import Aesop.BuiltinRules.DestructProducts
import SystemE.Meta.Tactics.Util
import SystemE.Meta.Tactics.Saturate

set_option autoImplicit false

open Lean Elab Tactic Meta

register_option systemE.simpAll : Bool := {
  defValue := true
  descr := "Run `simp_all` on a goal saturation could not close (default: true). Turn off for big contexts of area equations, where it can rewrite without end."
}

def getSimpAllOption : MetaM Bool := do
  return (← getOptions).getBool `systemE.simpAll true


namespace SystemE.Tactics

/- Data Structure for containing various information
   for the `euclid_apply` tactic
   Basically, everything here is used for reconstructing the tactic after
   the hole has been filled.


   `rule` : the argument to `euclid_apply, i.e., the application of some axiom to some arguments.
    When elaborated, `rule` will be a term of type `P -> Q`, where `P` is the hole to be filled
    `hole` : The antecedent of the above implication
    `nm ` : The name we will give to the premise `hole` once it is filled
    `isConstr` : True if the instance of `euclid_apply` is "constructive", i.e. is of the form `euclid_apply rule as i`
    `ident` : The identifier to be used to construct the object if `isConstr` is true
-/
structure EuclidStep where
  rule : Term
  hole : Expr
  holeName : Name
  isConstr := false
  idents : Array Ident

abbrev EuclidStepM := ReaderT EuclidStep TacticM

namespace EuclidStep

def init (g : MVarId) (hole : Expr) (rule : Term) (idents : Array Ident) : TacticM EuclidStep :=
  g.withContext do
    let n ← getUnusedUserName `aux
    return {hole := hole, holeName := n, rule := rule, isConstr := ¬ idents.isEmpty, idents := idents}

/- Add a new goal whose target is the whole to be filled.
   The original proof state will now have the hole as a premise.
 -/
def pushHole : EuclidStepM Unit := do
  let Γ ← read
  let p ← mkFreshExprMVar Γ.hole MetavarKind.natural
  let (_, mvarIdNew) ← Lean.MVarId.intro1P $ ← (← getMainGoal).assert Γ.holeName Γ.hole p
  replaceMainGoal [p.mvarId!, mvarIdNew]

/- We are now in a proof state where the hole has been filled, so we can reconstruct the tactic and apply the rule -/
private def applyHole (stx : Term) (hnm : Name) : EuclidStepM Unit := do
  let Γ ← read
  if Γ.isConstr then
    evalTactic $ ← `(tactic| obtain ⟨$Γ.idents,*, ($(mkIdent hnm))⟩ := $Γ.rule $stx)
  else
    evalTactic $ ← `(tactic| obtain ($(mkIdent hnm)) := $Γ.rule $stx)

/- invoke `applyHole` only if the hole actually exists -/
def finish : EuclidStepM Unit := do
  let Γ ← read
  withMainContext do
    match (← getLCtx).findFromUserName? Γ.holeName with
    | none =>   dbg_trace "finish: fail" ; failure
    | some d =>
      applyHole (← d.toExpr.toSyntax) (← getUnusedUserName `h) |>.run Γ
      evalTactic $ ← `(tactic| try (clear ($(mkIdent Γ.holeName))))
      -- Aesop no longer exposes the `aesop_destruct_products` tactic.
      -- Use its product-destructuring implementation directly.
      let saved ← Lean.Elab.Tactic.saveState
      try
        let ((goal, _), _) ← (Aesop.BuiltinRules.destructProductsCore (← getMainGoal) .reducible).run
        replaceMainGoal [goal]
      catch _ => saved.restore

end EuclidStep

open EuclidStep

private def simpAndSplit : TacticM Syntax := do
  if ← getSimpAllOption then
    `(tactic| try simp_all ; try split_ands)
  else
    `(tactic| try split_ands)

/--
The `euclid_finish` tactic proves the current goal by saturation; failing that, by `simp_all`.
Each conjunct left unproved is an error.
-/

def refersToCong (e : Expr) : MetaM Bool := do
match e.getAppFnArgs with
| (`Triangle.congruent, _) => return true
| _ => return false

def preprocess : TacticM Unit := do
  let ctx ← getLCtx
  for decl in ctx do
    if ← refersToCong decl.type then do
      let hname := decl.userName
      evalTactic $ ← `(tactic| try unfold Triangle.congruent at $(mkIdent hname):ident)
      evalTactic $ ← `(tactic| try simp at $(mkIdent hname):ident)

/-- ` (line N)` of the current step, for stats. -/
def stepLine : TacticM String := do
  match (← getRef).getPos? with
  | some p => return s!" (line {(← getFileMap).toPosition p |>.line})"
  | none => return ""

def EuclidFinish (isApply : Bool) : TacticM Unit := do
  if !isApply then preprocess
  if ← Saturate.getSaturateOption then
    if ← Saturate.close (← getMainGoal) then
      if systemE.stats.get (← getOptions) then logInfo m!"stats: saturated{← stepLine}"
      replaceMainGoal []
      return
  withMainContext do
    let subGoals ← evalTacticAt (← simpAndSplit) (← getMainGoal)
    replaceMainGoal subGoals
    for g in subGoals do
      let t ← instantiateMVars (← g.getType)
      logError m!"saturation could not prove {t}"
      g.admit

syntax "euclid_finish" : tactic

elab "euclid_finish" : tactic => withMainContext <| EuclidFinish false

/-
  Invoked when `euclid_apply` has a hole to be filled.
  `hole` : The expression corresponding to the `Prop` to be filled
  `rule` : The whole argument of `euclid_apply`, e.g. `circle_from_points a b`
  `ident` : The identifier to be used if the `euclid_apply` instance is constructive
-/
private def EuclidSolve : EuclidStepM Unit := do
  pushHole
  EuclidFinish true
  finish

/-
  Main function for `euclid_apply`
-/
def EuclidApply (rule : Term) (idents : Array Ident)  : TacticM Unit := do
  if (← getGoals).length != 1 then
    throwError "euclid_apply only works when there is a single goal"
  let hnm ← getUnusedUserName `h
  let τ ← inferType (← elabTerm rule none) >>= instantiateMVars

  match τ with
  | .forallE _ hole P _ => -- τ is an arrow
    if P.hasLooseBVars then  --  τ is an ∀
      evalTactic $ ← `(tactic| obtain ($(mkIdent hnm)) := $rule)
    else  -- τ is an implication, rather than ∀
      let Γ ← init (← getMainGoal) hole rule idents
      EuclidSolve |>.run Γ
  -- If there is no implication in the rule, i.e. no antecedent/hole to be filled, then just do the construction.
  | e =>
    match e.getAppFnArgs with
    | (``Exists, _) =>  -- τ is `∃ x, ...`
      evalTactic $ ← `(tactic| obtain ⟨$idents,*, ($(mkIdent hnm))⟩ := $rule)
    | _ =>
      evalTactic $ ← `(tactic| obtain ⟨$(mkIdent hnm)⟩ := $rule)

  elimAllConjunctions

syntax "euclid_apply" term : tactic

syntax "euclid_apply" term "as" ident : tactic

syntax "euclid_apply" term "as" "(" ident,+ ")" : tactic

syntax "euclid_assert" term : tactic

elab_rules : tactic
  | `(tactic| euclid_apply $t as $i) =>
    withMainContext $ EuclidApply t #[i]
  | `(tactic| euclid_apply $t as ($is,*)) =>
    withMainContext $ EuclidApply t is
  | `(tactic| euclid_apply $t) =>
    withMainContext $ EuclidApply t #[]

macro_rules
  | `(tactic| euclid_assert $t) => `(tactic| have : $t := by euclid_finish)

end SystemE.Tactics
