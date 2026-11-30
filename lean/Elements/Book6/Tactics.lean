import SystemE

/-
A tactic for Book 6's areas.
-/

open Lean Elab Tactic Meta

/-- `linarith`, with the area of each triangle in the goal and the hypotheses the same in
any order of its vertices: each is equal to the triangle with its vertices in one fixed
order (`area_symm_1`, `area_symm_2`). -/
elab "area_linarith" : tactic => withMainContext do
  let tris ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let visit (e : Expr) : MetaM Unit := do
    Meta.forEachExpr (← instantiateMVars e) fun s => do
      if s.isAppOfArity ``Triangle.ofPoints 3 then
        let t := (s.getAppArgs[0]!, s.getAppArgs[1]!, s.getAppArgs[2]!)
        unless (← tris.get).contains t do tris.modify (·.push t)
  visit (← getMainTarget)
  for d in ← getLCtx do
    if !d.isImplementationDetail then visit d.type
  let mut g ← getMainGoal
  for (x, y, z) in ← tris.get do
    let s := #[x, y, z].qsort Expr.lt
    -- `area xyz = area` of the sorted triangle
    let p ← match x == s[0]!, y == s[0]!, x == s[1]!, y == s[1]! with
      | true, _, _, true => pure none
      | true, _, _, false => some <$> mkAppM ``area_symm_2 #[x, y, z]
      | _, true, true, _ => some <$> do
          mkEqTrans (← mkAppM ``area_symm_2 #[x, y, z]) (← mkAppM ``area_symm_1 #[x, z, y])
      | _, true, false, _ => some <$> do mkEqSymm (← mkAppM ``area_symm_1 #[y, z, x])
      | _, _, true, _ => some <$> mkAppM ``area_symm_1 #[x, y, z]
      | _, _, false, _ => some <$> do
          mkEqTrans (← mkAppM ``area_symm_1 #[x, y, z]) (← mkAppM ``area_symm_2 #[z, x, y])
    if let some p := p then
      let (_, g') ← (← g.assert `h (← inferType p) p).intro1P
      g := g'
  replaceMainGoal [g]
  evalTactic (← `(tactic| linarith))
