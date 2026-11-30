import Lake
open Lake DSL

-- SystemE is ported from LeanEuclid (MIT)
package elements where
  leanOptions := #[⟨`relaxedAutoImplicit, true⟩]
  allowNonModules := true

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

-- the saturation engine, compiled natively
lean_lib SaturateCore where
  precompileModules := true

lean_lib SystemE

@[default_target]
lean_lib Elements
