import Lake
open Lake DSL

package PQTGProofs where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib PQTGProofs where
  srcDir := "."

-- Fails the build if a theorem under `PQTGProofs` rests on more than Lean's
-- own axioms. See `Audit.lean`.
@[default_target]
lean_lib Audit where
  srcDir := "."

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.27.0"
