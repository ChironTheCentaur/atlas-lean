/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxModelChristoffel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoxModelChristoffel3D`
-/

namespace MathlibExtTest.BoxModelChristoffel3D

open MathlibExt.Analysis.Scattering.BoxModelChristoffel3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Control: the flat inverse `ψ(z, y) = y − z` of `E w = z + w` (`Q = 0`) has `D²_yψ = 0`. -/
example (z v : E3) :
    MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.bil (fun p : E3 × E3 => p.2 - p.1) z v v =
      -(0 : E3) := by
  have h := inv_taylor_eq (ψ := fun p : E3 × E3 => p.2 - p.1) (z := z) (Ex := fun w => z + w)
    (Q := fun _ => 0) (r := 1) (K := 0) (c := 0) (ε₀ := 1) one_pos one_pos le_rfl le_rfl
    (fun t v => by simp) ?_ ?_ ?_
  · exact h.2.2 v
  · intro h _
    have hf : fderiv ℝ (fun p : E3 × E3 => p.2 - p.1) =
        fun _ => (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3) := by
      funext q
      exact ((ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt).fderiv
    rw [MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.taylor2_eq,
      MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.bil_apply, hf]
    simp
  · intro w _; simp
  · intro w _; simp

/-- Control: `x = 0` from `‖x‖ ≤ C ε` for small `ε`. -/
example (x : E3) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖x‖ ≤ 5 * ε) : x = 0 :=
  eq_zero_of_norm_le_mul one_pos h

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelChristoffel3D.inv_first_second'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_first_second

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelChristoffel3D.christoffel_apply_eq_chr'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms christoffel_apply_eq_chr

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelChristoffel3D.own_eq_chr'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_eq_chr

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelChristoffel3D.ownKappa_ge_class'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownKappa_ge_class

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelChristoffel3D.near_bend'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms near_bend

end MathlibExtTest.BoxModelChristoffel3D
