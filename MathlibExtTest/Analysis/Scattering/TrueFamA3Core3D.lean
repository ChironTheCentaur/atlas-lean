/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueFamA3Chart3D

/-! Axiom guards for `TrueFamA3Core3D` and `TrueFamA3Chart3D` (A3 from a bend floor). -/

namespace MathlibExtTest.Analysis.Scattering.TrueFamA3Core3D

open MathlibExt.Analysis.Scattering.TrueFamA3Core3D
open MathlibExt.Analysis.Scattering.TrueFamA3Chart3D

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamA3Core3D.xfloor_of_bend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xfloor_of_bend

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamA3Core3D.xfloor_of_bend_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xfloor_of_bend_neg

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamA3Chart3D.xc_floor_of_bend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xc_floor_of_bend

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamA3Chart3D.xc_floor_of_bend_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xc_floor_of_bend_neg

/-- A worked instance (the hypotheses are satisfiable): `λ(t) = t`, so `λ' = 1` and `λ(0) = 0`;
`x = (2 - t²/2)⁻¹` solves `x' = x² t` on `[0, 1]`, and the floor `x(0) = 1/2` is attained at
`t = 0`. -/
example : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    floorC ((fun t : ℝ => (2 - t ^ 2 / 2)⁻¹) 0) 1 0 ≤ (fun t : ℝ => (2 - t ^ 2 / 2)⁻¹) t := by
  refine xfloor_of_bend (x := fun t : ℝ => (2 - t ^ 2 / 2)⁻¹) (T := 1) (Λ := 0)
    (lam := fun t => t) (lam' := fun _ => 1) one_pos ?_ ?_ ?_ (by norm_num) (by norm_num)
  · intro t ht
    have h2 : (2 - t ^ 2 / 2) ≠ 0 := by nlinarith [ht.1, ht.2]
    have h : HasDerivAt (fun t : ℝ => 2 - t ^ 2 / 2) (0 - ↑2 * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
    refine (h.inv h2).congr_deriv ?_
    field_simp
    ring
  · exact fun t _ => hasDerivAt_id t
  · exact fun _ _ => le_rfl

end MathlibExtTest.Analysis.Scattering.TrueFamA3Core3D
