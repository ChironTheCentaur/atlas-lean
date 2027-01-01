/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ClosedRangePot3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ClosedRangePot3D`
-/

namespace MathlibExtTest.Analysis.Scattering.ClosedRangePot3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ClosedRangePot3D

/-- `Dom` contains every test one-form (non-vacuity): its graph pair lies in `Dom`. -/
example (ch : ScatChart) (F r : ℝ) {v : E3 → Vec3C} (hv : ch.IsTestField v) :
    ∃ x ∈ Dom ch F r, (x.1 : E3 → Vec3C) =ᵐ[ch.measureF r] v := by
  have h1 := memLp_test ch (r := r) hv
  have h2 := MathlibExt.Analysis.Scattering.PotentialsDensity3D.memLp_dsF ch F r
    (MathlibExt.Analysis.Scattering.ScatPoincare3D.test_contDiff_one hv) hv.2.1 hv.2.2
  exact ⟨(h1.toLp v, h2.toLp _), graph_le_dom ch F r ⟨v, hv, h1.coeFn_toLp, h2.coeFn_toLp⟩,
    h1.coeFn_toLp⟩

/-- The planted operator really is bounded by `1` and has non-closed range. -/
example : (∀ x n, ‖diagFun x n‖ ≤ ‖x n‖) ∧ ¬ ∃ x : ℕ → ℂ, Memℓp x 2 ∧ diagFun x = harm :=
  ⟨norm_diagFun_le, diag_not_closed.1⟩

/-- The constant: `(10 / F)² = 100 / F²`, 3b's form. -/
example (F : ℝ) : (10 / F) ^ 2 = 100 / F ^ 2 := by ring

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.potSpace_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms potSpace_eq_map

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.closedRange_needs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closedRange_needs_bound

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.Q_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Q_mem

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.Q_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Q_unique

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.potProj_eq_dsF_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms potProj_eq_dsF_Q

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.solProj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solProj_eq

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.solProj_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solProj_weak

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.solProj_weak_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solProj_weak_adj

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.polar_closed_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_closed_range

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.polar_grad_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_grad_bound

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.polar_grad_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_grad_cauchy

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.diag_not_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diag_not_closed

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.polar_dom_grad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_dom_grad

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.memLp_gradVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_gradVec

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePot3D.norm_gradVec_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_gradVec_sq

end MathlibExtTest.Analysis.Scattering.ClosedRangePot3D
