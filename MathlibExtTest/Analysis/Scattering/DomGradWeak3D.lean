/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DomGradWeak3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.DomGradWeak3D`
-/

namespace MathlibExtTest.Analysis.Scattering.DomGradWeak3D

open Filter Topology MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ClosedRangePot3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.UCOnTau3D
open MathlibExt.Analysis.Scattering.DomGradWeak3D

/-- Non-vacuity: a test one-form, as a constant sequence, has its `gradVec` class as `Dom`
gradient, so the bridge applies to it. -/
example (ch : ScatChart) (F r : ℝ) {v : E3 → Vec3C} (hv : ch.IsTestField v)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ ch.region)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) ch.region) :
    ∃ x g, IsDomGrad ch F r x g ∧ AdmOn ch.region (domField θ x g) := by
  have h1 := memLp_test ch (r := r) hv
  have h2 := MathlibExt.Analysis.Scattering.PotentialsDensity3D.memLp_dsF ch F r
    (MathlibExt.Analysis.Scattering.ScatPoincare3D.test_contDiff_one hv) hv.2.1 hv.2.2
  have h3 := memLp_gradVec ch (r := r) hv
  have hg : IsDomGrad ch F r (h1.toLp v, h2.toLp _) (h3.toLp _) :=
    ⟨fun _ => (h1.toLp v, h2.toLp _), fun _ => v, fun _ => h3.toLp _,
      fun _ => ⟨hv, h1.coeFn_toLp, h2.coeFn_toLp, h3.coeFn_toLp⟩, tendsto_const_nhds,
      tendsto_const_nhds⟩
  exact ⟨_, _, hg, admOn_of_isDomGrad hg ch.isOpen_region subset_rfl hθ hθc⟩

/-- The pointwise coframe bound, at the zero coframe. -/
example (a b : GradT) (j : Fin 3) :
    ‖eucGradAt (fun _ => 0) a j - eucGradAt (fun _ => 0) b j‖ ≤ 0 := by
  simpa using norm_eucGradAt_sub_le (fun _ => 0) a b j

/--
info: 'MathlibExt.Analysis.Scattering.DomGradWeak3D.admOn_of_isDomGrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms admOn_of_isDomGrad

/--
info: 'MathlibExt.Analysis.Scattering.DomGradWeak3D.polar_dom_admOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_dom_admOn

/--
info: 'MathlibExt.Analysis.Scattering.DomGradWeak3D.l1loc_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms l1loc_of_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.DomGradWeak3D.lintegral_le_eLpNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_le_eLpNorm

/--
info: 'MathlibExt.Analysis.Scattering.DomGradWeak3D.fderiv_eq_eucGrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_eq_eucGrad

end MathlibExtTest.Analysis.Scattering.DomGradWeak3D
