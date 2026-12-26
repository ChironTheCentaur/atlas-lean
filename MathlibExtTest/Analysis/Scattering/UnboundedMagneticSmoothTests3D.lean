/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D

open MeasureTheory Metric
open scoped ENNReal Convolution
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D

/-! Statement freeze and axiom audit for the MS5 kill test (testing on `H¹₀(B)` via mollifiers). -/

/-- The kill-test statement, restated: smooth tests in `B_R`, `R > 1`, give all `IsH10B` tests. -/
example {R : ℝ} (hR : 1 < R) {α : Fin 3 → E3 → ℂ} {β : E3 → ℂ}
    (hα : ∀ j, MemLp (α j) 2 (volume.restrict (ball (0 : E3) R)))
    (hβ : MemLp β (6 / 5) (volume.restrict (ball (0 : E3) R)))
    (hsol : ∀ θ, IsTest θ → tsupport θ ⊆ ball (0 : E3) R →
      ∫ x in ball (0 : E3) R, (∑ j, α j x * pd j θ x) + β x * θ x = 0)
    {w : E3 → ℂ} {Gw : Fin 3 → E3 → ℂ} (hw : IsH10B w Gw) :
    ∫ x in ball (0 : E3) R, (∑ j, α j x * Gw j x) + β x * w x = 0 :=
  form_eq_zero_of_isH10B hR hα hβ hsol hw

/-- Mollifiers converge in every `Lᵖ`, `1 ≤ p < ∞`. -/
example {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : E3 → ℂ} (hf : MemLp f p volume)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : E3), φ.rOut < r → eLpNorm (moll φ f - f) p volume ≤ ε :=
  exists_eLpNorm_moll_sub_le hp1 hp hf hε

example (φ : ContDiffBump (0 : E3)) (f : E3 → ℂ) :
    moll φ f = (φ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ), volume] f :=
  rfl

/-- The weak gradient commutes with mollification. -/
example (φ : ContDiffBump (0 : E3)) {w : E3 → ℂ} {Gw : Fin 3 → E3 → ℂ}
    (hw : LocallyIntegrable w volume)
    (hweak : ∀ θ, IsTest θ → ∀ j, ∫ x, w x * pd j θ x = -∫ x, Gw j x * θ x) (j : Fin 3) (x : E3) :
    pd j (moll φ w) x = moll φ (Gw j) x :=
  pd_moll_eq φ hw hweak j x

/-- The set-up is not vacuous: `IsH10B 0 0`, so the conclusion is about a non-empty class. -/
example : IsH10B (0 : E3 → ℂ) (fun _ => 0) :=
  ⟨MemLp.zero, MemLp.zero, fun _ => MemLp.zero, fun φ _ j => by simp,
    Filter.Eventually.of_forall fun _ _ => rfl⟩

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D.form_eq_zero_of_isH10B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms form_eq_zero_of_isH10B

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D.exists_eLpNorm_moll_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eLpNorm_moll_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D.exists_eLpNorm_moll_sub_le_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eLpNorm_moll_sub_le_of_continuous

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D.eLpNorm_moll_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_moll_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D.pd_moll_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_moll_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D.pd_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_moll

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D.moll_eq_zero_of_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moll_eq_zero_of_ae

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D.lintegral_enorm_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_enorm_mul_le
