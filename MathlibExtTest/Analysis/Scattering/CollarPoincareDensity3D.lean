/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarPoincareDensity3D

/-! Axiom guards for `CollarPoincareDensity3D`, and a check that `closure_weak`'s hypotheses
can be met (the zero sequence). -/

open MathlibExt.Analysis.Scattering.CollarPoincareDensity3D
open MeasureTheory MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.tendsto_integral_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_integral_smul

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.hasWeakGradOn_of_tendsto'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasWeakGradOn_of_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.hasWeakGradOn_of_contDiff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasWeakGradOn_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.ae_eq_of_L1locTendsto'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_eq_of_L1locTendsto

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.ae_restrict_of_compact'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_restrict_of_compact

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.norm_le_sum_coord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_sum_coord

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.norm_toSym6_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_toSym6_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.wdsF_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wdsF_sub

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.exists_norm_wdsF_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_wdsF_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.L1locTendsto_dsF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms L1locTendsto_dsF

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.L1locTendsto_coord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms L1locTendsto_coord

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.closure_weak'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closure_weak

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.rootSq_add_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rootSq_add_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.collar_poincare_closure'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collar_poincare_closure

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.continuousOn_weight'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_weight

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.exists_lintegral_le_measureF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_lintegral_le_measureF

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.L1locTendsto_of_measureF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms L1locTendsto_of_measureF

/--
info: 'MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.aestronglyMeasurable_wdsF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aestronglyMeasurable_wdsF

/-- Interface check: the zero sequence meets every hypothesis of `closure_weak`. -/
example (ch : ScatChart) (F : ℝ) :
    (∀ _j : Fin 3, MathlibExt.Analysis.Scattering.KillingWeakRegularity3D.HasWeakGradOn
      (fun _ : E3 => (0 : ℂ)) (fun _ => 0) ch.region) := by
  have h0 : ∀ (V : Type) [NormedAddCommGroup V] (f : ℕ → E3 → V) (f₀ : E3 → V),
      f = (fun _ => f₀) → L1locTendsto f f₀ ch.region := by
    intro V _ f f₀ hf K _ _
    subst hf
    simp
  have hw : MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D.wdsF ch F (fun _ => 0)
      (fun _ _ => 0) = fun _ => 0 := by
    funext z
    simp [MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D.wdsF,
      MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D.wdsym,
      MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D.conjGrad, toSym6]
    rfl
  have hc := closure_weak (ch := ch) ch.isOpen_region subset_rfl F (v := fun _ _ => 0)
    (fun _ => contDiff_const) (v₀ := fun _ => 0) (Dv₀ := fun _ _ => 0)
    (fun _ => continuous_const.locallyIntegrable.locallyIntegrableOn _)
    (fun _ => continuous_const.locallyIntegrable.locallyIntegrableOn _)
    aestronglyMeasurable_const (fun _ => aestronglyMeasurable_const) (h0 _ _ _ rfl)
    (fun j => h0 _ _ _ (by funext n z; simp))
  simpa using hc.1
