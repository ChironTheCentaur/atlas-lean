/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarKornClosure3D

/-! Axiom guards for `CollarKornClosure3D`, and a check that `korn_closure`'s hypotheses can be
met (the zero sequence, for any chart with a continuous coframe on an open `U ⊆ region`). -/

open MathlibExt.Analysis.Scattering.CollarKornClosure3D
open MeasureTheory Filter Topology MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.lintegral_sq_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.exists_L2_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_L2_limit

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.eLpNorm_sub_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_sub_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.exists_frameD_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_frameD_limit

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.continuous_frameD'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_frameD

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.fderiv_eq_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.L1locTendsto_fderiv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms L1locTendsto_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.locallyIntegrableOn_of_L1locTendsto'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms locallyIntegrableOn_of_L1locTendsto

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.tendsto_lintegral_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_lintegral_sq

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.measureF_ac_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measureF_ac_region

/--
info: 'MathlibExt.Analysis.Scattering.CollarKornClosure3D.korn_closure'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms korn_closure

/-- Interface check: the zero sequence meets every hypothesis of `korn_closure`. -/
example (ch : ScatChart) (F r : ℝ) {U : Set E3} (hU : IsOpen U) (hUr : U ⊆ ch.region)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) U) :
    ∃ Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ,
      (∀ j, MathlibExt.Analysis.Scattering.KillingWeakRegularity3D.HasWeakGradOn
        (fun _ : E3 => (0 : ℂ)) (Dv₀ j) U) ∧
      ∀ᵐ z ∂volume.restrict U, MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D.wdsF ch F
        (fun _ => 0) Dv₀ z = ch.dsF F (fun _ => 0) z := by
  have hD0 : ch.frameD (fun _ : E3 => (0 : Vec3C)) = 0 := by
    funext z i j
    simp [ScatChart.frameD]
  have h := korn_closure (r := r) (S := U) hU subset_rfl hUr F hθ hθc (v := fun _ _ => 0)
    (fun _ => contDiff_const) (v₀ := fun _ => 0) aestronglyMeasurable_const
    (g := ch.dsF F (fun _ => 0)) ?_ (C := 1) ENNReal.one_ne_top
    (fun _ => by rw [hD0]; exact MemLp.zero) (fun _ _ => by simp)
    (by simp) (by simp)
  · simpa using h
  · have e : ch.dsF F (fun _ => 0) = fun _ => 0 := by
      funext z
      simp [ScatChart.dsF, ScatChart.dsym, toSym6, hD0]
      rfl
    rw [e]
    exact aestronglyMeasurable_const
