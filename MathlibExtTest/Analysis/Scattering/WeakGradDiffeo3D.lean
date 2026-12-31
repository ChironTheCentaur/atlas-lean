/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeakGradDiffeo3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeakGradDiffeo3D`

* The adjugate identity at the identity matrix and the Piola sum at `H = 0`.
* Non-vacuity of the chain rule's hypotheses: the dilation `Ψ w = 2 w` (inverse `z / 2`,
  `A = ½ id`) meets every one of them on any open `U`, and the rule then gives the weak gradient
  `½ Df(z / 2)` of `f(z / 2)`.
* Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.WeakGradDiffeo3D

open Set MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.WeakGradDiffeo3D

/-- `I · adj I = det I · I` at one entry. -/
example : ∑ i, (fun a b : Fin 3 => if a = b then (1 : ℝ) else 0) 0 i *
    adjE (fun a b => if a = b then 1 else 0) i 0 = 1 := by
  simp [adjE]

example (M : Fin 3 → Fin 3 → ℝ) : ∑ k, dAdjE M (fun _ _ _ => 0) k k 0 = 0 :=
  sum_dAdjE M _ (fun _ _ _ => rfl) 0

/-- The dilation `L = 2 · id`. -/
noncomputable def L2 : E3 →L[ℝ] E3 := (2 : ℝ) • ContinuousLinearMap.id ℝ E3

/-- The dilation meets the hypotheses of `HasWeakGradOn.comp_diffeo`, which then applies. -/
example {U : Set E3} (hU : IsOpen U) {f : E3 → ℂ} {Df : E3 → E3 →L[ℝ] ℂ}
    (hf : HasWeakGradOn f Df U) (hfi : LocallyIntegrableOn f U)
    (hDi : LocallyIntegrableOn Df U) :
    HasWeakGradOn (fun z => f ((1 / 2 : ℝ) • z))
      (fun z => (Df ((1 / 2 : ℝ) • z)).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E3))
      (L2 '' U) := by
  have hL : ∀ w, L2 w = (2 : ℝ) • w := fun w => rfl
  refine HasWeakGradOn.comp_diffeo (A := fun _ => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E3)
    hU L2.contDiff.contDiffOn
    (fun a _ b _ h => ?_) (fun w _ => ?_) (continuous_const_smul (1 / 2 : ℝ)).continuousOn
    (fun w _ u => ?_) hf hfi hDi
  · rw [hL, hL] at h
    exact smul_right_injective E3 (two_ne_zero) h
  · rw [hL, smul_smul]; norm_num
  · rw [L2.fderiv, hL]
    simp [smul_smul]

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradDiffeo3D.HasWeakGradOn.comp_diffeo' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGradDiffeo3D.HasWeakGradOn.comp_diffeo

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradDiffeo3D.div_cofV' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGradDiffeo3D.div_cofV

end MathlibExtTest.Analysis.Scattering.WeakGradDiffeo3D
