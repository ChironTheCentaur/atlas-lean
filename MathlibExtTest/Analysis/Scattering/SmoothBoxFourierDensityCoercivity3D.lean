/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D

/-!
# Tests for `SmoothBoxFourierDensityCoercivity3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), a counterexample showing that the coercivity
hypothesis cannot be dropped, and a smoke test on a smooth bump tensor.
-/

open MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D
open MeasureTheory Set Filter Topology Real

/-! ## Negative controls -/

example {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ N, IsFiniteMeasure (μ N)]
    (T : ℕ → ((Fin 3 → ℝ) → ι → ℝ) → Ω → ℝ) (M : ℕ → ℝ) (w : ℕ → Mode → ℝ)
    (hw : ∀ N m, 0 < w N m)
    (hsub : ∀ N f g, Continuous f → Continuous g → ∀ ω, T N (f - g) ω = T N f ω - T N g ω)
    (hbd : ∀ N (f : (Fin 3 → ℝ) → ι → ℝ) (B : ℝ), Continuous f →
      (∀ y ∈ box3D, ∀ i, |f y i| ≤ B) → ∀ ω, |T N f ω| ≤ M N * B)
    (hcoer : ∀ N (A B : Mode → ι → ℝ), B 0 = 0 →
      ∑ m ∈ halfModes N, w N m * ampSq (A m) (B m)
        ≤ ∫ ω, (T N (tensorTrigPoly (halfModes N) A B) ω) ^ 2 ∂μ N)
    (hrate : ∀ m, Tendsto
      (fun N : ℕ => (μ N).real univ * M N ^ 2 / (w N m * (N : ℝ) ^ 2)) atTop (𝓝 0))
    {h : (Fin 3 → ℝ) → ι → ℝ} (hC4 : ContDiff ℝ 4 h) (hsupp : tsupport h ⊆ openBox3D)
    (hker : ∀ N ω, T N h ω = 0) : h = 0 := by
  -- each control removes one hypothesis; the closing tactic is otherwise the one used at the end
  fail_if_success
    (clear hw
     refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
       ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption)
  fail_if_success
    (clear hsub
     refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
       ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption)
  fail_if_success
    (clear hbd
     refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
       ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption)
  fail_if_success
    (clear hcoer
     refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
       ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption)
  fail_if_success
    (clear hrate
     refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
       ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption)
  fail_if_success
    (clear hC4
     refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
       ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption)
  fail_if_success
    (clear hsupp
     refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
       ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption)
  fail_if_success
    (clear hker
     refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
       ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption)
  refine (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> assumption

-- `C⁴` regularity on the torus is load-bearing for the decay theorem.
example {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) (hp : Periodic3D f) :
    ∃ C, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ y ∈ box3D, |f y - partialSum3D f N y| ≤ C / N := by
  fail_if_success
    (clear hp
     refine (fourier_coeff_decay_of_C4_3D (Periodic3D.hasPeriodicC4Extension ?_ ?_)).imp
       (fun _ h => ⟨h.1, h.2.2⟩) <;> assumption)
  fail_if_success
    (clear hf
     refine (fourier_coeff_decay_of_C4_3D (Periodic3D.hasPeriodicC4Extension ?_ ?_)).imp
       (fun _ h => ⟨h.1, h.2.2⟩) <;> assumption)
  refine (fourier_coeff_decay_of_C4_3D (Periodic3D.hasPeriodicC4Extension ?_ ?_)).imp
    (fun _ h => ⟨h.1, h.2.2⟩) <;> assumption

/-! ## Counterexample to a weakened statement -/

-- Without coercivity the conclusion is false: the zero transform is additive and bounded and
-- kills the bump tensor, which is a nonzero `C_c⁴((0, 2π)³)` tensor.
example : ∃ (T : ((Fin 3 → ℝ) → Fin 6 → ℝ) → Unit → ℝ) (h : (Fin 3 → ℝ) → Fin 6 → ℝ),
    (∀ f g ω, T (f - g) ω = T f ω - T g ω) ∧ (∀ f ω, |T f ω| ≤ 0) ∧ ContDiff ℝ 4 h ∧
      tsupport h ⊆ openBox3D ∧ (∀ ω, T h ω = 0) ∧ h ≠ 0 :=
  ⟨fun _ _ => 0, bumpTensor, by simp, by simp, bumpTensor_contDiff, bumpTensor_tsupport, by simp,
    fun h0 => by
      have h2 := congrFun (bumpTensor_center.symm.trans (congrFun h0 _)) 0
      norm_num at h2⟩

/-! ## Smoke tests on the bump tensor -/

example (k : Fin 6) : ∃ C, 0 ≤ C ∧
    (∀ m, |fourierCoeffA3D (fun y => bumpTensor y k) m| ≤ C / (1 + modeSize m) ^ 4 ∧
      |fourierCoeffB3D (fun y => bumpTensor y k) m| ≤ C / (1 + modeSize m) ^ 4) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ y ∈ box3D,
      |bumpTensor y k - partialSum3D (fun y => bumpTensor y k) N y| ≤ C / N :=
  fourier_coeff_decay_of_C4_3D
    (hasPeriodicC4Extension_of_tsupport_subset (contDiff_pi.1 bumpTensor_contDiff k)
      ((closure_mono (Function.support_subset_iff.2 fun y (hy : bumpTensor y k ≠ 0)
        (h0 : bumpTensor y = 0) => hy (by simp [h0]))).trans bumpTensor_tsupport))

example : bumpTensor (fun _ => π) 5 = 6 := by rw [bumpTensor_center]; norm_num

example : ∃ ω, evalOracle bumpTensor ω ≠ 0 := evalOracle_bumpTensor_ne_zero

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.fourier_coeff_decay_of_C4_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_coeff_decay_of_C4_3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.hasPeriodicC4Extension_of_tsupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasPeriodicC4Extension_of_tsupport_subset

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.fourierCoeffA3D_trigPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierCoeffA3D_trigPoly

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.fourierCoeffB3D_trigPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierCoeffB3D_trigPoly

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.injectivity_of_multimode_coercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_of_multimode_coercivity

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.smooth_tensor_box_injectivity_from_multimode_coercivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smooth_tensor_box_injectivity_from_multimode_coercivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.smooth_tensor_box_injectivity_gaussian_family_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smooth_tensor_box_injectivity_gaussian_family_3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.evalOracle_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalOracle_injective

/--
info: 'MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D.evalOracle_bumpTensor_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalOracle_bumpTensor_ne_zero
