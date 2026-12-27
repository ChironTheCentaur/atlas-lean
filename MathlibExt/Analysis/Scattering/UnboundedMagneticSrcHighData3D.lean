/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighDiv3D
public import MathlibExt.Analysis.Scattering.HabermanLittlewoodPaley3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCut3D
public import MathlibExt.Analysis.Scattering.HabermanAvgQ3D

/-!
# Size of the divergence data of a dyadic piece (assembly rung A2-3c-2)

Rung A2-3c of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file bounds data for one term of the source, it does not prove the theorem.

* `slobNorm_convK_le`: `slobNorm σ (K ∗ A) ≤ ‖K‖₁ · slobNorm σ A` (Young + Minkowski);
* `hPiece_eq_convK`: `hⱼ = c⁻¹ · (k_c ∗ A)`, `k = 𝓕⁻ lpSym j`, `k_c` its `L¹`-normalised dilate;
* `slobNorm_hPiece_le`: `slobNorm σ hⱼ ≤ c⁻¹ ‖𝓕⁻ lpSym j‖₁ slobNorm σ A`, so the divergence
  data of the piece at frequency `c` cost `c⁻¹`, uniformly in `c`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory Real
open scoped SchwartzMap ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (dataNorm)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (kerDil lintegral_comp_smul_pos)

/-- **Young + Minkowski in `slobNorm`.** -/
theorem slobNorm_convK_le {K A : R3 → ℂ} (hK : Measurable K) {CK : ℝ}
    (hKb : ∀ z, ‖K z‖ ≤ CK)
    (hA : Integrable A) (hAm : Measurable A) (σ : ℝ) :
    slobNorm σ (convK K A) ≤ (∫⁻ z, ‖K z‖ₑ) * slobNorm σ A := by
  have hint : ∀ a, Integrable (fun z => K z * A (a - z)) := fun a => by
    exact (hA.comp_sub_left a).bdd_mul hK.aestronglyMeasurable (Filter.Eventually.of_forall hKb)
  have hL : eLpNorm (convK K A) 3 volume ≤ (∫⁻ z, ‖K z‖ₑ) * eLpNorm A 3 volume := by
    have h := eLpNorm_convolution_le (p := 3) (by norm_num) (by norm_num) hK hAm
    rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable] at h
    exact h
  have hD : slobD σ (convK K A) ^ (1 / 3 : ℝ) ≤ (∫⁻ z, ‖K z‖ₑ) * slobD σ A ^ (1 / 3 : ℝ) := by
    calc slobD σ (convK K A) ^ (1 / 3 : ℝ)
        ≤ ((∫⁻ z, ‖K z‖ₑ) ^ (3 : ℝ) * slobD σ A) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow (slobD_convK_le hK hAm σ hint) (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
  rw [slobNorm_eq, slobNorm_eq, mul_add]
  exact add_le_add hL hD

theorem slobNorm_const_mul (σ : ℝ) (c : ℂ) (g : R3 → ℂ) :
    slobNorm σ (fun a => c * g a) = ‖c‖ₑ * slobNorm σ g := by
  rw [slobNorm_eq, slobNorm_eq, slobD_const_mul, show (fun a => c * g a) = c • g from rfl,
    eLpNorm_const_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    mul_add]
  norm_num

/-- The divergence potential as a convolution: `hⱼ = c⁻¹ · (k_c ∗ A)`, `k = 𝓕⁻ lpSym j`. -/
theorem hPiece_eq_convK {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A) (j : Fin 3)
    (x : R3) :
    hPiece c A j x = (c : ℂ)⁻¹ * convK (kerDil c (𝓕⁻ (lpSym j : R3 → ℂ))) A x := by
  rw [hPiece, mcut_const_mul, mcut]
  simp only
  rw [HabermanDyadicSlob3D.fourierInv_mul_fourier_eq_conv hc (lpSym j).integrable hA]
  rfl

theorem lintegral_enorm_kerDil {c : ℝ} (hc : 0 < c) (k : R3 → ℂ) :
    ∫⁻ y, ‖kerDil c k y‖ₑ = ∫⁻ y, ‖k y‖ₑ := by
  simp only [kerDil, eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top,
    lintegral_comp_smul_pos hc (fun y => ‖k y‖ₑ), ← mul_assoc]
  have : ‖((c ^ 3 : ℝ) : ℂ)‖ₑ * ENNReal.ofReal (c ^ 3)⁻¹ = 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [this, one_mul]

/-- The `L¹` norm of the gauge kernel `𝓕⁻ lpSym j`. -/
def hKerL1 (j : Fin 3) : ℝ≥0∞ := ∫⁻ y, ‖𝓕⁻ (lpSym j : R3 → ℂ) y‖ₑ

theorem hKerL1_ne_top (j : Fin 3) : hKerL1 j ≠ ⊤ := by
  rw [hKerL1, ← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ (lpSym j) : 𝓢(R3, ℂ)).integrable.2.ne

/-- **The divergence data cost `c⁻¹`.** `slobNorm σ hⱼ ≤ c⁻¹ ‖𝓕⁻ lpSym j‖₁ slobNorm σ A`. -/
theorem slobNorm_hPiece_le {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A)
    (hAm : Measurable A) (j : Fin 3) (σ : ℝ) :
    slobNorm σ (hPiece c A j) ≤ ENNReal.ofReal c⁻¹ * hKerL1 j * slobNorm σ A := by
  set k := kerDil c (𝓕⁻ (lpSym j : R3 → ℂ))
  have hkc : Continuous k := by
    have : Continuous (𝓕⁻ (lpSym j : R3 → ℂ)) := by
      rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ (lpSym j) : 𝓢(R3, ℂ)).continuous
    exact continuous_const.mul (this.comp (continuous_const_smul c))
  obtain ⟨C0, hC0⟩ : ∃ C, ∀ y, ‖𝓕⁻ (lpSym j : R3 → ℂ) y‖ ≤ C := by
    rw [← SchwartzMap.fourierInv_coe]
    exact ⟨_, fun y => (𝓕⁻ (lpSym j) : 𝓢(R3, ℂ)).norm_le_seminorm ℝ y⟩
  have hkb : ∀ z, ‖k z‖ ≤ c ^ 3 * C0 := fun z => by
    simp only [k, kerDil, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ c ^ 3)]
    exact mul_le_mul_of_nonneg_left (hC0 _) (by positivity)
  have he : hPiece c A j = fun x => (c : ℂ)⁻¹ * convK k A x :=
    funext (hPiece_eq_convK hc hA j)
  have hcn : ‖((c : ℂ)⁻¹)‖ₑ = ENNReal.ofReal c⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
  rw [he, slobNorm_const_mul, hcn, mul_assoc]
  have hmain := slobNorm_convK_le hkc.measurable hkb hA hAm σ
  rw [lintegral_enorm_kerDil hc] at hmain
  gcongr
  exact hmain

/-! ## The exact triangle inequality for `slobNorm` -/

/-- The difference quotient whose `L³(ℝ³ × ℝ³)` norm is `slobD^{1/3}`. -/
def slobG (σ : ℝ) (f : R3 → ℂ) (q : R3 × R3) : ℝ≥0∞ :=
  ‖f q.1 - f q.2‖ₑ / ‖q.1 - q.2‖ₑ ^ (1 + σ)

theorem measurable_slobG {f : R3 → ℂ} (hf : Measurable f) (σ : ℝ) : Measurable (slobG σ f) :=
  ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.div
    ((measurable_fst.sub measurable_snd).eNorm.pow_const _)

theorem slobD_eq_slobG {f : R3 → ℂ} (hf : Measurable f) (σ : ℝ) :
    slobD σ f = ∫⁻ q, slobG σ f q ^ (3 : ℝ) ∂(volume.prod volume) := by
  rw [lintegral_prod _ ((measurable_slobG hf σ).pow_const _).aemeasurable]
  unfold slobD slobG
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  congr 2; ring

theorem slobG_add_le (σ : ℝ) (f g : R3 → ℂ) (q : R3 × R3) :
    slobG σ (fun a => f a + g a) q ≤ slobG σ f q + slobG σ g q := by
  unfold slobG
  rw [← ENNReal.add_div]
  gcongr
  calc ‖f q.1 + g q.1 - (f q.2 + g q.2)‖ₑ = ‖(f q.1 - f q.2) + (g q.1 - g q.2)‖ₑ := by
        congr 1; ring
    _ ≤ _ := eNorm_add_le _ _

/-- **Minkowski for `slobNorm`**, constant `1`. -/
theorem slobNorm_add_le' {f g : R3 → ℂ} (hf : Measurable f) (hg : Measurable g) (σ : ℝ) :
    slobNorm σ (fun a => f a + g a) ≤ slobNorm σ f + slobNorm σ g := by
  rw [slobNorm_eq, slobNorm_eq, slobNorm_eq, add_add_add_comm]
  gcongr
  · exact eLpNorm_add_le (f := f) (g := g) (by norm_num)
  · rw [slobD_eq_slobG (show Measurable (fun a => f a + g a) from hf.add hg), slobD_eq_slobG hf,
      slobD_eq_slobG hg]
    calc (∫⁻ q, slobG σ (fun a => f a + g a) q ^ (3 : ℝ) ∂(volume.prod volume)) ^ (1 / 3 : ℝ)
        ≤ (∫⁻ q, (slobG σ f + slobG σ g) q ^ (3 : ℝ) ∂(volume.prod volume)) ^ (1 / 3 : ℝ) := by
          gcongr with q; exact slobG_add_le σ f g q
      _ ≤ _ := ENNReal.lintegral_Lp_add_le (measurable_slobG hf σ).aemeasurable
          (measurable_slobG hg σ).aemeasurable (by norm_num)

theorem slobNorm_finsetSum_le {ι : Type*} (s : Finset ι) {f : ι → R3 → ℂ}
    (hf : ∀ i, Measurable (f i)) (σ : ℝ) :
    slobNorm σ (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, slobNorm σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [slobNorm_eq, slobD]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (slobNorm_add_le' (hf i) (Finset.measurable_sum s fun j _ => hf j) σ).trans
      (add_le_add le_rfl ih)

/-! ## The data of one dyadic piece -/

theorem measurable_hPiece {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A) (j : Fin 3) :
    Measurable (hPiece c A j) := by
  exact (HabermanAvgInterp3D.continuous_mcut hc (lpSym j) (hA.const_mul _)).measurable

theorem contDiff_pd {ψ : 𝓢(R3, ℂ)} (j : Fin 3) : ContDiff ℝ ∞ (pd j ψ) := by
  unfold pd
  exact ((ψ.smooth ⊤).fderiv_right (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_pd {ψ : 𝓢(R3, ℂ)} (hψ : HasCompactSupport (ψ : R3 → ℂ)) (j : Fin 3) :
    HasCompactSupport (pd j ψ) :=
  hψ.fderiv_apply (𝕜 := ℝ) _

/-- **Data of one piece.** `dataNorm σ (g₀, g) ≤ C c⁻¹ slobNorm σ A` with `C` independent of `c`
and of `A`. -/
theorem dataNorm_piece_le {ψ : 𝓢(R3, ℂ)} (hψ : HasCompactSupport (ψ : R3 → ℂ)) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {c : ℝ}, 0 < c → ∀ {A : R3 → ℂ}, Integrable A → Measurable A →
      dataNorm σ (fun x => -∑ j, pd j ψ x * hPiece c A j x) (fun j x => ψ x * hPiece c A j x) ≤
        C * ENNReal.ofReal c⁻¹ * slobNorm σ A := by
  obtain ⟨C1, hC1, h1⟩ := exists_slobNorm_mul_le (ψ.smooth ⊤) hψ hσ0 hσ1
  choose Cd hCd hd using fun j : Fin 3 =>
    exists_slobNorm_mul_le (contDiff_pd (ψ := ψ) j) (hasCompactSupport_pd hψ j) hσ0 hσ1
  refine ⟨∑ j, (Cd j + C1) * hKerL1 j, ?_, fun {c} hc {A} hA hAm => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun j _ =>
      ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hCd j, hC1⟩) (hKerL1_ne_top j)
  have hm := measurable_hPiece hc hA
  have hH : ∀ j, slobNorm σ (hPiece c A j) ≤ ENNReal.ofReal c⁻¹ * hKerL1 j * slobNorm σ A :=
    fun j => slobNorm_hPiece_le hc hA hAm j σ
  have hneg : (fun x => -∑ j, pd j ψ x * hPiece c A j x) =
      fun x => (-1 : ℂ) * ∑ j, pd j ψ x * hPiece c A j x := by funext x; ring
  have hpdm : ∀ j, Measurable (pd j ψ) := fun j => (contDiff_pd (ψ := ψ) j).continuous.measurable
  have h0 : slobNorm σ (fun x => -∑ j, pd j ψ x * hPiece c A j x) ≤
      ∑ j, Cd j * (ENNReal.ofReal c⁻¹ * hKerL1 j * slobNorm σ A) := by
    rw [hneg, slobNorm_const_mul, eNorm_neg, eNorm_one, one_mul]
    refine (slobNorm_finsetSum_le _ (fun j => (hpdm j).mul (hm j)) σ).trans
      (Finset.sum_le_sum fun j _ => (hd j _ (hm j)).trans ?_)
    gcongr; exact hH j
  have hg : ∀ j, slobNorm σ (fun x => ψ x * hPiece c A j x) ≤
      C1 * (ENNReal.ofReal c⁻¹ * hKerL1 j * slobNorm σ A) := fun j =>
    (h1 _ (hm j)).trans (by gcongr; exact hH j)
  unfold dataNorm
  calc _ ≤ ∑ j, Cd j * (ENNReal.ofReal c⁻¹ * hKerL1 j * slobNorm σ A) +
        ∑ j, C1 * (ENNReal.ofReal c⁻¹ * hKerL1 j * slobNorm σ A) :=
        add_le_add h0 (Finset.sum_le_sum fun j _ => hg j)
    _ = _ := by
        rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
