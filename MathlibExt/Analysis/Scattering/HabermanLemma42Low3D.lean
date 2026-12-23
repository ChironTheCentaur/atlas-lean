/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma42Split3D

/-!
# Haberman's Lemma 4.2 on `ℝ³`: the `-ζ` frame and conjugation (AH81, rung 4b-3a)

On top of `HabermanLemma42Split3D` (rung 4b-2, same namespace), for B. Haberman, arXiv:1410.2201,
Lemma 4.2. In the bilinear form `∫ a·∇(u v)` the second factor `v` lives in `X^{1/2}_{-ζ}`, while
Lemma 4.1 (`habLemma41`) is stated for one frame. With `IsNegFrame F G` (`G` is the frame of `-ζ`):

* `habSym_of_isNegFrame`, `habMod_of_isNegFrame`: the symbols of `G` are those of `F` at `-k`;
* `fourier_conj`, `fourierInv_conj`: `𝓕 (conj f) ξ = conj (𝓕 f (-ξ))` and the inverse form;
* `habX_of_isNegFrame`: `‖v‖_{X_{-ζ}} = ‖conj v‖_{X_ζ}` (`habConj` is conjugation on `𝓢`);
* `habQ_of_isNegFrame`, `habLowPart_of_isNegFrame`: the `G`-cutoffs of `v` are the conjugates of the
  `F`-cutoffs of `conj v`, so every `L^p` norm of them can be read off in the frame `F`;
* `habLemma41_negFrame`, `habLemma41_negFrame_swap`: Lemma 4.1 with `u ∈ X_ζ`, `v ∈ X_{-ζ}`, either
  factor on the `L⁶` side;
* `convolution_fourierInv_mul`: if `𝓕 K = 1` on `supp A + supp B` then `K ∗ (𝓕⁻A · 𝓕⁻B) = 𝓕⁻A · 𝓕⁻B`
  (how the smooth cutoffs `P_λ`, `P^1_{≤8ν}` are inserted in front of a product of shells).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform ComplexConjugate
open scoped ENNReal SchwartzMap Convolution

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `G` is the frame of `-ζ` when `F` is the frame of `ζ`. -/
def IsNegFrame (F G : HabFrame) : Prop := G.e1 = -F.e1 ∧ G.e2 = -F.e2

/-- The frame `(-e₁, -e₂)`. -/
def habNegFrame (F : HabFrame) : HabFrame where
  e1 := -F.e1
  e2 := -F.e2
  norm_e1 := by rw [norm_neg, F.norm_e1]
  norm_e2 := by rw [norm_neg, F.norm_e2]
  inner_e1_e2 := by rw [inner_neg_left, inner_neg_right, neg_neg, F.inner_e1_e2]

theorem isNegFrame_habNegFrame (F : HabFrame) : IsNegFrame F (habNegFrame F) := ⟨rfl, rfl⟩

theorem habSym_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ : ℝ) (k : R3) :
    habSym τ G k = habSym τ F (-k) := by
  simp only [habSym, h.1, h.2, inner_neg_left, inner_neg_right, norm_neg]

theorem perpSq_neg_left (e x : R3) : perpSq (-e) x = perpSq e x := by
  simp only [perpSq, inner_neg_left, neg_sq]

theorem perpSq_neg_right (e x : R3) : perpSq e (-x) = perpSq e x := by
  simp only [perpSq, inner_neg_right, neg_sq, norm_neg]

theorem habMod_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ : ℝ) (k : R3) :
    habMod τ G k = habMod τ F (-k) := by
  have : k - τ • G.e2 = -(-k - τ • F.e2) := by rw [h.2]; module
  simp only [habMod, h.1, perpSq_neg_left, this, perpSq_neg_right, inner_neg_left,
    inner_neg_right, abs_neg]

theorem freq_neg (ξ : R3) : freq (-ξ) = -freq ξ := by simp [freq]

/-- Complex conjugation on `𝓢(ℝ³, ℂ)`. -/
def habConj (u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap u

theorem habConj_apply (u : 𝓢(R3, ℂ)) (x : R3) : habConj u x = conj (u x) := rfl

theorem fourier_conj (f : R3 → ℂ) (ξ : R3) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  congr 1; ext x
  simp only [Circle.smul_def, smul_eq_mul, map_mul, inner_neg_right, neg_neg]
  congr 1
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

theorem fourierInv_conj (g : R3 → ℂ) (x : R3) :
    𝓕⁻ (fun ξ => conj (g (-ξ))) x = conj (𝓕⁻ g x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1; ext ξ
  simp only [Circle.smul_def, smul_eq_mul, map_mul, inner_neg_left]
  congr 1
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

theorem habXHat_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ b : ℝ) (g : R3 → ℂ) :
    habXHat τ G b g = habXHat τ F b (fun ξ => conj (g (-ξ))) := by
  rw [habXHat, habXHat, ← lintegral_neg_eq_self]
  congr 1; ext ξ
  rw [habSym_of_isNegFrame h, freq_neg, neg_neg, RCLike.eNorm_conj]

theorem habX_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ b : ℝ) (v : 𝓢(R3, ℂ)) :
    habX τ G b v = habX τ F b (habConj v) := by
  rw [habX, habX, habXHat_of_isNegFrame h]
  congr 1; ext ξ
  have := fourier_conj (⇑v) ξ
  simp only [SchwartzMap.fourier_coe] at *
  rw [show (⇑(habConj v)) = fun x => conj (v x) from rfl, this]

theorem fourier_habConj (v : 𝓢(R3, ℂ)) (ξ : R3) :
    (𝓕 (habConj v) : 𝓢(R3, ℂ)) ξ = conj ((𝓕 v : 𝓢(R3, ℂ)) (-ξ)) := by
  have := fourier_conj (⇑v) ξ
  simp only [SchwartzMap.fourier_coe] at *
  exact this

/-- A cutoff in the frame `G` is the conjugate of the reflected cutoff in the frame `F`. -/
theorem fourierInv_indicator_reflect {S T : Set R3} (hST : ∀ ξ, ξ ∈ S ↔ -ξ ∈ T) (g : R3 → ℂ)
    (x : R3) : 𝓕⁻ (S.indicator g) x = conj (𝓕⁻ (T.indicator (fun ξ => conj (g (-ξ)))) x) := by
  rw [← fourierInv_conj]
  refine congrArg (fun h : R3 → ℂ => 𝓕⁻ h x) (funext fun ξ => ?_)
  by_cases h : ξ ∈ S
  · rw [indicator_of_mem h, indicator_of_mem ((hST ξ).1 h), neg_neg, Complex.conj_conj]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hST ξ).2 h')), map_zero]

theorem mem_habShell_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ l : ℝ) (ξ : R3) :
    ξ ∈ habShell τ G l ↔ -ξ ∈ habShell τ F l := by
  simp only [habShell, mem_ofPred_eq, habMod_of_isNegFrame h, freq_neg]

theorem mem_habLow_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ : ℝ) (ξ : R3) :
    ξ ∈ habLow τ G ↔ -ξ ∈ habLow τ F := by
  simp only [habLow, mem_ofPred_eq, habMod_of_isNegFrame h, freq_neg]

theorem habQ_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ l : ℝ) (v : 𝓢(R3, ℂ))
    (x : R3) : habQ τ G l v x = conj (habQ τ F l (habConj v) x) := by
  rw [habQ, habQ, fourierInv_indicator_reflect (mem_habShell_of_isNegFrame h τ l)]
  have hc : (fun ξ => conj ((𝓕 v : 𝓢(R3, ℂ)) (-ξ))) = ⇑(𝓕 (habConj v) : 𝓢(R3, ℂ)) :=
    funext fun ξ => (fourier_habConj v ξ).symm
  rw [hc]

theorem habLowPart_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ : ℝ) (v : 𝓢(R3, ℂ))
    (x : R3) : habLowPart τ G (𝓕 v : 𝓢(R3, ℂ)) x =
      conj (habLowPart τ F (𝓕 (habConj v) : 𝓢(R3, ℂ)) x) := by
  rw [habLowPart, habLowPart, fourierInv_indicator_reflect (mem_habLow_of_isNegFrame h τ)]
  have hc : (fun ξ => conj ((𝓕 v : 𝓢(R3, ℂ)) (-ξ))) = ⇑(𝓕 (habConj v) : 𝓢(R3, ℂ)) :=
    funext fun ξ => (fourier_habConj v ξ).symm
  rw [hc]

theorem eLpNorm_conj (f : R3 → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x => conj (f x)) p volume = eLpNorm f p volume := by
  have hm : AEStronglyMeasurable (fun x => conj (f x)) volume ↔ AEStronglyMeasurable f volume :=
    ⟨fun h => by simpa using Complex.continuous_conj.comp_aestronglyMeasurable h,
      fun h => Complex.continuous_conj.comp_aestronglyMeasurable h⟩
  simp only [eLpNorm, eLpNorm', eLpNormEssSup, RCLike.eNorm_conj]
  by_cases hf : AEStronglyMeasurable f volume
  · rw [ite_eq_left (hm.2 hf), ite_eq_left hf]
  · rw [ite_eq_right (fun h => hf (hm.1 h)), ite_eq_right hf]

theorem eLpNorm_habQ_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ l : ℝ)
    (v : 𝓢(R3, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (habQ τ G l v) p volume = eLpNorm (habQ τ F l (habConj v)) p volume := by
  rw [← eLpNorm_conj]
  congr 1; ext x
  rw [habQ_of_isNegFrame h, Complex.conj_conj]

theorem eLpNorm_habLowPart_of_isNegFrame {F G : HabFrame} (h : IsNegFrame F G) (τ : ℝ)
    (v : 𝓢(R3, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (habLowPart τ G (𝓕 v : 𝓢(R3, ℂ))) p volume =
      eLpNorm (habLowPart τ F (𝓕 (habConj v) : 𝓢(R3, ℂ))) p volume := by
  rw [← eLpNorm_conj]
  congr 1; ext x
  rw [habLowPart_of_isNegFrame h, Complex.conj_conj]

/-! ### Lemma 4.1 across the frames of `ζ` and `-ζ` -/

/-- `habLemma41` with `v ∈ X_{-ζ}` (frame `G`) on the `L²` side. -/
theorem habLemma41_negFrame {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) {F G : HabFrame}
    (h : IsNegFrame F G) (u v : 𝓢(R3, ℂ)) :
    ∑' j, ∑' k, ENNReal.ofReal (min 1 ((habLev τ j / lam) ^ (1 / 3 : ℝ))) *
        eLpNorm (habQ τ F (habLev τ (j + k)) u) 6 volume *
        eLpNorm (habQ τ G (habLev τ j) v) 2 volume ≤
      ENNReal.ofReal (3 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹ *
          (lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ))) *
        habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) v ^ (1 / 2 : ℝ) := by
  simp only [eLpNorm_habQ_of_isNegFrame h, habX_of_isNegFrame h]
  exact habLemma41 hτ hlam F u (habConj v)

/-- `habLemma41` with `v ∈ X_{-ζ}` (frame `G`) on the `L⁶` side. -/
theorem habLemma41_negFrame_swap {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) {F G : HabFrame}
    (h : IsNegFrame F G) (u v : 𝓢(R3, ℂ)) :
    ∑' j, ∑' k, ENNReal.ofReal (min 1 ((habLev τ j / lam) ^ (1 / 3 : ℝ))) *
        eLpNorm (habQ τ G (habLev τ (j + k)) v) 6 volume *
        eLpNorm (habQ τ F (habLev τ j) u) 2 volume ≤
      ENNReal.ofReal (3 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹ *
          (lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ))) *
        habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) v ^ (1 / 2 : ℝ) := by
  simp only [eLpNorm_habQ_of_isNegFrame h, habX_of_isNegFrame h]
  rw [mul_right_comm]
  exact habLemma41 hτ hlam F (habConj v) u

/-! ### Reproduction on products of band-limited functions -/

theorem fourierInv_convolution {A B : R3 → ℂ} (hA : Integrable A) (hB : Integrable B) (x : R3) :
    𝓕⁻ (A ⋆[ContinuousLinearMap.mul ℂ ℂ] B) x = 𝓕⁻ A x * 𝓕⁻ B x := by
  simp only [Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq hA hB _

/-- If `𝓕 K = 1` on `supp A + supp B`, convolving with `K` fixes `𝓕⁻ A · 𝓕⁻ B`. -/
theorem convolution_fourierInv_mul {K A B : R3 → ℂ} (hK : Integrable K) (hA : Integrable A)
    (hB : Integrable B) (h1 : ∀ ξ η, A ξ ≠ 0 → B η ≠ 0 → 𝓕 K (ξ + η) = 1) (x : R3) :
    ∫ t, K t * (𝓕⁻ A (x - t) * 𝓕⁻ B (x - t)) = 𝓕⁻ A x * 𝓕⁻ B x := by
  have hC : Integrable (A ⋆[ContinuousLinearMap.mul ℂ ℂ] B) :=
    hA.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hB
  simp_rw [← fourierInv_convolution hA hB]
  rw [convolution_fourierInv hK hC]
  refine congrArg (fun h : R3 → ℂ => 𝓕⁻ h x) (funext fun s => ?_)
  by_cases h0 : (A ⋆[ContinuousLinearMap.mul ℂ ℂ] B) s = 0
  · rw [h0, mul_zero]
  · have : ∃ ξ, A ξ ≠ 0 ∧ B (s - ξ) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      apply h0
      rw [convolution_def]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ => ?_)
      by_cases hA0 : A ξ = 0
      · simp [hA0]
      · simp [hc ξ hA0]
    obtain ⟨ξ, hAξ, hBξ⟩ := this
    rw [show s = ξ + (s - ξ) by abel, h1 ξ (s - ξ) hAξ hBξ, one_mul]

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
