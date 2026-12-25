/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12HighCoercive3D
public import MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
import Mathlib

/-!
# Sharp Bessel bounds of the low pieces of `T_g - 𝒮` (RC1 positive tail, piece b5)

arXiv 2612.17170v3, proof of `lem:step7c-w12`, the "low rows and columns" of (3.7): for
`T_g = 𝒯(formR ζ r V G Lφ Ld)` the three pieces `ℒ T_g ℋ`, `ℋ T_g ℒ`, `ℒ (T_g - 𝒯₀) ℒ` obey Bessel
(Hilbert–Schmidt) bounds `C₁(R) τ³ ‖r‖₂² + C₂(R) τ Γ_q(τ)`, per frame.

## Status

DONE (first formalization of this step). Headline `lowPieces_besselBound`: the three conclusions are
verbatim the hypotheses `h₁ h₂ h₃` of `exists_refOp_split` with
`Tg := opT hτ.ne' F (formR (habZeta τ F) r V G Lφ Ld)` and
`M = lowPiecesM R τ r V G = C₁ R · τ³ · ∫‖r‖² + C₂ R · τ · (gammaW τ (qSrc V G)).toReal`.

## Route

* `SymRealise`: `Lφ`, `Ld m` act on the low band `lowCut τ R'` as `η · 𝓕⁻(a · kLow · 𝓕v)`, symbols
  `1`, `2πi⟨ξ, e_m⟩` (closed under `+`, `•`).
* `LowFamily.fourier_opPert_lowCut` (Fubini, `c ∈ L¹`): `𝓕(𝒜ℛ𝒜 ℒ v)(ξ) = |p(2πξ)|^{-1/2} ⟪K_ξ, 𝓕v⟫`,
  so `besselBound_opPert_lowCut` (Hilbert–Schmidt) and, via the adjoint family `swap`, the three
  pieces
  (`besselBound_pieces`).
* `kern0_identity`: for `ζ = habZeta τ F` the principal symbol of `formR` is exactly
  `-½ m_τ(2πξ', 2π(ξ'-ξ))`
  (`ζ·ζ = 0`), the rest `q̂ = 𝓕V + 2πi u·𝓕G`.
* `core_bound`: change of variables `k = 2πξ'`, `η = 2π(ξ'-ξ)` and `(3.7)` (`body_principal`,
  `body_scalar`); `lintegral_fourier_sq` (Plancherel on `L¹ ∩ L²`) turns `∫|𝓕r|²` into `‖r‖₂²`;
  `gammaW_qSrc_lt_top` shows `Γ_q(τ) < ∞`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12LowPiecesHS3D

open MeasureTheory Real Set Metric FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: symbol realisations on the low bands -/

section Symbol

variable {τ : ℝ} {F : HabFrame}

/-- **`L` has symbol `a`** on every low band: `L 𝒜 ℒ_{τ,R} v = η 𝓕⁻¹(a k_low 𝓕 v)` a.e. -/
def SymRealise (hτ : 0 < τ) (F : HabFrame) (η : R3 → ℝ) (L : HabXDotSp τ F →L[ℂ] L2)
    (a : R3 → ℂ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ v : L2, (L (opA hτ.ne' F (lowCut τ R v)) : R3 → ℂ) =ᵐ[volume]
    fun x => (η x : ℂ) * 𝓕⁻ (fun ξ => a ξ * kLow τ R F ξ * (𝓕 v : L2) ξ) x

/-- The symbol `2πi⟨ξ, m⟩` of `∂_m`. -/
def dSym (m : R3) (ξ : R3) : ℂ := 2 * π * Complex.I * ((inner ℝ ξ m : ℝ) : ℂ)

theorem continuous_dSym (m : R3) : Continuous (dSym m) := by
  unfold dSym; fun_prop

theorem norm_dSym_le (m : R3) (ξ : R3) : ‖dSym m ξ‖ ≤ 2 * π * ‖m‖ * ‖ξ‖ := by
  simp only [dSym, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat, abs_of_pos pi_pos, mul_one]
  have := abs_real_inner_le_norm ξ m
  nlinarith [pi_pos, norm_nonneg m, norm_nonneg ξ]

/-- A symbol bounded on the low band times `k_low` is in `L²`. -/
theorem memLp_sym_mul_kLow {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) {a : R3 → ℂ}
    (ha : AEStronglyMeasurable a volume) {A : ℝ} (hA : ∀ ξ ∈ lowSet τ R, ‖a ξ‖ ≤ A) :
    MemLp (fun ξ => a ξ * kLow τ R F ξ) 2 volume := by
  refine (memLp_kLow (F := F) hτ hR).of_le_mul (c := max A 0)
    (ha.mul (measurable_kLow τ R F).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul]
  by_cases hl : ξ ∈ lowSet τ R
  · exact mul_le_mul_of_nonneg_right ((hA ξ hl).trans (le_max_left _ _)) (norm_nonneg _)
  · simp [kLow, lowIndFn, Set.indicator_of_notMem hl]

theorem integrable_sym_mul_kLow_mul {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) {a : R3 → ℂ}
    (ha : AEStronglyMeasurable a volume) {A : ℝ} (hA : ∀ ξ ∈ lowSet τ R, ‖a ξ‖ ≤ A) (v : L2) :
    Integrable (fun ξ => a ξ * kLow τ R F ξ * (𝓕 v : L2) ξ) :=
  (memLp_sym_mul_kLow hτ hR ha hA).integrable_mul (Lp.memLp (𝓕 v : L2))

theorem dSym_bound_low {τ R : ℝ} (m : R3) :
    ∀ ξ ∈ lowSet τ R, ‖dSym m ξ‖ ≤ ‖m‖ * (R * τ) := by
  intro ξ hξ
  have h := norm_dSym_le m ξ
  have hl : 2 * π * ‖ξ‖ ≤ R * τ := hξ
  nlinarith [norm_nonneg m]

/-- `Lφ = ηΦ` has symbol `1`. -/
theorem symRealise_Lφ (hτ : 0 < τ) {Φ : HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x) :
    SymRealise hτ F η Lφ 1 := by
  intro R hR v
  simpa only [Pi.one_apply, one_mul] using Lχ_opA_lowCut_ae hτ hR hΦ hη hηc hL v

/-- **`Ld m = η DΦ_m` has symbol `2πi⟨ξ, m⟩`.** -/
theorem symRealise_Ld (hτ : 0 < τ) {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (m : R3) {Ld : HabXDotSp τ F →L[ℂ] L2}
    (hL : ∀ ψ, Ld ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ m ψ x) :
    SymRealise hτ F η Ld (dSym m) := by
  intro R hR v
  set a := fun ξ => dSym m ξ * kLow τ R F ξ * (𝓕 v : L2) ξ
  have ha : Integrable a := integrable_sym_mul_kLow_mul hτ hR
    (continuous_dSym m).aestronglyMeasurable (dSym_bound_low m) v
  have hcont : Continuous (𝓕⁻ a) := by
    have : 𝓕⁻ a = fun x => 𝓕 a (-x) := funext fun x => fourierInv_eq_fourier_neg a x
    rw [this]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ha).comp continuous_neg
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Complex.continuous_ofReal.comp hη.continuous).mul hcont).locallyIntegrable ?_
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  set θ : 𝓢(R3, ℂ) := hgc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hθ : ∀ x, θ x = (g x : ℂ) := fun x => rfl
  have hl : ∫ x, g x • (Ld (opA hτ.ne' F (lowCut τ R v)) : R3 → ℂ) x =
      ⟪θ.toLp 2, Ld (opA hτ.ne' F (lowCut τ R v))⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [θ.coeFn_toLp 2 volume] with x hx
    rw [hx, hθ, RCLike.inner_apply', Complex.conj_ofReal, Complex.real_smul]
  rw [hl, inner_Ld_opA hτ hDΦ hη hηc m hL θ]
  rw [L2.inner_def]
  have hr : ∫ ξ, ⟪(dualD hτ F hη hηc m θ : R3 → ℂ) ξ, (𝓕 (lowCut τ R v) : L2) ξ⟫_ℂ =
      ∫ ξ, conj ((𝓕 (cutSchwartz hη hηc θ) : 𝓢(R3, ℂ)) ξ) * a ξ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dualD hτ F hη hηc m θ, fourier_lowCut τ R v] with ξ h1 h2
    rw [h1, fourier_eq_lie, h2, RCLike.inner_apply', map_mul, conj_wInvSqrt, derivSym_apply]
    simp only [a, kLow, dSym, fourier_eq_lie, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [hr, integral_conj_fourier_mul ha]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change conj (cutSchwartz hη hηc θ x) * 𝓕⁻ a x = g x • ((η x : ℂ) * 𝓕⁻ a x)
  rw [cutSchwartz_apply, hθ, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.real_smul]
  ring

end Symbol

/-! ## Section 2: Fubini identities for `L¹` data -/

section Fubini

/-- The character `x ↦ e^{2πit}` as a complex number. -/
abbrev ch (t : ℝ) : ℂ := ((Real.fourierChar t : Circle) : ℂ)

theorem norm_ch (t : ℝ) : ‖ch t‖ = 1 := Circle.norm_coe _

theorem ch_add (s t : ℝ) : ch (s + t) = ch s * ch t := by
  simp only [ch, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem conj_ch (t : ℝ) : conj (ch t) = ch (-t) := by
  have := conj_fourierChar_neg (-t)
  rw [neg_neg] at this
  exact this

theorem continuous_ch : Continuous ch :=
  continuous_subtype_val.comp Real.continuous_fourierChar

theorem fourier_eq_ch (f : R3 → ℂ) (w : R3) : 𝓕 f w = ∫ v, ch (-⟪v, w⟫_ℝ) * f v := by
  rw [Real.fourier_eq]; rfl

theorem fourierInv_eq_ch (f : R3 → ℂ) (w : R3) : 𝓕⁻ f w = ∫ v, ch ⟪v, w⟫_ℝ * f v := by
  rw [Real.fourierInv_eq]; rfl

theorem integrable_ch_mul {f : R3 → ℂ} (hf : Integrable f) (w : R3) (s : ℝ) :
    Integrable fun v => ch (s * ⟪v, w⟫_ℝ) * f v := by
  refine hf.bdd_mul (c := 1) ?_ (ae_of_all _ fun v => (norm_ch _).le)
  exact (continuous_ch.comp (continuous_const.mul
    (continuous_id.inner continuous_const))).aestronglyMeasurable

/-- `|𝓕 f| ≤ ‖f‖₁`. -/
theorem norm_fourier_le (f : R3 → ℂ) (w : R3) : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ :=
  Real.norm_fourier_le_integral_norm f w

theorem continuous_fourier_of_integrable {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem continuous_fourierInv_of_integrable {f : R3 → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) := by
  have : 𝓕⁻ f = fun x => 𝓕 f (-x) := funext fun x => fourierInv_eq_fourier_neg f x
  rw [this]
  exact (continuous_fourier_of_integrable hf).comp continuous_neg

theorem norm_fourierInv_le (f : R3 → ℂ) (w : R3) : ‖𝓕⁻ f w‖ ≤ ∫ v, ‖f v‖ := by
  rw [fourierInv_eq_fourier_neg]; exact norm_fourier_le f _

/-- **Fubini.** `∫ conj(𝓕⁻¹h) k = ∫ conj(h) 𝓕k` for integrable `h`, `k`. -/
theorem integral_conj_fourierInv_mul {h k : R3 → ℂ} (hh : Integrable h) (hk : Integrable k) :
    ∫ x, conj (𝓕⁻ h x) * k x = ∫ ξ, conj (h ξ) * 𝓕 k ξ := by
  have hF : Integrable (Function.uncurry fun (x ξ : R3) =>
      ch (-⟪ξ, x⟫_ℝ) * conj (h ξ) * k x) (volume.prod volume) := by
    refine Integrable.mono' (g := fun z : R3 × R3 => ‖k z.1‖ * ‖h z.2‖)
      (hk.norm.mul_prod hh.norm) ?_ (ae_of_all _ fun p => ?_)
    · refine ((Continuous.aestronglyMeasurable ?_).mul ?_).mul hk.aestronglyMeasurable.comp_fst
      · exact continuous_ch.comp (continuous_inner.comp
          (continuous_snd.prodMk continuous_fst)).neg
      · exact (Complex.continuous_conj.comp_aestronglyMeasurable hh.aestronglyMeasurable).comp_snd
    · simp only [Function.uncurry, norm_mul, norm_ch, one_mul, RCLike.norm_conj]
      apply le_of_eq; ring
  have h1 : ∀ x, conj (𝓕⁻ h x) = ∫ ξ, ch (-⟪ξ, x⟫_ℝ) * conj (h ξ) := by
    intro x
    rw [fourierInv_eq_ch, ← integral_conj]
    congr 1; funext ξ
    rw [map_mul, conj_ch]
  simp_rw [h1, ← integral_mul_const]
  rw [integral_integral_swap hF]
  congr 1; funext ξ
  rw [fourier_eq_ch, ← integral_const_mul]
  congr 1; funext x
  rw [real_inner_comm]
  ring

/-- **Convolution.** `𝓕(c 𝓕⁻¹g)(ξ) = ∫ 𝓕c(ξ - ξ') g(ξ') dξ'` for integrable `c`, `g`. -/
theorem fourier_mul_fourierInv {c g : R3 → ℂ} (hc : Integrable c) (hg : Integrable g) (ξ : R3) :
    𝓕 (fun x => c x * 𝓕⁻ g x) ξ = ∫ ξ', 𝓕 c (ξ - ξ') * g ξ' := by
  have hF : Integrable (Function.uncurry fun (x ξ' : R3) =>
      ch (-⟪x, ξ⟫_ℝ) * c x * (ch ⟪ξ', x⟫_ℝ * g ξ')) (volume.prod volume) := by
    refine Integrable.mono' (g := fun z : R3 × R3 => ‖c z.1‖ * ‖g z.2‖)
      (hc.norm.mul_prod hg.norm) ?_ (ae_of_all _ fun p => ?_)
    · refine (((Continuous.aestronglyMeasurable ?_).mul hc.aestronglyMeasurable.comp_fst).mul
        ((Continuous.aestronglyMeasurable ?_).mul hg.aestronglyMeasurable.comp_snd))
      · exact continuous_ch.comp (continuous_fst.inner continuous_const).neg
      · exact continuous_ch.comp (continuous_snd.inner continuous_fst)
    · simp only [Function.uncurry, norm_mul, norm_ch, one_mul]
      exact le_rfl
  rw [fourier_eq_ch]
  have e1 : ∀ x, ch (-⟪x, ξ⟫_ℝ) * (c x * 𝓕⁻ g x) =
      ∫ ξ', ch (-⟪x, ξ⟫_ℝ) * c x * (ch ⟪ξ', x⟫_ℝ * g ξ') := by
    intro x
    rw [fourierInv_eq_ch, ← integral_const_mul, ← integral_const_mul]
    congr 1; funext ξ'; ring
  simp_rw [e1]
  rw [integral_integral_swap hF]
  congr 1; funext ξ'
  rw [fourier_eq_ch, ← integral_mul_const]
  congr 1; funext x
  have : ch (-⟪x, ξ⟫_ℝ) * ch ⟪ξ', x⟫_ℝ = ch (-⟪x, ξ - ξ'⟫_ℝ) := by
    rw [← ch_add, inner_sub_right, real_inner_comm ξ' x]; congr 1; ring
  calc ch (-⟪x, ξ⟫_ℝ) * c x * (ch ⟪ξ', x⟫_ℝ * g ξ')
      = (ch (-⟪x, ξ⟫_ℝ) * ch ⟪ξ', x⟫_ℝ) * c x * g ξ' := by ring
    _ = _ := by rw [this]

end Fubini


theorem lintegral_enorm_sq_ne_top (f : L2) : ∫⁻ x, ‖(f : R3 → ℂ) x‖ₑ ^ 2 ≠ ⊤ := by
  have := Lp.eLpNorm_lt_top f
  rw [eLpNorm_two_eq_lintegral (Lp.aestronglyMeasurable f)] at this
  exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp this).ne

theorem norm_sq_eq_toReal (f : L2) : ‖f‖ ^ 2 = (∫⁻ x, ‖(f : R3 → ℂ) x‖ₑ ^ 2).toReal := by
  rw [Lp.norm_def, eLpNorm_two_eq_lintegral (Lp.aestronglyMeasurable f), ← ENNReal.toReal_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

theorem ofReal_norm_sq (f : L2) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖(f : R3 → ℂ) x‖ₑ ^ 2 := by
  rw [norm_sq_eq_toReal, ENNReal.ofReal_toReal (lintegral_enorm_sq_ne_top f)]

/-- **Hilbert–Schmidt kernel bound.** If `𝓕(A v)(ξ) = w(ξ) ⟪K_ξ, 𝓕 v⟫` for all `v`, then
`Σ ‖A vᵢ‖² ≤ ∫ |w|² ‖K_ξ‖²` over orthonormal `vᵢ`. -/
theorem besselBound_of_fourier_kernel {A : L2 →L[ℂ] L2} (w : R3 → ℂ) (K : R3 → L2) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hA : ∀ v, (𝓕 (A v) : L2) =ᵐ[volume] fun ξ => w ξ * ⟪K ξ, (𝓕 v : L2)⟫_ℂ)
    (hM : ∫⁻ ξ, ‖w ξ‖ₑ ^ 2 * ENNReal.ofReal (‖K ξ‖ ^ 2) ≤ ENNReal.ofReal M) :
    BesselBound A M := by
  intro n v hv
  have hFv : Orthonormal ℂ (fun j => (𝓕 (v j) : L2)) :=
    hv.comp_linearIsometryEquiv (Lp.fourierTransformₗᵢ R3 ℂ)
  have hpt : ∀ ξ, ∑ j, ‖⟪K ξ, (𝓕 (v j) : L2)⟫_ℂ‖ ^ 2 ≤ ‖K ξ‖ ^ 2 := by
    intro ξ
    have hb := Orthonormal.sum_inner_products_le (K ξ) hFv (s := Finset.univ)
    simpa only [norm_inner_symm] using hb
  have hn : ∀ j, ‖A (v j)‖ ^ 2 = (∫⁻ ξ, ‖w ξ * ⟪K ξ, (𝓕 (v j) : L2)⟫_ℂ‖ₑ ^ 2).toReal := by
    intro j
    rw [← (Lp.fourierTransformₗᵢ R3 ℂ).norm_map, ← fourier_eq_lie,
      ← ENNReal.toReal_ofReal (sq_nonneg ‖(𝓕 (A (v j)) : L2)‖), ofReal_norm_sq]
    congr 1
    exact lintegral_congr_ae (by filter_upwards [hA (v j)] with ξ h; rw [h])
  have hfin : ∀ j, ∫⁻ ξ, ‖w ξ * ⟪K ξ, (𝓕 (v j) : L2)⟫_ℂ‖ₑ ^ 2 ≠ ⊤ := by
    intro j
    have := lintegral_enorm_sq_ne_top (𝓕 (A (v j)) : L2)
    rwa [lintegral_congr_ae (by filter_upwards [hA (v j)] with ξ h; rw [h])] at this
  simp only [hn]
  rw [← ENNReal.toReal_sum fun j _ => hfin j]
  have hmeas : ∀ j, AEMeasurable (fun ξ => ‖w ξ * ⟪K ξ, (𝓕 (v j) : L2)⟫_ℂ‖ₑ ^ 2) volume := by
    intro j
    have h1 : AEStronglyMeasurable (fun ξ => w ξ * ⟪K ξ, (𝓕 (v j) : L2)⟫_ℂ) volume :=
      ((Lp.aestronglyMeasurable (𝓕 (A (v j)) : L2)).congr (hA (v j)))
    exact h1.eNorm.pow_const 2
  rw [← lintegral_finsetSum' _ fun j _ => hmeas j]
  refine ENNReal.toReal_le_of_le_ofReal hM0 ((lintegral_mono fun ξ => ?_).trans hM)
  calc ∑ j, ‖w ξ * ⟪K ξ, (𝓕 (v j) : L2)⟫_ℂ‖ₑ ^ 2
        = ‖w ξ‖ₑ ^ 2 * ENNReal.ofReal (∑ j, ‖⟪K ξ, (𝓕 (v j) : L2)⟫_ℂ‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [eNorm_mul, mul_pow, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ‖w ξ‖ₑ ^ 2 * ENNReal.ofReal (‖K ξ‖ ^ 2) := by
          gcongr; exact hpt ξ


/-! ## Section 2b: linear combinations of symbol realisations -/

section SymLin

theorem exists_bound_lowSet' {a : R3 → ℂ} (ha : Continuous a) (τ R : ℝ) :
    ∃ A, ∀ ξ ∈ lowSet τ R, ‖a ξ‖ ≤ A := by
  have hs : lowSet τ R = closedBall (0 : R3) (R * τ / (2 * π)) := by
    ext ξ
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity), mul_comm]
    rfl
  have hk : IsCompact (lowSet τ R) := hs ▸ isCompact_closedBall _ _
  exact hk.exists_bound_of_continuousOn ha.continuousOn

variable {τ : ℝ} {F : HabFrame}

theorem fourierInv_add_of_integrable {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (x : R3) : 𝓕⁻ (fun ξ => f ξ + g ξ) x = 𝓕⁻ f x + 𝓕⁻ g x := by
  simp only [fourierInv_eq_ch, mul_add]
  have h1 : Integrable fun v => ch ⟪v, x⟫_ℝ * f v := by
    simpa only [one_mul] using integrable_ch_mul hf x 1
  have h2 : Integrable fun v => ch ⟪v, x⟫_ℝ * g v := by
    simpa only [one_mul] using integrable_ch_mul hg x 1
  exact integral_add h1 h2

theorem fourierInv_const_mul (c : ℂ) (f : R3 → ℂ) (x : R3) :
    𝓕⁻ (fun ξ => c * f ξ) x = c * 𝓕⁻ f x := by
  simp only [fourierInv_eq_ch, ← integral_const_mul]
  congr 1; funext v; ring

theorem SymRealise.add {hτ : 0 < τ} {η : R3 → ℝ} {L₁ L₂ : HabXDotSp τ F →L[ℂ] L2}
    {a₁ a₂ : R3 → ℂ} (h₁ : SymRealise hτ F η L₁ a₁) (h₂ : SymRealise hτ F η L₂ a₂)
    (ha₁ : Continuous a₁) (ha₂ : Continuous a₂) :
    SymRealise hτ F η (L₁ + L₂) (fun ξ => a₁ ξ + a₂ ξ) := by
  intro R hR v
  obtain ⟨A₁, hA₁⟩ := exists_bound_lowSet' ha₁ τ R
  obtain ⟨A₂, hA₂⟩ := exists_bound_lowSet' ha₂ τ R
  have i₁ := integrable_sym_mul_kLow_mul (F := F) hτ hR ha₁.aestronglyMeasurable hA₁ v
  have i₂ := integrable_sym_mul_kLow_mul (F := F) hτ hR ha₂.aestronglyMeasurable hA₂ v
  filter_upwards [Lp.coeFn_add (L₁ (opA hτ.ne' F (lowCut τ R v)))
    (L₂ (opA hτ.ne' F (lowCut τ R v))),
    h₁ R hR v, h₂ R hR v] with x e e1 e2
  rw [add_apply, e, Pi.add_apply, e1, e2, ← mul_add,
    ← fourierInv_add_of_integrable i₁ i₂]
  simp only [add_mul]

theorem SymRealise.smul {hτ : 0 < τ} {η : R3 → ℝ} {L : HabXDotSp τ F →L[ℂ] L2}
    {a : R3 → ℂ} (h : SymRealise hτ F η L a) (c : ℂ) :
    SymRealise hτ F η (c • L) (fun ξ => c * a ξ) := by
  intro R hR v
  filter_upwards [Lp.coeFn_smul c (L (opA hτ.ne' F (lowCut τ R v))), h R hR v] with x e e1
  rw [smul_apply, e, Pi.smul_apply, e1, smul_eq_mul]
  have h2 := fourierInv_const_mul c (fun ξ => a ξ * kLow τ R F ξ * (𝓕 v : L2) ξ) x
  simp only [← mul_assoc] at h2
  rw [h2]; ring

end SymLin

/-! ## Section 4: operator algebra of the pieces -/

section Pieces

/-- A Bessel bound passes to the operator from its adjoint. -/
theorem besselBound_of_adjoint {A : L2 →L[ℂ] L2} {M : ℝ} (h : BesselBound (adjoint A) M) :
    BesselBound A M := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ L2
  refine besselBound_of_hilbertBasis_adjoint b A fun s => ?_
  have hv : Orthonormal ℂ (fun j : Fin s.card => b (s.equivFin.symm j)) :=
    b.orthonormal.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)
  have := h s.card _ hv
  calc ∑ i ∈ s, ‖adjoint A (b i)‖ ^ 2
      = ∑ j : Fin s.card, ‖adjoint A (b (s.equivFin.symm j))‖ ^ 2 := by
        rw [← Finset.sum_coe_sort s]
        exact (Fintype.sum_equiv s.equivFin _ _ fun i => by simp).trans rfl
    _ ≤ M := this

/-- A Bessel bound survives composition on the left with a contraction. -/
theorem besselBound_comp_contraction {A B : L2 →L[ℂ] L2} {M : ℝ} (hB : ∀ x, ‖B x‖ ≤ ‖x‖)
    (h : BesselBound A M) : BesselBound (B * A) M := by
  intro n v hv
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (h n v hv)
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2

theorem norm_lowCut_apply_le (τ R : ℝ) (x : L2) : ‖lowCut τ R x‖ ≤ ‖x‖ := by
  rw [← (Lp.fourierTransformₗᵢ R3 ℂ).norm_map (lowCut τ R x),
    ← (Lp.fourierTransformₗᵢ R3 ℂ).norm_map x, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_toReal, norm_sq_eq_toReal]
  refine ENNReal.toReal_mono (lintegral_enorm_sq_ne_top _) (lintegral_mono_ae ?_)
  filter_upwards [fourier_lowCut τ R x] with ξ h
  rw [h, eNorm_mul]
  rcases lowIndFn_mem τ R ξ with e | e <;> simp [e]

theorem norm_highCut_apply_le (τ R : ℝ) (x : L2) : ‖highCut τ R x‖ ≤ ‖x‖ := by
  rw [← (Lp.fourierTransformₗᵢ R3 ℂ).norm_map (highCut τ R x),
    ← (Lp.fourierTransformₗᵢ R3 ℂ).norm_map x, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_toReal, norm_sq_eq_toReal]
  refine ENNReal.toReal_mono (lintegral_enorm_sq_ne_top _) (lintegral_mono_ae ?_)
  filter_upwards [fourier_highCut τ R x] with ξ h
  rw [h, eNorm_mul]
  rcases lowIndFn_mem τ R ξ with e | e <;> simp [e]

theorem lowCut_mul_highCut (τ R : ℝ) : lowCut τ R * highCut τ R = 0 := by
  rw [highCut, mul_sub, mul_one, lowCut_mul_self, sub_self]

theorem highCut_mul_lowCut (τ R : ℝ) : highCut τ R * lowCut τ R = 0 := by
  rw [highCut, sub_mul, one_mul, lowCut_mul_self, sub_self]

variable {τ : ℝ} {F : HabFrame}

theorem ring_piece₁ {A : Type*} [Ring A] (L H T P : A) (hc : T * L = L * T) (hLH : L * H = 0) :
    L * (T + P) * H = L * P * H := by
  rw [mul_add, add_mul, ← hc, mul_assoc T, hLH, mul_zero, zero_add]

theorem ring_piece₂ {A : Type*} [Ring A] (L H T P : A) (hc : T * L = L * T) (hHL : H * L = 0) :
    H * (T + P) * L = H * (P * L) := by
  rw [mul_add, add_mul, mul_assoc H T, hc, ← mul_assoc H L, hHL, zero_mul, zero_add, mul_assoc]

/-- **The three pieces are perturbation pieces**: `𝒯₀` commutes with `ℒ_τ`. -/
theorem pieces_eq (hτ : τ ≠ 0) (R : ℝ) (S : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) :
    lowCut τ R * opT hτ F S * highCut τ R = lowCut τ R * opPert hτ F S * highCut τ R ∧
    highCut τ R * opT hτ F S * lowCut τ R = highCut τ R * (opPert hτ F S * lowCut τ R) ∧
    lowCut τ R * (opT hτ F S - opT0L hτ F) * lowCut τ R =
      lowCut τ R * opPert hτ F S * lowCut τ R := by
  have hT : opT hτ F S = opT0L hτ F + opPert hτ F S := rfl
  have hc := opT0_mul_lowCut hτ F R
  refine ⟨?_, ?_, ?_⟩
  · rw [hT]; exact ring_piece₁ _ _ _ _ hc (lowCut_mul_highCut τ R)
  · rw [hT]; exact ring_piece₂ _ _ _ _ hc (highCut_mul_lowCut τ R)
  · rw [hT, add_sub_cancel_left]

end Pieces

/-! ## Section 3: the Fourier side of `𝒜 ℛ 𝒜 ℒ_τ` -/

section Kernel

variable {τ : ℝ} {F : HabFrame}

/-- The low-band input `a k_low 𝓕v`. -/
def gIn (τ R : ℝ) (F : HabFrame) (a : R3 → ℂ) (v : L2) (ξ : R3) : ℂ :=
  a ξ * kLow τ R F ξ * (𝓕 v : L2) ξ

/-- The convolution `∫ 𝓕c(ξ - ξ') g(ξ') dξ'`. -/
def convFn (c g : R3 → ℂ) (ξ : R3) : ℂ := ∫ ξ', 𝓕 c (ξ - ξ') * g ξ'

theorem convFn_eq {c g : R3 → ℂ} (hc : Integrable c) (hg : Integrable g) :
    convFn c g = 𝓕 (fun x => c x * 𝓕⁻ g x) :=
  funext fun ξ => (fourier_mul_fourierInv hc hg ξ).symm

theorem integrable_mul_fourierInv {c g : R3 → ℂ} (hc : Integrable c) (hg : Integrable g) :
    Integrable fun x => c x * 𝓕⁻ g x := by
  refine hc.mul_bdd (c := ∫ v, ‖g v‖) (continuous_fourierInv_of_integrable hg).aestronglyMeasurable
    (ae_of_all _ fun x => norm_fourierInv_le g x)

theorem continuous_convFn {c g : R3 → ℂ} (hc : Integrable c) (hg : Integrable g) :
    Continuous (convFn c g) := by
  rw [convFn_eq hc hg]
  exact continuous_fourier_of_integrable (integrable_mul_fourierInv hc hg)

theorem norm_convFn_le {c g : R3 → ℂ} (hc : Integrable c) (hg : Integrable g) (ξ : R3) :
    ‖convFn c g ξ‖ ≤ (∫ x, ‖c x‖) * ∫ v, ‖g v‖ := by
  rw [convFn_eq hc hg]
  refine (norm_fourier_le _ ξ).trans ?_
  rw [← integral_mul_const]
  refine integral_mono (integrable_mul_fourierInv hc hg).norm (hc.norm.mul_const _)
    fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fourierInv_le g x) (norm_nonneg _)

theorem kLow_conj (τ R : ℝ) (F : HabFrame) (ξ : R3) : conj (kLow τ R F ξ) = kLow τ R F ξ := by
  simp only [kLow, map_mul, conj_wInvSqrt, lowIndFn_conj]

/-- **One term.** `⟪L₂ 𝒜 ℒ_{R'} y, c L₁ 𝒜 ℒ_R v⟫ = ∫ conj(b k_low' 𝓕y) · (𝓕c ⋆ a k_low 𝓕v)`. -/
theorem inner_term (hτ : 0 < τ) {η : R3 → ℝ} {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    {c : Lp ℂ ∞ (volume : Measure R3)} (hci : Integrable (c : R3 → ℂ))
    (hη2 : ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * c x = c x)
    {L₁ L₂ : HabXDotSp τ F →L[ℂ] L2} {a b : R3 → ℂ}
    (h₁ : SymRealise hτ F η L₁ a) (h₂ : SymRealise hτ F η L₂ b)
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    {A B : ℝ} (hA : ∀ ξ ∈ lowSet τ R, ‖a ξ‖ ≤ A) (hB : ∀ ξ ∈ lowSet τ R', ‖b ξ‖ ≤ B)
    (y v : L2) :
    ⟪L₂ (opA hτ.ne' F (lowCut τ R' y)), mulCoef c (L₁ (opA hτ.ne' F (lowCut τ R v)))⟫_ℂ =
      ∫ ξ, conj (gIn τ R' F b y ξ) * convFn c (gIn τ R F a v) ξ := by
  have ig : Integrable (gIn τ R F a v) := integrable_sym_mul_kLow_mul hτ hR ha hA v
  have ih : Integrable (gIn τ R' F b y) := integrable_sym_mul_kLow_mul hτ hR' hb hB y
  rw [L2.inner_def]
  have e : ∫ x, ⟪(L₂ (opA hτ.ne' F (lowCut τ R' y)) : R3 → ℂ) x,
      (mulCoef c (L₁ (opA hτ.ne' F (lowCut τ R v))) : R3 → ℂ) x⟫_ℂ =
      ∫ x, conj (𝓕⁻ (gIn τ R' F b y) x) * (c x * 𝓕⁻ (gIn τ R F a v) x) := by
    refine integral_congr_ae ?_
    filter_upwards [h₂ R' hR' y, coeFn_mulCoef c (L₁ (opA hτ.ne' F (lowCut τ R v))),
      h₁ R hR v, hη2] with x e2 em e1 eη
    rw [e2, em, e1, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
    unfold gIn
    linear_combination (conj (𝓕⁻ (fun ξ => b ξ * kLow τ R' F ξ * (𝓕 y : L2) ξ) x) *
      𝓕⁻ (fun ξ => a ξ * kLow τ R F ξ * (𝓕 v : L2) ξ) x) * eη
  rw [e, integral_conj_fourierInv_mul ih (integrable_mul_fourierInv hci ig), convFn_eq hci ig]

theorem exists_bound_lowSet {a : R3 → ℂ} (ha : Continuous a) (τ R : ℝ) :
    ∃ A, ∀ ξ ∈ lowSet τ R, ‖a ξ‖ ≤ A := by
  have hs : lowSet τ R = closedBall (0 : R3) (R * τ / (2 * π)) := by
    ext ξ
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity), mul_comm]
    rfl
  have hk : IsCompact (lowSet τ R) := hs ▸ isCompact_closedBall _ _
  obtain ⟨A, hA⟩ := hk.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨A, hA⟩

/-- **A finite family of coefficient terms** `Σ_j ∫ c_j (L₁ⱼ z) conj(L₂ⱼ w)`, each realisation with
a continuous symbol. -/
structure LowFamily (hτ : 0 < τ) (F : HabFrame) (η : R3 → ℝ) (ι : Type*) where
  c : ι → Lp ℂ ∞ (volume : Measure R3)
  L₁ : ι → HabXDotSp τ F →L[ℂ] L2
  L₂ : ι → HabXDotSp τ F →L[ℂ] L2
  a : ι → R3 → ℂ
  b : ι → R3 → ℂ
  hci : ∀ j, Integrable (c j : R3 → ℂ)
  hη2 : ∀ j, ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * c j x = c j x
  h₁ : ∀ j, SymRealise hτ F η (L₁ j) (a j)
  h₂ : ∀ j, SymRealise hτ F η (L₂ j) (b j)
  ha : ∀ j, Continuous (a j)
  hb : ∀ j, Continuous (b j)

namespace LowFamily

variable {hτ : 0 < τ} {η : R3 → ℝ} {ι : Type*} [Fintype ι] (P : LowFamily hτ F η ι)

/-- The form `Σ_j coefForm c_j L₁ⱼ L₂ⱼ`. -/
def form : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ :=
  ∑ j, coefForm (P.c j) (P.L₁ j) (P.L₂ j)

/-- The output symbol `Ψ_v(ξ) = |p_ζ|^{-1/2} Σ_j conj(b_j(ξ)) (𝓕c_j ⋆ a_j k_low 𝓕v)(ξ)`. -/
def psi (R : ℝ) (v : L2) (ξ : R3) : ℂ :=
  wInvSqrt (habWDot τ F) ξ * ∑ j, conj (P.b j ξ) * convFn (P.c j) (gIn τ R F (P.a j) v) ξ

omit [Fintype ι] in
theorem integrable_gIn {R : ℝ} (hR : 0 ≤ R) (j : ι) (v : L2) :
    Integrable (gIn τ R F (P.a j) v) := by
  obtain ⟨A, hA⟩ := exists_bound_lowSet (P.ha j) τ R
  exact integrable_sym_mul_kLow_mul hτ hR (P.ha j).aestronglyMeasurable hA v

/-- **The pairing.** `⟪ℒ_{R'} y, 𝒜ℛ𝒜 ℒ_R v⟫ = ∫ conj(𝓕y) 1_{low R'} Ψ_v`. -/
theorem inner_lowCut_opPert {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R') (y v : L2) :
    ⟪lowCut τ R' y, opPert hτ.ne' F P.form (lowCut τ R v)⟫_ℂ =
      ∫ ξ, conj ((𝓕 y : L2) ξ) * (lowIndFn τ R' ξ * P.psi R v ξ) := by
  rw [inner_opPert, form, sum_apply, sum_apply]
  have hterm : ∀ j, coefForm (P.c j) (P.L₁ j) (P.L₂ j) (opA hτ.ne' F (lowCut τ R' y))
      (opA hτ.ne' F (lowCut τ R v)) =
      ∫ ξ, conj (gIn τ R' F (P.b j) y ξ) * convFn (P.c j) (gIn τ R F (P.a j) v) ξ := by
    intro j
    obtain ⟨A, hA⟩ := exists_bound_lowSet (P.ha j) τ R
    obtain ⟨B, hB⟩ := exists_bound_lowSet (P.hb j) τ R'
    rw [coefForm_apply]
    exact inner_term hτ hR hR' (P.hci j) (P.hη2 j) (P.h₁ j) (P.h₂ j)
      (P.ha j).aestronglyMeasurable (P.hb j).aestronglyMeasurable hA hB y v
  simp_rw [hterm]
  have hint : ∀ j, Integrable fun ξ =>
      conj (gIn τ R' F (P.b j) y ξ) * convFn (P.c j) (gIn τ R F (P.a j) v) ξ := by
    intro j
    obtain ⟨B, hB⟩ := exists_bound_lowSet (P.hb j) τ R'
    have ih := integrable_sym_mul_kLow_mul (F := F) hτ hR' (P.hb j).aestronglyMeasurable hB y
    have ig := P.integrable_gIn hR j v
    have ihc : Integrable fun ξ => conj (gIn τ R' F (P.b j) y ξ) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp ih
    exact ihc.mul_bdd (continuous_convFn (P.hci j) ig).aestronglyMeasurable
      (ae_of_all _ fun ξ => norm_convFn_le (P.hci j) ig ξ)
  rw [← integral_finsetSum _ fun j _ => hint j]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [psi, Finset.mul_sum, gIn, kLow, map_mul, conj_wInvSqrt, lowIndFn_conj]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem measurable_wInvSqrt_hab (τ : ℝ) (F : HabFrame) : Measurable (wInvSqrt (habWDot τ F)) :=
  measurable_wInvSqrt (continuous_habWDot τ F).measurable

theorem aestronglyMeasurable_psi {R : ℝ} (hR : 0 ≤ R) (v : L2) :
    AEStronglyMeasurable (P.psi R v) volume := by
  refine (measurable_wInvSqrt_hab τ F).aestronglyMeasurable.mul ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact ((Complex.continuous_conj.comp (P.hb j)).mul
    (continuous_convFn (P.hci j) (P.integrable_gIn hR j v))).aestronglyMeasurable

theorem memLp_low_psi {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R') (v : L2) :
    MemLp (fun ξ => lowIndFn τ R' ξ * P.psi R v ξ) 2 volume := by
  choose B hB using fun j => exists_bound_lowSet (P.hb j) τ R'
  set C := ∑ j, max (B j) 0 * ((∫ x, ‖(P.c j : R3 → ℂ) x‖) * ∫ ξ, ‖gIn τ R F (P.a j) v ξ‖)
  refine (memLp_kLow (F := F) hτ hR').of_le_mul (c := C)
    (((measurable_one.indicator (measurableSet_lowSet τ R')).aestronglyMeasurable).mul
      (P.aestronglyMeasurable_psi hR v)) (ae_of_all _ fun ξ => ?_)
  by_cases hl : ξ ∈ lowSet τ R'
  · have e : lowIndFn τ R' ξ * P.psi R v ξ = kLow τ R' F ξ *
        ∑ j, conj (P.b j ξ) * convFn (P.c j) (gIn τ R F (P.a j) v) ξ := by
      simp only [psi, kLow]; ring
    rw [e, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul ((hB j ξ hl).trans (le_max_left _ _))
      (norm_convFn_le (P.hci j) (P.integrable_gIn hR j v) ξ) (norm_nonneg _) (le_max_right _ _)
  · simp only [lowIndFn, Set.indicator_of_notMem hl, zero_mul, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _)
      (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
        (integral_nonneg fun _ => norm_nonneg _))) (norm_nonneg _)

/-- **Identification on each band**: `1_{low R'} 𝓕(𝒜ℛ𝒜 ℒ_R v) = 1_{low R'} Ψ_v`. -/
theorem fourier_opPert_lowCut_low {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R') (v : L2) :
    ∀ᵐ ξ ∂volume, lowIndFn τ R' ξ * (𝓕 (opPert hτ.ne' F P.form (lowCut τ R v)) : L2) ξ =
      lowIndFn τ R' ξ * P.psi R v ξ := by
  set X := opPert hτ.ne' F P.form (lowCut τ R v)
  set e := Lp.fourierTransformₗᵢ R3 ℂ
  set Ψ := (P.memLp_low_psi hR hR' v).toLp _
  set D : L2 := mulCoef (lowInd τ R') (e X) - Ψ
  have hD : ∀ w : L2, ⟪w, D⟫_ℂ = 0 := by
    intro w
    set y := e.symm w
    have hw : e y = w := e.apply_symm_apply w
    have h1 : ⟪w, mulCoef (lowInd τ R') (e X)⟫_ℂ = ⟪lowCut τ R' y, X⟫_ℂ := by
      rw [← inner_mulCoef_lowInd, ← hw, ← e.inner_map_map (lowCut τ R' y) X, lowCut_apply]
      exact congrArg (fun t => ⟪t, e X⟫_ℂ) (e.apply_symm_apply _).symm
    have h2 : ⟪w, Ψ⟫_ℂ = ∫ ξ, conj ((𝓕 y : L2) ξ) * (lowIndFn τ R' ξ * P.psi R v ξ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(P.memLp_low_psi hR hR' v).coeFn_toLp] with ξ hξ
      rw [hξ, RCLike.inner_apply', fourier_eq_lie, hw]
    rw [inner_sub_right, h1, h2, P.inner_lowCut_opPert hR hR', sub_self]
  have hD0 : D = 0 := by
    have := hD D
    rwa [inner_self_eq_zero] at this
  have hc : (mulCoef (lowInd τ R') (e X) : R3 → ℂ) =ᵐ[volume] Ψ := by
    have := sub_eq_zero.mp hD0
    rw [this]
  filter_upwards [hc, coeFn_mulCoef (lowInd τ R') (e X), coeFn_lowInd τ R',
    (P.memLp_low_psi hR hR' v).coeFn_toLp] with ξ h1 h2 h3 h4
  rw [← h4, ← h1, h2, h3, fourier_eq_lie]

/-- **Identification**: `𝓕(𝒜ℛ𝒜 ℒ_R v) = Ψ_v` a.e. -/
theorem fourier_opPert_lowCut {R : ℝ} (hR : 0 ≤ R) (v : L2) :
    (𝓕 (opPert hτ.ne' F P.form (lowCut τ R v)) : L2) =ᵐ[volume] P.psi R v := by
  have h := ae_all_iff.mpr fun n : ℕ => P.fourier_opPert_lowCut_low hR (Nat.cast_nonneg n) v
  filter_upwards [h] with ξ hξ
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * π * ‖ξ‖ / τ)
  have hl : ξ ∈ lowSet τ (n : ℝ) := by
    change 2 * π * ‖ξ‖ ≤ n * τ
    rwa [div_le_iff₀ hτ] at hn
  have := hξ n
  simpa [lowIndFn, Set.indicator_of_mem hl] using this

/-- The kernel `k(ξ, ξ') = Σ_j conj(b_j(ξ)) 𝓕c_j(ξ - ξ') a_j(ξ') k_low(ξ')`. -/
def kern (R : ℝ) (ξ ξ' : R3) : ℂ :=
  ∑ j, conj (P.b j ξ) * 𝓕 (P.c j : R3 → ℂ) (ξ - ξ') * P.a j ξ' * kLow τ R F ξ'

/-- The Hilbert–Schmidt integral `∫ |p_ζ(ξ)|⁻¹ ∫ |k(ξ, ξ')|² dξ' dξ`. -/
def kerM (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, (ENNReal.ofReal (habWDot τ F ξ))⁻¹ * ∫⁻ ξ', ‖P.kern R ξ ξ'‖ₑ ^ 2

theorem memLp_conj_kern {R : ℝ} (hR : 0 ≤ R) (ξ : R3) :
    MemLp (fun ξ' => conj (P.kern R ξ ξ')) 2 volume := by
  choose A hA using fun j => exists_bound_lowSet (P.ha j) τ R
  set C := ∑ j, ‖P.b j ξ‖ * (∫ x, ‖(P.c j : R3 → ℂ) x‖) * max (A j) 0
  have hm : AEStronglyMeasurable (fun ξ' => P.kern R ξ ξ') volume := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    refine (Continuous.aestronglyMeasurable ?_).mul (measurable_kLow τ R F).aestronglyMeasurable
    exact (continuous_const.mul ((continuous_fourier_of_integrable (P.hci j)).comp
      (continuous_const.sub continuous_id))).mul (P.ha j)
  refine (memLp_kLow (F := F) hτ hR).of_le_mul (c := C)
    (Complex.continuous_conj.comp_aestronglyMeasurable hm) (ae_of_all _ fun ξ' => ?_)
  rw [RCLike.norm_conj]
  by_cases hl : ξ' ∈ lowSet τ R
  · rw [kern, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
    gcongr
    · exact norm_fourier_le _ _
    · exact (hA j ξ' hl).trans (le_max_left _ _)
  · simp only [kern, kLow, lowIndFn, Set.indicator_of_notMem hl, zero_mul, mul_zero,
      Finset.sum_const_zero, norm_zero]
    exact le_rfl

/-- `Ψ_v(ξ) = |p_ζ(ξ)|^{-1/2} ⟪K_ξ, 𝓕v⟫` with `K_ξ = conj k(ξ, ·)`. -/
theorem psi_eq_inner {R : ℝ} (hR : 0 ≤ R) (v : L2) (ξ : R3) :
    P.psi R v ξ = wInvSqrt (habWDot τ F) ξ *
      ⟪(P.memLp_conj_kern hR ξ).toLp _, (𝓕 v : L2)⟫_ℂ := by
  rw [psi]
  congr 1
  rw [L2.inner_def]
  have e2 : ∫ ξ', ⟪((P.memLp_conj_kern hR ξ).toLp _ : R3 → ℂ) ξ', (𝓕 v : L2) ξ'⟫_ℂ =
      ∫ ξ', P.kern R ξ ξ' * (𝓕 v : L2) ξ' := by
    refine integral_congr_ae ?_
    filter_upwards [(P.memLp_conj_kern hR ξ).coeFn_toLp] with ξ' h
    rw [h, RCLike.inner_apply', Complex.conj_conj]
  rw [e2]
  have hint : ∀ j, Integrable fun ξ' =>
      conj (P.b j ξ) * (𝓕 (P.c j : R3 → ℂ) (ξ - ξ') * gIn τ R F (P.a j) v ξ') := by
    intro j
    refine ((P.integrable_gIn hR j v).bdd_mul (c := ∫ x, ‖(P.c j : R3 → ℂ) x‖) ?_
      (ae_of_all _ fun ξ' => norm_fourier_le _ _)).const_mul _
    exact ((continuous_fourier_of_integrable (P.hci j)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  simp only [convFn, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => hint j]
  congr 1; funext ξ'
  simp only [kern, Finset.sum_mul, gIn]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The column Bessel bound** `‖𝒜ℛ𝒜 ℒ_τ‖²_{𝔖₂} ≤ ∫ |p_ζ|⁻¹ ∫ |k|²`. -/
theorem besselBound_opPert_lowCut {R : ℝ} (hR : 0 ≤ R) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : P.kerM R ≤ ENNReal.ofReal M) :
    BesselBound (opPert hτ.ne' F P.form ∘L lowCut τ R) M := by
  refine besselBound_of_fourier_kernel (wInvSqrt (habWDot τ F))
    (fun ξ => (P.memLp_conj_kern hR ξ).toLp _) hM0 (fun v => ?_) ?_
  · filter_upwards [P.fourier_opPert_lowCut hR v] with ξ h
    rw [ContinuousLinearMap.comp_apply, h, P.psi_eq_inner hR]
  · refine le_of_eq_of_le (lintegral_congr_ae ?_) hM
    filter_upwards [habWDot_pos_ae hτ.ne' F] with ξ hξ
    rw [enorm_wInvSqrt_sq hξ, ofReal_norm_sq]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [(P.memLp_conj_kern hR ξ).coeFn_toLp] with ξ' h
    rw [h, RCLike.eNorm_conj]

/-- The adjoint family: `c ↦ conj c`, `L₁ ↔ L₂`, `a ↔ b`. -/
def swap : LowFamily hτ F η ι where
  c j := star (P.c j)
  L₁ := P.L₂
  L₂ := P.L₁
  a := P.b
  b := P.a
  hci j := by
    have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp (P.hci j)
    exact h.congr (Lp.coeFn_star (P.c j)).symm
  hη2 j := by
    filter_upwards [P.hη2 j, Lp.coeFn_star (P.c j)] with x h hs
    rw [hs]
    have := congrArg conj h
    simpa [map_mul, map_pow, Complex.conj_ofReal] using this
  h₁ := P.h₂
  h₂ := P.h₁
  ha := P.hb
  hb := P.ha

theorem inner_mulCoef_star (c : Lp ℂ ∞ (volume : Measure R3)) (f g : L2) :
    ⟪mulCoef c f, g⟫_ℂ = ⟪f, mulCoef (star c) g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCoef c f, coeFn_mulCoef (star c) g, Lp.coeFn_star c] with x h1 h2 h3
  rw [h1, h2, h3, RCLike.inner_apply', RCLike.inner_apply', Pi.star_apply, map_mul]
  simp only [RCLike.star_def]
  ring

/-- **`(𝒜ℛ𝒜)† = 𝒜ℛ†𝒜`** for the adjoint family. -/
theorem adjoint_opPert : adjoint (opPert hτ.ne' F P.form) = opPert hτ.ne' F P.swap.form := by
  refine ContinuousLinearMap.ext fun z => ext_inner_left ℂ fun w => ?_
  rw [adjoint_inner_right, ← inner_conj_symm, inner_opPert, inner_opPert, form, form,
    sum_apply, sum_apply, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coefForm_apply, coefForm_apply, inner_conj_symm, inner_mulCoef_star]
  rfl

/-- **The three pieces of `T - 𝒮`** for `T = 𝒯(form)`, from the column kernel bounds of the family
and of its adjoint. -/
theorem besselBound_pieces {R : ℝ} (hR : 0 ≤ R) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : P.kerM R ≤ ENNReal.ofReal M) (hM' : P.swap.kerM R ≤ ENNReal.ofReal M) :
    BesselBound (lowCut τ R * opT hτ.ne' F P.form * highCut τ R) M ∧
    BesselBound (highCut τ R * opT hτ.ne' F P.form * lowCut τ R) M ∧
    BesselBound (lowCut τ R * (opT hτ.ne' F P.form - opT0L hτ.ne' F) * lowCut τ R) M := by
  obtain ⟨e1, e2, e3⟩ := pieces_eq hτ.ne' R P.form
  have col := P.besselBound_opPert_lowCut hR hM0 hM
  have col' := P.swap.besselBound_opPert_lowCut hR hM0 hM'
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    refine besselBound_of_adjoint ?_
    have : adjoint (lowCut τ R * opPert hτ.ne' F P.form * highCut τ R) =
        highCut τ R * (opPert hτ.ne' F P.swap.form ∘L lowCut τ R) := by
      simp only [ContinuousLinearMap.mul_def, adjoint_comp, lowCut_adjoint, highCut_adjoint,
        adjoint_opPert]
    rw [this]
    exact besselBound_comp_contraction (norm_highCut_apply_le τ R) col'
  · rw [e2]
    exact besselBound_comp_contraction (norm_highCut_apply_le τ R) col
  · rw [e3]
    refine besselBound_of_adjoint ?_
    have : adjoint (lowCut τ R * opPert hτ.ne' F P.form * lowCut τ R) =
        lowCut τ R * (opPert hτ.ne' F P.swap.form ∘L lowCut τ R) := by
      simp only [ContinuousLinearMap.mul_def, adjoint_comp, lowCut_adjoint, adjoint_opPert]
    rw [this]
    exact besselBound_comp_contraction (norm_lowCut_apply_le τ R) col'

end LowFamily

end Kernel

/-! ## Section 5: change of variables to `(k, η) = (2πξ', 2π(ξ' - ξ))` -/

section Change

theorem lintegral_smul_inv_two_pi {g : R3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x = ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ∫⁻ k, g ((2 * π)⁻¹ • k) := by
  have hr : ((2 * π)⁻¹ : ℝ) ≠ 0 := by positivity
  have hm := Measure.map_addHaar_smul (volume : Measure R3) hr
  rw [← lintegral_map hg (measurable_const_smul _), hm, lintegral_smul_measure, smul_eq_mul,
    finrank_euclideanSpace, Fintype.card_fin]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have : (2 * π) ^ 3 ≠ 0 := by positivity
  rw [inv_pow, inv_inv, abs_of_pos (by positivity), inv_mul_cancel₀ this, ENNReal.ofReal_one,
    one_mul]

/-- **Change of variables.** `∫∫ f(ξ, ξ') = (2π)⁻⁶ ∫∫ f((k - η)/2π, k/2π) dk dη`. -/
theorem lintegral_change {f : R3 → R3 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ξ, ∫⁻ ξ', f ξ ξ' = ENNReal.ofReal ((2 * π) ^ 6)⁻¹ *
      ∫⁻ η, ∫⁻ k, f ((2 * π)⁻¹ • (k - η)) ((2 * π)⁻¹ • k) := by
  rw [lintegral_lintegral_swap hf.aemeasurable]
  -- inner: `ξ = ξ' - u`
  have h1 : ∀ ξ', ∫⁻ ξ, f ξ ξ' = ∫⁻ u, f (ξ' - u) ξ' := fun ξ' =>
    (lintegral_sub_left_eq_self (fun ξ => f ξ ξ') ξ').symm
  simp_rw [h1]
  have hm2 : Measurable (Function.uncurry fun ξ' u => f (ξ' - u) ξ') :=
    hf.comp ((measurable_fst.sub measurable_snd).prodMk measurable_fst)
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  set r : ℝ := (2 * π)⁻¹
  set c := ENNReal.ofReal ((2 * π) ^ 3)⁻¹
  have hmk : ∀ u, Measurable fun ξ' => f (ξ' - u) ξ' := fun u =>
    hf.comp ((measurable_id.sub measurable_const).prodMk measurable_id)
  have e1 : ∀ u, ∫⁻ ξ', f (ξ' - u) ξ' = c * ∫⁻ k, f (r • k - u) (r • k) := fun u =>
    lintegral_smul_inv_two_pi (hmk u)
  simp_rw [e1]
  have hF : Measurable (Function.uncurry fun u k => f (r • k - u) (r • k)) :=
    hf.comp (((measurable_const_smul r).comp measurable_snd |>.sub measurable_fst).prodMk
      ((measurable_const_smul r).comp measurable_snd))
  have hG : Measurable fun u => ∫⁻ k, f (r • k - u) (r • k) := hF.lintegral_prod_right'
  rw [lintegral_const_mul _ hG, lintegral_smul_inv_two_pi hG]
  have e2 : ∀ η k : R3, f (r • k - r • η) (r • k) = f (r • (k - η)) (r • k) := fun η k => by
    rw [smul_sub]
  rw [← mul_assoc]
  congr 1
  · rw [← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← pow_add]
  · refine lintegral_congr fun η => lintegral_congr fun k => ?_
    simp only [smul_sub]
    rfl

theorem enorm_add_sq_le (x y : ℂ) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_add_le x y
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖)]

theorem enorm_wInvSqrt_sq_le {W : R3 → ℝ} (hW : ∀ ξ, 0 ≤ W ξ) (ξ : R3) :
    ‖wInvSqrt W ξ‖ₑ ^ 2 ≤ (ENNReal.ofReal (W ξ))⁻¹ := by
  rcases (hW ξ).lt_or_eq with h | h
  · exact (enorm_wInvSqrt_sq h).le
  · rw [← h, ENNReal.ofReal_zero, ENNReal.inv_zero]; exact le_top

theorem habWDot_smul_inv (τ : ℝ) (F : HabFrame) (k : R3) :
    habWDot τ F ((2 * π)⁻¹ • k) = ‖habSym τ F k‖ := by
  rw [habWDot, freq, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem mem_lowSet_smul_inv (τ R : ℝ) (k : R3) :
    (2 * π)⁻¹ • k ∈ lowSet τ R ↔ k ∈ closedBall (0 : R3) (R * τ) := by
  rw [mem_closedBall, dist_zero_right]
  change 2 * π * ‖(2 * π)⁻¹ • k‖ ≤ R * τ ↔ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

variable {τ : ℝ} {F : HabFrame}

/-- The kernel of `formR`, without `k_low`: `A(ξ - ξ') (-½ m_τ(2πξ', 2π(ξ' - ξ))) + Q(ξ - ξ')`. -/
def kerFR (τ : ℝ) (F : HabFrame) (A Q : R3 → ℂ) (ξ ξ' : R3) : ℂ :=
  A (ξ - ξ') * (-(1 / 2 : ℂ) * mSym τ F (freq ξ') (freq (ξ' - ξ))) + Q (ξ - ξ')

theorem continuous_mSym (τ : ℝ) (F : HabFrame) :
    Continuous fun p : R3 × R3 => mSym τ F p.1 p.2 := by
  unfold mSym habSym
  fun_prop

/-- `ofReal |p_ζ(2πξ)|`. -/
def wnE (τ : ℝ) (F : HabFrame) (ξ : R3) : ℝ≥0∞ := ENNReal.ofReal (habWDot τ F ξ)

theorem measurable_wnE (τ : ℝ) (F : HabFrame) : Measurable (wnE τ F) :=
  (continuous_habWDot τ F).measurable.ennreal_ofReal

/-- `1_{low} |p_ζ(2πξ')|⁻¹`. -/
def indLow (τ R : ℝ) (F : HabFrame) : R3 → ℝ≥0∞ :=
  (lowSet τ R).indicator fun ξ' => (wnE τ F ξ')⁻¹

theorem measurable_indLow (τ R : ℝ) (F : HabFrame) : Measurable (indLow τ R F) :=
  (measurable_wnE τ F).inv.indicator (measurableSet_lowSet τ R)

theorem continuous_freq : Continuous freq := by unfold freq; fun_prop

/-- The halved principal multiplier `-½ m_τ(2πξ', 2π(ξ' - ξ))`. -/
def mmFR (τ : ℝ) (F : HabFrame) (ξ ξ' : R3) : ℂ :=
  (-(1 / 2 : ℂ)) * mSym τ F (freq ξ') (freq (ξ' - ξ))

theorem continuous_mmFR (τ : ℝ) (F : HabFrame) : Continuous (Function.uncurry (mmFR τ F)) :=
by
  have hf : Continuous fun p : R3 × R3 => (freq p.2, freq (p.2 - p.1)) := by
    have := continuous_freq
    fun_prop
  have h := (continuous_mSym τ F).comp hf
  have h2 : Continuous fun p : R3 × R3 => (-(1 / 2 : ℂ)) * mSym τ F (freq p.2) (freq (p.2 - p.1)) :=
    continuous_const.mul h
  exact h2

/-- The majorant `2|A|²|m/2|² + 2|Q|²`. -/
def bodyFR (τ : ℝ) (F : HabFrame) (A Q : R3 → ℂ) (ξ ξ' : R3) : ℝ≥0∞ :=
  2 * ‖A (ξ - ξ')‖ₑ ^ 2 * ‖mmFR τ F ξ ξ'‖ₑ ^ 2 + 2 * ‖Q (ξ - ξ')‖ₑ ^ 2

theorem measurable_bodyFR (τ : ℝ) (F : HabFrame) {A Q : R3 → ℂ} (hA : Measurable A)
    (hQ : Measurable Q) : Measurable (Function.uncurry (bodyFR τ F A Q)) := by
  have hAm : Measurable fun p : R3 × R3 => ‖A (p.1 - p.2)‖ₑ ^ 2 :=
    (hA.comp (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
  have hQm : Measurable fun p : R3 × R3 => ‖Q (p.1 - p.2)‖ₑ ^ 2 :=
    (hQ.comp (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
  have hmm : Measurable fun p : R3 × R3 => ‖mmFR τ F p.1 p.2‖ₑ ^ 2 :=
    (continuous_mmFR τ F).measurable.eNorm.pow_const 2
  exact ((measurable_const.mul hAm).mul hmm).add (measurable_const.mul hQm)

theorem measurable_bodyFR_left (τ : ℝ) (F : HabFrame) {A Q : R3 → ℂ} (hA : Measurable A)
    (hQ : Measurable Q) (ξ : R3) : Measurable (bodyFR τ F A Q ξ) := by
  have h := (measurable_bodyFR τ F hA hQ).comp (measurable_prodMk_left (x := ξ))
  exact h

theorem kerFR_eq (τ : ℝ) (F : HabFrame) (A Q : R3 → ℂ) (ξ ξ' : R3) :
    kerFR τ F A Q ξ ξ' = A (ξ - ξ') * mmFR τ F ξ ξ' + Q (ξ - ξ') := rfl

theorem pt_bound (τ R : ℝ) (F : HabFrame) (A Q : R3 → ℂ) (ξ ξ' : R3) :
    ‖kLow τ R F ξ'‖ₑ ^ 2 * ‖kerFR τ F A Q ξ ξ'‖ₑ ^ 2 ≤ indLow τ R F ξ' * bodyFR τ F A Q ξ ξ' := by
  refine mul_le_mul' ?_ ?_
  · by_cases hl : ξ' ∈ lowSet τ R
    · rw [indLow, Set.indicator_of_mem hl, kLow, lowIndFn, Set.indicator_of_mem hl,
        Pi.one_apply, one_mul]
      exact enorm_wInvSqrt_sq_le (fun ξ => norm_nonneg _) ξ'
    · rw [indLow, Set.indicator_of_notMem hl, kLow, lowIndFn, Set.indicator_of_notMem hl]
      simp
  · rw [kerFR_eq]
    refine (enorm_add_sq_le _ _).trans ?_
    rw [eNorm_mul, mul_pow, bodyFR]
    exact le_of_eq (by ring)

theorem enorm_half_sq : ‖(-(1 / 2 : ℂ))‖ₑ ^ 2 = ENNReal.ofReal (1 / 4) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  norm_num

theorem continuous_habSym' (τ : ℝ) (F : HabFrame) : Continuous (habSym τ F) := by
  unfold habSym; fun_prop

/-- The two `(3.7)` integrands. -/
def P1 (τ : ℝ) (F : HabFrame) (η k : R3) : ℝ≥0∞ :=
  ‖mSym τ F k η‖ₑ ^ 2 * (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹

def P2 (τ : ℝ) (F : HabFrame) (η k : R3) : ℝ≥0∞ :=
  (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹

theorem measurable_P2 (τ : ℝ) (F : HabFrame) : Measurable fun p : R3 × R3 => P2 τ F p.1 p.2 := by
  have h := continuous_habSym' τ F
  unfold P2
  exact ((h.comp continuous_snd).measurable.eNorm.mul
    (h.comp (continuous_snd.sub continuous_fst)).measurable.eNorm).inv

theorem measurable_P1 (τ : ℝ) (F : HabFrame) : Measurable fun p : R3 × R3 => P1 τ F p.1 p.2 := by
  have hm : Measurable fun p : R3 × R3 => ‖mSym τ F p.2 p.1‖ₑ ^ 2 :=
    ((continuous_mSym τ F).comp (continuous_snd.prodMk continuous_fst)).measurable.eNorm.pow_const 2
  exact hm.mul (measurable_P2 τ F)

theorem measurable_P1_left (τ : ℝ) (F : HabFrame) (η : R3) : Measurable (P1 τ F η) := by
  have h := (measurable_P1 τ F).comp (measurable_prodMk_left (x := η))
  exact h

theorem measurable_P2_left (τ : ℝ) (F : HabFrame) (η : R3) : Measurable (P2 τ F η) := by
  have h := (measurable_P2 τ F).comp (measurable_prodMk_left (x := η))
  exact h

theorem integrand_eq (τ R : ℝ) (F : HabFrame) (A Q : R3 → ℂ) (η k : R3) :
    (wnE τ F ((2 * π)⁻¹ • (k - η)))⁻¹ * (indLow τ R F ((2 * π)⁻¹ • k) *
      bodyFR τ F A Q ((2 * π)⁻¹ • (k - η)) ((2 * π)⁻¹ • k)) =
    ENNReal.ofReal (1 / 4) * 2 * ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2 *
        (closedBall (0 : R3) (R * τ)).indicator (P1 τ F η) k +
      2 * ‖Q (-((2 * π)⁻¹ • η))‖ₑ ^ 2 * (closedBall (0 : R3) (R * τ)).indicator (P2 τ F η) k := by
  have hd : (2 * π)⁻¹ • (k - η) - (2 * π)⁻¹ • k = -((2 * π)⁻¹ • η) := by
    rw [smul_sub]; abel
  have hf1 : freq ((2 * π)⁻¹ • k) = k := by
    rw [freq, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hf2 : freq ((2 * π)⁻¹ • k - (2 * π)⁻¹ • (k - η)) = η := by
    rw [← smul_sub, sub_sub_cancel, freq, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hw : ∀ x, wnE τ F ((2 * π)⁻¹ • x) = ‖habSym τ F x‖ₑ := fun x => by
    rw [wnE, habWDot_smul_inv, ofReal_norm]
  rw [bodyFR, mmFR, hd, hf1, hf2, hw]
  by_cases hk : k ∈ closedBall (0 : R3) (R * τ)
  · have hl : (2 * π)⁻¹ • k ∈ lowSet τ R := (mem_lowSet_smul_inv τ R k).2 hk
    rw [indLow, Set.indicator_of_mem hl, hw, Set.indicator_of_mem hk, Set.indicator_of_mem hk,
      P1, P2, eNorm_mul, mul_pow, enorm_half_sq,
      ENNReal.mul_inv (Or.inr eNorm_ne_top) (Or.inl eNorm_ne_top)]
    ring
  · have hl : (2 * π)⁻¹ • k ∉ lowSet τ R := fun h => hk ((mem_lowSet_smul_inv τ R k).1 h)
    rw [indLow, Set.indicator_of_notMem hl, Set.indicator_of_notMem hk,
      Set.indicator_of_notMem hk]
    simp

/-- **The core bound**: the kernel integral of `formR` against `(3.7)`. -/
theorem core_bound (hτ : 0 < τ) {R : ℝ} (hR : 0 ≤ R) {A Q : R3 → ℂ} (hA : Measurable A)
    (hQ : Measurable Q) :
    ∫⁻ ξ, (wnE τ F ξ)⁻¹ * ∫⁻ ξ', ‖kLow τ R F ξ'‖ₑ ^ 2 * ‖kerFR τ F A Q ξ ξ'‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * π) ^ 6)⁻¹ *
        (2 * (ENNReal.ofReal (bodyC R * τ ^ 3 / 4) * ∫⁻ η, ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2) +
          2 * (ENNReal.ofReal (convC R) * ENNReal.ofReal τ *
            gammaW τ fun η => ‖Q (-((2 * π)⁻¹ • η))‖ₑ ^ 2)) := by
  have hb := measurable_bodyFR τ F hA hQ
  have hh'' : Measurable (Function.uncurry fun ξ ξ' => indLow τ R F ξ' * bodyFR τ F A Q ξ ξ') :=
    ((measurable_indLow τ R F).comp measurable_snd).mul hb
  have step1 : ∫⁻ ξ, (wnE τ F ξ)⁻¹ * ∫⁻ ξ', ‖kLow τ R F ξ'‖ₑ ^ 2 * ‖kerFR τ F A Q ξ ξ'‖ₑ ^ 2 ≤
      ∫⁻ ξ, ∫⁻ ξ', (wnE τ F ξ)⁻¹ * (indLow τ R F ξ' * bodyFR τ F A Q ξ ξ') := by
    refine lintegral_mono fun ξ => ?_
    have hm : Measurable fun ξ' => indLow τ R F ξ' * bodyFR τ F A Q ξ ξ' :=
      (measurable_indLow τ R F).mul (measurable_bodyFR_left τ F hA hQ ξ)
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (lintegral_mono fun ξ' => pt_bound τ R F A Q ξ ξ')
  refine step1.trans ?_
  have hjm : Measurable (Function.uncurry fun ξ ξ' =>
      (wnE τ F ξ)⁻¹ * (indLow τ R F ξ' * bodyFR τ F A Q ξ ξ')) :=
    ((measurable_wnE τ F).inv.comp measurable_fst).mul hh''
  rw [lintegral_change hjm]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_congr fun η => lintegral_congr fun k => integrand_eq τ R F A Q η k]
  have hB : MeasurableSet (closedBall (0 : R3) (R * τ)) := measurableSet_closedBall
  have hP1 : ∀ η, Measurable (P1 τ F η) := measurable_P1_left τ F
  have hP2 : ∀ η, Measurable (P2 τ F η) := measurable_P2_left τ F
  have inner : ∀ η, ∫⁻ k, (ENNReal.ofReal (1 / 4) * 2 * ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2 *
        (closedBall (0 : R3) (R * τ)).indicator (P1 τ F η) k +
      2 * ‖Q (-((2 * π)⁻¹ • η))‖ₑ ^ 2 * (closedBall (0 : R3) (R * τ)).indicator (P2 τ F η) k) =
      ENNReal.ofReal (1 / 4) * 2 * (‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2 *
        ∫⁻ k in closedBall (0 : R3) (R * τ), P1 τ F η k) +
      2 * (‖Q (-((2 * π)⁻¹ • η))‖ₑ ^ 2 * ∫⁻ k in closedBall (0 : R3) (R * τ), P2 τ F η k) := by
    intro η
    have hm : Measurable fun k => ENNReal.ofReal (1 / 4) * 2 * ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2 *
        (closedBall (0 : R3) (R * τ)).indicator (P1 τ F η) k :=
      measurable_const.mul ((hP1 η).indicator hB)
    rw [lintegral_add_left hm,
      lintegral_const_mul _ ((hP1 η).indicator hB), lintegral_const_mul _ ((hP2 η).indicator hB),
      lintegral_indicator hB, lintegral_indicator hB]
    ring
  rw [lintegral_congr inner]
  have hI1 : Measurable fun η => ∫⁻ k in closedBall (0 : R3) (R * τ), P1 τ F η k :=
    (measurable_P1 τ F).lintegral_prod_right'
  have hGa : Measurable fun η : R3 => ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2 :=
    (hA.comp (measurable_const_smul _).neg).eNorm.pow_const 2
  have hm : Measurable fun η => ENNReal.ofReal (1 / 4) * 2 * (‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2 *
        ∫⁻ k in closedBall (0 : R3) (R * τ), P1 τ F η k) :=
    measurable_const.mul (hGa.mul hI1)
  rw [lintegral_add_left hm,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)),
    lintegral_const_mul' _ _ (by simp)]
  refine add_le_add ?_ ?_
  · have h := body_principal F hR hτ (fun η => ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2)
    have h4 : ENNReal.ofReal (bodyC R * τ ^ 3 / 4) =
        ENNReal.ofReal (1 / 4) * ENNReal.ofReal (bodyC R * τ ^ 3) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    rw [h4]
    calc ENNReal.ofReal (1 / 4) * 2 * ∫⁻ η, ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2 *
            ∫⁻ k in closedBall (0 : R3) (R * τ), P1 τ F η k
        ≤ ENNReal.ofReal (1 / 4) * 2 * (ENNReal.ofReal (bodyC R * τ ^ 3) *
            ∫⁻ η, ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2) := mul_le_mul' le_rfl h
      _ = _ := by ring
  · exact mul_le_mul' le_rfl (body_scalar F hR hτ _)


end Change


/-! ## Section 7: `formR(habZeta)` as a low family -/

section FormR

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

variable {τ : ℝ} {F : HabFrame}

theorem inner_unitE' (v : R3) (m : Fin 3) : inner ℝ v (unitE m) = v m := by
  simp [unitE, EuclideanSpace.inner_single_right]

theorem dSym_unitE (m : Fin 3) (ξ : R3) : dSym (unitE m) ξ = 2 * π * Complex.I * (ξ m : ℂ) := by
  rw [dSym, inner_unitE']

theorem conj_dSym (m ξ : R3) : conj (dSym m ξ) = -dSym m ξ := by
  simp only [dSym, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem coefForm_neg (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ L₂ : HabXDotSp τ F →L[ℂ] L2) :
    coefForm (-c) L₁ L₂ = -coefForm c L₁ L₂ := by
  ext w z
  simp only [coefForm_apply, neg_apply, mulCoef, map_neg, inner_neg_right]

theorem fourier_neg_Lp (c : Lp ℂ ∞ (volume : Measure R3)) (u : R3) :
    𝓕 ((-c : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) u = -𝓕 (c : R3 → ℂ) u := by
  rw [fourier_eq_ch, fourier_eq_ch, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg c] with x hx
  rw [hx, Pi.neg_apply, mul_neg]

theorem fourier_star_Lp (c : Lp ℂ ∞ (volume : Measure R3)) (u : R3) :
    𝓕 ((star c : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) u = conj (𝓕 (c : R3 → ℂ) (-u)) := by
  rw [fourier_eq_ch, fourier_eq_ch, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star c] with x hx
  rw [hx, Pi.star_apply, map_mul, conj_ch, inner_neg_right, neg_neg]
  rfl

/-- `q̂ = 𝓕V + 2πi u·𝓕G`, the Fourier transform of `V + div G`
(with `𝓕 f(u) = ∫ e^{-2πi x·u} f`). -/
def qSrcHat (V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (u : R3) : ℂ :=
  𝓕 (V : R3 → ℂ) u + 2 * π * Complex.I * ∑ m, (u m : ℂ) * 𝓕 (G m : R3 → ℂ) u

/-- The index of the `formR` family: principal `m`, the two `G` terms `m`, and `V`. -/
abbrev FRIdx := Fin 3 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Unit))

/-- The `formR` symbol identity: the principal part is `-½ m_τ`, the rest `q̂`. -/
theorem kern0_identity (ξ ξ' : R3) (fr fv : ℂ) (fg : Fin 3 → ℂ) :
    (∑ m, conj (dSym (unitE m) ξ + -conj (habZeta τ F m) * 1) * fr *
        (dSym (unitE m) ξ' + habZeta τ F m * 1)) +
      ((∑ m, conj (dSym (unitE m) ξ) * (-fg m) * 1) +
        ((∑ m, conj 1 * (-fg m) * dSym (unitE m) ξ') + conj 1 * fv * 1)) =
    fr * mmFR τ F ξ ξ' +
      (fv + 2 * π * Complex.I * ∑ m, (((ξ - ξ') m : ℝ) : ℂ) * fg m) := by
  have hz := habZeta_dot_self τ F
  simp only [map_add, map_neg, map_mul, conj_dSym, Complex.conj_conj, map_one]
  simp only [dSym_unitE, mmFR, mSym, habSym_eq_dot, norm_sq_eq_sum, freq, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, Fin.sum_univ_three] at hz ⊢
  push_cast
  linear_combination (-fr) * hz + (-(4 * (π : ℂ) ^ 2 * fr) * ((ξ 0 : ℂ) * ξ' 0 + ξ 1 * ξ' 1 +
    ξ 2 * ξ' 2)) * Complex.I_sq

end FormR


section CoreRHS

variable {τ : ℝ} {F : HabFrame}

/-- The right side of `core_bound`. -/
def coreRHS (τ R : ℝ) (A Q : R3 → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * π) ^ 6)⁻¹ *
    (2 * (ENNReal.ofReal (bodyC R * τ ^ 3 / 4) * ∫⁻ η, ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2) +
      2 * (ENNReal.ofReal (convC R) * ENNReal.ofReal τ *
        gammaW τ fun η => ‖Q (-((2 * π)⁻¹ • η))‖ₑ ^ 2))

theorem LowFamily.kern_eq {hτ : 0 < τ} {η : R3 → ℝ} {ι : Type*} [Fintype ι]
    (P : LowFamily hτ F η ι) (R : ℝ) (ξ ξ' : R3) :
    P.kern R ξ ξ' = (∑ j, conj (P.b j ξ) * 𝓕 (P.c j : R3 → ℂ) (ξ - ξ') * P.a j ξ') *
      kLow τ R F ξ' := by
  rw [LowFamily.kern, Finset.sum_mul]

theorem LowFamily.swap_kern_eq {hτ : 0 < τ} {η : R3 → ℝ} {ι : Type*} [Fintype ι]
    (P : LowFamily hτ F η ι) (R : ℝ) (ξ ξ' : R3) :
    P.swap.kern R ξ ξ' =
      conj (∑ j, conj (P.b j ξ') * 𝓕 (P.c j : R3 → ℂ) (ξ' - ξ) * P.a j ξ) * kLow τ R F ξ' := by
  rw [LowFamily.kern, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change conj (P.a j ξ) * 𝓕 ((star (P.c j) : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) (ξ - ξ') *
    P.b j ξ' * kLow τ R F ξ' = _
  rw [fourier_star_Lp, neg_sub]
  simp only [map_mul, Complex.conj_conj]
  ring

theorem mmFR_symm (τ : ℝ) (F : HabFrame) (ξ ξ' : R3) : mmFR τ F ξ' ξ = mmFR τ F ξ ξ' := by
  have hf : ∀ a b : R3, freq (a - b) = freq a - freq b := fun a b => by
    simp only [freq, smul_sub]
  rw [mmFR, mmFR, mSym, mSym, hf, hf, sub_sub_cancel, sub_sub_cancel, norm_sub_rev]
  ring

theorem kerFR_swap (τ : ℝ) (F : HabFrame) (A Q : R3 → ℂ) (ξ ξ' : R3) :
    kerFR τ F A Q ξ' ξ = kerFR τ F (fun u => A (-u)) (fun u => Q (-u)) ξ ξ' := by
  rw [kerFR_eq, kerFR_eq, neg_sub, mmFR_symm]

/-- From a kernel identity to the two `kerM` bounds. -/
theorem LowFamily.kerM_le {hτ : 0 < τ} {η : R3 → ℝ} {ι : Type*} [Fintype ι]
    (P : LowFamily hτ F η ι) {R : ℝ} (hR : 0 ≤ R) {A Q : R3 → ℂ}
    (hA : Continuous A) (hQ : Continuous Q)
    (h0 : ∀ ξ ξ', ∑ j, conj (P.b j ξ) * 𝓕 (P.c j : R3 → ℂ) (ξ - ξ') * P.a j ξ' =
      kerFR τ F A Q ξ ξ') :
    P.kerM R ≤ coreRHS τ R A Q ∧
      P.swap.kerM R ≤ coreRHS τ R (fun u => A (-u)) (fun u => Q (-u)) := by
  constructor
  · have e : ∀ ξ ξ', ‖P.kern R ξ ξ'‖ₑ ^ 2 = ‖kLow τ R F ξ'‖ₑ ^ 2 * ‖kerFR τ F A Q ξ ξ'‖ₑ ^ 2 :=
      fun ξ ξ' => by rw [P.kern_eq, h0, eNorm_mul, mul_pow, mul_comm]
    have := core_bound (F := F) hτ hR hA.measurable hQ.measurable
    simp only [LowFamily.kerM, e]
    exact this
  · have e : ∀ ξ ξ', ‖P.swap.kern R ξ ξ'‖ₑ ^ 2 = ‖kLow τ R F ξ'‖ₑ ^ 2 *
        ‖kerFR τ F (fun u => A (-u)) (fun u => Q (-u)) ξ ξ'‖ₑ ^ 2 :=
      fun ξ ξ' => by
        rw [P.swap_kern_eq, h0, eNorm_mul, RCLike.eNorm_conj, kerFR_swap, mul_pow, mul_comm]
    have := core_bound (F := F) hτ hR (hA.comp continuous_neg).measurable
      (hQ.comp continuous_neg).measurable
    simp only [LowFamily.kerM, e]
    exact this

theorem gammaW_comp_neg (τ : ℝ) (G : R3 → ℝ≥0∞) : gammaW τ (fun η => G (-η)) = gammaW τ G := by
  rw [gammaW, gammaW]
  have := lintegral_neg_eq_self (μ := (volume : Measure R3))
    (fun ξ => (ENNReal.ofReal (‖ξ‖ ^ 2 + τ * ‖ξ‖))⁻¹ * G ξ)
  simp only [norm_neg] at this
  exact this

theorem coreRHS_neg (τ R : ℝ) (A Q : R3 → ℂ) :
    coreRHS τ R (fun u => A (-u)) (fun u => Q (-u)) = coreRHS τ R A Q := by
  have h1 := lintegral_neg_eq_self (μ := (volume : Measure R3))
    (fun η => ‖A (-((2 * π)⁻¹ • η))‖ₑ ^ 2)
  have h2 := gammaW_comp_neg τ (fun η => ‖Q (-((2 * π)⁻¹ • η))‖ₑ ^ 2)
  simp only [smul_neg, neg_neg] at h1 h2
  rw [coreRHS, coreRHS]
  simp only [neg_neg]
  rw [h1, h2]

end CoreRHS

/-! ## Section 8: the `L¹ ∩ L²` Fourier bridge -/

section Bridge

/-- On `L¹ ∩ L²` the `L²` Fourier transform is the Fourier integral. -/
theorem fourier_toLp_ae {f : R3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : L2) : R3 → ℂ) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (continuous_fourier_of_integrable h1).locallyIntegrable fun g hg hgc => ?_
  set gc : R3 → ℂ := fun x => (g x : ℂ) with hgcdef
  have hgc' : HasCompactSupport gc := hgc.comp_left Complex.ofReal_zero
  have hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gc := Complex.ofRealCLM.contDiff.comp hg
  set gs : 𝓢(R3, ℂ) := hgc'.toSchwartzMap hgd with hgsdef
  have hgs : (gs : R3 → ℂ) = gc := rfl
  have key : ⟪gs.toLp 2 (volume : Measure R3), 𝓕 (h2.toLp f)⟫_ℂ =
      ⟪(𝓕⁻ gs).toLp 2 (volume : Measure R3), h2.toLp f⟫_ℂ := by
    rw [← SchwartzMap.toLp_fourierInv_eq, ← Lp.inner_fourier_eq (𝓕⁻ _), fourier_fourierInv_eq]
  rw [L2.inner_def, L2.inner_def] at key
  have e1 : ∫ x, g x • (𝓕 (h2.toLp f) : L2) x =
      ∫ x, ⟪(gs.toLp 2 (volume : Measure R3) : R3 → ℂ) x, (𝓕 (h2.toLp f) : L2) x⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [gs.coeFn_toLp 2 volume] with x hx
    rw [hx, RCLike.inner_apply', hgs, hgcdef, Complex.conj_ofReal, Complex.real_smul]
  have e2 : ∫ x, ⟪((𝓕⁻ gs).toLp 2 (volume : Measure R3) : R3 → ℂ) x, (h2.toLp f : R3 → ℂ) x⟫_ℂ =
      ∫ x, conj (𝓕⁻ gc x) * f x := by
    refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ gs).coeFn_toLp 2 volume, h2.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply', SchwartzMap.fourierInv_coe, hgs]
  have e3 : ∫ x, conj (𝓕⁻ gc x) * f x = ∫ ξ, conj (gc ξ) * 𝓕 f ξ :=
    integral_conj_fourierInv_mul (hgs ▸ gs.integrable) h1
  have e4 : ∫ ξ, conj (gc ξ) * 𝓕 f ξ = ∫ x, g x • 𝓕 f x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hgcdef, Complex.conj_ofReal, Complex.real_smul]
  rw [e1, key, e2, e3, e4]

/-- **Plancherel on `L¹ ∩ L²`**: `∫ |𝓕f|² = ∫ |f|²`. -/
theorem lintegral_fourier_sq {f : R3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hA : ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ ξ, ‖((𝓕 (h2.toLp f) : L2) : R3 → ℂ) ξ‖ₑ ^ 2 :=
    lintegral_congr_ae (by filter_upwards [fourier_toLp_ae h1 h2] with x hx; rw [hx])
  have hB : ∫⁻ x, ‖f x‖ₑ ^ 2 = ∫⁻ x, ‖(h2.toLp f : R3 → ℂ) x‖ₑ ^ 2 :=
    lintegral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [hx])
  rw [hA, hB]
  have e : ∀ u : L2, ∫⁻ x, ‖(u : R3 → ℂ) x‖ₑ ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) := fun u =>
    (ofReal_norm_sq u).symm
  rw [e, e, Lp.norm_fourier_eq]

end Bridge


/-! ## Section 9: the `formR` family and its kernel -/

section Family

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

variable {τ : ℝ} {F : HabFrame}

/-- The data of `formR(habZeta τ F) r V G Lφ Ld` as a low family. -/
def frFamily (hτ : 0 < τ) {η : R3 → ℝ} (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : HabXDotSp τ F →L[ℂ] L2)
    (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2)
    (hSφ : SymRealise hτ F η Lφ 1) (hSd : ∀ m, SymRealise hτ F η (Ld m) (dSym (unitE m)))
    (hri : Integrable (r : R3 → ℂ)) (hVi : Integrable (V : R3 → ℂ))
    (hGi : ∀ m, Integrable (G m : R3 → ℂ))
    (hηr : ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * r x = r x)
    (hηV : ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * V x = V x)
    (hηG : ∀ m, ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * G m x = G m x) :
    LowFamily hτ F η FRIdx where
  c := Sum.elim (fun _ => r) (Sum.elim (fun m => -G m) (Sum.elim (fun m => -G m) fun _ => V))
  L₁ := Sum.elim (fun m => Ld m + habZeta τ F m • Lφ)
    (Sum.elim (fun m => Ld m) (Sum.elim (fun _ => Lφ) fun _ => Lφ))
  L₂ := Sum.elim (fun m => Ld m - (starRingEnd ℂ) (habZeta τ F m) • Lφ)
    (Sum.elim (fun _ => Lφ) (Sum.elim (fun m => Ld m) fun _ => Lφ))
  a := Sum.elim (fun m ξ => dSym (unitE m) ξ + habZeta τ F m * (1 : R3 → ℂ) ξ)
    (Sum.elim (fun m => dSym (unitE m)) (Sum.elim (fun _ => 1) fun _ => 1))
  b := Sum.elim (fun m ξ => dSym (unitE m) ξ + -(starRingEnd ℂ) (habZeta τ F m) * (1 : R3 → ℂ) ξ)
    (Sum.elim (fun _ => 1) (Sum.elim (fun m => dSym (unitE m)) fun _ => 1))
  hci := by
    rintro (m | m | m | _)
    · exact hri
    · exact (hGi m).neg.congr (Lp.coeFn_neg (G m)).symm
    · exact (hGi m).neg.congr (Lp.coeFn_neg (G m)).symm
    · exact hVi
  hη2 := by
    rintro (m | m | m | _)
    · exact hηr
    · filter_upwards [hηG m, Lp.coeFn_neg (G m)] with x h hn
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hn, Pi.neg_apply, mul_neg, h]
    · filter_upwards [hηG m, Lp.coeFn_neg (G m)] with x h hn
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hn, Pi.neg_apply, mul_neg, h]
    · exact hηV
  h₁ := by
    rintro (m | m | m | _)
    · exact (hSd m).add (hSφ.smul _) (continuous_dSym _) (continuous_const.mul continuous_const)
    · exact hSd m
    · exact hSφ
    · exact hSφ
  h₂ := by
    rintro (m | m | m | _)
    · have h := (hSd m).add (hSφ.smul (-(starRingEnd ℂ) (habZeta τ F m))) (continuous_dSym _)
        (continuous_const.mul continuous_const)
      show SymRealise hτ F η (Ld m - (starRingEnd ℂ) (habZeta τ F m) • Lφ)
        (fun ξ => dSym (unitE m) ξ + -(starRingEnd ℂ) (habZeta τ F m) * (1 : R3 → ℂ) ξ)
      have e : -((starRingEnd ℂ) (habZeta τ F m) • Lφ) =
          (-(starRingEnd ℂ) (habZeta τ F m)) • Lφ := by
        ext ψ; simp
      rw [sub_eq_add_neg, e]
      exact h
    · exact hSφ
    · exact hSd m
    · exact hSφ
  ha := by
    rintro (m | m | m | _)
    · exact (continuous_dSym _).add (continuous_const.mul continuous_const)
    · exact continuous_dSym _
    · exact continuous_const
    · exact continuous_const
  hb := by
    rintro (m | m | m | _)
    · exact (continuous_dSym _).add (continuous_const.mul continuous_const)
    · exact continuous_const
    · exact continuous_dSym _
    · exact continuous_const

end Family

section FamilyFacts

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

variable {τ : ℝ} {F : HabFrame} {hτ : 0 < τ} {η : R3 → ℝ} {r V : Lp ℂ ∞ (volume : Measure R3)}
  {G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)} {Lφ : HabXDotSp τ F →L[ℂ] L2}
  {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
  {hSφ : SymRealise hτ F η Lφ 1} {hSd : ∀ m, SymRealise hτ F η (Ld m) (dSym (unitE m))}
  {hri : Integrable (r : R3 → ℂ)} {hVi : Integrable (V : R3 → ℂ)}
  {hGi : ∀ m, Integrable (G m : R3 → ℂ)}
  {hηr : ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * r x = r x}
  {hηV : ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * V x = V x}
  {hηG : ∀ m, ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * G m x = G m x}

theorem sum_aux {M : Type*} [AddCommGroup M] (a b c : Fin 3 → M) (v : M) :
    ∑ m, a m + (∑ m, -b m + (∑ m, -c m + v)) = ∑ m, a m - ∑ m, (b m + c m) + v := by
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem frFamily_form :
    (frFamily hτ r V G Lφ Ld hSφ hSd hri hVi hGi hηr hηV hηG).form =
      formR (habZeta τ F) r V G Lφ Ld := by
  rw [LowFamily.form, formR, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  simp only [frFamily, Sum.elim_inl, Sum.elim_inr, coefForm_neg]
  exact sum_aux (M := HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) _ _ _ _

theorem frFamily_kern0 (ξ ξ' : R3) :
    ∑ j, conj ((frFamily hτ r V G Lφ Ld hSφ hSd hri hVi hGi hηr hηV hηG).b j ξ) *
        𝓕 ((frFamily hτ r V G Lφ Ld hSφ hSd hri hVi hGi hηr hηV hηG).c j : R3 → ℂ) (ξ - ξ') *
        (frFamily hτ r V G Lφ Ld hSφ hSd hri hVi hGi hηr hηV hηG).a j ξ' =
      kerFR τ F (𝓕 (r : R3 → ℂ)) (qSrcHat V G) ξ ξ' := by
  have h := kern0_identity (τ := τ) (F := F) ξ ξ' (𝓕 (r : R3 → ℂ) (ξ - ξ'))
    (𝓕 (V : R3 → ℂ) (ξ - ξ')) (fun m => 𝓕 (G m : R3 → ℂ) (ξ - ξ'))
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), kerFR_eq, qSrcHat]
  simp only [frFamily, Sum.elim_inl, Sum.elim_inr, fourier_neg_Lp, Pi.one_apply] at h ⊢
  linear_combination h

end FamilyFacts


/-! ## Section 10: `L¹ ∩ L∞` data, and finiteness of `Γ_q(τ)` -/

section Finite

variable {τ : ℝ}

theorem bound_Linf (c : Lp ℂ ∞ (volume : Measure R3)) :
    ∀ᵐ x ∂volume, ‖(c : R3 → ℂ) x‖ ≤ (eLpNorm (c : R3 → ℂ) ∞ volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := (volume : Measure R3)) (f := (c : R3 → ℂ))] with x hx
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable c)] at hx
  have := ENNReal.toReal_mono (Lp.eLpNorm_ne_top c) hx
  simpa using this

theorem integrable_sq_of_Linf (c : Lp ℂ ∞ (volume : Measure R3)) (hc : Integrable (c : R3 → ℂ)) :
    Integrable fun x => ‖(c : R3 → ℂ) x‖ ^ 2 := by
  refine (hc.norm.const_mul (eLpNorm (c : R3 → ℂ) ∞ volume).toReal).mono'
    (hc.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [bound_Linf c] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem memLp_two_of_Linf (c : Lp ℂ ∞ (volume : Measure R3)) (hc : Integrable (c : R3 → ℂ)) :
    MemLp (c : R3 → ℂ) 2 :=
  (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 (integrable_sq_of_Linf c hc)

theorem lintegral_sq_eq_ofReal (c : Lp ℂ ∞ (volume : Measure R3)) (hc : Integrable (c : R3 → ℂ)) :
    ∫⁻ x, ‖(c : R3 → ℂ) x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖(c : R3 → ℂ) x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_Linf c hc)
    (Filter.Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `∫ |𝓕c|² = ‖c‖₂²` for `c ∈ L¹ ∩ L∞`. -/
theorem lintegral_fourier_sq_Linf (c : Lp ℂ ∞ (volume : Measure R3))
    (hc : Integrable (c : R3 → ℂ)) :
    ∫⁻ ξ, ‖𝓕 (c : R3 → ℂ) ξ‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖(c : R3 → ℂ) x‖ ^ 2) := by
  rw [lintegral_fourier_sq hc (memLp_two_of_Linf c hc), lintegral_sq_eq_ofReal c hc]

theorem lintegral_comp_smul_eq {g : R3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ k, g ((2 * π)⁻¹ • k) = ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, g x := by
  rw [lintegral_smul_inv_two_pi hg, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The `G` part of `q̂` at `(2π)⁻¹η`. -/
theorem enorm_div_part_le (η : R3) (g : Fin 3 → ℂ) :
    ‖2 * π * Complex.I * ∑ m, ((((2 * π)⁻¹ • η) m : ℝ) : ℂ) * g m‖ₑ ^ 2 ≤
      3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖g m‖ₑ ^ 2 := by
  have e : 2 * π * Complex.I * ∑ m, ((((2 * π)⁻¹ • η) m : ℝ) : ℂ) * g m =
      Complex.I * ∑ m, ((η m : ℝ) : ℂ) * g m := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_ofNat, Fin.sum_univ_three]
    have : (2 * (π : ℂ)) ≠ 0 := by
      have := Real.pi_pos.ne'; exact_mod_cast mul_ne_zero two_ne_zero this
    field_simp
  rw [e, enorm_sq_eq]
  simp only [enorm_sq_eq]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have hb : ‖∑ m, ((η m : ℝ) : ℂ) * g m‖ ≤ ∑ m, ‖η‖ * ‖g m‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le η m) (norm_nonneg _)
  have h0 : 0 ≤ ‖∑ m, ((η m : ℝ) : ℂ) * g m‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ h0 hb 2
  refine hsq.trans ?_
  simp only [Fin.sum_univ_three] at *
  nlinarith [sq_nonneg (‖g 0‖ - ‖g 1‖), sq_nonneg (‖g 1‖ - ‖g 2‖), sq_nonneg (‖g 0‖ - ‖g 2‖),
    sq_nonneg ‖η‖]


/-- The `Γ` weight `(‖η‖² + τ‖η‖)⁻¹`. -/
def wG (τ : ℝ) (η : R3) : ℝ≥0∞ := (ENNReal.ofReal (‖η‖ ^ 2 + τ * ‖η‖))⁻¹

theorem measurable_wG (τ : ℝ) : Measurable (wG τ) := by
  unfold wG; fun_prop

theorem wG_mul_sq_le (hτ : 0 < τ) (η : R3) : wG τ η * ENNReal.ofReal (‖η‖ ^ 2) ≤ 1 := by
  rcases eq_or_ne ‖η‖ 0 with h | h
  · simp [h]
  have hpos : 0 < ‖η‖ ^ 2 + τ * ‖η‖ := by positivity
  calc wG τ η * ENNReal.ofReal (‖η‖ ^ 2)
      ≤ wG τ η * ENNReal.ofReal (‖η‖ ^ 2 + τ * ‖η‖) := by
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
        have : 0 ≤ τ * ‖η‖ := by positivity
        linarith
    _ = 1 := by
        rw [wG, ENNReal.inv_mul_cancel (by simpa using hpos) ENNReal.ofReal_ne_top]

theorem wG_le_one (hτ : 0 < τ) {η : R3} (hη : 1 ≤ ‖η‖) : wG τ η ≤ 1 := by
  rw [wG, ENNReal.inv_le_one]
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ τ * ‖η‖ := by positivity
  nlinarith

theorem wG_le_ball (τ : ℝ) (η : R3) : wG τ η ≤ (ENNReal.ofReal (τ * ‖η‖))⁻¹ := by
  rw [wG]
  refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [sq_nonneg ‖η‖]

/-- `∫_{|η| < 1} (τ|η|)⁻¹ < ∞`. -/
theorem lintegral_ball_inv_lt_top (hτ : 0 < τ) :
    ∫⁻ η in ball (0 : R3) 1, (ENNReal.ofReal (τ * ‖η‖))⁻¹ < ⊤ := by
  have hd : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hint : IntegrableOn (fun η : R3 => (τ * ‖η‖)⁻¹) (ball (0 : R3) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := τ⁻¹) (α := 1) (by rw [hd]; norm_num)
      (by rw [hd]; norm_num) (Filter.Eventually.of_forall fun η => ?_)
      (by fun_prop : Measurable fun η : R3 => (τ * ‖η‖)⁻¹).aestronglyMeasurable
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_inv]
  have h := hint.hasFiniteIntegral
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) h
  have h0 : ∀ᵐ η ∂(volume.restrict (ball (0 : R3) 1)), η ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure R3)) 0))
  filter_upwards [h0] with η hη
  have hp : 0 < τ * ‖η‖ := mul_pos hτ (norm_pos_iff.2 hη)
  rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos hp]


/-- `|q̂|²` in the frequency variable `k = 2πξ`, `q = V + div G`. -/
def qSrc (V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (η : R3) : ℝ≥0∞ :=
  ‖qSrcHat V G ((2 * π)⁻¹ • η)‖ₑ ^ 2

theorem gammaW_eq_wG (τ : ℝ) (G : R3 → ℝ≥0∞) : gammaW τ G = ∫⁻ η, wG τ η * G η := rfl

theorem lintegral_fourier_smul_lt_top (c : Lp ℂ ∞ (volume : Measure R3))
    (hc : Integrable (c : R3 → ℂ)) :
    ∫⁻ η, ‖𝓕 (c : R3 → ℂ) ((2 * π)⁻¹ • η)‖ₑ ^ 2 < ⊤ := by
  have hm : Measurable fun ξ => ‖𝓕 (c : R3 → ℂ) ξ‖ₑ ^ 2 :=
    (continuous_fourier_of_integrable hc).measurable.eNorm.pow_const 2
  rw [lintegral_comp_smul_eq hm, lintegral_fourier_sq_Linf c hc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **`Γ_q(τ) < ∞`** for `q = V + div G` with `V, G ∈ L¹ ∩ L∞`. -/
theorem gammaW_qSrc_lt_top (hτ : 0 < τ) (V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (hVi : Integrable (V : R3 → ℂ))
    (hGi : ∀ m, Integrable (G m : R3 → ℂ)) : gammaW τ (qSrc V G) < ⊤ := by
  set r : ℝ := (2 * π)⁻¹ with hr
  set K : ℝ≥0∞ := ENNReal.ofReal ((∫ x, ‖(V : R3 → ℂ) x‖) ^ 2)
  set a : R3 → ℝ≥0∞ := fun η => ‖𝓕 (V : R3 → ℂ) (r • η)‖ₑ ^ 2 with hadef
  set b : Fin 3 → R3 → ℝ≥0∞ := fun m η => ‖𝓕 (G m : R3 → ℂ) (r • η)‖ₑ ^ 2 with hbdef
  set ind : R3 → ℝ≥0∞ := (ball (0 : R3) 1).indicator fun η => (ENNReal.ofReal (τ * ‖η‖))⁻¹ * K
    with hinddef
  have ha : Measurable a :=
    ((continuous_fourier_of_integrable hVi).comp
      (continuous_const_smul r)).measurable.eNorm.pow_const 2
  have hb : ∀ m, Measurable (b m) := fun m =>
    ((continuous_fourier_of_integrable (hGi m)).comp
      (continuous_const_smul r)).measurable.eNorm.pow_const 2
  have hind : Measurable ind := by
    refine Measurable.indicator ?_ measurableSet_ball
    fun_prop
  -- pointwise
  have pt : ∀ η, wG τ η * qSrc V G η ≤ 2 * (ind η + a η) + 6 * (b 0 η + b 1 η + b 2 η) := by
    intro η
    have hq : qSrc V G η ≤ 2 * a η + 2 * (3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, b m η) := by
      refine (enorm_add_sq_le _ _).trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
      exact enorm_div_part_le η fun m => 𝓕 (G m : R3 → ℂ) (r • η)
    have hwa : wG τ η * a η ≤ ind η + a η := by
      by_cases hη : η ∈ ball (0 : R3) 1
      · rw [hinddef, Set.indicator_of_mem hη]
        refine le_add_right (mul_le_mul' (wG_le_ball τ η) ?_)
        show ‖𝓕 (V : R3 → ℂ) (r • η)‖ₑ ^ 2 ≤ K
        rw [enorm_sq_eq]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_le _ _) 2)
      · rw [hinddef, Set.indicator_of_notMem hη, zero_add]
        have h1 : 1 ≤ ‖η‖ := by simpa [mem_ball, dist_zero_right] using hη
        calc wG τ η * a η ≤ 1 * a η := mul_le_mul' (wG_le_one hτ h1) le_rfl
          _ = a η := one_mul _
    have hws := wG_mul_sq_le hτ η
    calc wG τ η * qSrc V G η
        ≤ wG τ η * (2 * a η + 2 * (3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, b m η)) :=
          mul_le_mul' le_rfl hq
      _ = 2 * (wG τ η * a η) + 6 * (wG τ η * ENNReal.ofReal (‖η‖ ^ 2)) * ∑ m, b m η := by ring
      _ ≤ 2 * (ind η + a η) + 6 * 1 * ∑ m, b m η := by gcongr
      _ = 2 * (ind η + a η) + 6 * (b 0 η + b 1 η + b 2 η) := by
          rw [mul_one, Fin.sum_univ_three]
  rw [gammaW_eq_wG]
  refine lt_of_le_of_lt (lintegral_mono pt) ?_
  have hia : Measurable fun η => ind η + a η := hind.add ha
  have hA : Measurable fun η => 2 * (ind η + a η) := measurable_const.mul hia
  have hb01 : Measurable fun η => b 0 η + b 1 η := (hb 0).add (hb 1)
  have hb012 : Measurable fun η => b 0 η + b 1 η + b 2 η := hb01.add (hb 2)
  rw [lintegral_add_left hA, lintegral_const_mul _ hia, lintegral_add_left hind,
    lintegral_const_mul _ hb012, lintegral_add_left hb01, lintegral_add_left (hb 0)]
  have hI : ∫⁻ η, ind η < ⊤ := by
    rw [hinddef, lintegral_indicator measurableSet_ball,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top (lintegral_ball_inv_lt_top hτ) ENNReal.ofReal_lt_top
  have hB : ∀ m, ∫⁻ η, b m η < ⊤ := fun m => lintegral_fourier_smul_lt_top (G m) (hGi m)
  have hAa : ∫⁻ η, a η < ⊤ := lintegral_fourier_smul_lt_top V hVi
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hI, hAa⟩),
    ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hB 0, hB 1⟩, hB 2⟩)⟩

end Finite


/-! ## Section 11: the low pieces of `T_g - 𝒮` (b5) -/

section LowPieces

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

variable {τ : ℝ} {F : HabFrame}

/-- The principal constant: `M = C₁(R) τ³ ‖r‖₂² + C₂(R) τ Γ_q(τ)`. -/
def C₁ (R : ℝ) : ℝ := ((2 * π) ^ 6)⁻¹ * (2 * (bodyC R / 4)) * (2 * π) ^ 3

/-- The source constant. -/
def C₂ (R : ℝ) : ℝ := ((2 * π) ^ 6)⁻¹ * (2 * convC R)

/-- **The b5 Bessel constant** `C₁(R) τ³ ‖r‖₂² + C₂(R) τ Γ_q(τ)`, `q = V + div G`
(`Γ_q(τ) = gammaW τ (qSrc V G)`, finite by `gammaW_qSrc_lt_top`). -/
def lowPiecesM (R τ : ℝ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) : ℝ :=
  C₁ R * τ ^ 3 * (∫ x, ‖(r : R3 → ℂ) x‖ ^ 2) + C₂ R * τ * (gammaW τ (qSrc V G)).toReal

theorem lowPiecesM_nonneg {R : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) : 0 ≤ lowPiecesM R τ r V G := by
  have h1 : 0 ≤ C₁ R := by have := bodyC_nonneg hR; unfold C₁; positivity
  have h2 : 0 ≤ C₂ R := by have := (convC_pos hR).le; unfold C₂; positivity
  unfold lowPiecesM
  exact add_nonneg (mul_nonneg (mul_nonneg h1 (pow_nonneg hτ.le 3))
    (integral_nonneg fun x => sq_nonneg ‖(r : R3 → ℂ) x‖))
    (mul_nonneg (mul_nonneg h2 hτ.le) ENNReal.toReal_nonneg)

theorem continuous_qSrcHat (V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (hVi : Integrable (V : R3 → ℂ))
    (hGi : ∀ m, Integrable (G m : R3 → ℂ)) : Continuous (qSrcHat V G) := by
  have hV := continuous_fourier_of_integrable hVi
  have hG := fun m => continuous_fourier_of_integrable (hGi m)
  have hc : ∀ m : Fin 3, Continuous fun u : R3 => ((u m : ℝ) : ℂ) := fun m =>
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ m)
  unfold qSrcHat
  simp only [Fin.sum_univ_three]
  exact hV.add (continuous_const.mul ((((hc 0).mul (hG 0)).add ((hc 1).mul (hG 1))).add
    ((hc 2).mul (hG 2))))

theorem coreRHS_eq (hτ : 0 < τ) {R : ℝ} (hR : 0 ≤ R) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (hri : Integrable (r : R3 → ℂ))
    (hVi : Integrable (V : R3 → ℂ)) (hGi : ∀ m, Integrable (G m : R3 → ℂ)) :
    coreRHS τ R (𝓕 (r : R3 → ℂ)) (qSrcHat V G) = ENNReal.ofReal (lowPiecesM R τ r V G) := by
  have hm : Measurable fun ξ => ‖𝓕 (r : R3 → ℂ) ξ‖ₑ ^ 2 :=
    (continuous_fourier_of_integrable hri).measurable.eNorm.pow_const 2
  have hIA : ∫⁻ η, ‖𝓕 (r : R3 → ℂ) (-((2 * π)⁻¹ • η))‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * π) ^ 3) * ENNReal.ofReal (∫ x, ‖(r : R3 → ℂ) x‖ ^ 2) := by
    have h := lintegral_neg_eq_self (μ := (volume : Measure R3))
      (fun η => ‖𝓕 (r : R3 → ℂ) ((2 * π)⁻¹ • η)‖ₑ ^ 2)
    simp only [smul_neg] at h
    rw [h, lintegral_comp_smul_eq hm, lintegral_fourier_sq_Linf r hri]
  have hG : (gammaW τ fun η => ‖qSrcHat V G (-((2 * π)⁻¹ • η))‖ₑ ^ 2) = gammaW τ (qSrc V G) := by
    rw [← gammaW_comp_neg τ (qSrc V G)]
    congr 1
    funext η
    rw [qSrc, smul_neg]
  have hfin := (gammaW_qSrc_lt_top hτ V G hVi hGi).ne
  rw [coreRHS, hIA, hG, ← ENNReal.ofReal_toReal hfin]
  have hB : 0 ≤ bodyC R * τ ^ 3 / 4 := by have := bodyC_nonneg hR; positivity
  have hC := (convC_pos hR).le
  have ha : 0 ≤ ∫ x, ‖(r : R3 → ℂ) x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hg := (ENNReal.toReal_nonneg : 0 ≤ (gammaW τ (qSrc V G)).toReal)
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * π) ^ 3),
    ← ENNReal.ofReal_mul hB, two_mul_ofReal,
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ convC R * τ),
    two_mul_ofReal,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold lowPiecesM C₁ C₂
  ring

/-- **b5: the three low pieces of `T_g − 𝒮` are bounded by `(3.7)`, per frame.**
For `T_g = 𝒯(formR(ζ) r V G)` with `ζ = habZeta τ F`, coefficients in `L¹ ∩ L∞` living where
`η = 1`, each of `ℒ T_g ℋ`, `ℋ T_g ℒ`, `ℒ (T_g − 𝒮₀) ℒ` satisfies the Bessel bound with
`M = C₁(R) τ³ ‖r‖₂² + C₂(R) τ Γ_q(τ)`, `q = V + div G`. These are the hypotheses `h₁ h₂ h₃`
of `exists_refOp_split`. -/
theorem lowPieces_besselBound (hτ : 0 < τ) {R : ℝ} (hR : 0 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x)
    {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hri : Integrable (r : R3 → ℂ)) (hVi : Integrable (V : R3 → ℂ))
    (hGi : ∀ m, Integrable (G m : R3 → ℂ))
    (hηr : ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * r x = r x)
    (hηV : ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * V x = V x)
    (hηG : ∀ m, ∀ᵐ x ∂volume, ((η x : ℂ)) ^ 2 * G m x = G m x) :
    BesselBound (lowCut τ R * opT hτ.ne' F (formR (habZeta τ F) r V G Lφ Ld) * highCut τ R)
        (lowPiecesM R τ r V G) ∧
      BesselBound (highCut τ R * opT hτ.ne' F (formR (habZeta τ F) r V G Lφ Ld) * lowCut τ R)
        (lowPiecesM R τ r V G) ∧
      BesselBound (lowCut τ R * (opT hτ.ne' F (formR (habZeta τ F) r V G Lφ Ld) -
        opT0L hτ.ne' F) * lowCut τ R) (lowPiecesM R τ r V G) := by
  have hSφ := symRealise_Lφ hτ hΦ hη hηc hLφ
  have hSd : ∀ m, SymRealise hτ F η (Ld m) (dSym (unitE m)) := fun m =>
    symRealise_Ld hτ hDΦ hη hηc (unitE m) (hLd m)
  set P := frFamily hτ r V G Lφ Ld hSφ hSd hri hVi hGi hηr hηV hηG
  obtain ⟨k1, k2⟩ := P.kerM_le hR (continuous_fourier_of_integrable hri)
    (continuous_qSrcHat V G hVi hGi) (frFamily_kern0)
  rw [coreRHS_neg] at k2
  have hM := coreRHS_eq hτ hR r V G hri hVi hGi
  rw [hM] at k1 k2
  have h := P.besselBound_pieces hR (lowPiecesM_nonneg hR hτ r V G) k1 k2
  rwa [frFamily_form] at h

end LowPieces

end MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
