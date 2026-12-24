/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The operators `𝒜`, `𝒯₀`, `𝒯_j` of the partial-inverse method (RC1 rung 1c, part 1)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, (2.4) (`box4-incident`) and Section 2.4. Conjugating
`-Δ` by `e^{τ a·x}` gives the symbol `d_a(ξ) = |ξ|² - τ² - 2iτ a·ξ` and the operators

  `𝒜 = |d_a(D)|^{-1/2}`, `𝒯₀ = d_a(D)/|d_a(D)|`, `𝒯_j = 𝒯₀ + 𝒜 ℛ_j 𝒜`.

This file builds them on `L²(ℝ³)` from Haberman's Fourier-side completion `Ẋ^{1/2}_ζ`
(`HabXDotSp τ F = L²(|p_ζ(2πξ)| dξ)`, AH93 `HabermanCGOSpaces3D`).

* `daSym_eq_neg_habSym` (frame bridge): with `a = F.e₁`,
  `d_a(ξ) = -p_ζ(ξ + τ e₂)`. So the paper's `d_a` is Haberman's symbol up to sign and the plane
  wave shift `e^{-iτ e₂·x}` (Haberman conjugates by `e^{x·ζ} = e^{τ e₁·x} e^{-iτ e₂·x}`); the
  frequency variable carries Mathlib's `2π` (`freq ξ = 2πξ`).
* `habWDot_pos_ae`: the zero set `Σ_ζ` of the symbol is Lebesgue-null (it lies in the plane
  `e₁·ξ = 0`).
* `weightIso`: for a measurable weight `W > 0` a.e., `f ↦ f · W^{-1/2}` is a linear isometry
  equivalence `L²(dξ) ≃ L²(W dξ)`.
* `opA τ F : L²(ℝ³) ≃ₗᵢ Ẋ^{1/2}_ζ`, `opA = weightIso ∘ 𝓕`: this IS the paper's `𝒜`, read with
  the target identified with its image (`(𝒜 z)^ = ẑ/|d|^{1/2}`, and `‖𝒜 z‖_{Ẋ^{1/2}} = ‖z‖₂`).
  `opA` is unitary: the paper's `Lemmas 3.1-3.2` local bounds are the realisation of
  `Ẋ^{1/2}_ζ` in `H¹_loc` (`HabermanCGORealise3D`), not used in this file.
* `opT0 = 𝒜⁻¹ (-σ) 𝒜` with `σ = p_ζ/|p_ζ|` (`habPhaseDot`; the sign is `d = -p_ζ`): a linear
  isometry equivalence of `L²` (`𝒯₀` is unitary), and `⟪w, 𝒯₀ z⟫ = -⟪𝒜 w, σ 𝒜 z⟫`.
* `opOfForm`: a bounded form `S(w, z)` (conjugate-linear in the test `w`) gives the operator
  with `⟪w, opOfForm S z⟫ = S w z`; `‖opOfForm S‖ ≤ ‖S‖`.
* `opT τ F R = 𝒯₀ + 𝒜⁻¹ ∘ R♯ ∘ 𝒜` for a bounded form `R` on `Ẋ^{1/2}_ζ` (the paper's
  `ℛ_j`, read on the completion), with `⟪w, 𝒯 z⟫ = ⟪𝒜 w, σ 𝒜 z⟫ + R(𝒜 w, 𝒜 z)`
  (`inner_opT`, with the sign of `𝒯₀`) and `‖𝒯 - 𝒯₀‖ ≤ ‖R‖` (`norm_opT_sub_le`).
* `opT_apply_eq_iff`: `𝒯 z = 𝒞 g` iff `ψ = 𝒜 z` solves the weak conjugated equation
  `-⟪v, σ ψ⟫ + R(v, ψ) = ⟪𝒜⁻¹ v, 𝒞 g⟫` for every `v ∈ Ẋ^{1/2}_ζ`. This is the first half of
  the realisation step of Proposition 2.7.
* `coefForm c L₁ L₂ (w, z) = ∫ conj(L₂ w) c (L₁ z)` for an `L^∞` coefficient `c` and bounded
  `L₁, L₂ : X → L²` (`coefForm_eq_integral`, `‖coefForm‖ ≤ ‖c‖‖L₁‖‖L₂‖`), and `formR`: the
  paper's perturbation form (2.5) `ℛ⁺(z, w̄) = ∫ r(∇z + ζz)·(∇w̄ - ζw̄) - G·∇(z w̄) + V z w̄`
  assembled from such forms, for any realisation maps `Lφ = χΦ`, `Ld m = χ ∂_m Φ`.

## Status

PARTIAL (RC1 rung 1c, part 1 of 3). Not yet done (see `HANDOFF.md` of RC1):
* instantiating `formR` with the `HabRealise6` maps (cut-off `χ = 1` on the coefficient
  support) and the sources `𝒞_j^± = 𝒜 ℛ_j^± ℰ_a` (`ℰ_a` on `L²` of the circle `S(a^⊥)`);
* the realisation `w = e^{τa·x}(ℰ_a g - 𝒜 z)` as an `H1Box3` solution (`IsConjSol`);
* the pairing hypothesis `hpair` of `W12CompressionAlgebra.compression_eq`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12PartialInverseOps3D

open MeasureTheory Real FourierTransform
open scoped ENNReal InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the paper's symbol `d_a` and Haberman's `p_ζ` -/

section Symbol

/-- The paper's symbol `d_a(ξ) = |ξ|² - τ² - 2iτ a·ξ` (arXiv:2612.17170, (2.4)). -/
def daSym (τ : ℝ) (a ξ : R3) : ℂ :=
  ((‖ξ‖ ^ 2 - τ ^ 2 : ℝ) : ℂ) - ((2 * τ * inner ℝ a ξ : ℝ) : ℂ) * Complex.I

/-- **Frame bridge.** With `a = F.e₁`, `d_a(ξ) = -p_ζ(ξ + τ e₂)`. -/
theorem daSym_eq_neg_habSym (τ : ℝ) (F : HabFrame) (ξ : R3) :
    daSym τ F.e1 ξ = -habSym τ F (ξ + τ • F.e2) := by
  have h12 : inner ℝ F.e1 F.e2 = 0 := F.inner_e1_e2
  have h22 : inner ℝ F.e2 F.e2 = 1 := by
    rw [real_inner_self_eq_norm_sq, F.norm_e2]; norm_num
  have hn : ‖ξ + τ • F.e2‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * τ * inner ℝ F.e2 ξ + τ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h22,
      real_inner_comm ξ F.e2, RCLike.conj_to_real]
    ring
  unfold daSym habSym
  rw [hn]
  simp only [inner_add_right, inner_smul_right, h12, h22]
  push_cast
  ring

/-- `|d_a(ξ)| = |p_ζ(ξ + τ e₂)|`. -/
theorem norm_daSym (τ : ℝ) (F : HabFrame) (ξ : R3) :
    ‖daSym τ F.e1 ξ‖ = ‖habSym τ F (ξ + τ • F.e2)‖ := by
  rw [daSym_eq_neg_habSym, norm_neg]

/-- On the zero set of `p_ζ` the frequency is orthogonal to `e₁` (`τ ≠ 0`). -/
theorem inner_e1_eq_zero_of_habSym_eq_zero {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame) {k : R3}
    (h : habSym τ F k = 0) : inner ℝ F.e1 k = 0 := by
  have h2 := congrArg Complex.im h
  simp only [habSym, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.I_re, Complex.ofReal_re, Complex.zero_im, mul_one, mul_zero, zero_add,
    add_zero] at h2
  rcases mul_eq_zero.mp h2 with h2 | h2
  · exact absurd h2 (mul_ne_zero two_ne_zero hτ)
  · exact h2

/-- **The zero set `Σ_ζ` is null**: `|p_ζ(2πξ)| > 0` for a.e. `ξ` (`τ ≠ 0`). -/
theorem habWDot_pos_ae {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame) :
    ∀ᵐ ξ ∂(volume : Measure R3), 0 < habWDot τ F ξ := by
  set P : Submodule ℝ R3 := LinearMap.ker (innerₛₗ ℝ F.e1)
  have hP : P ≠ ⊤ := by
    intro h
    have hm : F.e1 ∈ P := h ▸ Submodule.mem_top
    have : inner ℝ F.e1 F.e1 = 0 := hm
    rw [real_inner_self_eq_norm_sq, F.norm_e1] at this
    norm_num at this
  have h0 : (volume : Measure R3) (P : Set R3) = 0 := Measure.addHaar_submodule _ P hP
  rw [ae_iff]
  refine measure_mono_null (fun ξ hξ => ?_) h0
  simp only [Set.mem_ofPred_eq, not_lt] at hξ
  have hz : habSym τ F (freq ξ) = 0 :=
    norm_eq_zero.mp (le_antisymm hξ (norm_nonneg _))
  have h := inner_e1_eq_zero_of_habSym_eq_zero hτ F hz
  change inner ℝ F.e1 ξ = 0
  rw [freq, inner_smul_right] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (by positivity)
  · exact h

end Symbol

/-! ## Section 2: the weighted isometry `L²(dξ) ≃ L²(W dξ)` -/

section Weight

variable {W : R3 → ℝ}

/-- The multiplier `W^{-1/2}`. -/
def wInvSqrt (W : R3 → ℝ) (ξ : R3) : ℂ := ((W ξ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- The multiplier `W^{1/2}`. -/
def wSqrt (W : R3 → ℝ) (ξ : R3) : ℂ := ((W ξ ^ (1 / 2 : ℝ) : ℝ) : ℂ)

theorem measurable_wInvSqrt (hWm : Measurable W) : Measurable (wInvSqrt W) :=
  Complex.measurable_ofReal.comp (hWm.pow_const _)

theorem measurable_wSqrt (hWm : Measurable W) : Measurable (wSqrt W) :=
  Complex.measurable_ofReal.comp (hWm.pow_const _)

theorem lintegral_habWMeasure' (hWm : Measurable W) (g : R3 → ℂ) :
    ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 ∂habWMeasure W = ∫⁻ ξ, ENNReal.ofReal (W ξ) * ‖g ξ‖ₑ ^ 2 := by
  rw [habWMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    hWm.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

theorem enorm_mul_ofReal (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖z * (r : ℂ)‖ₑ = ‖z‖ₑ * ENNReal.ofReal r := by
  rw [← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    ENNReal.ofReal_mul (norm_nonneg _)]

theorem enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- `W · |W^{-1/2}|² = 1` where `W > 0`. -/
theorem ofReal_mul_enorm_wInvSqrt_sq {ξ : R3} (h : 0 < W ξ) :
    ENNReal.ofReal (W ξ) * ‖wInvSqrt W ξ‖ₑ ^ 2 = 1 := by
  have hp : 0 ≤ W ξ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h.le _
  rw [wInvSqrt, enorm_ofReal_of_nonneg hp, ← ENNReal.ofReal_pow hp,
    ← ENNReal.ofReal_mul h.le, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
  norm_num
  rw [Real.rpow_neg_one, mul_inv_cancel₀ h.ne']

/-- `|W^{1/2}|² = W`. -/
theorem enorm_wSqrt_sq {ξ : R3} (h : 0 ≤ W ξ) :
    ‖wSqrt W ξ‖ₑ ^ 2 = ENNReal.ofReal (W ξ) := by
  have hp : 0 ≤ W ξ ^ (1 / 2 : ℝ) := Real.rpow_nonneg h _
  rw [wSqrt, enorm_ofReal_of_nonneg hp, ← ENNReal.ofReal_pow hp,
    ← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

/-- `∫ |f W^{-1/2}|² W dξ = ∫ |f|² dξ` for `W > 0` a.e. -/
theorem lintegral_mul_wInvSqrt (hWm : Measurable W) (hW : ∀ᵐ ξ ∂volume, 0 < W ξ)
    (f : R3 → ℂ) :
    ∫⁻ ξ, ‖f ξ * wInvSqrt W ξ‖ₑ ^ 2 ∂habWMeasure W = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  rw [lintegral_habWMeasure' hWm]
  refine lintegral_congr_ae (hW.mono fun ξ h => ?_)
  have hp : 0 ≤ W ξ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h.le _
  simp only
  rw [wInvSqrt, enorm_mul_ofReal _ hp, mul_pow, mul_comm (‖f ξ‖ₑ ^ 2), ← mul_assoc,
    ← enorm_ofReal_of_nonneg hp, ← wInvSqrt, ofReal_mul_enorm_wInvSqrt_sq h, one_mul]

/-- `∫ |h W^{1/2}|² dξ = ∫ |h|² W dξ` for `W ≥ 0`. -/
theorem lintegral_mul_wSqrt (hWm : Measurable W) (hW : ∀ ξ, 0 ≤ W ξ) (h : R3 → ℂ) :
    ∫⁻ ξ, ‖h ξ * wSqrt W ξ‖ₑ ^ 2 = ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 ∂habWMeasure W := by
  rw [lintegral_habWMeasure' hWm]
  refine lintegral_congr fun ξ => ?_
  have hp : 0 ≤ W ξ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hW ξ) _
  rw [wSqrt, enorm_mul_ofReal _ hp, mul_pow, ← enorm_ofReal_of_nonneg hp, ← wSqrt,
    enorm_wSqrt_sq (hW ξ), mul_comm]

theorem eLpNorm_two_eq_lintegral {μ : Measure R3} {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ ξ, ‖f ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [← ENNReal.rpow_natCast]
  norm_num

theorem habWMeasure_ac (W : R3 → ℝ) : habWMeasure W ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem memLp_mul_wInvSqrt (hWm : Measurable W) (hW : ∀ᵐ ξ ∂volume, 0 < W ξ) (f : L2) :
    MemLp (fun ξ => f ξ * wInvSqrt W ξ) 2 (habWMeasure W) := by
  have hm : AEStronglyMeasurable (fun ξ => f ξ * wInvSqrt W ξ) (habWMeasure W) :=
    ((Lp.aestronglyMeasurable f).mono_ac (habWMeasure_ac W)).mul
    (measurable_wInvSqrt hWm).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_two_eq_lintegral hm, lintegral_mul_wInvSqrt hWm hW,
    ← eLpNorm_two_eq_lintegral (Lp.aestronglyMeasurable f)]
  exact Lp.eLpNorm_lt_top f

/-- `f ↦ f W^{-1/2}` as a linear map `L²(dξ) → L²(W dξ)`. -/
def weightLin (hWm : Measurable W) (hW : ∀ᵐ ξ ∂volume, 0 < W ξ) :
    L2 →ₗ[ℂ] Lp ℂ 2 (habWMeasure W) where
  toFun f := (memLp_mul_wInvSqrt hWm hW f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_mul_wInvSqrt hWm hW (f + g)).coeFn_toLp,
      (habWMeasure_ac W).ae_le (Lp.coeFn_add f g),
      Lp.coeFn_add ((memLp_mul_wInvSqrt hWm hW f).toLp _)
        ((memLp_mul_wInvSqrt hWm hW g).toLp _),
      (memLp_mul_wInvSqrt hWm hW f).coeFn_toLp, (memLp_mul_wInvSqrt hWm hW g).coeFn_toLp]
      with ξ e1 e2 e3 e4 e5
    rw [e1, e3, Pi.add_apply, e4, e5, e2, Pi.add_apply, add_mul]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_mul_wInvSqrt hWm hW (c • f)).coeFn_toLp,
      (habWMeasure_ac W).ae_le (Lp.coeFn_smul c f),
      Lp.coeFn_smul c ((memLp_mul_wInvSqrt hWm hW f).toLp _),
      (memLp_mul_wInvSqrt hWm hW f).coeFn_toLp]
      with ξ e1 e2 e3 e4
    rw [e1, RingHom.id_apply, e3, Pi.smul_apply, e4, e2, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring

theorem coeFn_weightLin (hWm : Measurable W) (hW : ∀ᵐ ξ ∂volume, 0 < W ξ) (f : L2) :
    (weightLin hWm hW f : R3 → ℂ) =ᵐ[habWMeasure W] fun ξ => f ξ * wInvSqrt W ξ :=
  (memLp_mul_wInvSqrt hWm hW f).coeFn_toLp

theorem norm_weightLin (hWm : Measurable W) (hW : ∀ᵐ ξ ∂volume, 0 < W ξ) (f : L2) :
    ‖weightLin hWm hW f‖ = ‖f‖ := by
  change ‖(memLp_mul_wInvSqrt hWm hW f).toLp _‖ = ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def,
    eLpNorm_two_eq_lintegral (memLp_mul_wInvSqrt hWm hW f).aestronglyMeasurable,
    lintegral_mul_wInvSqrt hWm hW, ← eLpNorm_two_eq_lintegral (Lp.aestronglyMeasurable f)]

theorem weightLin_surjective (hWm : Measurable W) (hW : ∀ᵐ ξ ∂volume, 0 < W ξ)
    (hW0 : ∀ ξ, 0 ≤ W ξ) : Function.Surjective (weightLin hWm hW) := by
  intro h
  have hm : MemLp (fun ξ => h ξ * wSqrt W ξ) 2 volume := by
    have hsm : AEStronglyMeasurable (fun ξ => h ξ * wSqrt W ξ) volume :=
      (Lp.stronglyMeasurable h).aestronglyMeasurable.mul
      (measurable_wSqrt hWm).aestronglyMeasurable (μ := volume)
    rw [memLp_iff, eLpNorm_two_eq_lintegral hsm, lintegral_mul_wSqrt hWm hW0,
      ← eLpNorm_two_eq_lintegral (Lp.aestronglyMeasurable h)]
    exact Lp.eLpNorm_lt_top h
  refine ⟨hm.toLp _, ?_⟩
  apply Lp.ext
  filter_upwards [coeFn_weightLin hWm hW (hm.toLp _),
    (habWMeasure_ac W).ae_le hm.coeFn_toLp, (habWMeasure_ac W).ae_le hW] with ξ e1 e2 e3
  rw [e1, e2, mul_assoc, wSqrt, wInvSqrt, ← Complex.ofReal_mul, ← Real.rpow_add e3]
  norm_num

/-- **The weighted isometry** `L²(dξ) ≃ₗᵢ L²(W dξ)`, `f ↦ f W^{-1/2}`. -/
def weightIso (hWm : Measurable W) (hW : ∀ᵐ ξ ∂volume, 0 < W ξ) (hW0 : ∀ ξ, 0 ≤ W ξ) :
    L2 ≃ₗᵢ[ℂ] Lp ℂ 2 (habWMeasure W) :=
  LinearIsometryEquiv.ofSurjective ⟨weightLin hWm hW, norm_weightLin hWm hW⟩
    (weightLin_surjective hWm hW hW0)

theorem coeFn_weightIso (hWm : Measurable W) (hW : ∀ᵐ ξ ∂volume, 0 < W ξ)
    (hW0 : ∀ ξ, 0 ≤ W ξ) (f : L2) :
    (weightIso hWm hW hW0 f : R3 → ℂ) =ᵐ[habWMeasure W] fun ξ => f ξ * wInvSqrt W ξ :=
  coeFn_weightLin hWm hW f

end Weight

/-! ## Section 3: `𝒜`, `𝒯₀` and `𝒯 = 𝒯₀ + 𝒜 ℛ 𝒜` -/

section Ops

variable {τ : ℝ}

/-- **The paper's `𝒜 = |d(D)|^{-1/2}`**, as the unitary `L²(ℝ³) ≃ Ẋ^{1/2}_ζ`,
`z ↦ ẑ · |p_ζ(2πξ)|^{-1/2}` (`τ ≠ 0`). -/
def opA (hτ : τ ≠ 0) (F : HabFrame) : L2 ≃ₗᵢ[ℂ] HabXDotSp τ F :=
  (Lp.fourierTransformₗᵢ R3 ℂ).trans
    (weightIso (continuous_habWDot τ F).measurable (habWDot_pos_ae hτ F)
      (fun _ => norm_nonneg _))

/-- `(𝒜 z)(ξ) = ẑ(ξ) |p_ζ(2πξ)|^{-1/2}`. -/
theorem coeFn_opA (hτ : τ ≠ 0) (F : HabFrame) (z : L2) :
    (opA hτ F z : R3 → ℂ) =ᵐ[habMuDot τ F]
      fun ξ => (𝓕 z : L2) ξ * wInvSqrt (habWDot τ F) ξ :=
  coeFn_weightIso (continuous_habWDot τ F).measurable (habWDot_pos_ae hτ F)
    (fun _ => norm_nonneg _) _

/-- `‖𝒜 z‖_{Ẋ^{1/2}_ζ} = ‖z‖₂`. -/
theorem norm_opA (hτ : τ ≠ 0) (F : HabFrame) (z : L2) : ‖opA hτ F z‖ = ‖z‖ :=
  (opA hτ F).norm_map z

/-- **The paper's `𝒯₀ = d(D)/|d(D)|`**: `𝒜⁻¹ (-σ) 𝒜`, a unitary of `L²(ℝ³)`. The sign is
`d = -p_ζ` (`daSym_eq_neg_habSym`). -/
def opT0 (hτ : τ ≠ 0) (F : HabFrame) : L2 ≃ₗᵢ[ℂ] L2 :=
  (((opA hτ F).trans (habPhaseDot τ F)).trans (LinearIsometryEquiv.neg ℂ)).trans
    (opA hτ F).symm

theorem opA_opT0 (hτ : τ ≠ 0) (F : HabFrame) (z : L2) :
    opA hτ F (opT0 hτ F z) = -habPhaseDot τ F (opA hτ F z) := by
  simp [opT0]

/-- `⟪w, 𝒯₀ z⟫ = -⟪𝒜 w, σ 𝒜 z⟫`. -/
theorem inner_opT0 (hτ : τ ≠ 0) (F : HabFrame) (w z : L2) :
    ⟪w, opT0 hτ F z⟫_ℂ = -⟪opA hτ F w, habPhaseDot τ F (opA hτ F z)⟫_ℂ := by
  rw [← inner_neg_right, ← opA_opT0, LinearIsometryEquiv.inner_map_map]

/-! ### Operators from bounded forms -/

section Form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The operator of a bounded form `S(w, z)`, conjugate-linear in the test `w`:
`⟪w, opOfForm S z⟫ = S w z`. -/
def opOfForm (S : E →L⋆[ℂ] E →L[ℂ] ℂ) : E →L[ℂ] E :=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin S)

theorem inner_opOfForm (S : E →L⋆[ℂ] E →L[ℂ] ℂ) (w z : E) :
    ⟪w, opOfForm S z⟫_ℂ = S w z := by
  rw [opOfForm, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]

theorem norm_opOfForm_le (S : E →L⋆[ℂ] E →L[ℂ] ℂ) : ‖opOfForm S‖ ≤ ‖S‖ := by
  rw [opOfForm, ContinuousLinearMap.adjoint.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w => ?_
  have h : InnerProductSpace.toDual ℂ E (InnerProductSpace.continuousLinearMapOfBilin S w) =
      S w := by
    ext z
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ E), h]
  exact S.le_opNorm w

end Form

/-- The perturbation `𝒜 ℛ 𝒜` of a bounded form `R` on `Ẋ^{1/2}_ζ`, as an operator of `L²`. -/
def opPert (hτ : τ ≠ 0) (F : HabFrame)
    (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) : L2 →L[ℂ] L2 :=
  (opA hτ F).symm.toLinearIsometry.toContinuousLinearMap ∘L opOfForm R ∘L
    (opA hτ F).toLinearIsometry.toContinuousLinearMap

theorem inner_opPert (hτ : τ ≠ 0) (F : HabFrame)
    (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) (w z : L2) :
    ⟪w, opPert hτ F R z⟫_ℂ = R (opA hτ F w) (opA hτ F z) := by
  have : opPert hτ F R z = (opA hτ F).symm (opOfForm R (opA hτ F z)) := rfl
  rw [this, ← LinearIsometryEquiv.inner_map_map (opA hτ F), LinearIsometryEquiv.apply_symm_apply,
    inner_opOfForm]

theorem norm_opPert_le (hτ : τ ≠ 0) (F : HabFrame)
    (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) : ‖opPert hτ F R‖ ≤ ‖R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun z => ?_
  have : opPert hτ F R z = (opA hτ F).symm (opOfForm R (opA hτ F z)) := rfl
  rw [this, LinearIsometryEquiv.norm_map, ← norm_opA hτ F z]
  exact ((opOfForm R).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_opOfForm_le R) (norm_nonneg _))

/-- **The paper's `𝒯_j = 𝒯₀ + 𝒜 ℛ_j 𝒜`** for a bounded form `R` on `Ẋ^{1/2}_ζ`. -/
def opT (hτ : τ ≠ 0) (F : HabFrame)
    (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) : L2 →L[ℂ] L2 :=
  (opT0 hτ F).toLinearIsometry.toContinuousLinearMap + opPert hτ F R

/-- `⟪w, 𝒯 z⟫ = -⟪𝒜 w, σ 𝒜 z⟫ + R(𝒜 w, 𝒜 z)`: the conjugated form, read through `𝒜`. -/
theorem inner_opT (hτ : τ ≠ 0) (F : HabFrame)
    (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) (w z : L2) :
    ⟪w, opT hτ F R z⟫_ℂ =
      -⟪opA hτ F w, habPhaseDot τ F (opA hτ F z)⟫_ℂ + R (opA hτ F w) (opA hτ F z) := by
  rw [opT, add_apply, inner_add_right, inner_opPert]
  congr 1
  exact inner_opT0 hτ F w z

/-- `‖𝒯 - 𝒯₀‖ ≤ ‖R‖`. -/
theorem norm_opT_sub_le (hτ : τ ≠ 0) (F : HabFrame)
    (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) :
    ‖opT hτ F R - (opT0 hτ F).toLinearIsometry.toContinuousLinearMap‖ ≤ ‖R‖ := by
  rw [opT, add_sub_cancel_left]
  exact norm_opPert_le hτ F R

/-- **`𝒯 z = 𝒞 g` is the weak conjugated equation for `ψ = 𝒜 z`.** For every `y ∈ L²`
(a source vector `𝒞 g`), `𝒯 z = y` iff `-⟪v, σ ψ⟫ + R(v, ψ) = ⟪𝒜⁻¹ v, y⟫` for all
`v ∈ Ẋ^{1/2}_ζ` (`-⟪v, σψ⟫ = ∫ d ψ̂ v̄̂`, the `d(D)` part of the conjugated operator). -/
theorem opT_apply_eq_iff (hτ : τ ≠ 0) (F : HabFrame)
    (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) (z y : L2) :
    opT hτ F R z = y ↔ ∀ v : HabXDotSp τ F,
      -⟪v, habPhaseDot τ F (opA hτ F z)⟫_ℂ + R v (opA hτ F z) =
        ⟪(opA hτ F).symm v, y⟫_ℂ := by
  constructor
  · rintro rfl v
    rw [inner_opT, LinearIsometryEquiv.apply_symm_apply]
  · intro h
    refine ext_inner_left ℂ fun w => ?_
    have := h (opA hτ F w)
    rw [LinearIsometryEquiv.symm_apply_apply] at this
    rw [inner_opT, this]

end Ops

/-! ## Section 4: bounded coefficient forms `∫ c (L₁ z) conj(L₂ w)` -/

section CoefForm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- Multiplication by an `L^∞` coefficient, as an operator of `L²` (Hölder `∞, 2, 2`). -/
def mulCoef (c : Lp ℂ ∞ (volume : Measure R3)) : L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 c

theorem coeFn_mulCoef (c : Lp ℂ ∞ (volume : Measure R3)) (f : L2) :
    (mulCoef c f : R3 → ℂ) =ᵐ[volume] fun x => c x * f x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) c f

theorem norm_mulCoef_le (c : Lp ℂ ∞ (volume : Measure R3)) : ‖mulCoef c‖ ≤ ‖c‖ := by
  calc ‖mulCoef c‖ ≤ ‖(ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure R3) ∞ 2 2‖ * ‖c‖ :=
        ContinuousLinearMap.le_opNorm _ c
    _ ≤ 1 * ‖c‖ := by
        gcongr
        exact (ContinuousLinearMap.norm_holderL_le _).trans
          (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
    _ = ‖c‖ := one_mul _

/-- **The coefficient form** `(w, z) ↦ ∫ c (L₁ z) conj(L₂ w)` for `L¹`-type realisations
`L₁, L₂ : X → L²` (in the application: `χ Φ`, `χ ∂_m Φ`, `HabRealise6`). -/
def coefForm (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ L₂ : X →L[ℂ] L2) :
    X →L⋆[ℂ] X →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ X L2 ℂ).flip (mulCoef c ∘L L₁)).comp
    ((innerSL ℂ (E := L2)).comp L₂)

omit [CompleteSpace X] in
theorem coefForm_apply (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ L₂ : X →L[ℂ] L2) (w z : X) :
    coefForm c L₁ L₂ w z = ⟪L₂ w, mulCoef c (L₁ z)⟫_ℂ := rfl

omit [CompleteSpace X] in
/-- `coefForm c L₁ L₂ w z = ∫ conj(L₂ w) · c · L₁ z`. -/
theorem coefForm_eq_integral (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ L₂ : X →L[ℂ] L2)
    (w z : X) :
    coefForm c L₁ L₂ w z = ∫ x, (starRingEnd ℂ) (L₂ w x) * (c x * L₁ z x) := by
  rw [coefForm_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCoef c (L₁ z)] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

omit [CompleteSpace X] in
theorem norm_coefForm_le (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ L₂ : X →L[ℂ] L2) :
    ‖coefForm c L₁ L₂‖ ≤ ‖c‖ * ‖L₁‖ * ‖L₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [coefForm_apply]
  calc ‖⟪L₂ w, mulCoef c (L₁ z)⟫_ℂ‖ ≤ ‖L₂ w‖ * ‖mulCoef c (L₁ z)‖ := norm_inner_le_norm _ _
    _ ≤ (‖L₂‖ * ‖w‖) * (‖c‖ * (‖L₁‖ * ‖z‖)) := by
        gcongr
        · exact L₂.le_opNorm w
        · exact ((mulCoef c).le_opNorm _).trans
            (mul_le_mul (norm_mulCoef_le c) (L₁.le_opNorm z) (norm_nonneg _) (norm_nonneg _))
    _ = ‖c‖ * ‖L₁‖ * ‖L₂‖ * ‖w‖ * ‖z‖ := by ring

/-- **The paper's perturbation form (2.5)**, `ℛ⁺(z, w̄) = ∫ r (∇z + ζz)·(∇w̄ - ζw̄)
- G·∇(z w̄) + V z w̄`, in Haberman's frame `u = e^{-iτe₂·x} φ`, for realisations
`Lφ = χΦ`, `Ld m = χ ∂_m Φ` and complex frequency `ζ` (the paper's `τ a` plus the shift). The
coefficients are `L^∞`: `r = a - 1`, `G`, `V` of Definition 2.2 are only bounded measurable for a
`W^{1,2}` conductivity. -/
def formR (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2) :
    X →L⋆[ℂ] X →L[ℂ] ℂ :=
  (∑ m, coefForm r (Ld m + ζ m • Lφ) (Ld m - (starRingEnd ℂ) (ζ m) • Lφ))
    - (∑ m, (coefForm (G m) (Ld m) Lφ + coefForm (G m) Lφ (Ld m)))
    + coefForm V Lφ Lφ

omit [CompleteSpace X] in
/-- `formR` evaluated termwise. -/
theorem formR_apply (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2)
    (w z : X) :
    formR ζ r V G Lφ Ld w z =
      (∑ m, coefForm r (Ld m + ζ m • Lφ) (Ld m - (starRingEnd ℂ) (ζ m) • Lφ) w z)
        - (∑ m, (coefForm (G m) (Ld m) Lφ w z + coefForm (G m) Lφ (Ld m) w z))
        + coefForm V Lφ Lφ w z := by
  simp [formR]

end CoefForm

end MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
