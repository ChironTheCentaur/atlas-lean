/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12SourceOps3D
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Trace pairings of rank-one integrals (RC1 rung R3b, abstract part)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Section 3. There is no Schatten-class API in Mathlib, so
the trace norm of the response is replaced (agreed interface `r3/TRACE_DECAY_INTERFACE.md`, §1) by
the pairing with contractions against ONE fixed Hilbert basis:

* `trB b X = ∑' i, ⟪b i, X (b i)⟫`, `trNormB b X = ⨆_{‖Z‖ ≤ 1} ‖trB b (Z ∘ X)‖ₑ`;
  on the weight space `Weights = L²(circleMeasure)`: `wBasis`, `trW`, `trNormW`.
* `wIdx` is countable (`countable_wIdx`): `Weights` is separable.

The response operators of RC1 are **rank-one integrals**:
`⟪k, Q g⟫ = ∑ⱼ ∫ cⱼ(x) ⟪k, uⱼ(x)⟫ ⟪vⱼ(x), g⟫ dμ(x)` with `cⱼ ∈ L¹` and `‖uⱼ‖, ‖vⱼ‖ ≤ A`.
For such `Q` and any bounded `Z` (`trace_rankOneInt`):

* the trace series of `Z ∘ Q` is summable (so `trB` is a genuine sum, not the junk value `0`);
* `trB b (Z ∘ Q) = ∑ⱼ ∫ cⱼ(x) ⟪vⱼ(x), Z uⱼ(x)⟫ dμ` (**trace identity**: Parseval in `b` + Fubini);
* `‖trB b (Z ∘ Q)‖ ≤ ‖Z‖ A² ∑ⱼ ∫ |cⱼ|` and `trNormB b Q ≤ A² ∑ⱼ ∫ |cⱼ|`.

Only weak measurability of `uⱼ, vⱼ` is assumed (`x ↦ ⟪y, uⱼ x⟫` a.e.-strongly measurable for
each `y`), which is what plane-wave families supply.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TraceIdentity3D

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.Scattering.W12SourceOps3D

/-! ## Section 1: the trace pairing against a Hilbert basis -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*}

/-- `tr_b X = ∑' i, ⟪b i, X (b i)⟫`. -/
def trB (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] H) : ℂ := ∑' i, ⟪b i, X (b i)⟫_ℂ

/-- The trace-norm stand-in `sup_{‖Z‖ ≤ 1} |tr_b (Z X)|`. -/
def trNormB (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ Z : {Z : H →L[ℂ] H // ‖Z‖ ≤ 1}, ‖trB b (Z.1 ∘L X)‖ₑ

omit [CompleteSpace H] in
/-- **Parseval for squares**: `∑ |⟪b i, y⟫|² = ‖y‖²`. -/
theorem hasSum_norm_inner_sq (b : HilbertBasis ι ℂ H) (y : H) :
    HasSum (fun i => ‖⟪b i, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr y)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] at h
  exact h

omit [CompleteSpace H] in
/-- `∑ |⟪b i, y⟫| |⟪z, b i⟫| ≤ (‖y‖² + ‖z‖²)/2` (AM-GM + Parseval), with summability. -/
theorem summable_norm_inner_mul (b : HilbertBasis ι ℂ H) (y z : H) :
    Summable (fun i => ‖⟪b i, y⟫_ℂ‖ * ‖⟪z, b i⟫_ℂ‖) ∧
      ∑' i, ‖⟪b i, y⟫_ℂ‖ * ‖⟪z, b i⟫_ℂ‖ ≤ (‖y‖ ^ 2 + ‖z‖ ^ 2) / 2 := by
  have hy := hasSum_norm_inner_sq b y
  have hz := hasSum_norm_inner_sq b z
  have hz' : HasSum (fun i => ‖⟪z, b i⟫_ℂ‖ ^ 2) (‖z‖ ^ 2) := by
    simpa only [← inner_conj_symm (b _) z, RCLike.norm_conj] using hz
  have hs : HasSum (fun i => (‖⟪b i, y⟫_ℂ‖ ^ 2 + ‖⟪z, b i⟫_ℂ‖ ^ 2) / 2)
      ((‖y‖ ^ 2 + ‖z‖ ^ 2) / 2) := (hy.add hz').div_const 2
  have hle : ∀ i, ‖⟪b i, y⟫_ℂ‖ * ‖⟪z, b i⟫_ℂ‖ ≤ (‖⟪b i, y⟫_ℂ‖ ^ 2 + ‖⟪z, b i⟫_ℂ‖ ^ 2) / 2 :=
    fun i => by nlinarith [sq_nonneg (‖⟪b i, y⟫_ℂ‖ - ‖⟪z, b i⟫_ℂ‖)]
  have hsum : Summable (fun i => ‖⟪b i, y⟫_ℂ‖ * ‖⟪z, b i⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun i => by positivity) hle hs.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hle hs.summable).trans_eq hs.tsum_eq⟩

/-! ## Section 2: rank-one integrals -/

variable [Countable ι] {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : Type*} [Fintype J]

/-- **Trace identity for rank-one integrals.** If
`⟪k, Q g⟫ = ∑ⱼ ∫ cⱼ ⟪k, uⱼ⟫ ⟪vⱼ, g⟫` with `cⱼ ∈ L¹`, `‖uⱼ‖, ‖vⱼ‖ ≤ A` and `uⱼ, vⱼ` weakly
measurable, then for every bounded `Z` the trace series of `Z ∘ Q` is summable and
`tr_b (Z ∘ Q) = ∑ⱼ ∫ cⱼ ⟪vⱼ, Z uⱼ⟫`. -/
theorem trace_rankOneInt (b : HilbertBasis ι ℂ H) (c : J → X → ℂ) (hc : ∀ j, Integrable (c j) μ)
    (u v : J → X → H) {A : ℝ} (hu : ∀ j x, ‖u j x‖ ≤ A) (hv : ∀ j x, ‖v j x‖ ≤ A)
    (hum : ∀ j y, AEStronglyMeasurable (fun x => ⟪y, u j x⟫_ℂ) μ)
    (hvm : ∀ j y, AEStronglyMeasurable (fun x => ⟪v j x, y⟫_ℂ) μ)
    (Q : H →L[ℂ] H)
    (hQ : ∀ k g, ⟪k, Q g⟫_ℂ = ∑ j, ∫ x, c j x * (⟪k, u j x⟫_ℂ * ⟪v j x, g⟫_ℂ) ∂μ)
    (Z : H →L[ℂ] H) :
    Summable (fun i => ⟪b i, (Z ∘L Q) (b i)⟫_ℂ) ∧
      trB b (Z ∘L Q) = ∑ j, ∫ x, c j x * ⟪v j x, Z (u j x)⟫_ℂ ∂μ := by
  -- the terms
  set f : J → ι → X → ℂ := fun j i x => c j x * (⟪b i, Z (u j x)⟫_ℂ * ⟪v j x, b i⟫_ℂ) with hf
  have hterm : ∀ i, ⟪b i, (Z ∘L Q) (b i)⟫_ℂ = ∑ j, ∫ x, f j i x ∂μ := by
    intro i
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hQ]
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf, ContinuousLinearMap.adjoint_inner_left]
  -- measurability of the terms
  have hfm : ∀ j i, AEStronglyMeasurable (f j i) μ := by
    intro j i
    have h1 : AEStronglyMeasurable (fun x => ⟪b i, Z (u j x)⟫_ℂ) μ := by
      simpa only [ContinuousLinearMap.adjoint_inner_left] using
        hum j (ContinuousLinearMap.adjoint Z (b i))
    exact (hc j).aestronglyMeasurable.mul (h1.mul (hvm j (b i)))
  -- pointwise summability and bound
  have hpt : ∀ j x, Summable (fun i => ‖f j i x‖) ∧
      (∑' i, ‖f j i x‖) ≤ ‖c j x‖ * (((‖Z‖ * A) ^ 2 + A ^ 2) / 2) := by
    intro j x
    obtain ⟨hs, hle⟩ := summable_norm_inner_mul b (Z (u j x)) (v j x)
    have hnorm : ∀ i, ‖f j i x‖ = ‖c j x‖ * (‖⟪b i, Z (u j x)⟫_ℂ‖ * ‖⟪v j x, b i⟫_ℂ‖) :=
      fun i => by simp only [hf, norm_mul]
    simp only [hnorm]
    refine ⟨hs.mul_left _, ?_⟩
    rw [tsum_mul_left]
    have hZu : ‖Z (u j x)‖ ≤ ‖Z‖ * A :=
      (Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu j x) (norm_nonneg _))
    have h1 : ‖Z (u j x)‖ ^ 2 + ‖v j x‖ ^ 2 ≤ (‖Z‖ * A) ^ 2 + A ^ 2 := by
      gcongr
      exact hv j x
    calc ‖c j x‖ * ∑' i, ‖⟪b i, Z (u j x)⟫_ℂ‖ * ‖⟪v j x, b i⟫_ℂ‖
        ≤ ‖c j x‖ * ((‖Z (u j x)‖ ^ 2 + ‖v j x‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ ≤ ‖c j x‖ * (((‖Z‖ * A) ^ 2 + A ^ 2) / 2) := by gcongr
  -- pointwise sum
  have hptsum : ∀ j x, ∑' i, f j i x = c j x * ⟪v j x, Z (u j x)⟫_ℂ := by
    intro j x
    simp only [hf]
    rw [tsum_mul_left]
    congr 1
    rw [← b.tsum_inner_mul_inner (v j x) (Z (u j x))]
    exact tsum_congr fun i => mul_comm _ _
  -- the lintegral bound, giving Fubini
  set K : ℝ := ((‖Z‖ * A) ^ 2 + A ^ 2) / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hlint : ∀ j, ∑' i, ∫⁻ x, ‖f j i x‖ₑ ∂μ ≠ ∞ := by
    intro j
    rw [← lintegral_tsum fun i => (hfm j i).eNorm]
    refine ne_top_of_le_ne_top ((hc j).mul_const (K : ℂ)).hasFiniteIntegral.ne
      (lintegral_mono fun x => ?_)
    obtain ⟨hs, hle⟩ := hpt j x
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) hs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hK0]
    exact ENNReal.ofReal_le_ofReal hle
  -- summability of the integrated terms
  have hsumj : ∀ j, Summable (fun i => ∫ x, f j i x ∂μ) := by
    intro j
    refine Summable.of_norm_bounded (ENNReal.summable_toReal (hlint j)) fun i => ?_
    refine (norm_integral_le_lintegral_norm _).trans_eq ?_
    simp only [ofReal_norm]
  have hsum : Summable (fun i => ⟪b i, (Z ∘L Q) (b i)⟫_ℂ) := by
    simp only [hterm]
    exact summable_sum fun j _ => hsumj j
  refine ⟨hsum, ?_⟩
  rw [trB]
  simp only [hterm]
  rw [Summable.tsum_finsetSum fun j _ => hsumj j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_tsum (hfm j) (hlint j)]
  exact integral_congr_ae (Eventually.of_forall fun x => hptsum j x)

/-- **Norm bound**: `|tr_b (Z ∘ Q)| ≤ ‖Z‖ A² ∑ⱼ ∫ |cⱼ|`. -/
theorem norm_trace_rankOneInt_le (b : HilbertBasis ι ℂ H) (c : J → X → ℂ)
    (hc : ∀ j, Integrable (c j) μ) (u v : J → X → H) {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ j x, ‖u j x‖ ≤ A) (hv : ∀ j x, ‖v j x‖ ≤ A)
    (hum : ∀ j y, AEStronglyMeasurable (fun x => ⟪y, u j x⟫_ℂ) μ)
    (hvm : ∀ j y, AEStronglyMeasurable (fun x => ⟪v j x, y⟫_ℂ) μ)
    (Q : H →L[ℂ] H)
    (hQ : ∀ k g, ⟪k, Q g⟫_ℂ = ∑ j, ∫ x, c j x * (⟪k, u j x⟫_ℂ * ⟪v j x, g⟫_ℂ) ∂μ)
    (Z : H →L[ℂ] H) :
    ‖trB b (Z ∘L Q)‖ ≤ ‖Z‖ * A ^ 2 * ∑ j, ∫ x, ‖c j x‖ ∂μ := by
  rw [(trace_rankOneInt b c hc u v hu hv hum hvm Q hQ Z).2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hc j).norm.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  have h1 : ‖⟪v j x, Z (u j x)⟫_ℂ‖ ≤ ‖Z‖ * A ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have hZu : ‖Z (u j x)‖ ≤ ‖Z‖ * A :=
      (Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu j x) (norm_nonneg _))
    calc ‖v j x‖ * ‖Z (u j x)‖ ≤ A * (‖Z‖ * A) :=
          mul_le_mul (hv j x) hZu (norm_nonneg _) hA
      _ = ‖Z‖ * A ^ 2 := by ring
  calc ‖c j x‖ * ‖⟪v j x, Z (u j x)⟫_ℂ‖ ≤ ‖c j x‖ * (‖Z‖ * A ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

/-- **Trace-norm bound**: `trNorm_b Q ≤ A² ∑ⱼ ∫ |cⱼ|`. -/
theorem trNormB_rankOneInt_le (b : HilbertBasis ι ℂ H) (c : J → X → ℂ)
    (hc : ∀ j, Integrable (c j) μ) (u v : J → X → H) {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ j x, ‖u j x‖ ≤ A) (hv : ∀ j x, ‖v j x‖ ≤ A)
    (hum : ∀ j y, AEStronglyMeasurable (fun x => ⟪y, u j x⟫_ℂ) μ)
    (hvm : ∀ j y, AEStronglyMeasurable (fun x => ⟪v j x, y⟫_ℂ) μ)
    (Q : H →L[ℂ] H)
    (hQ : ∀ k g, ⟪k, Q g⟫_ℂ = ∑ j, ∫ x, c j x * (⟪k, u j x⟫_ℂ * ⟪v j x, g⟫_ℂ) ∂μ) :
    trNormB b Q ≤ ENNReal.ofReal (A ^ 2 * ∑ j, ∫ x, ‖c j x‖ ∂μ) := by
  refine iSup_le fun Z => ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_trace_rankOneInt_le b c hc u v hA hu hv hum hvm Q hQ
    Z.1).trans ?_)
  have h0 : 0 ≤ A ^ 2 * ∑ j, ∫ x, ‖c j x‖ ∂μ :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => integral_nonneg fun x => norm_nonneg _)
  calc ‖Z.1‖ * A ^ 2 * ∑ j, ∫ x, ‖c j x‖ ∂μ = ‖Z.1‖ * (A ^ 2 * ∑ j, ∫ x, ‖c j x‖ ∂μ) := by ring
    _ ≤ 1 * (A ^ 2 * ∑ j, ∫ x, ‖c j x‖ ∂μ) := mul_le_mul_of_nonneg_right Z.2 h0
    _ = _ := one_mul _

omit [CompleteSpace H] [Countable ι] in
/-- A Hilbert basis of a separable space has a countable index (balls of radius `1/2` around
the basis vectors are disjoint, since `‖b i - b j‖ = √2`). -/
theorem countable_of_hilbertBasis [TopologicalSpace.SeparableSpace H] (b : HilbertBasis ι ℂ H) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2))
    (fun i j hij => ?_) (fun i => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self
      (by norm_num)⟩)
  refine Metric.ball_disjoint_ball ?_
  have ho := b.orthonormal
  have h2 : ‖b i - b j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, ho.1 i, ho.1 j, ho.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

end Generic

/-! ## Section 3: the weight space `Weights = L²(circleMeasure)` -/

/-- The index set of the fixed Hilbert basis of `Weights`. -/
def wIdx : Set Weights := (exists_hilbertBasis ℂ Weights).choose

/-- **The fixed Hilbert basis** of `Weights` (interface §1). -/
def wBasis : HilbertBasis wIdx ℂ Weights := (exists_hilbertBasis ℂ Weights).choose_spec.choose

instance : TopologicalSpace.SeparableSpace Weights := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

instance countable_wIdx : Countable wIdx := countable_of_hilbertBasis wBasis

/-- `tr_W X = ∑' i, ⟪wBasis i, X (wBasis i)⟫`. -/
def trW (X : Weights →L[ℂ] Weights) : ℂ := trB wBasis X

/-- `trNorm_W X = sup_{‖Z‖ ≤ 1} |tr_W (Z ∘ X)|` (interface §1). -/
def trNormW (X : Weights →L[ℂ] Weights) : ℝ≥0∞ := trNormB wBasis X

theorem trNormW_eq (X : Weights →L[ℂ] Weights) :
    trNormW X = ⨆ Z : {Z : Weights →L[ℂ] Weights // ‖Z‖ ≤ 1}, ‖trW (Z.1 ∘L X)‖ₑ := rfl

end MathlibExt.Analysis.Scattering.W12TraceIdentity3D
