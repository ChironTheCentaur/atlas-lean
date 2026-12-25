/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12CompressedTrace3D
public import MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
import Mathlib

/-!
# The deletion estimate in trace norm (RC1, PT4e part a)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, (3.2) `eq:step7a-deletion`: for an orthogonal projection
`P` of finite corank,

`‖Q − P Q P‖_{𝔖₁} ≤ C √(rank (I − P)) ‖Q‖_{𝔖₂}`.

In the trace-pairing stand-in (`trNormB b X = sup_{‖Z‖ ≤ 1} |tr_b (Z X)|`):

* `trace_finRank`, `trNormB_finRank_le`: an operator of the form `⟪k, X g⟫ = Σ_{i<n} ⟪k, xᵢ⟫⟪yᵢ, g⟫`
  has summable trace series against every bounded `Z`, `tr_b (Z X) = Σ ⟪yᵢ, Z xᵢ⟫`, and
  `trNormB b X ≤ Σ ‖xᵢ‖ ‖yᵢ‖`.
* `trNormB_sub_compress_le`: `trNormB b (Q − P Q P) ≤ 2 √k √M` whenever `BesselBound Q M` and
  `finrank Kᗮ ≤ k` (`P = K.starProjection`). The constant is `2` rather than the paper's `√2`:
  the two pieces `(I − P) Q` and `P Q (I − P)` are bounded separately.
* `trNormW_sub_compress_compat_le`: the same on `Weights` for `K = compat F₁ F₂ W₁ W₂ C₁⁺ C₂⁻` with
  `RankLe F₁ k₁`, `RankLe F₂ k₂`, at `k = k₁ + k₂`
  (`W12CompressionAlgebra.finrank_compat_orthogonal_le`).

Status: DONE (PT4e part a).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12DeletionTrace3D

open MeasureTheory Filter Topology ContinuousLinearMap Module
open scoped _root_.InnerProductSpace ENNReal NNReal

open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.HSCalculus
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*}

/-! ## Section 1: finite-rank operators -/

/-- **Trace of a finite-rank operator**: `tr_b (Z X) = Σ ⟪yᵢ, Z xᵢ⟫`, as a summable series. -/
theorem trace_finRank (b : HilbertBasis ι ℂ H) {n : ℕ} (x y : Fin n → H) (X : H →L[ℂ] H)
    (hX : ∀ k g, ⟪k, X g⟫_ℂ = ∑ i, ⟪k, x i⟫_ℂ * ⟪y i, g⟫_ℂ) (Z : H →L[ℂ] H) :
    Summable (fun m => ⟪b m, (Z ∘L X) (b m)⟫_ℂ) ∧
      trB b (Z ∘L X) = ∑ i, ⟪y i, Z (x i)⟫_ℂ := by
  have hterm : ∀ m, ⟪b m, (Z ∘L X) (b m)⟫_ℂ =
      ∑ i, ⟪y i, b m⟫_ℂ * ⟪b m, Z (x i)⟫_ℂ := by
    intro m
    rw [comp_apply, ← adjoint_inner_left, hX]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjoint_inner_left, mul_comm]
  have hs : ∀ i, Summable (fun m => ⟪y i, b m⟫_ℂ * ⟪b m, Z (x i)⟫_ℂ) := by
    intro i
    refine Summable.of_norm ?_
    have h := (summable_norm_inner_mul b (Z (x i)) (y i)).1
    refine h.congr fun m => ?_
    rw [norm_mul, mul_comm]
  have hsum : Summable (fun m => ⟪b m, (Z ∘L X) (b m)⟫_ℂ) := by
    simp only [hterm]
    exact summable_sum fun i _ => hs i
  refine ⟨hsum, ?_⟩
  unfold trB
  simp only [hterm]
  rw [Summable.tsum_finsetSum fun i _ => hs i]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact b.tsum_inner_mul_inner (y i) (Z (x i))

/-- A finite-rank operator has summable trace series against every contraction. -/
theorem trSummable_finRank (b : HilbertBasis ι ℂ H) {n : ℕ} (x y : Fin n → H) (X : H →L[ℂ] H)
    (hX : ∀ k g, ⟪k, X g⟫_ℂ = ∑ i, ⟪k, x i⟫_ℂ * ⟪y i, g⟫_ℂ) : TrSummable b X :=
  fun Z _ => (trace_finRank b x y X hX Z).1

/-- **Trace norm of a finite-rank operator**: `trNormB b X ≤ Σ ‖xᵢ‖ ‖yᵢ‖`. -/
theorem trNormB_finRank_le (b : HilbertBasis ι ℂ H) {n : ℕ} (x y : Fin n → H) (X : H →L[ℂ] H)
    (hX : ∀ k g, ⟪k, X g⟫_ℂ = ∑ i, ⟪k, x i⟫_ℂ * ⟪y i, g⟫_ℂ) :
    trNormB b X ≤ ENNReal.ofReal (∑ i, ‖x i‖ * ‖y i‖) := by
  refine iSup_le fun Z => ?_
  obtain ⟨Z, hZ⟩ := Z
  change ‖trB b (Z ∘L X)‖ₑ ≤ _
  rw [(trace_finRank b x y X hX Z).2, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 : ‖Z (x i)‖ ≤ ‖x i‖ :=
    (Z.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hZ (norm_nonneg (x i)))
  calc ‖y i‖ * ‖Z (x i)‖ ≤ ‖y i‖ * ‖x i‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖x i‖ * ‖y i‖ := mul_comm _ _

/-! ## Section 2: the deletion estimate -/

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- `Σ_{i<n} ‖vᵢ‖ ≤ √n √M` for vectors with `Σ ‖vᵢ‖² ≤ M`. -/
theorem sum_norm_le_sqrt {n : ℕ} (v : Fin n → H) {M : ℝ} (hM : ∑ i, ‖v i‖ ^ 2 ≤ M) :
    ∑ i, ‖v i‖ ≤ √n * √M := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => ‖v i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _))

variable (K : Submodule ℂ H) [K.HasOrthogonalProjection] [FiniteDimensional ℂ Kᗮ]

/-- The orthonormal basis of `Kᗮ`, as vectors of `H`. -/
def perpVec (i : Fin (finrank ℂ Kᗮ)) : H := (stdOrthonormalBasis ℂ Kᗮ i : H)

omit [CompleteSpace H] [K.HasOrthogonalProjection] in
theorem orthonormal_perpVec : Orthonormal ℂ (perpVec K) :=
  (stdOrthonormalBasis ℂ Kᗮ).orthonormal.comp_linearIsometry Kᗮ.subtypeₗᵢ

omit [CompleteSpace H] [K.HasOrthogonalProjection] in
theorem norm_perpVec (i : Fin (finrank ℂ Kᗮ)) : ‖perpVec K i‖ = 1 :=
  (orthonormal_perpVec K).1 i

omit [CompleteSpace H] [FiniteDimensional ℂ Kᗮ] in
/-- `‖P v‖ ≤ ‖v‖`. -/
theorem norm_starProjection_apply_le (v : H) : ‖K.starProjection v‖ ≤ ‖v‖ := by
  have h := K.starProjection.le_opNorm v
  have h1 := mul_le_mul_of_nonneg_right K.starProjection_norm_le (norm_nonneg v)
  rw [one_mul] at h1
  exact h.trans h1

omit [CompleteSpace H] in
/-- `(I − P) g = Σ ⟪eᵢ, g⟫ eᵢ`. -/
theorem starProjection_perp_eq_sum (g : H) :
    Kᗮ.starProjection g = ∑ i, ⟪perpVec K i, g⟫_ℂ • perpVec K i := by
  rw [(stdOrthonormalBasis ℂ Kᗮ).starProjection_eq_sum_rankOne]
  simp [perpVec, InnerProductSpace.rankOne_apply]

/-- The left piece `(I − P) Q` in finite-rank form. -/
theorem inner_left_piece (Q : H →L[ℂ] H) (k g : H) :
    ⟪k, (Kᗮ.starProjection ∘L Q) g⟫_ℂ =
      ∑ i, ⟪k, perpVec K i⟫_ℂ * ⟪adjoint Q (perpVec K i), g⟫_ℂ := by
  rw [comp_apply, starProjection_perp_eq_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, adjoint_inner_left, mul_comm]

omit [CompleteSpace H] in
/-- Minus the right piece `P Q (I − P)` in finite-rank form. -/
theorem inner_neg_right_piece (Q : H →L[ℂ] H) (k g : H) :
    ⟪k, (-(K.starProjection ∘L Q ∘L Kᗮ.starProjection)) g⟫_ℂ =
      ∑ i, ⟪k, -(K.starProjection (Q (perpVec K i)))⟫_ℂ * ⟪perpVec K i, g⟫_ℂ := by
  rw [neg_apply, comp_apply, comp_apply, starProjection_perp_eq_sum, map_sum, map_sum,
    inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, inner_smul_right, inner_neg_right, mul_comm, neg_mul]

/-- **The deletion estimate (3.2)**: `trNormB b (Q − P Q P) ≤ 2 √k √M` for `BesselBound Q M` and
`finrank Kᗮ ≤ k`, `P = K.starProjection`. -/
theorem trNormB_sub_compress_le (b : HilbertBasis ι ℂ H) {Q : H →L[ℂ] H} {M : ℝ}
    (hQ : BesselBound Q M) {k : ℕ} (hk : finrank ℂ Kᗮ ≤ k) :
    trNormB b (Q - K.starProjection ∘L Q ∘L K.starProjection) ≤
      ENNReal.ofReal (2 * (√k * √M)) := by
  have hM := besselBound_nonneg hQ
  set n := finrank ℂ Kᗮ
  have hon := orthonormal_perpVec K
  -- Bessel sums over the basis of `Kᗮ`
  have hB₁ : ∑ i, ‖adjoint Q (perpVec K i)‖ ^ 2 ≤ M := besselBound_adjoint hQ n _ hon
  have hB₂ : ∑ i, ‖-(K.starProjection (Q (perpVec K i)))‖ ^ 2 ≤ M := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hQ n _ hon)
    rw [norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_starProjection_apply_le K _) 2
  have hX₁ := trNormB_finRank_le b (perpVec K) (fun i => adjoint Q (perpVec K i)) _
    (inner_left_piece K Q)
  have hX₂ := trNormB_finRank_le b (fun i => -(K.starProjection (Q (perpVec K i)))) (perpVec K) _
    (inner_neg_right_piece K Q)
  have hs₁ := trSummable_finRank b (perpVec K) (fun i => adjoint Q (perpVec K i)) _
    (inner_left_piece K Q)
  have hs₂ := trSummable_finRank b (fun i => -(K.starProjection (Q (perpVec K i)))) (perpVec K) _
    (inner_neg_right_piece K Q)
  have e : Q - K.starProjection ∘L Q ∘L K.starProjection =
      Kᗮ.starProjection ∘L Q - -(K.starProjection ∘L Q ∘L Kᗮ.starProjection) := by
    rw [sub_compress_eq, sub_neg_eq_add]
  rw [e]
  refine (trNormB_sub_le b hs₁ hs₂).trans ?_
  have hn : √(n : ℝ) ≤ √(k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have h₁ : ∑ i, ‖perpVec K i‖ * ‖adjoint Q (perpVec K i)‖ ≤ √k * √M := by
    simp only [norm_perpVec, one_mul]
    exact (sum_norm_le_sqrt _ hB₁).trans (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))
  have h₂ : ∑ i, ‖-(K.starProjection (Q (perpVec K i)))‖ * ‖perpVec K i‖ ≤ √k * √M := by
    simp only [norm_perpVec, mul_one]
    exact (sum_norm_le_sqrt _ hB₂).trans (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))
  calc trNormB b (Kᗮ.starProjection ∘L Q) + trNormB b (-(K.starProjection ∘L Q ∘L
        Kᗮ.starProjection))
      ≤ ENNReal.ofReal (√k * √M) + ENNReal.ofReal (√k * √M) :=
        add_le_add (hX₁.trans (ENNReal.ofReal_le_ofReal h₁))
          (hX₂.trans (ENNReal.ofReal_le_ofReal h₂))
    _ = ENNReal.ofReal (2 * (√k * √M)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

end Generic

/-! ## Section 3: on `Weights`, for the compatible subspace -/

section Weights

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- **PT4e (a) on `Weights`**: with `P = (compat F₁ F₂ W₁ W₂ C₁⁺ C₂⁻).starProjection`,
`RankLe F₁ k₁` and `RankLe F₂ k₂`,
`trNorm_W (Q − P Q P) ≤ 2 √(k₁ + k₂) √M` for `BesselBound Q M`. -/
theorem trNormW_sub_compress_compat_le {F₁ F₂ W₁ W₂ : L →L[ℂ] L} {C₁p C₂m : Weights →L[ℂ] L}
    {k₁ k₂ : ℕ} (hF₁ : RankLe F₁ k₁) (hF₂ : RankLe F₂ k₂) {Q : Weights →L[ℂ] Weights} {M : ℝ}
    (hQ : BesselBound Q M) :
    trNormW (Q - (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) ≤
      ENNReal.ofReal (2 * (√((k₁ + k₂ : ℕ) : ℝ) * √M)) := by
  obtain ⟨hfd₁, hr₁⟩ := hF₁.finrank_range
  obtain ⟨hfd₂, hr₂⟩ := hF₂.finrank_range
  obtain ⟨hfd, hk⟩ := finrank_compat_orthogonal_le F₁ F₂ W₁ W₂ C₁p C₂m
  exact trNormB_sub_compress_le (compat F₁ F₂ W₁ W₂ C₁p C₂m) wBasis hQ
    (hk.trans (add_le_add hr₁ hr₂))

end Weights

end MathlibExt.Analysis.Scattering.W12DeletionTrace3D
