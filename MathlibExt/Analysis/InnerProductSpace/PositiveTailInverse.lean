/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.InnerProductSpace.HSRankBound
public import MathlibExt.Analysis.InnerProductSpace.TailNormalizer
import Mathlib

/-!
# The positive tail and the inverse (RC1 positive tail, piece PT2b)

Abstract form of (3.11)-(3.12) of arXiv 2612.17170v3, §3 ("The positive tail and the inverse").
Let `T = T_g + U U*` on a complex Hilbert space `X`, with `U : Y →L[ℂ] X`, and let `S` be invertible
with `‖S‖, ‖S⁻¹‖ ≤ C`. Suppose

* `T_g - S = N₁ + F₁` with `‖N₁‖ ≤ ε₁` and `F₁` of rank `≤ k₁`;
* `L + H = 1`, `‖U* H‖ ≤ ε₂`, and `P` of rank `≤ m` with `‖U* L (1 - P)‖ ≤ δ`
  (supplied by `exists_proj_small_of_besselBound` from the Hilbert–Schmidt bound on `U* L`);
* `C (ε₁ + (C+1)(2ε₃ + ε₃²)) ≤ 1/2`, `ε₃ = δ + ε₂`.

Then `exists_tail_inverse` gives `𝓕` of rank `≤ k₁ + 4m` and a two-sided inverse `W` of `T - 𝓕` with
`‖W‖, ‖W U‖, ‖U* W‖, ‖U* W U‖ ≤ 2C`. Route: the paper's `D_* = (1 + UU*)^{-1/2}` (`TailNormalizer`),
`W = D (D T D - F)⁻¹ D`, `𝓕 = D⁻¹ F D⁻¹`; the split of `1 - D` into finite rank plus small uses
`‖(1 - D) y‖ ≤ ‖U* y‖` instead of a spectral projection.

`RankLe F k`: the range of `F` lies in a subspace of dimension `≤ k` (`RankLe.finrank_range` gives
the `finrank (range F) ≤ k` form used by `W12CompressionAlgebra`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

open ContinuousLinearMap Module
open scoped _root_.InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.TailNormalizer
open MathlibExt.Analysis.InnerProductSpace.HSRankBound

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- `F` has range inside a subspace of dimension at most `k`. -/
def RankLe (F : X →L[ℂ] X) (k : ℕ) : Prop :=
  ∃ V : Submodule ℂ X, FiniteDimensional ℂ V ∧ finrank ℂ V ≤ k ∧ ∀ x, F x ∈ V

omit [CompleteSpace X] in
theorem RankLe.mono {F : X →L[ℂ] X} {k k' : ℕ} (h : RankLe F k) (hk : k ≤ k') : RankLe F k' :=
  let ⟨V, hV, hd, hr⟩ := h; ⟨V, hV, hd.trans hk, hr⟩

omit [CompleteSpace X] in
theorem RankLe.add {F₁ F₂ : X →L[ℂ] X} {k₁ k₂ : ℕ} (h₁ : RankLe F₁ k₁) (h₂ : RankLe F₂ k₂) :
    RankLe (F₁ + F₂) (k₁ + k₂) := by
  obtain ⟨V₁, hV₁, hd₁, hr₁⟩ := h₁
  obtain ⟨V₂, hV₂, hd₂, hr₂⟩ := h₂
  refine ⟨V₁ ⊔ V₂, inferInstance,
    (Submodule.finrank_add_le_finrank_add_finrank V₁ V₂).trans (add_le_add hd₁ hd₂), fun x => ?_⟩
  exact Submodule.add_mem_sup (hr₁ x) (hr₂ x)

omit [CompleteSpace X] in
theorem RankLe.neg {F : X →L[ℂ] X} {k : ℕ} (h : RankLe F k) : RankLe (-F) k :=
  let ⟨V, hV, hd, hr⟩ := h; ⟨V, hV, hd, fun x => by simpa using V.neg_mem (hr x)⟩

omit [CompleteSpace X] in
theorem RankLe.mul_left {F : X →L[ℂ] X} {k : ℕ} (A : X →L[ℂ] X) (h : RankLe F k) :
    RankLe (A * F) k := by
  obtain ⟨V, hV, hd, hr⟩ := h
  exact ⟨V.map (A : X →ₗ[ℂ] X), inferInstance, (Submodule.finrank_map_le _ _).trans hd,
    fun x => Submodule.mem_map_of_mem (hr x)⟩

omit [CompleteSpace X] in
theorem RankLe.mul_right {F : X →L[ℂ] X} {k : ℕ} (A : X →L[ℂ] X) (h : RankLe F k) :
    RankLe (F * A) k :=
  let ⟨V, hV, hd, hr⟩ := h; ⟨V, hV, hd, fun x => hr (A x)⟩

omit [CompleteSpace X] in
/-- The range of a `RankLe F k` operator is finite-dimensional of dimension `≤ k`. -/
theorem RankLe.finrank_range {F : X →L[ℂ] X} {k : ℕ} (h : RankLe F k) :
    FiniteDimensional ℂ (LinearMap.range (F : X →ₗ[ℂ] X)) ∧
      finrank ℂ (LinearMap.range (F : X →ₗ[ℂ] X)) ≤ k := by
  obtain ⟨V, hV, hd, hr⟩ := h
  have hle : LinearMap.range (F : X →ₗ[ℂ] X) ≤ V := by rintro _ ⟨x, rfl⟩; exact hr x
  exact ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans hd⟩

omit [CompleteSpace X] in
theorem rankLe_starProjection (E : Submodule ℂ X) [FiniteDimensional ℂ E] :
    RankLe E.starProjection (finrank ℂ E) :=
  ⟨E, inferInstance, le_rfl, fun x => E.starProjection_apply_mem x⟩

/-- **Neumann series.** If `S Sᵢ = 1 = Sᵢ S`, `‖Sᵢ‖ ≤ C` and `C ‖N‖ ≤ 1/2`, then `S + N` has a
two-sided inverse of norm at most `2C`. -/
theorem exists_inverse_add_small {S Si N : X →L[ℂ] X} {C : ℝ} (hS : S * Si = 1) (hS' : Si * S = 1)
    (hSi : ‖Si‖ ≤ C) (hN : C * ‖N‖ ≤ 1 / 2) :
    ∃ Z : X →L[ℂ] X, (S + N) * Z = 1 ∧ Z * (S + N) = 1 ∧ ‖Z‖ ≤ 2 * C := by
  set x : X →L[ℂ] X := -(Si * N)
  have hx : ‖x‖ ≤ 1 / 2 := by
    rw [norm_neg]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hSi (norm_nonneg _)).trans hN)
  have hx1 : ‖x‖ < 1 := by linarith
  set g := ∑' n : ℕ, x ^ n
  have hg : ‖g‖ ≤ 2 := by
    have h := tsum_geometric_le_of_norm_lt_one x hx1
    have h1 : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := norm_id_le
    have h2 : (1 - ‖x‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hgl : g * (1 - x) = 1 := geom_series_mul_neg x hx1
  have hgr : (1 - x) * g = 1 := mul_neg_geom_series x hx1
  have hfac : S + N = S * (1 - x) := by
    simp only [x, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hS, one_mul]
  have hC : 0 ≤ C := (norm_nonneg _).trans hSi
  refine ⟨g * Si, ?_, ?_, ?_⟩
  · rw [hfac, mul_assoc, ← mul_assoc (1 - x), hgr, one_mul, hS]
  · rw [hfac, mul_assoc, ← mul_assoc Si, hS', one_mul, hgl]
  · calc ‖g * Si‖ ≤ ‖g‖ * ‖Si‖ := norm_mul_le _ _
      _ ≤ 2 * C := mul_le_mul hg hSi (norm_nonneg _) (by norm_num)

omit [CompleteSpace X] in
theorem RankLe.sub {F₁ F₂ : X →L[ℂ] X} {k₁ k₂ : ℕ} (h₁ : RankLe F₁ k₁) (h₂ : RankLe F₂ k₂) :
    RankLe (F₁ - F₂) (k₁ + k₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- From a Bessel bound on `A` (e.g. `A = U* L`) and `δ > 0`: a finite-dimensional `E` with
`δ · dim E ≤ M` and `‖A (1 - P_E)‖ ≤ √δ`. -/
theorem exists_proj_small_of_besselBound {A : X →L[ℂ] Y} {M : ℝ} (hA : BesselBound A M)
    (hc : IsCompactOperator A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Submodule ℂ X, ∃ _ : FiniteDimensional ℂ E, δ * finrank ℂ E ≤ M ∧
      ‖A ∘L (1 - E.starProjection)‖ ≤ Real.sqrt δ := by
  obtain ⟨E, hE, hdim, -, -, -, hnorm⟩ := exists_spectral_split hA hc hδ
  refine ⟨E, hE, hdim, ?_⟩
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  set z := (1 - E.starProjection) x
  have hzeq : z = Eᗮ.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val]; simp [z]
  have hz : z ∈ Eᗮ := hzeq ▸ Eᗮ.starProjection_apply_mem x
  have hPz : E.starProjection z = 0 := (Submodule.starProjection_apply_eq_zero_iff (K := E)).mpr hz
  have hzx : ‖z‖ ≤ ‖x‖ := hzeq ▸ Eᗮ.norm_starProjection_apply_le x
  set T := adjoint A ∘L A
  have hTz : T z = (T - E.starProjection ∘L T ∘L E.starProjection) z := by
    simp [hPz]
  have h1 : ‖A z‖ ^ 2 ≤ δ * ‖z‖ ^ 2 := by
    rw [← re_inner_adjoint_comp_self A z]
    calc RCLike.re ⟪z, T z⟫_ℂ ≤ ‖⟪z, T z⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖z‖ * ‖T z‖ := norm_inner_le_norm _ _
      _ ≤ ‖z‖ * (δ * ‖z‖) := by
          rw [hTz]
          exact mul_le_mul_of_nonneg_left
            ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
            (norm_nonneg _)
      _ = δ * ‖z‖ ^ 2 := by ring
  have h2 : ‖A z‖ ≤ Real.sqrt δ * ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (A z)), ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul hδ.le]
    exact Real.sqrt_le_sqrt h1
  exact h2.trans (mul_le_mul_of_nonneg_left hzx (Real.sqrt_nonneg _))

omit [CompleteSpace X] in
/-- The ring identity behind the normalized tail: with `D = 1 - (G_F + G_N)` and
`D Q D = 1 - D²`, `D (S + N₁ + F₁ + Q) D - S` splits into the small and the finite-rank part. -/
theorem tail_ring_identity {R : Type*} [Ring R] (D GF GN S N₁ F₁ Q : R)
    (hD : D = 1 - (GF + GN)) (hQ : D * Q * D = 1 - D * D) :
    D * (S + N₁ + F₁ + Q) * D =
      S + (D * N₁ * D - GN * (S - 1) - (S - 1) * GN + GN * (S - 1) * GN) +
        (D * F₁ * D - GF * (S - 1) - (S - 1) * GF + GF * (S - 1) * (GF + GN) +
          GN * (S - 1) * GF) := by
  have h1 : D * (S + N₁ + F₁ + Q) * D = D * (S + N₁ + F₁) * D + D * Q * D := by noncomm_ring
  rw [h1, hQ]
  subst hD
  noncomm_ring

/-- `‖(1 - D) A‖ ≤ c` when `‖U* A‖ ≤ c`. -/
theorem norm_one_sub_tailNorm_mul_le (U : Y →L[ℂ] X) (A : X →L[ℂ] X) {c : ℝ}
    (hA : ‖adjoint U ∘L A‖ ≤ c) : ‖(1 - tailNorm U) * A‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hA
  refine opNorm_le_bound _ hc fun x => ?_
  calc ‖((1 - tailNorm U) * A) x‖ = ‖(1 - tailNorm U) (A x)‖ := rfl
    _ ≤ ‖adjoint U (A x)‖ := norm_one_sub_tailNorm_apply_le U (A x)
    _ = ‖(adjoint U ∘L A) x‖ := rfl
    _ ≤ c * ‖x‖ := (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- **Abstract positive tail ((3.11)-(3.12) of arXiv 2612.17170v3).** A finite-rank correction
`𝓕` (rank `≤ k₁ + 4m`) makes `T_g + U U* - 𝓕` invertible with inverse `W`, and
`‖W‖, ‖W U‖, ‖U* W‖, ‖U* W U‖ ≤ 2C`. -/
theorem exists_tail_inverse {Tg S Si N₁ F₁ L H P : X →L[ℂ] X} (U : Y →L[ℂ] X)
    {C ε₁ ε₂ δ : ℝ} {k₁ m : ℕ}
    (hS : S * Si = 1) (hS' : Si * S = 1) (hSn : ‖S‖ ≤ C) (hSi : ‖Si‖ ≤ C)
    (hTg : Tg - S = N₁ + F₁) (hN₁ : ‖N₁‖ ≤ ε₁) (hF₁ : RankLe F₁ k₁)
    (hLH : L + H = 1) (hH : ‖adjoint U ∘L H‖ ≤ ε₂)
    (hP : RankLe P m) (hLP : ‖adjoint U ∘L (L * (1 - P))‖ ≤ δ)
    (hsmall : C * (ε₁ + (C + 1) * (2 * (δ + ε₂) + (δ + ε₂) ^ 2)) ≤ 1 / 2) :
    ∃ 𝓕 W : X →L[ℂ] X, RankLe 𝓕 (k₁ + 4 * m) ∧
      (Tg + U ∘L adjoint U - 𝓕) * W = 1 ∧ W * (Tg + U ∘L adjoint U - 𝓕) = 1 ∧
      ‖W‖ ≤ 2 * C ∧ ‖W ∘L U‖ ≤ 2 * C ∧ ‖adjoint U ∘L W‖ ≤ 2 * C ∧
      ‖adjoint U ∘L W ∘L U‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hSi
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hLP
  have hε₂ : 0 ≤ ε₂ := (norm_nonneg _).trans hH
  have hε₁ : 0 ≤ ε₁ := (norm_nonneg _).trans hN₁
  have hD1 := norm_tailNorm_le U
  have hDU := norm_tailNorm_comp_le U
  have hUD := norm_adjoint_comp_tailNorm_le U
  have hDDi := tailNorm_mul_tailNormInv U
  have hDiD := tailNormInv_mul_tailNorm U
  have hDsq := tailNorm_mul_tailSq_mul U
  have hGN : ‖(1 - tailNorm U) * (L * (1 - P)) + (1 - tailNorm U) * H‖ ≤ δ + ε₂ :=
    (norm_add_le _ _).trans (add_le_add (norm_one_sub_tailNorm_mul_le U _ hLP)
      (norm_one_sub_tailNorm_mul_le U _ hH))
  have hGF : RankLe ((1 - tailNorm U) * L * P) m := hP.mul_left _
  have hsplit : 1 - tailNorm U =
      (1 - tailNorm U) * L * P + ((1 - tailNorm U) * (L * (1 - P)) + (1 - tailNorm U) * H) := by
    have : (1 - tailNorm U) * L * P + ((1 - tailNorm U) * (L * (1 - P)) + (1 - tailNorm U) * H) =
        (1 - tailNorm U) * (L + H) := by noncomm_ring
    rw [this, hLH, mul_one]
  generalize hGFg : (1 - tailNorm U) * L * P = GF at hGF hsplit
  generalize hGNg : (1 - tailNorm U) * (L * (1 - P)) + (1 - tailNorm U) * H = GN at hGN hsplit
  generalize hDg : tailNorm U = D at hD1 hDU hUD hDDi hDiD hDsq hsplit
  generalize hDig : tailNormInv U = Di at hDDi hDiD
  have hD : D = 1 - (GF + GN) := by rw [← hsplit]; abel
  have hS1 : ‖S - 1‖ ≤ C + 1 := (norm_sub_le _ _).trans (add_le_add hSn norm_id_le)
  have hTgS : Tg = S + N₁ + F₁ := by rw [add_assoc, ← hTg]; abel
  set N : X →L[ℂ] X := D * N₁ * D - GN * (S - 1) - (S - 1) * GN + GN * (S - 1) * GN with hNdef
  set F : X →L[ℂ] X := D * F₁ * D - GF * (S - 1) - (S - 1) * GF + GF * (S - 1) * (GF + GN) +
    GN * (S - 1) * GF with hFdef
  have hkey : D * (Tg + U ∘L adjoint U) * D = S + N + F := by
    rw [hTgS]
    exact tail_ring_identity D GF GN S N₁ F₁ (U ∘L adjoint U) hD hDsq
  have hF : RankLe F (k₁ + 4 * m) := by
    have := ((((hF₁.mul_left D).mul_right D).sub (hGF.mul_right (S - 1))).sub
      (hGF.mul_left (S - 1))).add ((hGF.mul_right (S - 1)).mul_right (GF + GN)) |>.add
      (hGF.mul_left (GN * (S - 1)))
    exact this.mono (by omega)
  set ε₃ := δ + ε₂
  have hε₃ : 0 ≤ ε₃ := add_nonneg hδ hε₂
  have hN : ‖N‖ ≤ ε₁ + (C + 1) * (2 * ε₃ + ε₃ ^ 2) := by
    have hDN : ‖D * N₁ * D‖ ≤ ε₁ :=
      (norm_mul_le _ _).trans <| (mul_le_mul (norm_mul_le _ _) hD1 (norm_nonneg _)
        (by positivity)).trans <| by nlinarith [norm_nonneg D, norm_nonneg N₁]
    have hC1 : 0 ≤ C + 1 := by linarith
    have ha : ‖GN * (S - 1)‖ ≤ ε₃ * (C + 1) :=
      (norm_mul_le _ _).trans (mul_le_mul hGN hS1 (norm_nonneg _) hε₃)
    have hb : ‖(S - 1) * GN‖ ≤ (C + 1) * ε₃ :=
      (norm_mul_le _ _).trans (mul_le_mul hS1 hGN (norm_nonneg _) hC1)
    have hc : ‖GN * (S - 1) * GN‖ ≤ ε₃ * (C + 1) * ε₃ :=
      (norm_mul_le _ _).trans (mul_le_mul ha hGN (norm_nonneg _) (by positivity))
    calc ‖N‖ ≤ ‖D * N₁ * D‖ + ‖GN * (S - 1)‖ + ‖(S - 1) * GN‖ + ‖GN * (S - 1) * GN‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ ε₁ + ε₃ * (C + 1) + (C + 1) * ε₃ + ε₃ * (C + 1) * ε₃ := by gcongr
      _ = ε₁ + (C + 1) * (2 * ε₃ + ε₃ ^ 2) := by ring
  have hCN : C * ‖N‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hN hC).trans hsmall
  obtain ⟨Z, hZr, hZl, hZn⟩ := exists_inverse_add_small hS hS' hSi hCN
  have hT : Tg + U ∘L adjoint U - Di * F * Di = Di * (S + N) * Di := by
    have h1 : Di * (D * (Tg + U ∘L adjoint U) * D) * Di = Tg + U ∘L adjoint U := by
      calc Di * (D * (Tg + U ∘L adjoint U) * D) * Di
          = (Di * D) * (Tg + U ∘L adjoint U) * (D * Di) := by noncomm_ring
        _ = _ := by rw [hDiD, hDDi, one_mul, mul_one]
    rw [← h1, hkey]; noncomm_ring
  have h2C : 0 ≤ 2 * C := by positivity
  refine ⟨Di * F * Di, D * Z * D, (hF.mul_left Di).mul_right Di, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    calc Di * (S + N) * Di * (D * Z * D) = Di * ((S + N) * (Di * D) * Z) * D := by noncomm_ring
      _ = 1 := by rw [hDiD, mul_one, hZr, mul_one, hDiD]
  · rw [hT]
    calc D * Z * D * (Di * (S + N) * Di) = D * (Z * (D * Di) * (S + N)) * Di := by noncomm_ring
      _ = 1 := by rw [hDDi, mul_one, hZl, mul_one, hDDi]
  · calc ‖D * Z * D‖ ≤ ‖D‖ * ‖Z‖ * ‖D‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (2 * C) * 1 := by gcongr
      _ = 2 * C := by ring
  · have : (D * Z * D) ∘L U = (D * Z) ∘L (D ∘L U) := rfl
    rw [this]
    calc ‖(D * Z) ∘L (D ∘L U)‖ ≤ ‖D * Z‖ * ‖D ∘L U‖ := opNorm_comp_le _ _
      _ ≤ (1 * (2 * C)) * 1 := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul hD1 hZn (norm_nonneg _) zero_le_one)
      _ = 2 * C := by ring
  · have : adjoint U ∘L (D * Z * D) = (adjoint U ∘L D) ∘L (Z * D) := rfl
    rw [this]
    calc ‖(adjoint U ∘L D) ∘L (Z * D)‖ ≤ ‖adjoint U ∘L D‖ * ‖Z * D‖ := opNorm_comp_le _ _
      _ ≤ 1 * ((2 * C) * 1) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul hZn hD1 (norm_nonneg _) h2C)
      _ = 2 * C := by ring
  · have : adjoint U ∘L (D * Z * D) ∘L U = (adjoint U ∘L D) ∘L Z ∘L (D ∘L U) := rfl
    rw [this]
    calc ‖(adjoint U ∘L D) ∘L Z ∘L (D ∘L U)‖ ≤ ‖adjoint U ∘L D‖ * (‖Z‖ * ‖D ∘L U‖) :=
          (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
            (norm_nonneg _))
      _ ≤ 1 * ((2 * C) * 1) := by gcongr
      _ = 2 * C := by ring

end MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
