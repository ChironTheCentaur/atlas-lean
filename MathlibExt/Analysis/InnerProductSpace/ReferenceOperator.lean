/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
public import MathlibExt.Analysis.InnerProductSpace.HSCompact
import Mathlib

/-!
# The reference operator `S = L T₀ L + H T_g H` (RC1 positive tail, piece PT3b, abstract part)

Abstract form of the proof of `lem:moving-inverse` in arXiv 2612.17170v3 (§2.5): on a complex
Hilbert space `X`, let `L` be an orthogonal projection (`L * L = L`, `L† = L`), `H = 1 - L`,
`T₀` unitary and commuting with `L` (both are Fourier multipliers in the application), and `T_g`
coercive on the range of `H`:

  `c ‖H x‖² ≤ Re ⟪H x, T_g (H x)⟫`.

* `exists_inverse_of_coercive` (complex Lax–Milgram on the whole space): `c ‖x‖² ≤ Re ⟪x, B x⟫`
  with `c > 0` gives a two-sided inverse with `‖B⁻¹‖ ≤ c⁻¹`.
* `exists_reference_inverse`: `S = L T₀ L + H T_g H` has a two-sided inverse `Si` with
  `‖Si‖ ≤ max 1 c⁻¹`, and `‖S‖ ≤ 1 + ‖T_g‖`. Route: `S = (L T₀ L + H) (L + H T_g H)`; the first
  factor is a unitary (inverse `L T₀† L + H`), the second is coercive on all of `X`
  (`Re ⟪x, (L + H T_g H) x⟫ ≥ ‖L x‖² + c ‖H x‖²`), so no subspace operator is ever formed.
* `tg_sub_reference`: `T_g - S = L T_g H + H T_g L + L (T_g - T₀) L` (pure algebra).
* `exists_small_add_rankLe`: an operator with a Bessel (Hilbert–Schmidt) bound `M` is, for each
  `δ > 0`, the sum of an operator of norm `≤ √δ` and one of rank `≤ k` with `δ k ≤ M`
  (PT1 `exists_proj_small_of_besselBound` + PT3a `isCompactOperator_of_besselBound`).
* `exists_reference_split`: the three pieces of `T_g - S` with Bessel bounds `M₁, M₂, M₃` give
  `T_g - S = N₁ + F₁`, `‖N₁‖ ≤ 3 √δ`, `RankLe F₁ k`, `δ k ≤ M₁ + M₂ + M₃`: exactly the hypotheses
  `hTg`, `hN₁`, `hF₁` of `PositiveTailInverse.exists_tail_inverse`, with `S`, `Si` for `hS`, `hS'`,
  `hSn`, `hSi`.

## Status

PARTIAL (piece PT3b, abstract part). Not in this file: the concrete facts for `L = lowCut`,
`T₀ = opT0`, `T_g = opT` with the `W^{1,2}` form: commutation of `lowCut` with `opT0`,
high-frequency coercivity of `opT`, and the Bessel bounds of the three pieces.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.InnerProductSpace.ReferenceOperator

open ContinuousLinearMap Module RCLike
open scoped _root_.InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-! ## Complex Lax–Milgram on the whole space -/

omit [CompleteSpace X] in
/-- A coercive bounded operator (`c ‖x‖² ≤ Re ⟪x, B x⟫`) is bounded below by `c`. -/
theorem norm_le_of_coercive {B : X →L[ℂ] X} {c : ℝ}
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ re ⟪x, B x⟫_ℂ) (x : X) : c * ‖x‖ ≤ ‖B x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have h1 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖B x‖ := (h x).trans (re_inner_le_norm x (B x))
    have h2 : (c * ‖x‖) * ‖x‖ ≤ ‖B x‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_right h2 hpos

/-- **Complex Lax–Milgram on `X`.** A coercive bounded operator has a two-sided inverse of norm
at most `c⁻¹`. -/
theorem exists_inverse_of_coercive {B : X →L[ℂ] X} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ re ⟪x, B x⟫_ℂ) :
    ∃ Bi : X →L[ℂ] X, B * Bi = 1 ∧ Bi * B = 1 ∧ ‖Bi‖ ≤ c⁻¹ := by
  have hbelow := norm_le_of_coercive h
  have hanti : AntilipschitzWith (c⁻¹).toNNReal B := by
    refine ContinuousLinearMap.antilipschitz_of_bound B fun x => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hbelow x
  have hinj : Function.Injective B := hanti.injective
  set Rg := LinearMap.range (B : X →ₗ[ℂ] X) with hRg
  have hclosed : IsClosed (Rg : Set X) := by
    convert hanti.isClosed_range B.uniformContinuous using 1
    ext y; simp [hRg]
  have hsurj : Function.Surjective B := by
    have : CompleteSpace Rg := hclosed.completeSpace_coe
    have hbot : Rgᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h0 : ⟪w, B w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hw (B w) (LinearMap.mem_range_self _ w)
      have h1 : re ⟪w, B w⟫_ℂ = 0 := by
        rw [h0]; simp
      have h2 : c * ‖w‖ ^ 2 ≤ 0 := h1 ▸ h w
      have : ‖w‖ ^ 2 ≤ 0 := by
        by_contra hne; push Not at hne; nlinarith
      have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
      exact norm_eq_zero.mp this
    have htop := (Submodule.orthogonal_eq_bot_iff).mp hbot
    exact LinearMap.range_eq_top.mp htop
  have hu : IsUnit B := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩
  refine ⟨↑hu.unit⁻¹, hu.mul_val_inv, hu.val_inv_mul, ?_⟩
  refine opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y => ?_
  have hy : B ((↑hu.unit⁻¹ : X →L[ℂ] X) y) = y := by
    change (B * ↑hu.unit⁻¹) y = y
    rw [hu.mul_val_inv]; rfl
  have := hbelow ((↑hu.unit⁻¹ : X →L[ℂ] X) y)
  rw [hy] at this
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact this

/-! ## Orthogonal projections -/

section Proj

variable {L H : X →L[ℂ] X}

omit [CompleteSpace X] in
theorem norm_add_sq_of_orth {x y : X} (h : ⟪x, y⟫_ℂ = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

theorem inner_proj_self (hLL : L * L = L) (hLa : adjoint L = L) (x : X) :
    ⟪x, L x⟫_ℂ = ((‖L x‖ ^ 2 : ℝ) : ℂ) := by
  have : ⟪x, L x⟫_ℂ = ⟪L x, L x⟫_ℂ :=
    calc ⟪x, L x⟫_ℂ = ⟪x, (L * L) x⟫_ℂ := by rw [hLL]
      _ = ⟪x, adjoint L (L x)⟫_ℂ := by rw [hLa]; rfl
      _ = ⟪L x, L x⟫_ℂ := adjoint_inner_right L x (L x)
  rw [this, inner_self_eq_norm_sq_to_K]
  simp

theorem norm_proj_apply_le (hLL : L * L = L) (hLa : adjoint L = L) (x : X) :
    ‖L x‖ ≤ ‖x‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) x (L x)
  rw [inner_proj_self hLL hLa, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    at h
  rcases eq_or_lt_of_le (norm_nonneg (L x)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

theorem inner_proj_compl (hLL : L * L = L) (hLa : adjoint L = L) (hLH : L + H = 1)
    (x y : X) : ⟪L x, H y⟫_ℂ = 0 := by
  have hH : H = 1 - L := by rw [← hLH]; abel
  rw [← adjoint_inner_right, hLa, hH]
  change ⟪x, (L * (1 - L)) y⟫_ℂ = 0
  rw [mul_sub, mul_one, hLL, sub_self]
  simp

theorem compl_mul_self (hLL : L * L = L) (hLH : L + H = 1) : H * H = H := by
  have hH : H = 1 - L := by rw [← hLH]; abel
  rw [hH, sub_mul, mul_sub, mul_sub, hLL]; simp

theorem compl_adjoint (hLa : adjoint L = L) (hLH : L + H = 1) : adjoint H = H := by
  have hH : H = 1 - L := by rw [← hLH]; abel
  rw [hH, map_sub, hLa, adjoint_one]

theorem norm_sq_eq_proj (hLL : L * L = L) (hLa : adjoint L = L) (hLH : L + H = 1) (x : X) :
    ‖x‖ ^ 2 = ‖L x‖ ^ 2 + ‖H x‖ ^ 2 := by
  have hx : x = L x + H x := by
    change x = (L + H) x
    rw [hLH]; rfl
  conv_lhs => rw [hx]
  rw [norm_add_sq_of_orth (inner_proj_compl hLL hLa hLH x x)]

end Proj

/-! ## The reference operator -/

section Reference

variable {T₀ Tg L H : X →L[ℂ] X}

/-- **`T_g - S = L T_g H + H T_g L + L (T_g - T₀) L`** for `S = L T₀ L + H T_g H`. -/
theorem tg_sub_reference (hLH : L + H = 1) :
    Tg - (L * T₀ * L + H * Tg * H) = L * Tg * H + H * Tg * L + L * (Tg - T₀) * L := by
  have hH : H = 1 - L := by rw [← hLH]; abel
  subst hH
  noncomm_ring

/-- An isometry (`T₀† T₀ = 1`) has norm at most one. -/
theorem norm_le_one_of_isometry (hT : adjoint T₀ * T₀ = 1) : ‖T₀‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  have : ‖T₀ x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ⟪T₀ x, T₀ x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← adjoint_inner_right]
      change ⟪x, (adjoint T₀ * T₀) x⟫_ℂ = _
      rw [hT]; rfl
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this.le

/-- `‖L A L + H‖ ≤ 1` for `‖A‖ ≤ 1`. -/
theorem norm_proj_sandwich_add_le {A : X →L[ℂ] X} (hLL : L * L = L) (hLa : adjoint L = L)
    (hLH : L + H = 1) (hA : ‖A‖ ≤ 1) : ‖L * A * L + H‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hLy : L (A (L x)) = (L * A * L) x := rfl
  have horth : ⟪(L * A * L) x, H x⟫_ℂ = 0 := by
    rw [← hLy]; exact inner_proj_compl hLL hLa hLH _ _
  have hsq : ‖(L * A * L + H) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    change ‖(L * A * L) x + H x‖ ^ 2 ≤ _
    rw [norm_add_sq_of_orth horth,
      norm_sq_eq_proj hLL hLa hLH x]
    have h1 : ‖(L * A * L) x‖ ≤ ‖L x‖ := by
      rw [← hLy]
      refine (norm_proj_apply_le hLL hLa _).trans ?_
      exact (A.le_opNorm _).trans (by nlinarith [norm_nonneg (L x)])
    gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- **Lax–Milgram on high frequencies and unitarity on low frequencies.** `S = L T₀ L + H T_g H`
is invertible with `‖S⁻¹‖ ≤ max 1 c⁻¹` and `‖S‖ ≤ 1 + ‖T_g‖`. -/
theorem exists_reference_inverse {c : ℝ} (hc : 0 < c)
    (hLL : L * L = L) (hLa : adjoint L = L) (hLH : L + H = 1)
    (hT₀ : adjoint T₀ * T₀ = 1) (hT₀' : T₀ * adjoint T₀ = 1) (hcomm : T₀ * L = L * T₀)
    (hcoer : ∀ x, c * ‖H x‖ ^ 2 ≤ re ⟪H x, Tg (H x)⟫_ℂ) :
    ∃ Si : X →L[ℂ] X,
      (L * T₀ * L + H * Tg * H) * Si = 1 ∧ Si * (L * T₀ * L + H * Tg * H) = 1 ∧
      ‖Si‖ ≤ max 1 c⁻¹ ∧ ‖L * T₀ * L + H * Tg * H‖ ≤ 1 + ‖Tg‖ := by
  have hH : H = 1 - L := by rw [← hLH]; abel
  have hHH := compl_mul_self hLL hLH
  have hHa := compl_adjoint hLa hLH
  have hLHz : L * H = 0 := by rw [hH, mul_sub, mul_one, hLL, sub_self]
  have hHLz : H * L = 0 := by rw [hH, sub_mul, one_mul, hLL, sub_self]
  have hcomm' : adjoint T₀ * L = L * adjoint T₀ :=
    calc adjoint T₀ * L = adjoint T₀ * adjoint L := by rw [hLa]
      _ = adjoint (L * T₀) := (adjoint_comp L T₀).symm
      _ = adjoint (T₀ * L) := by rw [hcomm]
      _ = adjoint L * adjoint T₀ := adjoint_comp T₀ L
      _ = L * adjoint T₀ := by rw [hLa]
  -- the unitary factor and its inverse
  set U₁ := L * T₀ * L + H with hU₁
  set U₁' := L * adjoint T₀ * L + H with hU₁'
  set B := L + H * Tg * H with hB
  have hfac : L * T₀ * L + H * Tg * H = U₁ * B := by
    rw [hU₁, hB]
    have e1 : L * T₀ * L * L = L * T₀ * L := by rw [mul_assoc, hLL]
    have e2 : L * T₀ * L * (H * Tg * H) = 0 := by
      rw [show L * T₀ * L * (H * Tg * H) = L * T₀ * (L * H) * Tg * H by noncomm_ring, hLHz]
      simp
    have e3 : H * L = 0 := hHLz
    have e4 : H * (H * Tg * H) = H * Tg * H := by
      rw [← mul_assoc, ← mul_assoc, hHH]
    rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]; abel
  have hLTL : ∀ A : X →L[ℂ] X, A * L = L * A → L * A * L = L * A := by
    intro A hA; rw [mul_assoc, hA, ← mul_assoc, hLL]
  have hUU : U₁ * U₁' = 1 := by
    rw [hU₁, hU₁', hLTL T₀ hcomm, hLTL (adjoint T₀) hcomm']
    have : (L * T₀ + H) * (L * adjoint T₀ + H) =
        L * (T₀ * L) * adjoint T₀ + L * T₀ * H + H * L * adjoint T₀ + H * H := by noncomm_ring
    rw [this, hcomm, hHH, hHLz, show L * (L * T₀) * adjoint T₀ = (L * L) * (T₀ * adjoint T₀) by
      noncomm_ring, hT₀', hLL, show L * T₀ * H = T₀ * (L * H) by rw [← mul_assoc, hcomm], hLHz]
    simp [← hLH, mul_add, hLL, hLHz]
  have hUU' : U₁' * U₁ = 1 := by
    rw [hU₁, hU₁', hLTL T₀ hcomm, hLTL (adjoint T₀) hcomm']
    have : (L * adjoint T₀ + H) * (L * T₀ + H) =
        L * (adjoint T₀ * L) * T₀ + L * adjoint T₀ * H + H * L * T₀ + H * H := by noncomm_ring
    rw [this, hcomm', hHH, hHLz, show L * (L * adjoint T₀) * T₀ = (L * L) * (adjoint T₀ * T₀) by
      noncomm_ring, hT₀, hLL, show L * adjoint T₀ * H = adjoint T₀ * (L * H) by
      rw [← mul_assoc, hcomm'], hLHz]
    simp [← hLH, mul_add, hLL, hLHz]
  have hT₀n : ‖T₀‖ ≤ 1 := norm_le_one_of_isometry hT₀
  have hT₀an : ‖adjoint T₀‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact hT₀n
  have hU₁n : ‖U₁‖ ≤ 1 := norm_proj_sandwich_add_le hLL hLa hLH hT₀n
  have hU₁'n : ‖U₁'‖ ≤ 1 := norm_proj_sandwich_add_le hLL hLa hLH hT₀an
  -- coercivity of `B` on all of `X`
  set c' := min 1 c with hc'
  have hc'pos : 0 < c' := lt_min one_pos hc
  have hBcoer : ∀ x, c' * ‖x‖ ^ 2 ≤ re ⟪x, B x⟫_ℂ := by
    intro x
    have h1 : re ⟪x, L x⟫_ℂ = ‖L x‖ ^ 2 := by
      rw [inner_proj_self hLL hLa]; exact Complex.ofReal_re _
    have h2 : ⟪x, (H * Tg * H) x⟫_ℂ = ⟪H x, Tg (H x)⟫_ℂ := by
      change ⟪x, H (Tg (H x))⟫_ℂ = _
      rw [← adjoint_inner_left, hHa]
    have hBx : ⟪x, B x⟫_ℂ = ⟪x, L x⟫_ℂ + ⟪x, (H * Tg * H) x⟫_ℂ := by
      rw [hB, add_apply, inner_add_right]
    rw [hBx, map_add, h1, h2, norm_sq_eq_proj hLL hLa hLH x]
    have := hcoer x
    have hc1 : c' ≤ 1 := min_le_left _ _
    have hc2 : c' ≤ c := min_le_right _ _
    nlinarith [sq_nonneg ‖L x‖, sq_nonneg ‖H x‖]
  obtain ⟨Bi, hBBi, hBiB, hBin⟩ := exists_inverse_of_coercive hc'pos hBcoer
  refine ⟨Bi * U₁', ?_, ?_, ?_, ?_⟩
  · rw [hfac, show U₁ * B * (Bi * U₁') = U₁ * (B * Bi) * U₁' by noncomm_ring, hBBi, mul_one, hUU]
  · rw [hfac, show Bi * U₁' * (U₁ * B) = Bi * (U₁' * U₁) * B by noncomm_ring, hUU', mul_one, hBiB]
  · have hc'inv : c'⁻¹ = max 1 c⁻¹ := by
      rw [hc']
      rcases le_total 1 c with h | h
      · rw [min_eq_left h, inv_one, max_eq_left (inv_le_one_of_one_le₀ h)]
      · rw [min_eq_right h, max_eq_right ((one_le_inv₀ hc).mpr h)]
    calc ‖Bi * U₁'‖ ≤ ‖Bi‖ * ‖U₁'‖ := opNorm_comp_le _ _
      _ ≤ c'⁻¹ * 1 := mul_le_mul hBin hU₁'n (norm_nonneg _) (inv_nonneg.mpr hc'pos.le)
      _ = max 1 c⁻¹ := by rw [mul_one, hc'inv]
  · have hLn : ‖L‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact norm_proj_apply_le hLL hLa x
    have hHn : ‖H‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact norm_proj_apply_le hHH hHa x
    have hBn : ‖B‖ ≤ 1 + ‖Tg‖ := by
      refine (norm_add_le _ _).trans (add_le_add hLn ?_)
      calc ‖H * Tg * H‖ ≤ ‖H * Tg‖ * ‖H‖ := opNorm_comp_le _ _
        _ ≤ (‖H‖ * ‖Tg‖) * ‖H‖ := by gcongr; exact opNorm_comp_le _ _
        _ ≤ (1 * ‖Tg‖) * 1 := by gcongr
        _ = ‖Tg‖ := by ring
    rw [hfac]
    calc ‖U₁ * B‖ ≤ ‖U₁‖ * ‖B‖ := opNorm_comp_le _ _
      _ ≤ 1 * (1 + ‖Tg‖) := mul_le_mul hU₁n hBn (norm_nonneg _) zero_le_one
      _ = 1 + ‖Tg‖ := one_mul _

end Reference

/-! ## Hilbert–Schmidt pieces are small plus finite rank -/

/-- **Small plus finite rank.** A Bessel (Hilbert–Schmidt) bound `M` gives, for each `δ > 0`,
`K = N + F` with `‖N‖ ≤ √δ` and `F` of rank `≤ k`, `δ k ≤ M`. -/
theorem exists_small_add_rankLe {K : X →L[ℂ] X} {M δ : ℝ} (hK : BesselBound K M) (hδ : 0 < δ) :
    ∃ N F : X →L[ℂ] X, ∃ k : ℕ, K = N + F ∧ ‖N‖ ≤ Real.sqrt δ ∧ RankLe F k ∧ δ * k ≤ M := by
  obtain ⟨E, hE, hdim, hnorm⟩ := exists_proj_small_of_besselBound hK
    (HSCompact.isCompactOperator_of_besselBound hK) hδ
  refine ⟨K ∘L (1 - E.starProjection), K ∘L E.starProjection, finrank ℂ E, ?_, hnorm, ?_, hdim⟩
  · ext x; simp
  · refine ⟨E.map (K : X →ₗ[ℂ] X), inferInstance, Submodule.finrank_map_le _ _, fun x => ?_⟩
    exact Submodule.mem_map_of_mem (E.starProjection_apply_mem x)

/-- **The split of `T_g - S`** (`lem:moving-inverse`, last paragraph): Bessel bounds on the three
pieces `L T_g H`, `H T_g L`, `L (T_g - T₀) L` give `T_g - S = N₁ + F₁` with `‖N₁‖ ≤ 3 √δ` and
`F₁` of rank `≤ k`, `δ k ≤ M₁ + M₂ + M₃`. -/
theorem exists_reference_split {T₀ Tg L H : X →L[ℂ] X} {M₁ M₂ M₃ δ : ℝ} (hδ : 0 < δ)
    (hLH : L + H = 1)
    (h₁ : BesselBound (L * Tg * H) M₁) (h₂ : BesselBound (H * Tg * L) M₂)
    (h₃ : BesselBound (L * (Tg - T₀) * L) M₃) :
    ∃ N₁ F₁ : X →L[ℂ] X, ∃ k : ℕ, Tg - (L * T₀ * L + H * Tg * H) = N₁ + F₁ ∧
      ‖N₁‖ ≤ 3 * Real.sqrt δ ∧ RankLe F₁ k ∧ δ * k ≤ M₁ + M₂ + M₃ := by
  obtain ⟨Na, Fa, ka, ea, hNa, hFa, hka⟩ := exists_small_add_rankLe h₁ hδ
  obtain ⟨Nb, Fb, kb, eb, hNb, hFb, hkb⟩ := exists_small_add_rankLe h₂ hδ
  obtain ⟨Nc, Fc, kc, ec, hNc, hFc, hkc⟩ := exists_small_add_rankLe h₃ hδ
  refine ⟨Na + Nb + Nc, Fa + Fb + Fc, ka + kb + kc, ?_, ?_, (hFa.add hFb).add hFc, ?_⟩
  · rw [tg_sub_reference hLH, ea, eb, ec]; abel
  · calc ‖Na + Nb + Nc‖ ≤ ‖Na‖ + ‖Nb‖ + ‖Nc‖ := norm_add₃_le
      _ ≤ Real.sqrt δ + Real.sqrt δ + Real.sqrt δ := by gcongr
      _ = 3 * Real.sqrt δ := by ring
  · push_cast; linarith

end MathlibExt.Analysis.InnerProductSpace.ReferenceOperator
