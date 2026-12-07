/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Finite-box truncations of the almost Mathieu operator

For `N : ℕ`, the box projection `P_N` on `ℓ²(ℤ, ℂ)` keeps the coordinates with `|n| ≤ N` and
sets the others to zero. The finite-section almost Mathieu operator is `P_N H_{α, λ, θ} P_N`.

## Main results

* `truncCLM` : the box projection `P_N`, as a real diagonal multiplication operator.
* `truncCLM_mul_self`, `isSelfAdjoint_truncCLM`, `norm_truncCLM_le` : `P_N` is an orthogonal
  projection with `‖P_N‖ ≤ 1`.
* `tendsto_truncCLM_apply` : `P_N u → u` as `N → ∞` (strong convergence to the identity).
* `truncAlmostMathieuCLM` : the finite-section operator `P_N H_{α, λ, θ} P_N`.
* `isSelfAdjoint_truncAlmostMathieuCLM`, `norm_truncAlmostMathieuCLM_le` : it is self-adjoint
  with `‖P_N H P_N‖ ≤ 2 + 2 |λ|`.
* `tendsto_truncAlmostMathieuCLM_apply` : `P_N H P_N u → H u` as `N → ∞`.
* `truncAlmostMathieuCLM_eq_almostMathieuCLM_of_interior` : `P_N H P_N u = H u` when `u`
  vanishes at every site `n` with `N ≤ |n|`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Filter Topology
open scoped ENNReal

section BoxProjection

/-- The box indicator `n ↦ 𝟙[|n| ≤ N]` is bounded by `1` in absolute value. -/
theorem abs_boxIndicator_le (N : ℕ) (n : ℤ) :
    |(if |n| ≤ (N : ℤ) then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-- **Finite-box projection.** `truncCLM N` multiplies the `n`-th coordinate of `ℓ²(ℤ, ℂ)` by the
indicator of `|n| ≤ N`. -/
noncomputable def truncCLM (N : ℕ) : EllTwo →L[ℂ] EllTwo :=
  diagMulCLM (fun n : ℤ => if |n| ≤ (N : ℤ) then (1 : ℝ) else 0) 1 zero_le_one
    (abs_boxIndicator_le N)

theorem truncCLM_apply (N : ℕ) (u : EllTwo) (n : ℤ) :
    truncCLM N u n = if |n| ≤ (N : ℤ) then u n else 0 := by
  simp only [truncCLM, diagMulCLM_apply]
  split_ifs <;> simp

/-- `P_N` is idempotent. -/
theorem truncCLM_mul_self (N : ℕ) : truncCLM N * truncCLM N = truncCLM N := by
  ext u n
  change truncCLM N (truncCLM N u) n = truncCLM N u n
  simp only [truncCLM_apply]
  by_cases h : |n| ≤ (N : ℤ)
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

/-- `P_N` is self-adjoint. -/
theorem isSelfAdjoint_truncCLM (N : ℕ) : IsSelfAdjoint (truncCLM N) :=
  isSelfAdjoint_diagMulCLM _ _ _ _

/-- `‖P_N‖ ≤ 1`. -/
theorem norm_truncCLM_le (N : ℕ) : ‖truncCLM N‖ ≤ 1 :=
  norm_diagMulCLM_le _ _ _ _

/-- `P_N u = u` when `u` vanishes at every site `n` with `N < |n|`. -/
theorem truncCLM_apply_eq_self {N : ℕ} {u : EllTwo}
    (hsupp : ∀ n : ℤ, (N : ℤ) < |n| → u n = 0) : truncCLM N u = u := by
  ext n
  rw [truncCLM_apply]
  by_cases h : |n| ≤ (N : ℤ)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hsupp n (not_le.mp h)]

private theorem hasSum_norm_sq (v : EllTwo) : HasSum (fun n : ℤ => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have h := lp.hasSum_norm hp v
  simp only [h2, Real.rpow_two] at h
  exact h

/-- Pythagorean identity for the box projection:
`‖P_N u - u‖² = ‖u‖² - ∑_{|n| ≤ N} ‖u n‖²`. -/
theorem norm_truncCLM_apply_sub_sq (N : ℕ) (u : EllTwo) :
    ‖truncCLM N u - u‖ ^ 2 = ‖u‖ ^ 2 - ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖u n‖ ^ 2 := by
  have hfin : HasSum (fun n : ℤ => if |n| ≤ (N : ℤ) then ‖u n‖ ^ 2 else 0)
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖u n‖ ^ 2) := by
    have hs : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (if |n| ≤ (N : ℤ) then ‖u n‖ ^ 2 else 0) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖u n‖ ^ 2 :=
      Finset.sum_congr rfl fun n hn => ite_eq_left (abs_le.mpr (Finset.mem_Icc.mp hn))
    rw [← hs]
    exact hasSum_sum_of_ne_finset_zero fun n hn =>
      ite_eq_right (by rwa [Finset.mem_Icc, ← abs_le] at hn)
  have hfun : (fun n : ℤ => ‖(truncCLM N u - u) n‖ ^ 2) =
      fun n => ‖u n‖ ^ 2 - (if |n| ≤ (N : ℤ) then ‖u n‖ ^ 2 else 0) := by
    funext n
    simp only [lp.coeFn_sub, Pi.sub_apply, truncCLM_apply]
    split_ifs <;> simp
  have hd := hasSum_norm_sq (truncCLM N u - u)
  rw [hfun] at hd
  exact hd.unique ((hasSum_norm_sq u).sub hfin)

/-- **Strong convergence of the box projections.** `P_N u → u` as `N → ∞`. -/
theorem tendsto_truncCLM_apply (u : EllTwo) :
    Tendsto (fun N : ℕ => truncCLM N u) atTop (𝓝 u) := by
  have hmono : Monotone fun N : ℕ => Finset.Icc (-(N : ℤ)) N := fun a b hab =>
    Finset.Icc_subset_Icc (by omega) (by omega)
  have hcover : ∀ n : ℤ, ∃ N : ℕ, n ∈ Finset.Icc (-(N : ℤ)) N := fun n =>
    ⟨n.natAbs, Finset.mem_Icc.mpr ⟨by rw [Int.natCast_natAbs]; exact neg_abs_le n,
      by rw [Int.natCast_natAbs]; exact le_abs_self n⟩⟩
  have hu : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, ‖u n‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) :=
    hasSum_norm_sq u
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖u n‖ ^ 2) atTop
      (𝓝 (‖u‖ ^ 2)) :=
    hu.comp (tendsto_atTop_finset_of_monotone hmono hcover)
  have hsq : Tendsto (fun N : ℕ => ‖truncCLM N u - u‖ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖u‖ ^ 2) atTop
      (𝓝 (‖u‖ ^ 2))).sub hsum
    rw [sub_self] at h
    exact h.congr fun N => (norm_truncCLM_apply_sub_sq N u).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun N => ?_)
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Strong convergence of compressions.** For every bounded operator `T`,
`P_N T P_N u → T u` as `N → ∞`. -/
theorem tendsto_truncCLM_mul_mul_truncCLM_apply (T : EllTwo →L[ℂ] EllTwo) (u : EllTwo) :
    Tendsto (fun N : ℕ => (truncCLM N * T * truncCLM N) u) atTop (𝓝 (T u)) := by
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_truncCLM_apply u)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_truncCLM_apply (T u))
  have hlim : Tendsto (fun N : ℕ => ‖T‖ * ‖truncCLM N u - u‖ + ‖truncCLM N (T u) - T u‖)
      atTop (𝓝 0) := by
    have h := (h1.const_mul ‖T‖).add h2
    rwa [mul_zero, add_zero] at h
  have hbound : ∀ N : ℕ, ‖(truncCLM N * T * truncCLM N) u - T u‖ ≤
      ‖T‖ * ‖truncCLM N u - u‖ + ‖truncCLM N (T u) - T u‖ := by
    intro N
    have hdecomp : (truncCLM N * T * truncCLM N) u - T u =
        truncCLM N (T (truncCLM N u - u)) + (truncCLM N (T u) - T u) := by
      rw [map_sub, map_sub, sub_add_sub_cancel]
      rfl
    have hP : ‖truncCLM N (T (truncCLM N u - u))‖ ≤ ‖T‖ * ‖truncCLM N u - u‖ :=
      calc ‖truncCLM N (T (truncCLM N u - u))‖
          ≤ ‖truncCLM N‖ * ‖T (truncCLM N u - u)‖ := (truncCLM N).le_opNorm _
        _ ≤ 1 * (‖T‖ * ‖truncCLM N u - u‖) :=
          mul_le_mul (norm_truncCLM_le N) (T.le_opNorm _) (norm_nonneg _) zero_le_one
        _ = ‖T‖ * ‖truncCLM N u - u‖ := one_mul _
    rw [hdecomp]
    linarith [norm_add_le (truncCLM N (T (truncCLM N u - u))) (truncCLM N (T u) - T u)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun N => norm_nonneg _) hbound hlim)

end BoxProjection

section FiniteSection

/-- **Finite-section almost Mathieu operator.** The compression `P_N H_{α, λ, θ} P_N` of the
almost Mathieu operator to the box `[-N, N]`. -/
noncomputable def truncAlmostMathieuCLM (α coupling θ : ℝ) (N : ℕ) : EllTwo →L[ℂ] EllTwo :=
  truncCLM N * almostMathieuCLM α coupling θ * truncCLM N

theorem truncAlmostMathieuCLM_apply (α coupling θ : ℝ) (N : ℕ) (u : EllTwo) :
    truncAlmostMathieuCLM α coupling θ N u =
      truncCLM N (almostMathieuCLM α coupling θ (truncCLM N u)) :=
  rfl

/-- The finite-section almost Mathieu operator is self-adjoint. -/
theorem isSelfAdjoint_truncAlmostMathieuCLM (α coupling θ : ℝ) (N : ℕ) :
    IsSelfAdjoint (truncAlmostMathieuCLM α coupling θ N) := by
  have h := (isSelfAdjoint_almostMathieuCLM α coupling θ).conjugate (truncCLM N)
  rw [(isSelfAdjoint_truncCLM N).star_eq] at h
  exact h

/-- Operator norm bound `‖P_N H_{α, λ, θ} P_N‖ ≤ 2 + 2 |λ|`. -/
theorem norm_truncAlmostMathieuCLM_le (α coupling θ : ℝ) (N : ℕ) :
    ‖truncAlmostMathieuCLM α coupling θ N‖ ≤ 2 + 2 * |coupling| := by
  have hP := norm_truncCLM_le N
  have hH := norm_almostMathieuCLM_le α coupling θ
  unfold truncAlmostMathieuCLM
  calc ‖truncCLM N * almostMathieuCLM α coupling θ * truncCLM N‖
      ≤ ‖truncCLM N * almostMathieuCLM α coupling θ‖ * ‖truncCLM N‖ := norm_mul_le _ _
    _ ≤ ‖truncCLM N‖ * ‖almostMathieuCLM α coupling θ‖ * ‖truncCLM N‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * (2 + 2 * |coupling|) * 1 := by gcongr
    _ = 2 + 2 * |coupling| := by rw [one_mul, mul_one]

/-- **Strong convergence of finite sections.** `P_N H_{α, λ, θ} P_N u → H_{α, λ, θ} u` as
`N → ∞`. -/
theorem tendsto_truncAlmostMathieuCLM_apply (α coupling θ : ℝ) (u : EllTwo) :
    Tendsto (fun N : ℕ => truncAlmostMathieuCLM α coupling θ N u) atTop
      (𝓝 (almostMathieuCLM α coupling θ u)) :=
  tendsto_truncCLM_mul_mul_truncCLM_apply (almostMathieuCLM α coupling θ) u

/-- The finite section agrees with `H_{α, λ, θ}` on vectors supported in the open box: if
`u n = 0` whenever `N ≤ |n|`, then `P_N H_{α, λ, θ} P_N u = H_{α, λ, θ} u`. -/
theorem truncAlmostMathieuCLM_eq_almostMathieuCLM_of_interior {α coupling θ : ℝ} {N : ℕ}
    {u : EllTwo} (hsupp : ∀ n : ℤ, (N : ℤ) ≤ |n| → u n = 0) :
    truncAlmostMathieuCLM α coupling θ N u = almostMathieuCLM α coupling θ u := by
  have hPu : truncCLM N u = u := truncCLM_apply_eq_self fun n hn => hsupp n hn.le
  have hPHu : truncCLM N (almostMathieuCLM α coupling θ u) = almostMathieuCLM α coupling θ u := by
    refine truncCLM_apply_eq_self fun n hn => ?_
    rw [lt_abs] at hn
    have h0 : u n = 0 := hsupp n (by rw [le_abs]; omega)
    have h1 : u (n + 1) = 0 := hsupp (n + 1) (by rw [le_abs]; omega)
    have h2 : u (n - 1) = 0 := hsupp (n - 1) (by rw [le_abs]; omega)
    simp only [almostMathieuCLM_apply, h0, h1, h2, mul_zero, add_zero]
  rw [truncAlmostMathieuCLM_apply, hPu, hPHu]

end FiniteSection

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
