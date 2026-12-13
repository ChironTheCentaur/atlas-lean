/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

/-!
# Discrete Fourier uncertainty: Donoho–Stark and a level-one fractal gain

Let `F_N u(ξ) = N^{-1/2} ∑_{x<N} u(x) e^{-2πi xξ/N}` be the unitary discrete Fourier transform
on `ℤ/Nℤ`, modelled on `{0, …, N - 1}` (`unitaryDFT`). We prove:

* `sum_range_norm_unitaryDFT_sq`: Plancherel `‖F_N u‖₂ = ‖u‖₂`;
* `unitaryDFT_inversion`: Fourier inversion `u(x) = N^{-1/2} ∑_ξ F_N u(ξ) e^{2πi xξ/N}`;
* `norm_unitaryDFT_le`: the Hausdorff–Young bound `‖F_N u‖_∞ ≤ N^{-1/2} ‖u‖₁`;
* `donoho_stark_card_support_mul`: the **Donoho–Stark uncertainty principle**
  `N ≤ |supp u| · |supp F_N u|` for `u ≠ 0`, and its AM–GM form
  `donoho_stark_sum_cards_ge`: `2 √N ≤ |supp u| + |supp F_N u|`.

For the discrete Cantor sets `C_k` of `FractalUncertaintyOneD`, with `N = M^k`:

* `cantorSet_zero_support_inter_empty`: if `|A|^{2k} < M^k`, the Fourier transform of a nonzero
  `u` supported in `C_k` does not vanish identically off `C_k`;
* `fupNorm_le_sqrt`: `r_k ≤ (|A|^{2k} / M^k)^{1/2}`, hence `fupNorm_lt_one_of_sq_lt`: `r_k < 1`
  when `|A|^{2k} < M^k`. At `k = 1` this is `|A|^2 < M`, a level the condition `|A|^k M ≤ M^k`
  of `fupNorm_lt_one` reaches only when `|A| ≤ 1`.

Reference: D. L. Donoho and P. B. Stark, *Uncertainty principles and signal recovery*,
SIAM J. Appl. Math. 49 (1989), 906–931.
-/

@[expose] public section

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

open Complex Finset

/-- The **unitary discrete Fourier transform** `F_N u(ξ) = N^{-1/2} ∑_{x<N} u(x) e^{-2πi xξ/N}`. -/
noncomputable def unitaryDFT (N : ℕ) (u : ℕ → ℂ) (ξ : ℕ) : ℂ :=
  (Real.sqrt (N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, u x * ephase ((x : ℝ) * ξ / N)

section UnitaryDFT

theorem unitaryDFT_eq_cantorDFT (N : ℕ) (u : ℕ → ℂ) (ξ : ℕ) :
    unitaryDFT N u ξ = (Real.sqrt (N : ℝ))⁻¹ * cantorDFT N (range N) 1 u ξ := by
  simp only [unitaryDFT, cantorDFT, cantorSet_one, pow_one]
  exact congrArg _ (sum_congr rfl fun x _ => mul_comm _ _)

/-- **Plancherel** for the unitary discrete Fourier transform. -/
theorem sum_range_norm_unitaryDFT_sq (N : ℕ) (u : ℕ → ℂ) :
    ∑ ξ ∈ range N, ‖unitaryDFT N u ξ‖ ^ 2 = ∑ x ∈ range N, ‖u x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := sum_range_norm_cantorDFT_sq (M := N) (A := range N) (fun a ha => mem_range.mp ha) 1 u
  simp only [pow_one, cantorSet_one] at h
  simp_rw [unitaryDFT_eq_cantorDFT, norm_mul, mul_pow, ← mul_sum, h,
    Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt hN'.le]
  field_simp

/-- **Fourier inversion** for the unitary discrete Fourier transform. -/
theorem unitaryDFT_inversion (N : ℕ) (u : ℕ → ℂ) {x : ℕ} (hx : x < N) :
    u x = (Real.sqrt (N : ℝ))⁻¹ *
      ∑ ξ ∈ Finset.range N, unitaryDFT N u ξ * ephase (-((x : ℝ) * ξ / N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hs : (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hrow : ∀ y ∈ range N, u y * ∑ ξ ∈ range N, ephase ((y : ℝ) * ξ / N) *
      (starRingEnd ℂ) (ephase ((x : ℝ) * ξ / N)) = if y = x then (N : ℂ) * u x else 0 := by
    intro y hy
    rw [sum_ephase_mul_conj (mem_range.mp hy) hx]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]
  have hswap : ∑ ξ ∈ range N, unitaryDFT N u ξ * ephase (-((x : ℝ) * ξ / N)) =
      (Real.sqrt (N : ℝ))⁻¹ * ∑ y ∈ range N, u y * ∑ ξ ∈ range N,
        ephase ((y : ℝ) * ξ / N) * (starRingEnd ℂ) (ephase ((x : ℝ) * ξ / N)) := by
    simp_rw [unitaryDFT, conj_ephase, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun ξ _ => by ring
  rw [hswap, ← mul_assoc, hs, sum_congr rfl hrow, sum_ite_eq' (range N) x,
    ite_eq_left (mem_range.mpr hx),
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]

/-- **Hausdorff–Young** `L¹ → L^∞` bound for the unitary discrete Fourier transform. -/
theorem norm_unitaryDFT_le (N : ℕ) (u : ℕ → ℂ) (ξ : ℕ) :
    ‖unitaryDFT N u ξ‖ ≤ (Real.sqrt (N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, ‖u x‖ := by
  rw [unitaryDFT, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  gcongr
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [norm_mul, norm_ephase, mul_one]

end UnitaryDFT

section DonohoStark

/-- **Donoho–Stark uncertainty principle.** A nonzero `u` and its unitary discrete Fourier
transform cannot both have small support: `N ≤ |supp u| · |supp F_N u|`. -/
theorem donoho_stark_card_support_mul (N : ℕ) (u : ℕ → ℂ) (hne : ∃ x ∈ Finset.range N, u x ≠ 0) :
    N ≤ ((Finset.range N).filter (fun x => u x ≠ 0)).card *
      ((Finset.range N).filter (fun ξ => unitaryDFT N u ξ ≠ 0)).card := by
  set S := (range N).filter (fun x => u x ≠ 0)
  set T := (range N).filter (fun ξ => unitaryDFT N u ξ ≠ 0)
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt (mem_range.mp hx₀)
  set E := ∑ x ∈ range N, ‖u x‖ ^ 2
  have hE : 0 < E := lt_of_lt_of_le (by positivity) (single_le_sum (f := fun x => ‖u x‖ ^ 2)
    (fun x _ => by positivity) hx₀)
  have hES : ∑ x ∈ S, ‖u x‖ ^ 2 = E := sum_filter_of_ne fun x _ h hx => h (by simp [hx])
  have hL1 : ∑ x ∈ S, ‖u x‖ = ∑ x ∈ range N, ‖u x‖ :=
    sum_filter_of_ne fun x _ h hx => h (by simp [hx])
  have hET : ∑ ξ ∈ T, ‖unitaryDFT N u ξ‖ ^ 2 = E := by
    refine Eq.trans ?_ (sum_range_norm_unitaryDFT_sq N u)
    exact sum_filter_of_ne fun ξ _ h hξ => h (by simp [hξ])
  have hpt : ∀ ξ, ‖unitaryDFT N u ξ‖ ^ 2 ≤ S.card * E / N := by
    intro ξ
    have h1 := norm_unitaryDFT_le N u ξ
    rw [← hL1] at h1
    calc ‖unitaryDFT N u ξ‖ ^ 2 ≤ ((Real.sqrt (N : ℝ))⁻¹ * ∑ x ∈ S, ‖u x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (∑ x ∈ S, ‖u x‖) ^ 2 / N := by rw [mul_pow, inv_pow, Real.sq_sqrt hN.le]; ring
      _ ≤ S.card * E / N := by rw [← hES]; gcongr; exact sq_sum_le_card_mul_sum_sq
  have hmain : E ≤ T.card * (S.card * E / N) := by
    calc E = ∑ ξ ∈ T, ‖unitaryDFT N u ξ‖ ^ 2 := hET.symm
      _ ≤ ∑ _ξ ∈ T, (S.card * E / N : ℝ) := sum_le_sum fun ξ _ => hpt ξ
      _ = T.card * (S.card * E / N) := by rw [sum_const, nsmul_eq_mul]
  rw [show (T.card : ℝ) * (S.card * E / N) = S.card * T.card * E / N by ring,
    le_div_iff₀ hN] at hmain
  have h3 : (N : ℝ) * E ≤ (S.card * T.card) * E := by linarith
  exact_mod_cast le_of_mul_le_mul_right h3 hE

/-- **Donoho–Stark, additive form**: `2 √N ≤ |supp u| + |supp F_N u|` for `u ≠ 0`. -/
theorem donoho_stark_sum_cards_ge (N : ℕ) (u : ℕ → ℂ) (hne : ∃ x ∈ Finset.range N, u x ≠ 0) :
    (2 : ℝ) * Real.sqrt N ≤ ((Finset.range N).filter (fun x => u x ≠ 0)).card +
      ((Finset.range N).filter (fun ξ => unitaryDFT N u ξ ≠ 0)).card := by
  have h : (N : ℝ) ≤ ((range N).filter (fun x => u x ≠ 0)).card *
      ((range N).filter (fun ξ => unitaryDFT N u ξ ≠ 0)).card := by
    exact_mod_cast donoho_stark_card_support_mul N u hne
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N), Real.sqrt_nonneg (N : ℝ),
    sq_nonneg (((range N).filter (fun x => u x ≠ 0)).card -
      ((range N).filter (fun ξ => unitaryDFT N u ξ ≠ 0)).card : ℝ)]

end DonohoStark

section Cantor

variable {M : ℕ} {A : Finset ℕ}

theorem cantorDFT_eq_unitaryDFT (hA : ∀ a ∈ A, a < M) {k : ℕ} {u : ℕ → ℂ}
    (hu : ∀ x ∉ cantorSet M A k, u x = 0) (ξ : ℕ) :
    cantorDFT M A k u ξ = Real.sqrt ((M ^ k : ℕ) : ℝ) * unitaryDFT (M ^ k) u ξ := by
  have hsub : cantorSet M A k ⊆ range (M ^ k) := fun x hx =>
    mem_range.mpr (lt_of_mem_cantorSet hA hx)
  rcases Nat.eq_zero_or_pos (M ^ k) with h0 | hpos
  · rw [h0, range_zero, subset_empty] at hsub
    simp [cantorDFT, hsub, unitaryDFT, h0]
  have hs : Real.sqrt ((M ^ k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hpos)).ne'
  rw [unitaryDFT, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one,
    one_mul, cantorDFT,
    sum_subset hsub fun x _ hx => by rw [hu x hx, mul_zero]]
  push_cast
  exact sum_congr rfl fun x _ => mul_comm _ _

/-- A nonzero `u` supported in `C_k` with `|A|^{2k} < M^k` has a nonzero Fourier coefficient at
a frequency outside `C_k`. -/
theorem cantorSet_zero_support_inter_empty (hA : ∀ a ∈ A, a < M) (hM : 0 < M) {k : ℕ}
    (hk : A.card ^ (2 * k) < M ^ k) {u : ℕ → ℂ} (hu : ∀ x ∉ cantorSet M A k, u x = 0)
    (hne : ∃ x ∈ cantorSet M A k, u x ≠ 0) :
    ∃ ξ ∈ Finset.range (M ^ k), ξ ∉ cantorSet M A k ∧ cantorDFT M A k u ξ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set C := cantorSet M A k
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hDS := donoho_stark_card_support_mul (M ^ k) u
    ⟨x₀, mem_range.mpr (lt_of_mem_cantorSet hA hx₀), hux₀⟩
  have hS : (range (M ^ k)).filter (fun x => u x ≠ 0) ⊆ C := fun x hx => by
    by_contra h
    exact (mem_filter.mp hx).2 (hu x h)
  have hT : (range (M ^ k)).filter (fun ξ => unitaryDFT (M ^ k) u ξ ≠ 0) ⊆ C := fun ξ hξ => by
    by_contra h
    have h0 := hcon ξ (mem_filter.mp hξ).1 h
    rw [cantorDFT_eq_unitaryDFT hA hu] at h0
    refine (mem_filter.mp hξ).2 ((mul_eq_zero.mp h0).resolve_left ?_)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast pow_pos hM k)).ne'
  have h2 : M ^ k ≤ A.card ^ (2 * k) :=
    calc M ^ k ≤ _ := hDS
      _ ≤ C.card * C.card := Nat.mul_le_mul (card_le_card hS) (card_le_card hT)
      _ = A.card ^ (2 * k) := by rw [card_cantorSet hA]; ring
  exact absurd hk (not_lt.mpr h2)

/-- The trivial `L¹ → L^∞` bound: `r_k ≤ (|A|^{2k} / M^k)^{1/2}`. -/
theorem fupNorm_le_sqrt (hA : ∀ a ∈ A, a < M) (hM : 1 ≤ M) (k : ℕ) :
    fupNorm M A k ≤ Real.sqrt ((A.card : ℝ) ^ (2 * k) / (M : ℝ) ^ k) := by
  refine fupNorm_le (Real.sqrt_nonneg _) fun u => ?_
  have hN : (0 : ℝ) < (M : ℝ) ^ k := pow_pos (by exact_mod_cast hM) k
  rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hN.ne']
  set C := cantorSet M A k
  have hpt : ∀ ξ, ‖cantorDFT M A k u ξ‖ ^ 2 ≤ C.card * ∑ x ∈ C, ‖u x‖ ^ 2 := by
    intro ξ
    have h1 : ‖cantorDFT M A k u ξ‖ ≤ ∑ x ∈ C, ‖u x‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
      rw [norm_mul, norm_ephase, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans sq_sum_le_card_mul_sum_sq
  calc ∑ ξ ∈ C, ‖cantorDFT M A k u ξ‖ ^ 2
      ≤ ∑ _ξ ∈ C, (C.card * ∑ x ∈ C, ‖u x‖ ^ 2 : ℝ) := sum_le_sum fun ξ _ => hpt ξ
    _ = (A.card : ℝ) ^ (2 * k) * ∑ x ∈ C, ‖u x‖ ^ 2 := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, card_cantorSet hA]; push_cast; ring

/-- **Fractal uncertainty gain from Donoho–Stark counting**: `r_k < 1` when `|A|^{2k} < M^k`;
at `k = 1` this is `|A|^2 < M`. -/
theorem fupNorm_lt_one_of_sq_lt (hA : ∀ a ∈ A, a < M) (hM : 1 ≤ M) {k : ℕ}
    (hk : A.card ^ (2 * k) < M ^ k) : fupNorm M A k < 1 := by
  have hN : (0 : ℝ) < (M : ℝ) ^ k := pow_pos (by exact_mod_cast hM) k
  refine (fupNorm_le_sqrt hA hM k).trans_lt ?_
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hN]
  exact_mod_cast hk

end Cantor

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
