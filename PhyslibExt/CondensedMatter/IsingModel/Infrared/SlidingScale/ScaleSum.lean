/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.LowMomentumBound
import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog

/-!
# The shells of the box sum, weighted by scale multipliers

Let `χ_n` be the box sums of the free Ising two-point function on `ℤ^d`, `d ≥ 3`, with increments
`w_0 = χ_0`, `w_s = χ_s - χ_{s-1}` (`increment`). Let `ω(q) = 2 ∑ (1 - cos (q i))` (`latSymbol`) and
`T_s(q) = 1 / (1 + s² ω(q))` (`scaleMult`). If `G` is summable, then for `q ≠ 0`

`∑_{s ≤ R} w_s T_s(q)² ≤ C Ĝ(q)`, with `C = C(d)`   (`exists_sum_scales_le`).

This is the second of the two estimates after (30) in Y. Shmalo, *Strict power decay of critical
Ising correlations in three dimensions* (preprint, Zenodo 25190341, 2026), there for dyadic scales.
Here all integer scales are used. With `N ≈ 1 / ‖q‖_∞` the sliding-scale infrared bound gives
`χ_s ≤ C χ_N (1 + s² / N²)`; summation by parts moves this to the increments (`sum_increment_le`),
the remaining sum telescopes because `T_s - T_{s+1} = (2 s + 1) ω T_s T_{s+1}`, and
`χ_N ≤ C Ĝ(q)` is the low-momentum bound.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset
open StatMech.Lattice StatMech.Ising.Triviality StatMech.Ising.Scaling

variable {d D : ℕ} {β : ℝ}

/-- The increments of a sequence, with `f 0` as the first one. -/
def increment (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | s + 1 => f (s + 1) - f s

@[simp] lemma increment_zero (f : ℕ → ℝ) : increment f 0 = f 0 := rfl

@[simp] lemma increment_succ (f : ℕ → ℝ) (s : ℕ) : increment f (s + 1) = f (s + 1) - f s := rfl

/-- Summation by parts: against a nonincreasing nonnegative weight, a larger sequence has a larger
weighted sum of increments. -/
lemma sum_increment_le {f g m : ℕ → ℝ} (hfg : ∀ s, f s ≤ g s) (hm : Antitone m)
    (hm0 : ∀ s, 0 ≤ m s) (n : ℕ) :
    ∑ s ∈ range (n + 1), increment f s * m s ≤ ∑ s ∈ range (n + 1), increment g s * m s := by
  have key : ∑ s ∈ range (n + 1), increment f s * m s ≤
      ∑ s ∈ range (n + 1), increment g s * m s - (g n - f n) * m n := by
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ (fun s => increment g s * m s)]
      simp only [increment_succ]
      have := mul_le_mul_of_nonneg_left (hm (Nat.le_succ n)) (sub_nonneg.mpr (hfg n))
      simp only [Nat.succ_eq_add_one] at this
      linarith
  have := mul_nonneg (sub_nonneg.mpr (hfg n)) (hm0 n)
  linarith

/-- The symbol `2 ∑ (1 - cos (q i))` of minus the lattice Laplacian. -/
noncomputable def latSymbol (q : Fin d → ℝ) : ℝ := 2 * ∑ i, (1 - Real.cos (q i))

lemma latSymbol_nonneg (q : Fin d → ℝ) : 0 ≤ latSymbol q :=
  mul_nonneg zero_le_two (sum_nonneg fun i _ => by linarith [Real.cos_le_one (q i)])

lemma latSymbol_ge {q : Fin d → ℝ} (i : Fin d) (hi : |q i| ≤ Real.pi) :
    4 / Real.pi ^ 2 * |q i| ^ 2 ≤ latSymbol q := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq hi
  have h2 := single_le_sum (f := fun i => 1 - Real.cos (q i))
    (fun i _ => by linarith [Real.cos_le_one (q i)]) (mem_univ i)
  rw [sq_abs, latSymbol]
  have : 4 / Real.pi ^ 2 * q i ^ 2 = 2 * (2 / Real.pi ^ 2 * q i ^ 2) := by ring
  linarith

/-- The multiplier `1 / (1 + s² ω)`. -/
noncomputable def scaleMult (s : ℕ) (q : Fin d → ℝ) : ℝ := (1 + (s : ℝ) ^ 2 * latSymbol q)⁻¹

lemma scaleMult_pos (s : ℕ) (q : Fin d → ℝ) : 0 < scaleMult s q := by
  have := latSymbol_nonneg q
  unfold scaleMult; positivity

lemma scaleMult_anti (q : Fin d → ℝ) : Antitone fun s => scaleMult s q := fun s t h => by
  have h0 := latSymbol_nonneg q
  have : (s : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by gcongr
  simp only [scaleMult]
  gcongr

/-- The telescoping bound `∑_{s < n} (2 s + 1) T_{s+1}² ≤ 1 / ω`. -/
lemma sum_scaleMult_sq_le {q : Fin d → ℝ} (hq : 0 < latSymbol q) (n : ℕ) :
    ∑ s ∈ range n, (2 * (s : ℝ) + 1) * scaleMult (s + 1) q ^ 2 ≤ (latSymbol q)⁻¹ := by
  have key : latSymbol q * ∑ s ∈ range n, (2 * (s : ℝ) + 1) * scaleMult (s + 1) q ^ 2 ≤
      1 - scaleMult n q := by
    induction n with
    | zero => simp [scaleMult]
    | succ n ih =>
      rw [sum_range_succ, mul_add]
      have h1 := scaleMult_pos n q
      have h2 := scaleMult_pos (n + 1) q
      have h3 : scaleMult (n + 1) q ≤ scaleMult n q := scaleMult_anti q (Nat.le_succ n)
      have h4 : scaleMult n q - scaleMult (n + 1) q =
          latSymbol q * (2 * n + 1) * (scaleMult n q * scaleMult (n + 1) q) := by
        have e1 : (1 + (n : ℝ) ^ 2 * latSymbol q) ≠ 0 := by positivity
        have e2 : (1 + ((n : ℝ) + 1) ^ 2 * latSymbol q) ≠ 0 := by positivity
        simp only [scaleMult, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      have h5 : latSymbol q * ((2 * (n : ℝ) + 1) * scaleMult (n + 1) q ^ 2) ≤
          scaleMult n q - scaleMult (n + 1) q := by
        rw [h4, sq]
        have := mul_le_mul_of_nonneg_right h3 h2.le
        have h6 : 0 ≤ latSymbol q * (2 * (n : ℝ) + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h6]
      linarith
  rw [← one_div, le_div_iff₀ hq, mul_comm]
  linarith [scaleMult_pos n q]

/-- `Ĝ` is at least a constant times `χ_1` on the whole torus. -/
lemma exists_shat_ge_boxSum_one (hD : 2 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ β, 0 ≤ β → Summable (freePhysTwoPoint (D + 1) β) →
      ∀ q : Fin (D + 1) → ℝ, c * boxSum (freePhysTwoPoint (D + 1) β) 1 ≤ shat (D + 1) β q := by
  obtain ⟨c, hc, h⟩ := exists_shat_ge_boxSum hD
  have hpi := Real.pi_gt_three
  set Λ := (Real.pi ^ 2 / 4 * (Real.pi / 1) ^ 2) ^ (D + 1) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  refine ⟨c / Λ, by positivity, fun β hβ hS q => ?_⟩
  have h1 := h β hβ hS 1 le_rfl (fun _ => 1) (by simp)
  have h2 := shat_le_diag hβ (Nat.succ_pos D) hS (a := 1) (p := Real.pi) (q := fun _ => 1)
    one_pos (by linarith) le_rfl (fun _ => by rw [abs_one]; exact ⟨le_rfl, by linarith⟩)
  have h3 : shat (D + 1) β (fun _ => Real.pi) ≤ shat (D + 1) β q :=
    shat_mono hβ hS fun i => by rw [Real.cos_pi]; exact Real.neg_one_le_cos _
  rw [div_mul_eq_mul_div, div_le_iff₀ hΛ0]
  calc c * boxSum (freePhysTwoPoint (D + 1) β) 1 ≤ _ := h1
    _ ≤ Λ * shat (D + 1) β fun _ => Real.pi := h2
    _ ≤ shat (D + 1) β q * Λ := by rw [mul_comm]; gcongr

/-- For `q ≠ 0` there is a scale `N ≥ 1` with `N² ω(q) ≥ π⁻²` and `χ_N ≤ C Ĝ(q)`. -/
lemma exists_scale (hD : 2 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ β, 0 ≤ β → Summable (freePhysTwoPoint (D + 1) β) →
      ∀ q : Fin (D + 1) → ℝ, (∀ i, |q i| ≤ Real.pi) → (∃ i, q i ≠ 0) →
        ∃ N : ℕ, 1 ≤ N ∧ 1 / Real.pi ^ 2 ≤ (N : ℝ) ^ 2 * latSymbol q ∧
          c * boxSum (freePhysTwoPoint (D + 1) β) N ≤ shat (D + 1) β q := by
  obtain ⟨c, hc, h⟩ := exists_shat_ge_boxSum hD
  obtain ⟨c', hc', h'⟩ := exists_shat_ge_boxSum_one hD
  have hpi := Real.pi_gt_three
  refine ⟨min c c', lt_min hc hc', fun β hβ hS q hq ⟨i₀, hi₀⟩ => ?_⟩
  have hχ : ∀ n, 0 ≤ boxSum (freePhysTwoPoint (D + 1) β) n :=
    boxSum_nonneg fun x => i4b_freePhys_nonneg hβ x
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |q i|) univ_nonempty
  have hm : 0 < |q i| := (abs_pos.mpr hi₀).trans_le (hi i₀ (mem_univ _))
  have hω := latSymbol_ge i (hq i)
  rcases le_or_gt |q i| 1 with h1 | h1
  · have hinv : 1 ≤ 1 / |q i| := (one_le_div hm).mpr h1
    have hN1 : 1 ≤ ⌊1 / |q i|⌋₊ := Nat.le_floor (by exact_mod_cast hinv)
    set N := ⌊1 / |q i|⌋₊ with hN
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hNle : (N : ℝ) ≤ 1 / |q i| := Nat.floor_le (by positivity)
    have hNgt : 1 / |q i| < N + 1 := Nat.lt_floor_add_one _
    refine ⟨N, hN1, ?_, ?_⟩
    · have h2 : 1 ≤ 2 * N * |q i| := by
        have : 1 < (N + 1) * |q i| := (div_lt_iff₀ hm).mp hNgt
        nlinarith
      have h3 : 1 ≤ (2 * N * |q i|) ^ 2 := one_le_pow₀ h2
      calc 1 / Real.pi ^ 2 ≤ (2 * N * |q i|) ^ 2 / Real.pi ^ 2 := by gcongr
        _ = (N : ℝ) ^ 2 * (4 / Real.pi ^ 2 * |q i| ^ 2) := by ring
        _ ≤ _ := by gcongr
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (hχ N)).trans
        (h β hβ hS N hN1 q fun k => (hi k (mem_univ k)).trans ?_)
      rw [le_div_iff₀ (by linarith), mul_comm]
      exact (le_div_iff₀ hm).mp hNle
  · refine ⟨1, le_rfl, ?_, (mul_le_mul_of_nonneg_right (min_le_right _ _) (hχ 1)).trans
      (h' β hβ hS q)⟩
    have h2 : 1 ≤ |q i| ^ 2 := one_le_pow₀ h1.le
    calc 1 / Real.pi ^ 2 ≤ 4 / Real.pi ^ 2 * 1 := by rw [mul_one]; gcongr; norm_num
      _ ≤ 4 / Real.pi ^ 2 * |q i| ^ 2 := by gcongr
      _ ≤ _ := by rw [Nat.cast_one, one_pow, one_mul]; exact hω

/-- **The scales add up to at most the Fourier transform**:
`∑_{s ≤ R} (χ_s - χ_{s-1}) / (1 + s² ω(q))² ≤ C Ĝ(q)` for `q ≠ 0`. -/
theorem exists_sum_scales_le (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, 0 ≤ β → Summable (freePhysTwoPoint (D + 1) β) → ∀ R : ℕ,
      ∀ q : Fin (D + 1) → ℝ, (∀ i, |q i| ≤ Real.pi) → (∃ i, q i ≠ 0) →
        ∑ s ∈ range (R + 1), increment (boxSum (freePhysTwoPoint (D + 1) β)) s *
          scaleMult s q ^ 2 ≤ C * shat (D + 1) β q := by
  obtain ⟨c, hc, hsc⟩ := exists_scale hD
  obtain ⟨C, hC, hsl⟩ := exists_boxSum_le_of_summable' hD
  have hpi := Real.pi_gt_three
  refine ⟨(C + 1) * (1 + Real.pi ^ 2) / c, by positivity, fun β hβ hS R q hq h0 => ?_⟩
  obtain ⟨N, hN, hω, hNq⟩ := hsc β hβ hS q hq h0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : ∀ x, 0 ≤ freePhysTwoPoint (D + 1) β x := fun x => i4b_freePhys_nonneg hβ x
  set χ := boxSum (freePhysTwoPoint (D + 1) β) with hχ
  have hχ0 : 0 ≤ χ N := boxSum_nonneg hnn N
  have hω0 : 0 < latSymbol q := by
    by_contra! h
    have h1 : (N : ℝ) ^ 2 * latSymbol q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    have h2 : 0 < 1 / Real.pi ^ 2 := by positivity
    linarith
  set K := (C + 1) * χ N with hK
  have hK0 : 0 ≤ K := by positivity
  let g : ℕ → ℝ := fun s => K * (1 + (s : ℝ) ^ 2 / (N : ℝ) ^ 2)
  have hg : ∀ s, χ s ≤ g s := fun s => by
    have e : 0 ≤ (s : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
    have hCχ : 0 ≤ C * χ N := by positivity
    rcases le_total s N with h | h
    · have h1 : χ s ≤ χ N := boxSum_mono hnn h
      simp only [g, hK]
      nlinarith [mul_nonneg hCχ e, mul_nonneg hχ0 e]
    · have h1 := hsl β hβ hS N s hN h
      rw [div_pow] at h1
      simp only [g, hK]
      change χ s ≤ C * ((s : ℝ) ^ 2 / (N : ℝ) ^ 2) * χ N at h1
      nlinarith [mul_nonneg hCχ e, mul_nonneg hχ0 e]
  have h1 := sum_increment_le hg (m := fun s => scaleMult s q ^ 2)
    (fun s t h => pow_le_pow_left₀ (scaleMult_pos t q).le (scaleMult_anti q h) 2)
    (fun s => by positivity) R
  have h2 : ∑ s ∈ range (R + 1), increment g s * scaleMult s q ^ 2 =
      K * (1 + ((N : ℝ) ^ 2)⁻¹ *
        ∑ s ∈ range R, (2 * (s : ℝ) + 1) * scaleMult (s + 1) q ^ 2) := by
    rw [sum_range_succ', add_comm, mul_add, mul_sum, mul_sum]
    congr 1
    · simp [g, scaleMult]
    · refine sum_congr rfl fun s _ => ?_
      simp only [increment_succ, g]
      push_cast
      ring
  have h3 : ((N : ℝ) ^ 2)⁻¹ * ∑ s ∈ range R, (2 * (s : ℝ) + 1) * scaleMult (s + 1) q ^ 2 ≤
      Real.pi ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (sum_scaleMult_sq_le hω0 R) (by positivity)).trans ?_
    rw [← mul_inv, inv_le_comm₀ (by positivity) (by positivity), ← one_div]
    exact hω
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ K * (1 + Real.pi ^ 2) := by gcongr
    _ = (C + 1) * (1 + Real.pi ^ 2) / c * (c * χ N) := by rw [hK]; field_simp
    _ ≤ _ := by gcongr

end StatMech.Ising.Infrared.SlidingScale
