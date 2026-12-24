/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BubbleNonGaussian

/-!
# Growth of `χ` faster than `n^{3/2}` gives a non-Gaussian limit field

For the critical Ising model on `ℤ³`, if `χ_n ≥ n^{3/2 + ε}` at infinitely many scales `n`, for some
`ε > 0`, then the bubble bound of `BubbleUrsell` holds at infinitely many scales
(`exists_bubbleBound_of_growth`), and some limit field is non-Gaussian on every nonzero nonnegative
test (`exists_nonGaussian_limitField`). Informally the hypothesis says `η < 1/2`, for
`G(x) ≈ |x|^{-1-η}`.

The growth of `χ` is a **hypothesis**. It is not proved in this library.

## Proof

If the bubble bound fails with every constant at all large scales, then
`B_{2n} - B_n ≤ K χ_n² / n³` is a small fraction of `B_n`, so `B_n ≤ D n^ε`. By Cauchy–Schwarz
`χ_n² ≤ (2n+1)³ B_n ≤ 27 D n^{3+ε}`, against the growth `χ_n² ≥ n^{3+2ε}`.

Compare the choice of scales with exponent `13/8 > 3/2` in Section 5 of T. C. Huang (Hexagon
preprint 2612.01421v1, not refereed), where the remaining scales need a different argument.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset ProbabilityTheory
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.AngularInduction (two_lt_three)

lemma critBubble_mono {m n : ℕ} (h : m ≤ n) : critBubble m ≤ critBubble n :=
  sum_le_sum_of_subset_of_nonneg (symBox_mono h) fun _ _ _ => sq_nonneg _

/-- Cauchy–Schwarz: `χ_n² ≤ (2n+1)³ B_n`. -/
lemma chi_sq_le (n : ℕ) : chi 3 n ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 3 * critBubble n := by
  rw [← card_symBox_real]
  exact sq_sum_le_card_mul_sum_sq

/-- The bubble between the scales `n` and `2n` is at most `K χ_n² / n³`. -/
lemma critBubble_two_mul_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 * (critBubble (2 * n) - critBubble n) ≤ 125 * 27 ^ 2 * chi 3 n ^ 2 := by
  classical
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : symBox 3 n ⊆ symBox 3 (2 * n) := symBox_mono (by omega)
  have h1 : critBubble (2 * n) - critBubble n =
      ∑ x ∈ symBox 3 (2 * n) \ symBox 3 n, critG 3 x ^ 2 := by
    rw [critBubble, critBubble, ← sum_sdiff hsub, add_sub_cancel_right]
  have h2 : ∑ x ∈ symBox 3 (2 * n) \ symBox 3 n, critG 3 x ^ 2 ≤
      ((symBox 3 (2 * n)).card : ℝ) * (27 * (chi 3 n / (n : ℝ) ^ 3)) ^ 2 := by
    refine (sum_le_card_nsmul _ _ _ fun x hx => pow_le_pow_left₀
      (critG_nonneg (by norm_num) x) (critG_le_of_far hn fun h =>
        (mem_sdiff.mp hx).2 (symBox_mono (Nat.sub_le n 1) h)) 2).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact sdiff_subset
  rw [card_symBox_real] at h2
  have h3 : (2 * ((2 * n : ℕ) : ℝ) + 1) ^ 3 ≤ 125 * (n : ℝ) ^ 3 := by
    push_cast
    calc (2 * (2 * (n : ℝ)) + 1) ^ 3 ≤ (5 * (n : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  rw [h1]
  calc _ ≤ (n : ℝ) ^ 3 * (125 * (n : ℝ) ^ 3 * (27 * (chi 3 n / (n : ℝ) ^ 3)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = _ := by field_simp

/-- If the bubble at most doubles its exponent-`ε` share at every large scale, `B_n ≤ D n^ε`. -/
lemma critBubble_le_rpow {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ n, N ≤ n → critBubble (2 * n) ≤ 2 ^ ε * critBubble n) (n : ℕ) (hn : N ≤ n) :
    critBubble n ≤ critBubble (2 * N) * ((n : ℝ) - 1) ^ ε := by
  have hD : 0 ≤ critBubble (2 * N) := zero_le_one.trans (one_le_critBubble _)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n (2 * N) with h2 | h2
    · have h1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
        linarith
      exact (critBubble_mono h2).trans (le_mul_of_one_le_right hD (Real.one_le_rpow h1 hε.le))
    · set m := (n + 1) / 2 with hm
      have a1 : N ≤ m := by omega
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hmn : 2 * ((m : ℝ) - 1) ≤ (n : ℝ) - 1 := by
        have : 2 * m ≤ n + 1 := by omega
        have : 2 * (m : ℝ) ≤ n + 1 := by exact_mod_cast this
        linarith
      calc critBubble n ≤ critBubble (2 * m) := critBubble_mono (by omega)
        _ ≤ 2 ^ ε * critBubble m := h m a1
        _ ≤ 2 ^ ε * (critBubble (2 * N) * ((m : ℝ) - 1) ^ ε) :=
            mul_le_mul_of_nonneg_left (ih m (by omega) a1) (by positivity)
        _ = critBubble (2 * N) * (2 * ((m : ℝ) - 1)) ^ ε := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) hmn hε.le) hD

/-- **Growth of `χ` faster than `n^{3/2}` gives the bubble bound** at infinitely many scales. -/
theorem exists_bubbleBound_of_growth {ε : ℝ} (hε : 0 < ε)
    (h : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (3 / 2 + ε) ≤ chi 3 n) :
    ∃ C : ℝ, ∃ᶠ n in atTop, BubbleBound C n := by
  by_contra hcon
  simp only [not_exists, not_frequently] at hcon
  have hδ : (0 : ℝ) < 2 ^ ε - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hcon (125 * 27 ^ 2 / (2 ^ ε - 1)))
  set N := max N₀ 2
  have hstep : ∀ n, N ≤ n → critBubble (2 * n) ≤ 2 ^ ε * critBubble n := fun n hn => by
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 3 := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have h1 := critBubble_two_mul_le (n := n) (by omega)
    have h2 := (not_le.mp (hN₀ n ((le_max_left _ _).trans hn))).le
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h2
    refine le_of_mul_le_mul_left ?_ hn0
    linarith
  have hB := critBubble_le_rpow hε (le_max_right N₀ 2) hstep
  set D := critBubble (2 * N)
  have hD : 0 < D := one_pos.trans_le (one_le_critBubble _)
  have hlim : ∀ᶠ n : ℕ in atTop, 27 * D < (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨n, hn, hn1, hn2⟩ := (h.and_eventually (hlim.and (eventually_ge_atTop N))).exists
  have hn0 : (1 : ℝ) ≤ n := by
    exact_mod_cast (by have := le_max_right N₀ 2; omega : 1 ≤ n)
  have hnp : (0 : ℝ) < n := by linarith
  have h1 : ((n : ℝ) ^ (3 / 2 + ε)) ^ 2 ≤ chi 3 n ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
  have h2 : ((n : ℝ) ^ (3 / 2 + ε)) ^ 2 = (n : ℝ) ^ 3 * (n : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hnp, ← Real.rpow_add hnp,
      ← Real.rpow_natCast, ← Real.rpow_mul hnp.le]
    congr 1; push_cast; ring
  have h3 : (2 * (n : ℝ) + 1) ^ 3 ≤ 27 * (n : ℝ) ^ 3 := by
    calc (2 * (n : ℝ) + 1) ^ 3 ≤ (3 * (n : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have h4 : critBubble n ≤ D * (n : ℝ) ^ ε := (hB n hn2).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hε.le) hD.le)
  have h5 : chi 3 n ^ 2 ≤ 27 * (n : ℝ) ^ 3 * (D * (n : ℝ) ^ ε) := (chi_sq_le n).trans
    (mul_le_mul h3 h4 (zero_le_one.trans (one_le_critBubble _)) (by positivity))
  rw [h2] at h1
  have h6 : (n : ℝ) ^ 3 * (n : ℝ) ^ ε * (27 * D) < (n : ℝ) ^ 3 * (n : ℝ) ^ ε * (n : ℝ) ^ ε :=
    mul_lt_mul_of_pos_left hn1 (by positivity)
  linarith

/-- **Conditional existence of a non-Gaussian limit field.** If `χ_n ≥ n^{3/2 + ε}` at infinitely
many scales, then along some sequence of scales the critical 3D Ising model has a limit field `X`
with `X(f)` not Gaussian for every nonzero nonnegative test `f`. -/
theorem exists_nonGaussian_limitField {ε : ℝ} (hε : 0 < ε)
    (h : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (3 / 2 + ε) ≤ chi 3 n) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Test 3 → ℝ)), Tendsto φ atTop atTop ∧
      IsFieldLimit φ μ ∧ ∀ f : Test 3, (∀ y, 0 ≤ f y) → f ≠ 0 →
        ¬ IsGaussian ((μ : Measure (Test 3 → ℝ)).map fun X => X f) := by
  obtain ⟨C, hC⟩ := exists_bubbleBound_of_growth hε h
  obtain ⟨ψ, hψ, hB⟩ := extraction_of_frequently_atTop hC
  obtain ⟨θ, μ, hθ, hμ⟩ := exists_isFieldLimit two_lt_three hψ.tendsto_atTop
  have hφ : Tendsto (ψ ∘ θ) atTop atTop := hψ.tendsto_atTop.comp hθ
  exact ⟨ψ ∘ θ, μ, hφ, hμ, fun f hf0 hf => not_isGaussian_of_bubbleBound hμ hφ
    ⟨C, (Eventually.of_forall fun j => hB (θ j)).frequently⟩ hf0 hf⟩

end StatMech.Ising.Scaling.Field
