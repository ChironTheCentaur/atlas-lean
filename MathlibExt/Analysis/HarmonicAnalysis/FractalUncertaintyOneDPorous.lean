/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
public import WantedExt.Analysis.FractalUncertaintyWanted

/-!
# One-dimensional Cantor sets are porous

For a base `M ≥ 2` and an alphabet `A ⊆ {0, …, M - 1}` that misses a digit, let `N = M^k` and
let `cantorNbhd M A k = ⋃_{x ∈ C_k} [x/N, (x+1)/N] ⊆ ℝ` be the `N⁻¹`-neighbourhood of the
rescaled discrete Cantor set `C_k / N` (`cantorSet` from `FractalUncertaintyOneD`). We show that
it is porous at every scale between `2M/N` and `1`, with the explicit constant `ν = 1/(8M²)`:

* `exists_gap_cantorNbhd`: every interval `[lo, lo + R]` with `2M/N < R < 1` contains a point `c`
  whose `R/(8M²)`-neighbourhood misses `cantorNbhd M A k`;
* `porousOnLines_cantorNbhdEuclid` / `porousOnBalls_cantorNbhdEuclid`: the same set, viewed in
  `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, is `1/(8M²)`-porous on lines and on balls from scale `2M/N` to
  `1`, in the sense of `FractalUncertaintyWanted.FractalUncertainty.PorousOnLines` /
  `PorousOnBalls`.

The gap is the level-`(j+1)` cell with a missing last digit inside a level-`j` cell contained in
the interval, where `M^{-j}` is the largest cell size `≤ R/2`.
-/

@[expose] public section

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

open MathlibExt.Analysis.FractalUncertaintyWanted.FractalUncertainty

variable {M : ℕ} {A : Finset ℕ}

section Digits

theorem mod_mem_of_mem_cantorSet_succ (hA : ∀ a ∈ A, a < M) {s x : ℕ}
    (hx : x ∈ cantorSet M A (s + 1)) : x % M ∈ A := by
  simp only [cantorSet, Finset.mem_image, Finset.mem_product] at hx
  obtain ⟨⟨a, y⟩, ⟨ha, _⟩, rfl⟩ := hx
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hA a ha)]
  exact ha

/-- Every base-`M` digit of an element of `C_k` lies in `A`. -/
theorem digit_mem_of_mem_cantorSet (hA : ∀ a ∈ A, a < M) {k t x : ℕ} (ht : t < k)
    (hx : x ∈ cantorSet M A k) : x / M ^ t % M ∈ A := by
  obtain ⟨s, rfl⟩ : ∃ s, k = t + (s + 1) := ⟨k - t - 1, by omega⟩
  rw [cantorSet_add] at hx
  simp only [Finset.mem_image, Finset.mem_product] at hx
  obtain ⟨⟨x₀, x₁⟩, ⟨hx₀, hx₁⟩, rfl⟩ := hx
  have h0 := lt_of_mem_cantorSet hA hx₀
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h0), Nat.div_eq_of_lt h0, zero_add]
  exact mod_mem_of_mem_cantorSet_succ hA hx₁

end Digits

/-- **Neighbourhood of the rescaled Cantor set.** `⋃_{x ∈ C_k} [x/M^k, (x+1)/M^k] ⊆ ℝ`. -/
noncomputable def cantorNbhd (M : ℕ) (A : Finset ℕ) (k : ℕ) : Set ℝ :=
  ⋃ x ∈ cantorSet M A k, Set.Icc ((x : ℝ) / (M : ℝ) ^ k) (((x : ℝ) + 1) / (M : ℝ) ^ k)

section Gap

/-- Points of `cantorNbhd` stay at distance `≥ s/2` from the centre of a level-`(j+1)` cell
whose last digit is missing (`s = M^{-(j+1)}`). -/
theorem half_le_abs_sub_of_mem (hA : ∀ a ∈ A, a < M) (hM : 1 ≤ M) {k j : ℕ} (hjk : j + 1 ≤ k)
    {b : ℕ} (hbA : b ∉ A) (hbM : b < M) (m : ℤ) {z : ℝ} (hz : z ∈ cantorNbhd M A k) :
    1 / (2 * (M : ℝ) ^ (j + 1)) ≤
      |z - ((b : ℤ) + M * m + 1 / 2 : ℝ) / (M : ℝ) ^ (j + 1)| := by
  simp only [cantorNbhd, Set.mem_iUnion, Set.mem_Icc] at hz
  obtain ⟨x, hx, hz1, hz2⟩ := hz
  set t := k - (j + 1) with ht
  have hkt : k = (j + 1) + t := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMt : 0 < M ^ t := pow_pos (by omega : 0 < M) t
  set q := x / M ^ t with hq
  have hqA : q % M ∈ A := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have : k = j + 1 := by omega
      have hx' : x ∈ cantorSet M A (j + 1) := this ▸ hx
      have := digit_mem_of_mem_cantorSet hA (show 0 < j + 1 by omega) hx'
      simpa [hq, h0] using this
    · exact digit_mem_of_mem_cantorSet hA (show t < k by omega) hx
  -- `q ≠ b + M m` as integers
  have hne : (q : ℤ) ≠ (b : ℤ) + M * m := by
    intro h
    have h1 : ((q : ℤ) % M) = (b : ℤ) % M := by rw [h, Int.add_mul_emod_self_left]
    have h2 : (b : ℤ) % M = b := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hbM)
    have h3 : ((q % M : ℕ) : ℤ) = b := by push_cast; rw [h1, h2]
    have : q % M = b := by exact_mod_cast h3
    exact hbA (this ▸ hqA)
  -- `q M^t ≤ x < (q+1) M^t`
  have hlow : q * M ^ t ≤ x := Nat.div_mul_le_self x (M ^ t)
  have hhigh : x + 1 ≤ (q + 1) * M ^ t := by
    have := Nat.lt_succ_iff.mpr (le_refl x)
    have h := Nat.div_add_mod x (M ^ t)
    have hm := Nat.mod_lt x hMt
    nlinarith
  have hN : (M : ℝ) ^ k = (M : ℝ) ^ (j + 1) * (M : ℝ) ^ t := by rw [hkt, pow_add]
  have hs : (0 : ℝ) < (M : ℝ) ^ (j + 1) := by positivity
  have hMt' : (0 : ℝ) < (M : ℝ) ^ t := by positivity
  have hlowR : (q : ℝ) / (M : ℝ) ^ (j + 1) ≤ z := by
    refine le_trans ?_ hz1
    rw [hN, div_le_div_iff₀ hs (by positivity)]
    have : (q : ℝ) * (M : ℝ) ^ t ≤ x := by exact_mod_cast hlow
    nlinarith
  have hhighR : z ≤ ((q : ℝ) + 1) / (M : ℝ) ^ (j + 1) := by
    refine le_trans hz2 ?_
    rw [hN, div_le_div_iff₀ (by positivity) hs]
    have : ((x : ℝ) + 1) ≤ ((q : ℝ) + 1) * (M : ℝ) ^ t := by exact_mod_cast hhigh
    nlinarith
  set p : ℤ := (b : ℤ) + M * m with hp
  have hpR : ((b : ℤ) + M * m + 1 / 2 : ℝ) = (p : ℝ) + 1 / 2 := by rw [hp]; push_cast; ring
  rw [hpR]
  have e1 : ((p : ℝ) + 1 / 2) / (M : ℝ) ^ (j + 1) - (p : ℝ) / (M : ℝ) ^ (j + 1) =
      1 / (2 * (M : ℝ) ^ (j + 1)) := by field_simp; ring
  have e2 : ((p : ℝ) + 1) / (M : ℝ) ^ (j + 1) - ((p : ℝ) + 1 / 2) / (M : ℝ) ^ (j + 1) =
      1 / (2 * (M : ℝ) ^ (j + 1)) := by field_simp; ring
  have hpos : 0 < 1 / (2 * (M : ℝ) ^ (j + 1)) := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
    have hz' : z ≤ (p : ℝ) / (M : ℝ) ^ (j + 1) :=
      le_trans hhighR ((div_le_div_iff_of_pos_right hs).mpr h1)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h1 : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hgt
    have hz' : ((p : ℝ) + 1) / (M : ℝ) ^ (j + 1) ≤ z :=
      le_trans ((div_le_div_iff_of_pos_right hs).mpr h1) hlowR
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- **Gaps at every scale.** Every interval `[lo, lo + R]` with `2M/M^k < R < 1` contains a point
whose `R/(8M²)`-neighbourhood misses `cantorNbhd M A k`. -/
theorem exists_gap_cantorNbhd (hA : ∀ a ∈ A, a < M) (hM : 2 ≤ M) (hAM : A.card < M) {k : ℕ}
    {R : ℝ} (hR0 : 2 * (M : ℝ) / (M : ℝ) ^ k < R) (hR1 : R < 1) (lo : ℝ) :
    ∃ c ∈ Set.Icc lo (lo + R), ∀ z : ℝ, |z - c| ≤ R / (8 * (M : ℝ) ^ 2) →
      z ∉ cantorNbhd M A k := by
  obtain ⟨b, hbM, hbA⟩ := exists_missing_digit hAM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hRpos : 0 < R := lt_trans (by positivity) hR0
  -- `k ≥ 1`
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with _ | k
    · exfalso
      simp only [pow_zero, div_one] at hR0
      linarith
    · exact ⟨k, rfl⟩
  -- the level `j`: least with `M^{-j} ≤ R/2`
  have hex : ∃ j : ℕ, 1 / (M : ℝ) ^ j ≤ R / 2 := by
    refine ⟨k, ?_⟩
    rw [pow_succ] at hR0
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 * (M : ℝ) / ((M : ℝ) ^ k * M) = 2 / (M : ℝ) ^ k := by field_simp
    rw [this, div_lt_iff₀ (by positivity)] at hR0
    linarith
  classical
  set j := Nat.find hex with hjdef
  have hj : 1 / (M : ℝ) ^ j ≤ R / 2 := Nat.find_spec hex
  have hjk : j ≤ k := Nat.find_min' hex (by
    rw [pow_succ] at hR0
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 * (M : ℝ) / ((M : ℝ) ^ k * M) = 2 / (M : ℝ) ^ k := by field_simp
    rw [this, div_lt_iff₀ (by positivity)] at hR0
    linarith)
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exfalso
      rw [h0, pow_zero] at hj
      linarith
    · exact ⟨j - 1, by omega⟩
  have hjm : R / 2 < 1 / (M : ℝ) ^ i := by
    have := Nat.find_min hex (show i < j by omega)
    push Not at this
    exact this
  -- the cell
  set m : ℤ := ⌈lo * (M : ℝ) ^ j⌉ with hm
  set c : ℝ := ((b : ℤ) + M * m + 1 / 2 : ℝ) / (M : ℝ) ^ (j + 1) with hc
  have hMj : (0 : ℝ) < (M : ℝ) ^ j := by positivity
  have hm1 : lo * (M : ℝ) ^ j ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < lo * (M : ℝ) ^ j + 1 := Int.ceil_lt_add_one _
  have hcm : c = (m : ℝ) / (M : ℝ) ^ j + ((b : ℝ) + 1 / 2) / (M : ℝ) ^ (j + 1) := by
    rw [hc, pow_succ]; push_cast; field_simp; ring
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · rw [hcm]
    have h1 : lo ≤ (m : ℝ) / (M : ℝ) ^ j := by rw [le_div_iff₀ hMj]; exact hm1
    have h2 : 0 ≤ ((b : ℝ) + 1 / 2) / (M : ℝ) ^ (j + 1) := by positivity
    linarith
  · rw [hcm]
    have hb' : (b : ℝ) + 1 / 2 ≤ M := by
      have : (b : ℝ) + 1 ≤ M := by exact_mod_cast hbM
      linarith
    have h1 : ((b : ℝ) + 1 / 2) / (M : ℝ) ^ (j + 1) ≤ 1 / (M : ℝ) ^ j := by
      rw [pow_succ, div_le_div_iff₀ (by positivity) hMj]
      nlinarith
    have h2 : (m : ℝ) / (M : ℝ) ^ j < lo + 1 / (M : ℝ) ^ j := by
      rw [div_lt_iff₀ hMj, add_mul, one_div_mul_cancel hMj.ne']
      linarith
    linarith
  · intro z hz hmem
    have hgap := half_le_abs_sub_of_mem hA (by omega) (show j + 1 ≤ k + 1 by omega) hbA hbM m hmem
    rw [← hc] at hgap
    -- `R/(8M²) < 1/(2 M^{j+1})`
    have hlt : R / (8 * (M : ℝ) ^ 2) < 1 / (2 * (M : ℝ) ^ (j + 1)) := by
      rw [hi]
      have hMi : (0 : ℝ) < (M : ℝ) ^ i := by positivity
      have h' : R * (M : ℝ) ^ i < 2 := by
        have := hjm
        rw [lt_div_iff₀ hMi] at this
        linarith
      have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have e : (M : ℝ) ^ (i + 1 + 1) = (M : ℝ) ^ i * M ^ 2 := by ring
      rw [e]
      nlinarith [mul_lt_mul_of_pos_right h' hM2]
    linarith

end Gap

section Euclid

/-- The set `cantorNbhd M A k` viewed in `ℝ¹ = EuclideanSpace ℝ (Fin 1)`. -/
def cantorNbhdEuclid (M : ℕ) (A : Finset ℕ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z | z 0 ∈ cantorNbhd M A k}

theorem dist_eq_abs_fin_one (z w : EuclideanSpace ℝ (Fin 1)) : dist z w = |z 0 - w 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq (dist_nonneg), Real.dist_eq]

theorem closedBall_inter_cantorNbhdEuclid_eq_empty {k : ℕ} {R c : ℝ}
    (hc : ∀ z : ℝ, |z - c| ≤ R / (8 * (M : ℝ) ^ 2) → z ∉ cantorNbhd M A k)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = c) :
    Metric.closedBall x (1 / (8 * (M : ℝ) ^ 2) * R) ∩ cantorNbhdEuclid M A k = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, cantorNbhdEuclid, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hz
  apply hc
  rw [dist_eq_abs_fin_one, hx] at hz
  calc |z 0 - c| ≤ 1 / (8 * (M : ℝ) ^ 2) * R := hz
    _ = R / (8 * (M : ℝ) ^ 2) := by ring

/-- **Porosity on lines.** The neighbourhood of the rescaled Cantor set is `1/(8M²)`-porous on lines
from scale `2M/M^k` to `1`. -/
theorem porousOnLines_cantorNbhdEuclid (hA : ∀ a ∈ A, a < M) (hM : 2 ≤ M) (hAM : A.card < M)
    (k : ℕ) :
    PorousOnLines (1 / (8 * (M : ℝ) ^ 2)) (2 * (M : ℝ) / (M : ℝ) ^ k) 1
      (cantorNbhdEuclid M A k) := by
  intro R hR y₁ y₂ hy
  rw [dist_eq_abs_fin_one] at hy
  obtain ⟨c, hcI, hc⟩ := exists_gap_cantorNbhd hA hM hAM hR.1 hR.2 (min (y₁ 0) (y₂ 0))
  have hmax : min (y₁ 0) (y₂ 0) + R = max (y₁ 0) (y₂ 0) := by
    rw [← hy]
    rcases le_total (y₁ 0) (y₂ 0) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]; ring
  rw [hmax] at hcI
  have hseg : c ∈ segment ℝ (y₁ 0) (y₂ 0) := by
    rw [segment_eq_uIcc]; exact hcI
  obtain ⟨s, t, hs, ht, hst, hcst⟩ := hseg
  refine ⟨s • y₁ + t • y₂, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
  apply closedBall_inter_cantorNbhdEuclid_eq_empty hc
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← hcst, smul_eq_mul, smul_eq_mul]

/-- **Porosity on balls.** The neighbourhood of the rescaled Cantor set is `1/(8M²)`-porous on balls
from scale `2M/M^k` to `1`. -/
theorem porousOnBalls_cantorNbhdEuclid (hA : ∀ a ∈ A, a < M) (hM : 2 ≤ M) (hAM : A.card < M)
    (k : ℕ) :
    PorousOnBalls (1 / (8 * (M : ℝ) ^ 2)) (2 * (M : ℝ) / (M : ℝ) ^ k) 1
      (cantorNbhdEuclid M A k) := by
  intro y R hR
  obtain ⟨c, hcI, hc⟩ := exists_gap_cantorNbhd hA hM hAM hR.1 hR.2 (y 0 - R / 2)
  let e₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ => 1
  have he₁ : e₁ 0 = 1 := rfl
  set x : EuclideanSpace ℝ (Fin 1) := y + (c - y 0) • e₁ with hxdef
  have hx0 : x 0 = c := by
    simp only [hxdef, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₁, mul_one]
    ring
  refine ⟨x, ?_, closedBall_inter_cantorNbhdEuclid_eq_empty hc hx0⟩
  rw [Metric.mem_closedBall, dist_eq_abs_fin_one, hx0, abs_le]
  constructor <;> linarith [hcI.1, hcI.2]

end Euclid

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
