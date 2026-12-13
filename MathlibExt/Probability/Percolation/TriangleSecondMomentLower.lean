/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleClusterMoments
public import MathlibExt.Probability.Percolation.TriangleBALimit

/-!
# The second-moment lower bound under the triangle condition

This file proves `E_p[|C|²] ≥ c χ(p)³` near `p_c` under the triangle condition (`d ≥ 2`), which
discharges the named Prop `tcm_SecondMomentLowerBound` of `TriangleClusterMoments`, so the gap
exponent `Δ = 2` holds under the triangle condition alone.

## i. Overview

The route goes through the magnetization `M(p, h) = E_p[1 - e^{-h|C|}]` (`tmg_mag`) and the
Barsky–Aizenman bound `M(p_c, h) ≤ C √h`, proved from the triangle condition in
`TriangleBALimit` (`tbz_BA91Prop31`, `tba_barskyAizenmanMag`).

1. **Moments as tail sums** (section A). `|C| = ∑_{k ≥ 0} 1{|C| ≥ k + 1}` and
   `|C|² = ∑_{k ≥ 0} (2k + 1) 1{|C| ≥ k + 1}` in `[0, ∞]`, so
   `E|C| = ∑_k ℙ(|C| ≥ k + 1)` and `E|C|² = ∑_k (2k + 1) ℙ(|C| ≥ k + 1)`
   (`tsm_moment_one_eq`, `tsm_moment_two_eq`).
2. **Monotonicity in `p`** (section B). `ℙ_p(|C| ≥ j)` is a limit of finitely dependent increasing
   box events, so it is monotone in `p`, and so is `M(·, h)` (`tsm_tail_mono`, `tsm_mag_mono`).
3. **A second-order lower bound on `M`** (section C). The weight `(1 - e^{-h}) e^{-hk}` of
   `ℙ(|C| ≥ k + 1)` in `M` is at least `h - h² (2k + 1) / 2` (`tsm_weight_ge`), so below `p_c`
   `M(p, h) ≥ h χ(p) - (h² / 2) E_p[|C|²]` (`tsm_mag_ge`).
4. **The choice of `h`** (section D). With `M(p, h) ≤ M(p_c, h) ≤ C √h` and `√h = 2C / χ(p)`,
   `(h² / 2) E|C|² ≥ h χ - C √h = C √h`, i.e. `E|C|² ≥ χ³ / (4C²)`. The choice needs `h ≤ 1`, that
   is `χ(p) ≥ 2C`, which holds near `p_c` because `χ(p) ≥ (2d (p_c - p))⁻¹`.

No step uses a bound on the size of the triangle; the only input from the triangle condition is
`M(p_c, h) ≤ C √h`.

## ii. Key results

- `tsm_moment_one_eq`, `tsm_moment_two_eq` : the first two cluster moments as tail sums, no
  hypothesis
- `tsm_tail_mono`, `tsm_mag_mono` : `ℙ_p(|C| ≥ j)` and `M(p, h)` are monotone in `p`
- `tsm_mag_ge` : `h χ(p) - (h² / 2) E_p[|C|²] ≤ M(p, h)` for `0 ≤ p < p_c`, `0 < h ≤ 1`
- `tsm_secondMomentLowerBound` : **`tcm_SecondMomentLowerBound d` for `d ≥ 2`**, with
  `c = 1 / (4C²)`
- `tsm_gap_eq_two` : **`Δ = 2` from the triangle condition alone** (`d ≥ 2`)

## iii. References

- B. G. Nguyen, *Gap exponents for percolation processes with triangle condition*, J. Stat. Phys.
  49 (1987) 235–243
- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The first two moments as tail sums -/

section TailSums

/-- `e = ∑_{k ≥ 0} 1{e ≥ k + 1}` for `e ∈ ℕ∪{∞}`, in `[0, ∞]`. -/
theorem tsm_enat_eq_tsum (e : ℕ∞) :
    (e : ℝ≥0∞) = ∑' k : ℕ, if ((k + 1 : ℕ) : ℝ≥0∞) ≤ (e : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 := by
  induction e using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, le_top, ite_true]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    simp only [ENat.toENNReal_coe, Nat.cast_le]
    rw [tsum_eq_sum (s := Finset.range n) fun k hk => ite_eq_right (by simp at hk; omega),
      Finset.sum_congr rfl fun k hk => ite_eq_left (by simp at hk; omega)]
    simp

theorem tsm_sum_odd (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- `e² = ∑_{k ≥ 0} (2k + 1) 1{e ≥ k + 1}` for `e ∈ ℕ∪{∞}`, in `[0, ∞]`. -/
theorem tsm_enat_sq_eq_tsum (e : ℕ∞) :
    (e : ℝ≥0∞) ^ 2 = ∑' k : ℕ,
      if ((k + 1 : ℕ) : ℝ≥0∞) ≤ (e : ℝ≥0∞) then ((2 * k + 1 : ℕ) : ℝ≥0∞) else 0 := by
  induction e using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, le_top, ite_true]
    refine (top_unique ?_).symm
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) :=
          tsum_le_tsum fun k => by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  | coe n =>
    simp only [ENat.toENNReal_coe, Nat.cast_le]
    rw [tsum_eq_sum (s := Finset.range n) fun k hk => ite_eq_right (by simp at hk; omega),
      Finset.sum_congr rfl fun k hk => ite_eq_left (by simp at hk; omega), ← Nat.cast_sum,
      tsm_sum_odd]
    push_cast; ring

/-- `|C(0)| = (cluster of 0).encard`. -/
theorem tsm_clusterSize_eq (ω : ConfigSpace (Sym2 (Site d))) :
    tcm_clusterSize d ω = ((cluster d ω (origin d)).encard : ℝ≥0∞) := by
  unfold tcm_clusterSize
  have h : ∀ y, ({ω' | Connected d ω' (origin d) y}).indicator (fun _ => (1 : ℝ≥0∞)) ω =
      (cluster d ω (origin d)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : Connected d ω (origin d) y
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | Connected d ω' (origin d) y} from hy),
        Set.indicator_of_mem (show y ∈ cluster d ω (origin d) from hy)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | Connected d ω' (origin d) y} from hy),
        Set.indicator_of_notMem (show y ∉ cluster d ω (origin d) from hy)]
  simp_rw [h]
  rw [← tsum_subtype, ENNReal.tsum_set_one]

theorem tsm_measurableSet_ge (a : ℝ≥0∞) :
    MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | a ≤ tcm_clusterSize d ω} :=
  measurableSet_le measurable_const tcm_measurable_clusterSize

/-- `∫ c 1{|C| ≥ k + 1} dℙ_p = c ℙ_p(|C| ≥ k + 1)`. -/
theorem tsm_lintegral_ite {p : ℝ} (hp : p.toNNReal ≤ 1) (c : ℝ≥0∞) (k : ℕ) :
    ∫⁻ ω, (if ((k + 1 : ℕ) : ℝ≥0∞) ≤ tcm_clusterSize d ω then c else 0) ∂(tcm_mu d p) =
      c * ENNReal.ofReal (tbd_tail d p (k + 1)) := by
  have hfun : (fun ω => if ((k + 1 : ℕ) : ℝ≥0∞) ≤ tcm_clusterSize d ω then c else 0) =
      {ω | ((k + 1 : ℕ) : ℝ≥0∞) ≤ tcm_clusterSize d ω}.indicator (fun _ => c) := by
    ext ω; simp [Set.indicator_apply]
  rw [hfun, lintegral_indicator_const (tsm_measurableSet_ge _)]
  congr 1
  rw [tbd_tail, dite_eq_left hp, tcm_mu, dite_eq_left hp, ofReal_measureReal (measure_ne_top _ _)]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, tsm_clusterSize_eq]
  rw [← ENat.toENNReal_coe, ENat.toENNReal_le]

theorem tsm_measurable_ite (c : ℝ≥0∞) (k : ℕ) :
    Measurable fun ω : ConfigSpace (Sym2 (Site d)) =>
      if ((k + 1 : ℕ) : ℝ≥0∞) ≤ tcm_clusterSize d ω then c else 0 :=
  Measurable.ite (tsm_measurableSet_ge _) measurable_const measurable_const

/-- **`E_p|C| = ∑_k ℙ_p(|C| ≥ k + 1)`**, in `[0, ∞]`, no hypothesis on `p ∈ [0, 1]`. -/
theorem tsm_moment_one_eq {p : ℝ} (hp : p.toNNReal ≤ 1) :
    tcm_moment d p 1 = ∑' k : ℕ, ENNReal.ofReal (tbd_tail d p (k + 1)) := by
  rw [tcm_moment_eq_lintegral]
  have h : ∀ ω, tcm_clusterSize d ω ^ 1 = ∑' k : ℕ,
      if ((k + 1 : ℕ) : ℝ≥0∞) ≤ tcm_clusterSize d ω then (1 : ℝ≥0∞) else 0 := by
    intro ω; rw [pow_one, tsm_clusterSize_eq]; exact tsm_enat_eq_tsum _
  simp_rw [h]
  rw [lintegral_tsum fun k => (tsm_measurable_ite 1 k).aemeasurable]
  simp_rw [tsm_lintegral_ite hp, one_mul]

/-- **`E_p|C|² = ∑_k (2k + 1) ℙ_p(|C| ≥ k + 1)`**, in `[0, ∞]`, no hypothesis on `p ∈ [0, 1]`. -/
theorem tsm_moment_two_eq {p : ℝ} (hp : p.toNNReal ≤ 1) :
    tcm_moment d p 2 =
      ∑' k : ℕ, ENNReal.ofReal ((2 * k + 1 : ℝ) * tbd_tail d p (k + 1)) := by
  rw [tcm_moment_eq_lintegral]
  have h : ∀ ω, tcm_clusterSize d ω ^ 2 = ∑' k : ℕ,
      if ((k + 1 : ℕ) : ℝ≥0∞) ≤ tcm_clusterSize d ω then ((2 * k + 1 : ℕ) : ℝ≥0∞) else 0 := by
    intro ω; rw [tsm_clusterSize_eq]; exact tsm_enat_sq_eq_tsum _
  simp_rw [h]
  rw [lintegral_tsum fun k => (tsm_measurable_ite _ k).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [tsm_lintegral_ite hp, ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← ENNReal.ofReal_natCast]
  push_cast; rfl

end TailSums

/-! ## B. Monotonicity in `p` -/

section Mono

/-- **`ℙ_p(|C| ≥ j)` is monotone in `p`.** -/
theorem tsm_tail_mono {p q : ℝ} (hpq : p ≤ q) (hq1 : q ≤ 1) (j : ℕ) :
    tbd_tail d p j ≤ tbd_tail d q j := by
  have hp' : p.toNNReal ≤ 1 := by rw [Real.toNNReal_le_one]; exact hpq.trans hq1
  have hq' : q.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  exact le_of_tendsto_of_tendsto' (tmb_tendsto_tailEvent hp' j) (tmb_tendsto_tailEvent hq' j)
    fun n => realProb_mono_of_increasing_cylinder _ (tmb_tailEvent_isIncreasing _ j)
      (edgesWithinFinset (boxFinset d n)) (tmb_tailEvent_dependsOn _ j) hp' hq'
      (Real.toNNReal_le_toNNReal hpq)

/-- **`M(p, h)` is monotone in `p`.** -/
theorem tsm_mag_mono {p q : ℝ} (hpq : p ≤ q) (hq1 : q ≤ 1) {h : ℝ} (hh : 0 < h) :
    tmg_mag d p h ≤ tmg_mag d q h :=
  (tmg_summable d p hh).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (tsm_tail_mono hpq hq1 _) (tmg_weight_nonneg hh k))
    (tmg_summable d q hh)

end Mono

/-! ## C. The second-order lower bound on `M` -/

section MagLower

/-- `e^{-h} ≤ 1 - h + h² / 2` for `h ≥ 0`. -/
theorem tsm_exp_neg_le {h : ℝ} (hh : 0 ≤ h) : Real.exp (-h) ≤ 1 - h + h ^ 2 / 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg hh
  have hpos : 0 < 1 + h + h ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ hpos hq).trans ?_
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith [sq_nonneg (h ^ 2)]

/-- **The weight bound** `(1 - e^{-h}) e^{-hk} ≥ h - h² (2k + 1) / 2` for `0 < h ≤ 1`. -/
theorem tsm_weight_ge {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (k : ℕ) :
    h - h ^ 2 / 2 * (2 * k + 1) ≤ (1 - Real.exp (-h)) * Real.exp (-h) ^ k := by
  have hw := tmg_weight_nonneg hh k
  have h1 : h - h ^ 2 / 2 ≤ 1 - Real.exp (-h) := by linarith [tsm_exp_neg_le hh.le]
  have h2 : 1 - h * k ≤ Real.exp (-h) ^ k := by
    rw [← Real.exp_nat_mul]
    linarith [Real.add_one_le_exp ((k : ℝ) * -h)]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hk : 0 ≤ 1 - h * k
  · have h3 : (h - h ^ 2 / 2) * (1 - h * k) ≤ (1 - Real.exp (-h)) * Real.exp (-h) ^ k :=
      mul_le_mul h1 h2 hk (by nlinarith)
    nlinarith [mul_nonneg (mul_nonneg hh.le hh.le) (mul_nonneg hh.le hk0)]
  · push Not at hk
    nlinarith [mul_pos hh hh]

/-- **The second-order lower bound on the magnetization.** For `d ≥ 1`, `0 ≤ p < p_c` and
`0 < h ≤ 1`: `h χ(p) - (h² / 2) E_p[|C|²] ≤ M(p, h)`. -/
theorem tsm_mag_ge (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hpc : p < pc d) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) :
    h * tri_chi d p - h ^ 2 / 2 * (tcm_moment d p 2).toReal ≤ tmg_mag d p h := by
  have hp1 : p.toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]; exact hpc.le.trans (tri_pc_le_one d)
  set T : ℕ → ℝ := fun k => tbd_tail d p (k + 1) with hT
  have hT0 : ∀ k, 0 ≤ T k := fun k => tbd_tail_nonneg d p _
  -- first moment
  have hm1 : ∑' k, ENNReal.ofReal (T k) = ENNReal.ofReal (tri_chi d p) := by
    rw [← tsm_moment_one_eq hp1, tcm_moment_one, tcm_chiE_eq hd hp0 hpc]
  have hne1 : ∑' k, ENNReal.ofReal (T k) ≠ ⊤ := by rw [hm1]; exact ENNReal.ofReal_ne_top
  have hs1 : Summable T := by
    simpa [ENNReal.toReal_ofReal (hT0 _)] using ENNReal.summable_toReal hne1
  have hsum1 : ∑' k, T k = tri_chi d p := by
    have := congrArg ENNReal.toReal hm1
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (tri_chi_pos hd hp0 hpc).le] at this
    simpa [ENNReal.toReal_ofReal (hT0 _)] using this
  -- second moment
  set U : ℕ → ℝ := fun k => (2 * k + 1 : ℝ) * T k with hU
  have hU0 : ∀ k, 0 ≤ U k := fun k => mul_nonneg (by positivity) (hT0 k)
  have hm2 : ∑' k, ENNReal.ofReal (U k) = tcm_moment d p 2 := (tsm_moment_two_eq hp1).symm
  have hne2 : ∑' k, ENNReal.ofReal (U k) ≠ ⊤ := by
    rw [hm2]; exact (tcm_moment_lt_top hd hp0 hpc 2).ne
  have hs2 : Summable U := by
    simpa [ENNReal.toReal_ofReal (hU0 _)] using ENNReal.summable_toReal hne2
  have hsum2 : ∑' k, U k = (tcm_moment d p 2).toReal := by
    rw [← hm2, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    simp [ENNReal.toReal_ofReal (hU0 _)]
  -- compare termwise
  have hsL : Summable fun k => h * T k - h ^ 2 / 2 * U k :=
    (hs1.mul_left h).sub (hs2.mul_left (h ^ 2 / 2))
  have hle : ∀ k, h * T k - h ^ 2 / 2 * U k ≤
      (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_tail d p (k + 1) := by
    intro k
    have hw := tsm_weight_ge hh hh1 k
    have : h * T k - h ^ 2 / 2 * U k = (h - h ^ 2 / 2 * (2 * k + 1)) * T k := by
      simp only [hU]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hw (hT0 k)
  calc h * tri_chi d p - h ^ 2 / 2 * (tcm_moment d p 2).toReal
      = ∑' k, (h * T k - h ^ 2 / 2 * U k) := by
        rw [(hs1.mul_left h).tsum_sub (hs2.mul_left (h ^ 2 / 2)), tsum_mul_left, tsum_mul_left,
          hsum1, hsum2]
    _ ≤ tmg_mag d p h := hsL.tsum_le_tsum hle (tmg_summable d p hh)

end MagLower

/-! ## D. The second-moment lower bound and `Δ = 2` -/

section Main

/-- **The second-moment lower bound** `E_p[|C|²] ≥ χ(p)³ / (4C²)` near `p_c` under the triangle
condition, for `d ≥ 2`, where `M(p_c, h) ≤ C √h` (Barsky–Aizenman). This discharges
`tcm_SecondMomentLowerBound`. -/
theorem tsm_secondMomentLowerBound (hd : 2 ≤ d) : tcm_SecondMomentLowerBound d := by
  intro hT
  have hd0 : 0 < d := by omega
  obtain ⟨C, hC, hM⟩ := tba_barskyAizenmanMag hd (tbz_BA91Prop31 hd) hT
  have hpc0 : (0 : ℝ) < pc d := by exact_mod_cast pc_pos hd0
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hδ : 0 < 1 / (4 * d * C) := by positivity
  refine ⟨1 / (4 * C ^ 2), by positivity, max 0 ((pc d : ℝ) - 1 / (4 * d * C)),
    le_max_left _ _, max_lt hpc0 (by linarith), fun p hp hpc => ?_⟩
  have hp0 : 0 ≤ p := (le_max_left _ _).trans hp
  have hpp : (pc d : ℝ) - p ≤ 1 / (4 * d * C) := by
    have := (le_max_right _ _).trans hp; linarith
  have hgap : 0 < (pc d : ℝ) - p := sub_pos.mpr hpc
  set χ := tri_chi d p with hχdef
  have hχpos : 0 < χ := tri_chi_pos hd0 hp0 hpc
  -- `χ ≥ 2C`
  have hχ : 2 * C ≤ χ := by
    have hlow := tri_chi_ge_of_russoBK hd (tri_russoBKBound hd0) hp0 hpc
    have h1 : 2 * (d : ℝ) * ((pc d : ℝ) - p) ≤ (2 * C)⁻¹ := by
      calc 2 * (d : ℝ) * ((pc d : ℝ) - p) ≤ 2 * d * (1 / (4 * d * C)) :=
            mul_le_mul_of_nonneg_left hpp (by positivity)
        _ = (2 * C)⁻¹ := by field_simp; ring
    have h2 : 2 * C ≤ (2 * (d : ℝ) * ((pc d : ℝ) - p))⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by positivity)]; exact h1
    exact h2.trans hlow
  -- the choice `√h = s = 2C / χ`
  set s := 2 * C / χ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hχpos]; exact hχ
  have hsχ : s * χ = 2 * C := by rw [hs]; field_simp
  have hh : 0 < s ^ 2 := by positivity
  have hh1 : s ^ 2 ≤ 1 := by nlinarith
  have hsqrt : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs0.le
  have hup : tmg_mag d p (s ^ 2) ≤ C * s := by
    refine (tsm_mag_mono hpc.le (by exact_mod_cast pc_le_one) hh).trans ?_
    have := hM (s ^ 2) hh hh1
    rwa [hsqrt] at this
  have hlo := tsm_mag_ge hd0 hp0 hpc hh hh1
  set B := (tcm_moment d p 2).toReal with hB
  -- `s² χ - s⁴ B / 2 ≤ C s` and `s² χ = 2 C s`
  have key : 2 * C * s ≤ s ^ 4 * B := by
    have : s ^ 2 * χ = 2 * C * s := by rw [← hsχ]; ring
    nlinarith
  have hBs : 2 * C ≤ s ^ 3 * B := by
    have : s * (2 * C) ≤ s * (s ^ 3 * B) := by nlinarith
    exact le_of_mul_le_mul_left this hs0
  have hfin : tcm_moment d p 2 ≠ ⊤ := (tcm_moment_lt_top hd0 hp0 hpc 2).ne
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hχs : χ = 2 * C / s := by rw [hs]; field_simp
  rw [hχs]
  have : 1 / (4 * C ^ 2) * (2 * C / s) ^ 3 = 2 * C / s ^ 3 := by field_simp; ring
  rw [this, div_le_iff₀ (by positivity)]
  linarith

/-- **`Δ = 2` from the triangle condition alone** (`d ≥ 2`): there is `p₀ < p_c` such that for
every `k` there are `0 < c₁, c₂` with
`c₁ (p_c - p)^{-2} E[|C|^{k+1}] ≤ E[|C|^{k+2}] ≤ c₂ (p_c - p)^{-2} E[|C|^{k+1}]` on `[p₀, p_c)`. -/
theorem tsm_gap_eq_two (hd : 2 ≤ d) (hT : tri_TriangleCondition d) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc d ∧ ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ p : ℝ, p₀ ≤ p → p < pc d →
      ENNReal.ofReal (c₁ / ((pc d : ℝ) - p) ^ 2) * tcm_moment d p (k + 1) ≤
          tcm_moment d p (k + 2) ∧
        tcm_moment d p (k + 2) ≤
          ENNReal.ofReal (c₂ / ((pc d : ℝ) - p) ^ 2) * tcm_moment d p (k + 1) :=
  tcm_gap_eq_two hd hT (tsm_secondMomentLowerBound hd)

end Main

end Percolation

end StatMech
