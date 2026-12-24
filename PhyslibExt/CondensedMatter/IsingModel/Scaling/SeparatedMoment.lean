/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit

/-!
# The Limit Two-Point Moment does not Vanish on Separated Tests

Along the spread scales `2 χ_n ≤ χ_{4n}` (`SpreadScale`) the two-point function keeps a fixed share
of its mass in the annulus `n < ‖x‖_∞ ≤ 4n`. Hence, for `f, g ≥ 0` with `f = 1` on
`‖y‖_∞ ≤ 1/8` and `g = 1` on `3/4 ≤ ‖y‖_∞ ≤ 5`,

  `⟨Φ_n(f) Φ_n(g)⟩_{β_c} ≥ 8^{-d}`   (`fieldMoment_two_ge`),

and the same bound holds for `isingMoment` (`isingMoment_two_ge`) along any moment scales infinitely
many of which are spread; `spreadScales` is such a sequence. For other scales it is not proved.
The tests `innerTest` and `annulusTest` are continuous, box-supported and have supports at
distance at least `1/4` (`isingMoment_separated_pos`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-- The two-point lattice moment as a double sum of the critical two-point function. -/
theorem fieldMoment_two_eq (hd : 2 < d) (n : ℕ) (A : Fin 2 → ℕ) (t : Fin 2 → (Fin d → ℝ) → ℝ) :
    fieldMoment d n 2 A t =
      (∑ x ∈ symBox d (A 0 * n), ∑ y ∈ symBox d (A 1 * n),
        testWeights n (t 0) x * testWeights n (t 1) y * critG d (x - y)) / fieldNorm d n ^ 2 := by
  have hint : ∀ (c : ℝ) (x y : Site d),
      Integrable (fun ω => c * (spin ω x * spin ω y)) (critFree d) := fun c x y =>
    (freeState_integrable_of_continuous (continuous_spin_mul_spin x y)).const_mul c
  have e : ∀ ω, ∏ i, latticeField d (A i) n (t i) ω =
      (∑ x ∈ symBox d (A 0 * n), ∑ y ∈ symBox d (A 1 * n),
        testWeights n (t 0) x * testWeights n (t 1) y * (spin ω x * spin ω y)) /
          fieldNorm d n ^ 2 := fun ω => by
    rw [Fin.prod_univ_two]
    simp only [latticeField, rescaledSum, latticeWeighted]
    rw [div_mul_div_comm, ← sq, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [fieldMoment, e]
  rw [integral_div, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint _ x y]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hint _ x y]
  exact sum_congr rfl fun y _ => by rw [integral_const_mul, criticalTwoPoint_eq_integral hd]

/-- **Lower bound for separated tests at a spread scale.** -/
theorem fieldMoment_two_ge (hd : 2 < d) {n : ℕ} (hn : 1 ≤ n) (hs : SpreadScale d n)
    {A : Fin 2 → ℕ} (hA0 : 1 ≤ A 0) (hA1 : 5 ≤ A 1) {t : Fin 2 → (Fin d → ℝ) → ℝ}
    (h0 : ∀ i y, 0 ≤ t i y) (hf : ∀ y, ‖y‖ ≤ 1 / 8 → t 0 y = 1)
    (hg : ∀ y, 3 / 4 ≤ ‖y‖ → ‖y‖ ≤ 5 → t 1 y = 1) :
    (1 / 8 : ℝ) ^ d ≤ fieldMoment d n 2 A t := by
  classical
  have hG := critG_nonneg (d := d) (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hχ : 0 < boxSum (critG d) n := critical_boxSum_pos (by omega) n
  have hD2 : fieldNorm d n ^ 2 = (n : ℝ) ^ d * boxSum (critG d) n := Real.sq_sqrt (by positivity)
  have hcoord : ∀ (x : Site d) (i : Fin d), |scalePt n x i| = |(x i : ℝ)| / n := fun x i => by
    simp [scalePt, abs_div]
  set m := n / 8
  have hm : (m : ℝ) ≤ n / 8 := Nat.cast_div_le
  set Z := symBox d (4 * n) \ symBox d n
  have hZ : boxSum (critG d) n ≤ ∑ z ∈ Z, critG d z := by
    have h := sum_sdiff (f := critG d) (symBox_mono (d := d) (show n ≤ 4 * n by omega))
    unfold SpreadScale boxSum at hs
    unfold boxSum
    linarith
  have hx1 : ∀ x ∈ symBox d m, ∀ i, |(x i : ℝ)| ≤ n / 8 := fun x hx i =>
    le_trans (by exact_mod_cast mem_symBox.mp hx i) hm
  have hinner : ∀ x ∈ symBox d m, boxSum (critG d) n ≤
      ∑ y ∈ symBox d (A 1 * n),
        testWeights n (t 0) x * testWeights n (t 1) y * critG d (x - y) := by
    intro x hx
    have hfx : testWeights n (t 0) x = 1 := by
      refine hf _ ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_)
      rw [Real.norm_eq_abs, hcoord, div_le_iff₀ hnpos]
      linarith [hx1 x hx i]
    have hinj : Set.InjOn (fun z : Site d => x - z) Z := fun a _ b _ h => sub_right_injective h
    have hy : ∀ z ∈ Z, x - z ∈ symBox d (A 1 * n) ∧ testWeights n (t 1) (x - z) = 1 := by
      intro z hz
      obtain ⟨hz4, hz1⟩ := mem_sdiff.mp hz
      have hz4' : ∀ i, |(z i : ℝ)| ≤ 4 * n := fun i => by exact_mod_cast mem_symBox.mp hz4 i
      have hup : ∀ i, |((x - z) i : ℝ)| ≤ 5 * n := fun i => by
        have := abs_sub (x i : ℝ) (z i)
        have := hx1 x hx i
        have := hz4' i
        push_cast [Pi.sub_apply]
        linarith
      refine ⟨mem_symBox.mpr fun i => ?_, hg _ ?_ ?_⟩
      · have h5 : (5 : ℝ) * n ≤ ((A 1 * n : ℕ) : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) hnpos.le
        exact_mod_cast (hup i).trans h5
      · simp only [mem_symBox, not_forall, not_le] at hz1
        obtain ⟨i, hi⟩ := hz1
        have hi' : (n : ℝ) < |(z i : ℝ)| := by exact_mod_cast hi
        refine le_trans ?_ (norm_le_pi_norm (scalePt n (x - z)) i)
        rw [Real.norm_eq_abs, hcoord, le_div_iff₀ hnpos]
        have h1 := abs_sub_abs_le_abs_sub (z i : ℝ) (x i)
        have := hx1 x hx i
        rw [abs_sub_comm] at h1
        push_cast [Pi.sub_apply]
        linarith
      · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
        rw [Real.norm_eq_abs, hcoord, div_le_iff₀ hnpos]
        exact hup i
    calc boxSum (critG d) n ≤ ∑ z ∈ Z, critG d z := hZ
      _ = ∑ y ∈ Z.image (fun z => x - z),
            testWeights n (t 0) x * testWeights n (t 1) y * critG d (x - y) := by
          rw [sum_image hinj]
          exact sum_congr rfl fun z hz => by rw [hfx, (hy z hz).2, sub_sub_cancel]; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr fun z hz => (hy z hz).1)
          fun y _ _ => mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (hG _)
  rw [fieldMoment_two_eq hd, hD2, le_div_iff₀ (by positivity)]
  have hcount : (1 / 8 : ℝ) ^ d * (n : ℝ) ^ d ≤ ((symBox d m).card : ℝ) := by
    rw [card_symBox, ← mul_pow, Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have : n ≤ 8 * (2 * m + 1) := by omega
    have : (n : ℝ) ≤ 8 * ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc (1 / 8 : ℝ) ^ d * ((n : ℝ) ^ d * boxSum (critG d) n)
      ≤ (symBox d m).card * boxSum (critG d) n := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcount hχ.le
    _ = ∑ _x ∈ symBox d m, boxSum (critG d) n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ symBox d m, ∑ y ∈ symBox d (A 1 * n),
          testWeights n (t 0) x * testWeights n (t 1) y * critG d (x - y) := sum_le_sum hinner
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (symBox_mono (le_trans (Nat.div_le_self n 8) (Nat.le_mul_of_pos_left n hA0)))
        fun x _ _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (hG _)

/-- **The limit two-point moment is at least `8^{-d}`** on nonnegative tests with `t 0 = 1` on
`‖y‖_∞ ≤ 1/8` and `t 1 = 1` on `3/4 ≤ ‖y‖_∞ ≤ 5`, for moment scales infinitely many of which are
spread. -/
theorem isingMoment_two_ge [MomentScales d] (hd : 2 < d)
    (hs : ∃ᶠ n in atTop, SpreadScale d (isingSubseq hd n))
    {A : Fin 2 → ℕ} (hA0 : 1 ≤ A 0) (hA1 : 5 ≤ A 1)
    {t : Fin 2 → (Fin d → ℝ) → ℝ} (ht : ∀ i, Continuous (t i))
    (h0 : ∀ i y, 0 ≤ t i y) (hf : ∀ y, ‖y‖ ≤ 1 / 8 → t 0 y = 1)
    (hg : ∀ y, 3 / 4 ≤ ‖y‖ → ‖y‖ ≤ 5 → t 1 y = 1) :
    (1 / 8 : ℝ) ^ d ≤ isingMoment hd 2 A t := by
  refine ge_of_tendsto_of_frequently
    (tendsto_isingMoment hd ht (Fin.forall_fin_two.mpr ⟨hA0, by omega⟩)) ?_
  exact (hs.and_eventually ((tendsto_isingSubseq hd).eventually_ge_atTop 1)).mono
    fun _ hn => fieldMoment_two_ge hd hn.2 hn.1 hA0 hA1 h0 hf hg

/-- A tent: `1` on `‖y‖_∞ ≤ 1/8`, `0` off `‖y‖_∞ < 1/4`. -/
noncomputable def innerTest (d : ℕ) (y : Fin d → ℝ) : ℝ := max 0 (min 1 (2 - 8 * ‖y‖))

/-- A plateau: `1` on `3/4 ≤ ‖y‖_∞ ≤ 5`, `0` off `1/2 < ‖y‖_∞ < 6`. -/
noncomputable def annulusTest (d : ℕ) (y : Fin d → ℝ) : ℝ :=
  max 0 (min 1 (min (4 * ‖y‖ - 2) (6 - ‖y‖)))

lemma continuous_innerTest : Continuous (innerTest d) := by unfold innerTest; fun_prop

lemma continuous_annulusTest : Continuous (annulusTest d) := by unfold annulusTest; fun_prop

lemma norm_lt_of_innerTest_ne {y : Fin d → ℝ} (h : innerTest d y ≠ 0) : ‖y‖ < 1 / 4 := by
  by_contra! hc
  exact h (max_eq_left ((min_le_right _ _).trans (by linarith)))

lemma norm_mem_of_annulusTest_ne {y : Fin d → ℝ} (h : annulusTest d y ≠ 0) :
    1 / 2 < ‖y‖ ∧ ‖y‖ < 6 := by
  constructor <;> by_contra! hc <;> refine h (max_eq_left ((min_le_right _ _).trans ?_))
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The supports of the two tests are at distance at least `1/4`. -/
lemma dist_of_innerTest_annulusTest {y z : Fin d → ℝ} (hy : innerTest d y ≠ 0)
    (hz : annulusTest d z ≠ 0) : 1 / 4 ≤ dist y z := by
  have h1 := norm_lt_of_innerTest_ne hy
  have h2 := (norm_mem_of_annulusTest_ne hz).1
  have h3 := norm_sub_norm_le z y
  rw [dist_comm, dist_eq_norm]
  linarith

/-- **The lattice two-point moment of two separated tests** is at least `8^{-d}` at spread
scales. -/
theorem fieldMoment_separated_ge (hd : 2 < d) {n : ℕ} (hn : 1 ≤ n) (hs : SpreadScale d n)
    {A : Fin 2 → ℕ} (hA0 : 1 ≤ A 0) (hA1 : 5 ≤ A 1) :
    (1 / 8 : ℝ) ^ d ≤ fieldMoment d n 2 A ![innerTest d, annulusTest d] := by
  refine fieldMoment_two_ge hd hn hs hA0 hA1 ?_ ?_ ?_
  · exact Fin.forall_fin_two.mpr ⟨fun _ => le_max_left _ _, fun _ => le_max_left _ _⟩
  · intro y hy
    simp only [Matrix.cons_val_zero, innerTest]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · intro y hy1 hy2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, annulusTest]
    rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

/-- **The limit two-point moment of two separated tests is positive**, for moment scales infinitely
many of which are spread. -/
theorem isingMoment_separated_pos [MomentScales d] (hd : 2 < d)
    (hs : ∃ᶠ n in atTop, SpreadScale d (isingSubseq hd n))
    {A : Fin 2 → ℕ} (hA0 : 1 ≤ A 0) (hA1 : 5 ≤ A 1) :
    0 < isingMoment hd 2 A ![innerTest d, annulusTest d] := by
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 8) ^ d) (ge_of_tendsto_of_frequently
    (tendsto_isingMoment hd (Fin.forall_fin_two.mpr ⟨continuous_innerTest, continuous_annulusTest⟩)
      (Fin.forall_fin_two.mpr ⟨hA0, by omega⟩)) ?_)
  exact (hs.and_eventually ((tendsto_isingSubseq hd).eventually_ge_atTop 1)).mono
    fun _ hn => fieldMoment_separated_ge hd hn.2 hn.1 hA0 hA1

end StatMech.Ising.Scaling.Transfer
