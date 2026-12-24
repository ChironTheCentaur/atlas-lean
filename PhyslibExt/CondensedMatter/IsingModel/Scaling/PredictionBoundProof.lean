/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.PredictionGrowth
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatingPrediction
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TentPotential
import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity
import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog

/-!
# The prediction bound for the critical 3D Ising model

For `g(n) = G(n e₀)`, the critical two-point function of the nearest-neighbour Ising model on `ℤ³`,

`g(20 R) ∑_{j ≤ R} (j + 2) g(j) ≤ C R² g(R)²` for all `R ≥ 1`   (`predictionBound`).

This is the hypothesis `PredictionBound` of `PredictionGrowth`, now proved, so its consequences
hold without hypothesis: `c χ_R ≤ R³ g(R)` at every scale (`critical_cube_mul_axis_ge`), growth of
`χ` by a fixed factor from `n` to `4 n` (`critical_chi_growth`), and, for every limit field, some
pair of tests at positive distance with positive covariance (`separated_pos`).

## Proof

Fix `0 ≤ β < β_c`; all constants are uniform in `β`. Let `f` be a tent of width `R` at the origin
and `h` its translate by `9 R e₀`. The surface `D = {‖x‖_∞ = 4 R}` separates them, so by
`freeState_two_mul_sum_le` a bound `(∑ b ψ)² ≤ B G(b, b)` for all `b` on `D`, where
`ψ = G * (f + h)`, gives `2 G(f, h) ≤ B`. On `D`, `ψ` agrees with `θ_s ψ` for a cutoff `θ_s` at
scale `s`, and `∑ ((1 - s² Δ)(θ_s ψ))² ≤ C (s + 1) R² g(R)²`. By the pairing bound summed over
scales `B = C R² g(R)² / ∑_{s ≤ R} (χ_s - χ_{s-1}) / (s + 1)`. The sum is at least a constant times
`∑_{j ≤ R} (j + 2) g(j)`, and `G(f, h) ≥ c g(20 R)`, both by reflection monotonicity. Then
`β → β_c`.

## Sources

The bound and this strategy are the first half of the proof of Theorem 16 of Y. Shmalo, *Strict
power decay of critical Ising correlations in three dimensions* (preprint, Zenodo 25190341, 2026,
not refereed), which builds on T. C. Huang (Hexagon preprint 2612.01421), on the sliding-scale
infrared bound of M. Aizenman and H. Duminil-Copin (Ann. of Math. 194 (2021)) and on the
correlation inequality of J. Ding, J. Song and R. Sun (arXiv:2107.09243). The cutoffs, the sum over
all integer scales and the comparison of `G` with its axis values here are written independently.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Ising.Infrared.SlidingScale

variable {β : ℝ}

/-! ### Comparison with the axis -/

/-- `g_β(n) = G_β(n e₀)` on `ℤ³`. -/
noncomputable def axisAt (β : ℝ) (n : ℕ) : ℝ := freePhysTwoPoint 3 β ![(n : ℤ), 0, 0]

lemma axisAt_nonneg (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ axisAt β n := i4b_freePhys_nonneg hβ _

lemma twoPoint_le_axisAt (hβ : 0 ≤ β) {z : Site 3} {m : ℕ} (hz : ∃ i, (m : ℤ) ≤ |z i|) :
    freePhysTwoPoint 3 β z ≤ axisAt β m := by
  obtain ⟨i, hi⟩ := hz
  have h1 : freePhysTwoPoint 3 β z ≤ freePhysTwoPoint 3 β (Pi.single i (m : ℤ)) :=
    freePhysTwoPoint_le_of_abs_le hβ fun k => by
      by_cases hk : k = i
      · subst hk; simpa using hi
      · simp [hk]
  rw [freePhysTwoPoint_single_eq hβ i 0] at h1
  refine h1.trans_eq ?_
  rw [axisAt]
  congr 1
  funext k
  fin_cases k <;> simp

lemma axisAt_anti (hβ : 0 ≤ β) {m n : ℕ} (h : m ≤ n) : axisAt β n ≤ axisAt β m :=
  twoPoint_le_axisAt hβ ⟨0, by simpa using h⟩

/-- `g_β(n) ≤ G_β(z)` when `‖z‖₁ ≤ n`. -/
lemma axisAt_le_twoPoint (hβ : 0 ≤ β) {z : Site 3} {n : ℕ} (hz : |z 0| + |z 1| + |z 2| ≤ n) :
    axisAt β n ≤ freePhysTwoPoint 3 β z := by
  have h0 := abs_nonneg (z 0)
  have h1 := abs_nonneg (z 1)
  have h2 := abs_nonneg (z 2)
  have a1 : freePhysTwoPoint 3 β ![|z 0|, |z 1|, |z 2|] ≤ freePhysTwoPoint 3 β z :=
    freePhysTwoPoint_le_of_abs_le hβ fun k => by fin_cases k <;> simp
  refine le_trans ?_ ((freePhysTwoPoint_axis_le_orthant hβ _ _ _ h0 h1 h2).trans a1)
  refine freePhysTwoPoint_le_of_abs_le hβ fun k => ?_
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Nat.abs_cast]
    rw [abs_of_nonneg (by omega)]; omega
  · simp
  · simp

/-! ### The increments of the box sums -/

lemma card_shell {a b : ℕ} (h : a ≤ b) :
    ((symBox 3 b \ symBox 3 a).card : ℝ) = (2 * b + 1) ^ 3 - (2 * a + 1) ^ 3 := by
  rw [card_sdiff_of_subset (symBox_mono h), Nat.cast_sub (card_le_card (symBox_mono h)),
    card_symBox_real, card_symBox_real]

/-- `(s + 1)² g(3 s) ≤ χ_s - χ_{s-1}`. -/
lemma sq_mul_axisAt_le_increment (hβ : 0 ≤ β) (s : ℕ) :
    ((s : ℝ) + 1) ^ 2 * axisAt β (3 * s) ≤ increment (boxSum (freePhysTwoPoint 3 β)) s := by
  have hsub : ∀ n : ℕ, ∀ z ∈ symBox 3 n, axisAt β (3 * n) ≤ freePhysTwoPoint 3 β z :=
    fun n z hz => axisAt_le_twoPoint hβ (by
      have h := mem_symBox.mp hz
      have a := h 0; have b := h 1; have c := h 2
      push_cast; omega)
  cases s with
  | zero =>
    have h : axisAt β (3 * 0) ≤ boxSum (freePhysTwoPoint 3 β) 0 := by
      refine (hsub 0 0 (by simp [mem_symBox])).trans ?_
      exact single_le_sum (f := freePhysTwoPoint 3 β) (fun x _ => i4b_freePhys_nonneg hβ x)
        (by simp [mem_symBox])
    simpa using h
  | succ s =>
    have h1 := sum_sdiff (f := freePhysTwoPoint 3 β) (symBox_mono (d := 3) (Nat.le_succ s))
    have h2 : increment (boxSum (freePhysTwoPoint 3 β)) (s + 1) =
        ∑ z ∈ symBox 3 (s + 1) \ symBox 3 s, freePhysTwoPoint 3 β z := by
      rw [increment_succ, boxSum, boxSum]
      simp only [Nat.succ_eq_add_one] at h1
      linarith
    have h3 := card_nsmul_le_sum (symBox 3 (s + 1) \ symBox 3 s) (freePhysTwoPoint 3 β)
      (axisAt β (3 * (s + 1))) fun z hz => hsub (s + 1) z (mem_sdiff.mp hz).1
    rw [nsmul_eq_mul, card_shell (Nat.le_succ s)] at h3
    rw [h2]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (axisAt_nonneg hβ _)) h3
    have hs : (0 : ℝ) ≤ s := s.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hs hs]

/-- `∑_{j < 3 n} (j + 2) g(j) ≤ 9 ∑_{s < n} (s + 1) g(3 s)`. -/
lemma sum_axisAt_le (hβ : 0 ≤ β) (n : ℕ) :
    ∑ j ∈ range (3 * n), ((j : ℝ) + 2) * axisAt β j ≤
      9 * ∑ s ∈ range n, ((s : ℝ) + 1) * axisAt β (3 * s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have a1 := mul_le_mul_of_nonneg_left (axisAt_anti hβ (Nat.le_succ (3 * n)))
      (by positivity : (0 : ℝ) ≤ 3 * n + 1 + 2)
    have a2 := mul_le_mul_of_nonneg_left (axisAt_anti hβ (by omega : 3 * n ≤ 3 * n + 1 + 1))
      (by positivity : (0 : ℝ) ≤ 3 * n + 1 + 1 + 2)
    push_cast
    simp only [Nat.succ_eq_add_one] at a1
    nlinarith

lemma sum_axisAt_le_sum_increment (hβ : 0 ≤ β) (R : ℕ) :
    ∑ j ∈ range (R + 1), ((j : ℝ) + 2) * axisAt β j ≤
      9 * ∑ s ∈ range (R + 1),
        increment (boxSum (freePhysTwoPoint 3 β)) s / ((s : ℝ) + 1) := by
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega : R + 1 ≤ 3 * (R + 1)))
    fun j _ _ => mul_nonneg (by positivity) (axisAt_nonneg hβ j)).trans
    ((sum_axisAt_le hβ (R + 1)).trans ?_)
  gcongr with s
  rw [le_div_iff₀ (by positivity)]
  exact (le_of_eq (by ring)).trans (sq_mul_axisAt_le_increment hβ s)

/-! ### The two tests and the surface between them -/

/-- The surface `‖x‖_∞ = 4 R`. -/
def cubeSurface (R : ℕ) : Finset (Site 3) := symBox 3 (4 * R) \ symBox 3 (4 * R - 1)

lemma mem_cubeSurface {R : ℕ} (hR : 1 ≤ R) {x : Site 3} : x ∈ cubeSurface R ↔
    (∀ i, |x i| ≤ 4 * (R : ℤ)) ∧ ∃ i, |x i| = 4 * (R : ℤ) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_sdiff.mp h
    simp only [mem_symBox, not_forall, not_le] at h1 h2
    obtain ⟨i, hi⟩ := h2
    have := h1 i
    exact ⟨fun i => by simpa using h1 i, i, by push_cast at this; omega⟩
  · rintro ⟨h1, i, hi⟩
    refine mem_sdiff.mpr ⟨mem_symBox.mpr fun i => by simpa using h1 i, fun h => ?_⟩
    have := mem_symBox.mp h i
    omega

lemma cubeSurface_separates {R : ℕ} (hR : 1 ≤ R) (x y : Site 3)
    (hxy : (hypercubicLattice 3).Adj x y) (hx : x ∉ cubeSurface R) (hy : y ∉ cubeSurface R) :
    x ∈ {x : Site 3 | ∀ i, |x i| < 4 * (R : ℤ)} ↔ y ∈ {x : Site 3 | ∀ i, |x i| < 4 * (R : ℤ)} := by
  have key : ∀ x y : Site 3, (hypercubicLattice 3).Adj x y → y ∉ cubeSurface R →
      (∀ i, |x i| < 4 * (R : ℤ)) → ∀ i, |y i| < 4 * (R : ℤ) := by
    intro x y hxy hy hx i
    have h1 : ∀ j, |x j - y j| ≤ 1 := fun j => by
      have h := (hypercubicLattice_adj 3 x y).1 hxy
      have := single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_univ j)
      rw [h] at this
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    have h2 : ∀ j, |y j| ≤ 4 * (R : ℤ) := fun j => by
      have a := h1 j; have b := hx j
      rw [abs_le] at a ⊢; rw [abs_lt] at b
      constructor <;> omega
    exact lt_of_le_of_ne (h2 i) fun h => hy ((mem_cubeSurface hR).2 ⟨h2, i, h⟩)
  exact ⟨key x y hxy hy, key y x hxy.symm hx⟩

/-- The translation `9 R e₀`. -/
def farShift (R : ℕ) : Site 3 := Pi.single 0 (9 * (R : ℤ))

/-- The potential of the two tents. -/
noncomputable def twoTents (β : ℝ) (R : ℕ) (x : Site 3) : ℝ :=
  pot (freePhysTwoPoint 3 β) (tentProd R) x +
    pot (freePhysTwoPoint 3 β) (tentProd R) (x - farShift R)

/-- The size, first and second differences of the potential of the two tents near the surface. -/
lemma twoTents_bounds (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R) {x : Site 3}
    (h1 : ∃ i, 2 * (R : ℤ) ≤ |x i|) (h2 : |x 0| ≤ 7 * (R : ℤ)) :
    |twoTents β R x| ≤ 54 * axisAt β R ∧
      (∀ i, ∀ δ : ℤ, |δ| ≤ 1 → |twoTents β R (x + Pi.single i δ) - twoTents β R x| ≤
        54 * axisAt β R / R) ∧
      ∀ i, |twoTents β R (x + Pi.single i 1) + twoTents β R (x + Pi.single i (-1)) -
        2 * twoTents β R x| ≤ 2 * (54 * axisAt β R) / R ^ 2 := by
  have hM := axisAt_nonneg hβ R
  have hG : ∀ z : Fin 3 → ℤ, (∃ i, (R : ℤ) ≤ |z i|) → |freePhysTwoPoint 3 β z| ≤ axisAt β R :=
    fun z hz => by
      rw [abs_of_nonneg (i4b_freePhys_nonneg hβ z)]; exact twoPoint_le_axisAt hβ hz
  have h2' : ∃ i, 2 * (R : ℤ) ≤ |(x - farShift R) i| := by
    refine ⟨0, ?_⟩
    have e : (x - farShift R) 0 = x 0 - 9 * (R : ℤ) := by simp [farShift]
    rw [e]
    rw [abs_le] at h2
    rw [le_abs]; right; omega
  have e : ∀ v : Site 3, x + v - farShift R = x - farShift R + v := fun v => by abel
  refine ⟨?_, fun i δ hδ => ?_, fun i => ?_⟩
  · refine (abs_add_le _ _).trans ((add_le_add (abs_pot_le hR hM hG h1)
      (abs_pot_le hR hM hG h2')).trans_eq ?_)
    ring
  · have a := abs_pot_sub_le hR hM hG h1 i hδ
    have b := abs_pot_sub_le hR hM hG h2' i hδ
    simp only [twoTents, e]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))
  · have a := abs_pot_second_diff_le hR hM hG h1 i
    have b := abs_pot_second_diff_le hR hM hG h2' i
    simp only [twoTents, e]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add a b).trans_eq
      (by ring : _ = 2 * (54 * axisAt β R) / (R : ℝ) ^ 2)))
    congr 1; ring

/-! ### The cut-off potential -/

/-- `θ_s ψ`. -/
noncomputable def cutPot (β : ℝ) (R s : ℕ) (x : Site 3) : ℝ := cubeCut R s x * twoTents β R x

lemma cutPot_eq_zero {R s : ℕ} (hs : s ≤ R) {x : Site 3} (hx : x ∉ symBox 3 (5 * R + 1)) :
    cutPot β R s x = 0 := by
  rw [cutPot, cubeCut_eq_zero_of_notMem fun h => hx (symBox_mono (by omega) h), zero_mul]

lemma abs_single_le (i j : Fin 3) {δ : ℤ} (hδ : |δ| ≤ 1) : |(Pi.single i δ : Site 3) j| ≤ 1 := by
  by_cases h : j = i
  · subst h; simpa using hδ
  · simp [h]

/-- `(1 - s² Δ)(θ_s ψ)` vanishes unless `4 R - s - 1 ≤ ‖x‖_∞ ≤ 4 R + s + 1`. -/
lemma scaleOp_cutPot_eq_zero {R s : ℕ} {x : Site 3}
    (hx : x ∉ symBox 3 (4 * R + s + 1) \ symBox 3 (4 * R - s - 2)) (hR : 1 ≤ R) (hs : s ≤ R) :
    scaleOp s (cutPot β R s) x = 0 := by
  have key : ∀ δ : Site 3, (∀ j, |δ j| ≤ 1) → cubeCut R s (x + δ) = 0 := fun δ hδ => by
    have hx : x ∈ symBox 3 (4 * R + s + 1) → x ∈ symBox 3 (4 * R - s - 2) := fun h1 => by
      by_contra h2
      exact hx (mem_sdiff.mpr ⟨h1, h2⟩)
    by_cases h : x ∈ symBox 3 (4 * R + s + 1)
    · refine cubeCut_eq_zero_of_mem (mem_symBox.mpr fun j => ?_)
      have a := mem_symBox.mp (hx h) j
      have b := hδ j
      rw [Pi.add_apply]
      rw [abs_le] at a b ⊢
      constructor <;> omega
    · refine cubeCut_eq_zero_of_notMem fun h' => h (mem_symBox.mpr fun j => ?_)
      have a := mem_symBox.mp h' j
      have b := hδ j
      rw [Pi.add_apply] at a
      rw [abs_le] at a b ⊢
      push_cast at a ⊢
      constructor <;> omega
  have h0 : cubeCut R s x = 0 := by simpa using key 0 (by simp)
  have h1 : ∀ i, cubeCut R s (x + Pi.single i 1) = 0 := fun i =>
    key _ fun j => abs_single_le i j (by norm_num)
  have h2 : ∀ i, cubeCut R s (x - Pi.single i 1) = 0 := fun i => by
    rw [sub_eq_add_neg, ← Pi.single_neg]
    exact key _ fun j => abs_single_le i j (by norm_num)
  simp [scaleOp, latLap, cutPot, h0, h1, h2]

/-- `∑ ((1 - s² Δ)(θ_s ψ))² ≤ C (s + 1) R² g(R)²`. -/
lemma sum_scaleOp_cutPot_sq_le (hβ : 0 ≤ β) {R s : ℕ} (hR : 1 ≤ R) (hs : s ≤ R) :
    ∑ x ∈ symBox 3 (5 * R + 1), scaleOp s (cutPot β R s) x ^ 2 ≤
      3042 * (199 * (54 * axisAt β R)) ^ 2 * R ^ 2 * ((s : ℝ) + 1) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs' : (s : ℝ) ≤ R := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hA : 0 ≤ 54 * axisAt β R := by have := axisAt_nonneg hβ R; positivity
  set A := 54 * axisAt β R
  set T := symBox 3 (4 * R + s + 1) \ symBox 3 (4 * R - s - 2)
  have hTS : T ⊆ symBox 3 (5 * R + 1) := sdiff_subset.trans (symBox_mono (by omega))
  rw [← sum_subset hTS fun x _ hx => by
    rw [scaleOp_cutPot_eq_zero hx hR hs, zero_pow two_ne_zero]]
  have h1 : ∀ x ∈ T, scaleOp s (cutPot β R s) x ^ 2 ≤ (199 * A) ^ 2 := fun x hx => by
    obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
    simp only [mem_symBox, not_forall, not_le] at hx1 hx2
    obtain ⟨i, hi⟩ := hx2
    obtain ⟨b0, b1, b2⟩ := twoTents_bounds hβ hR (x := x) ⟨i, by omega⟩
      ((hx1 0).trans (by push_cast; omega))
    have h := abs_scaleOp_mul_le hR hs hA x b0 b1 b2
    refine sq_le_sq' ?_ ?_
    · refine le_trans (neg_le_neg ?_) (neg_le_of_abs_le h)
      norm_num
    · refine (le_of_abs_le h).trans ?_
      norm_num
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, card_shell (by omega)]
  have e : ((4 * R - s - 2 : ℕ) : ℝ) = 4 * R - s - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hc : (2 * ((4 * R + s + 1 : ℕ) : ℝ) + 1) ^ 3 - (2 * ((4 * R - s - 2 : ℕ) : ℝ) + 1) ^ 3 ≤
      3042 * (R : ℝ) ^ 2 * ((s : ℝ) + 1) := by
    rw [e]; push_cast
    set a := 2 * (4 * (R : ℝ) + s + 1) + 1
    set b := 2 * (4 * (R : ℝ) - s - 2) + 1
    have ha : a ≤ 13 * R := by simp only [a]; linarith
    have hb0 : 0 ≤ b := by simp only [b]; linarith
    have hba : b ≤ a := by simp only [a, b]; linarith
    have ha0 : 0 ≤ a := hb0.trans hba
    have h3 : a - b ≤ 6 * ((s : ℝ) + 1) := by simp only [a, b]; linarith
    have h4 : a ^ 2 + a * b + b ^ 2 ≤ 3 * (13 * (R : ℝ)) ^ 2 := by nlinarith
    calc a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
      _ ≤ 6 * ((s : ℝ) + 1) * (3 * (13 * (R : ℝ)) ^ 2) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = _ := by ring
  calc _ ≤ 3042 * (R : ℝ) ^ 2 * ((s : ℝ) + 1) * (199 * A) ^ 2 := by gcongr
    _ = _ := by ring

/-! ### The bound below the critical point -/

/-- The support box of the translated tent. -/
def farBox (R : ℕ) : Finset (Site 3) :=
  (symBox 3 (R - 1)).map (Equiv.addRight (farShift R)).toEmbedding

lemma mem_farBox {R : ℕ} {y : Site 3} : y ∈ farBox R ↔ y - farShift R ∈ symBox 3 (R - 1) := by
  simp [farBox, sub_eq_add_neg]

lemma tentProd_eq_zero_of_notMem' {R : ℕ} (hR : 1 ≤ R) (y : Site 3) (hy : y ∉ symBox 3 (R - 1)) :
    tentProd R y = 0 := by
  simp only [mem_symBox, not_forall, not_le] at hy
  obtain ⟨i, hi⟩ := hy
  exact tentProd_eq_zero (i := i) (by omega)

lemma tent_mass_ge {R : ℕ} (hR : 1 ≤ R) : 1 / 8 ≤ ∑ x ∈ symBox 3 (R - 1), tentProd R x := by
  rw [sum_subset (symBox_mono (Nat.sub_le R 1)) fun x _ hx => tentProd_eq_zero_of_notMem' hR x hx,
    sum_tentProd_eq]
  calc (1 : ℝ) / 8 = (1 / 2) ^ 3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (half_le_sum_tau hR) 3

/-- The potential of the two tents as a finite sum. -/
lemma sum_tents_eq {R : ℕ} (hR : 1 ≤ R) (x : Site 3) :
    ∑ y ∈ symBox 3 (R - 1) ∪ farBox R, freePhysTwoPoint 3 β (y - x) *
      (tentProd R y + tentProd R (y - farShift R)) = twoTents β R x := by
  have h1 : ∀ y ∉ symBox 3 (R - 1) ∪ farBox R, tentProd R y = 0 := fun y hy =>
    tentProd_eq_zero_of_notMem' hR y fun h => hy (mem_union_left _ h)
  have h2 : ∀ y ∉ symBox 3 (R - 1) ∪ farBox R, tentProd R (y + -farShift R) = 0 := fun y hy =>
    tentProd_eq_zero_of_notMem' hR _ fun h => hy (mem_union_right _ (mem_farBox.mpr
      (by rwa [sub_eq_add_neg])))
  rw [twoTents, sub_eq_add_neg x, pot_add, pot_eq_sum _ h1, pot_eq_sum _ h2, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [sub_eq_add_neg y (farShift R)]; ring

/-- The two tents are correlated at least like `g(20 R)`. -/
lemma tents_cov_ge (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R) :
    1 / 64 * axisAt β (20 * R) ≤ ∑ x ∈ symBox 3 (R - 1), ∑ y ∈ farBox R,
      tentProd R x * freePhysTwoPoint 3 β (y - x) * tentProd R (y - farShift R) := by
  have hg := axisAt_nonneg hβ (20 * R)
  have hm := tent_mass_ge hR
  have hm2 : ∑ y ∈ farBox R, tentProd R (y - farShift R) =
      ∑ x ∈ symBox 3 (R - 1), tentProd R x := by
    rw [farBox, sum_map]
    exact sum_congr rfl fun y _ => by simp
  calc _ = 1 / 8 * (1 / 8) * axisAt β (20 * R) := by ring
    _ ≤ (∑ x ∈ symBox 3 (R - 1), tentProd R x) * (∑ y ∈ farBox R, tentProd R (y - farShift R)) *
        axisAt β (20 * R) := by
      rw [hm2]; gcongr
    _ = ∑ x ∈ symBox 3 (R - 1), ∑ y ∈ farBox R,
        tentProd R x * axisAt β (20 * R) * tentProd R (y - farShift R) := by
      rw [sum_mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      have a := mem_symBox.mp hx
      have b := mem_symBox.mp (mem_farBox.mp hy)
      have e0 : (y - farShift R) 0 = y 0 - 9 * (R : ℤ) := by simp [farShift]
      have e1 : (y - farShift R) 1 = y 1 := by simp [farShift]
      have e2 : (y - farShift R) 2 = y 2 := by simp [farShift]
      have a0 := a 0; have a1 := a 1; have a2 := a 2
      have b0 := b 0; have b1 := b 1; have b2 := b 2
      rw [e0] at b0; rw [e1] at b1; rw [e2] at b2
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (tentProd_nonneg R x))
        (tentProd_nonneg R _)
      refine axisAt_le_twoPoint hβ ?_
      simp only [Pi.sub_apply]
      have c0 : |y 0 - x 0| ≤ 11 * (R : ℤ) := by
        rw [abs_le] at a0 b0 ⊢; constructor <;> omega
      have c1 : |y 1 - x 1| ≤ 2 * (R : ℤ) := by
        rw [abs_le] at a1 b1 ⊢; constructor <;> omega
      have c2 : |y 2 - x 2| ≤ 2 * (R : ℤ) := by
        rw [abs_le] at a2 b2 ⊢; constructor <;> omega
      push_cast; omega

/-- **The prediction bound below the critical point**, with a constant uniform in `β`. -/
theorem exists_prediction_subcritical : ∃ C : ℝ, 0 < C ∧ ∀ β, 0 ≤ β →
    Summable (freePhysTwoPoint 3 β) → ∀ R : ℕ, 1 ≤ R →
      axisAt β (20 * R) * ∑ j ∈ range (R + 1), ((j : ℝ) + 2) * axisAt β j ≤
        C * (R : ℝ) ^ 2 * axisAt β R ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_pairing_sq_mul_sum_le (D := 2) le_rfl
  refine ⟨288 * C * (3042 * (199 * 54) ^ 2), by positivity, fun β hβ hS R hR => ?_⟩
  have hg := axisAt_nonneg hβ (20 * R)
  set K := 3042 * (199 * (54 * axisAt β R)) ^ 2 * (R : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set W := ∑ s ∈ range (R + 1), increment (boxSum (freePhysTwoPoint 3 β)) s / ((s : ℝ) + 1)
    with hW
  have hWpos : 0 < W := by
    have h0 : 0 < increment (boxSum (freePhysTwoPoint 3 β)) 0 / (((0 : ℕ) : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ boxSum (freePhysTwoPoint 3 β) 0 := one_le_boxSum hβ 0
      rw [increment_zero]
      positivity
    exact h0.trans_le (single_le_sum
      (f := fun s => increment (boxSum (freePhysTwoPoint 3 β)) s / ((s : ℝ) + 1))
      (fun s _ => div_nonneg (increment_boxSum_nonneg hβ s) (by positivity))
      (mem_range.mpr (Nat.succ_pos R)))
  have hSD : cubeSurface R ⊆ symBox 3 (5 * R + 1) := fun x hx =>
    symBox_mono (by omega) (mem_sdiff.mp hx).1
  have hpred : ∀ b : Site 3 → ℝ, (∑ x ∈ cubeSurface R, ∑ y ∈ symBox 3 (R - 1) ∪ farBox R,
      b x * freePhysTwoPoint 3 β (y - x) * (tentProd R y + tentProd R (y - farShift R))) ^ 2 ≤
      C * K / W * ∑ x ∈ cubeSurface R, ∑ y ∈ cubeSurface R,
        b x * freePhysTwoPoint 3 β (y - x) * b y := fun b => by
    classical
    let b' : Site 3 → ℝ := fun x => if x ∈ cubeSurface R then b x else 0
    have hb' : ∀ x ∉ cubeSurface R, b' x = 0 := fun x hx => by simp [b', hx]
    have hb'' : ∀ x ∈ cubeSurface R, b' x = b x := fun x hx => by simp [b', hx]
    set P := ∑ x ∈ cubeSurface R, b x * twoTents β R x with hP
    have e1 : ∑ x ∈ cubeSurface R, ∑ y ∈ symBox 3 (R - 1) ∪ farBox R, b x *
        freePhysTwoPoint 3 β (y - x) * (tentProd R y + tentProd R (y - farShift R)) = P := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_tents_eq hR, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    have e2 : ∑ x ∈ symBox 3 (5 * R + 1), ∑ y ∈ symBox 3 (5 * R + 1),
        b' x * b' y * freePhysTwoPoint 3 β (y - x) = ∑ x ∈ cubeSurface R, ∑ y ∈ cubeSurface R,
          b x * freePhysTwoPoint 3 β (y - x) * b y := by
      rw [← sum_subset hSD fun x _ hx => sum_eq_zero fun y _ => by rw [hb' x hx]; ring]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_subset hSD fun y _ hy => by rw [hb' y hy]; ring]
      exact sum_congr rfl fun y hy => by rw [hb'' x hx, hb'' y hy]; ring
    have h1 := h β hβ hS R (symBox 3 (5 * R + 1)) b' (cutPot β R) P K hK0
      (fun x hx => hb' x fun hc => hx (hSD hc)) (fun s hs x hx => cutPot_eq_zero hs hx)
      (fun s hs x hx => scaleOp_cutPot_eq_zero
        (fun hc => hx (symBox_mono (by omega) (mem_sdiff.mp hc).1)) hR hs)
      (fun s hs => by
        rw [← sum_subset hSD fun x _ hx => by rw [hb' x hx, zero_mul]]
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨c1, i, c2⟩ := (mem_cubeSurface hR).mp hx
        rw [hb'' x hx, cutPot, cubeCut_eq_one hR hs c1 c2, one_mul])
      (fun s hs => sum_scaleOp_cutPot_sq_le hβ hR hs)
    rw [e2] at h1
    rw [e1, div_mul_eq_mul_div, le_div_iff₀ hWpos]
    exact h1
  have h1 := freeState_two_mul_sum_le hβ (G := freePhysTwoPoint 3 β)
    (integral_spin_mul_spin hβ) (F := symBox 3 (R - 1)) (H := farBox R) (D := cubeSurface R)
    {x : Site 3 | ∀ i, |x i| < 4 * (R : ℤ)} (cubeSurface_separates hR)
    (fun x hx i => by have := mem_symBox.mp hx i; omega)
    (fun x hx hc => by
      have a := mem_symBox.mp (mem_farBox.mp hx) 0
      have b := hc 0
      have e0 : (x - farShift R) 0 = x 0 - 9 * (R : ℤ) := by simp [farShift]
      rw [e0, abs_le] at a
      rw [abs_lt] at b
      omega)
    (f := tentProd R) (h := fun y => tentProd R (y - farShift R)) (tentProd_nonneg R)
    (fun x => tentProd_nonneg R _) (tentProd_eq_zero_of_notMem' hR)
    (fun y hy => tentProd_eq_zero_of_notMem' hR _ fun hc => hy (mem_farBox.mpr hc))
    (B := C * K / W) (by positivity) hpred
  have h2 := (mul_le_mul_of_nonneg_left (tents_cov_ge hβ hR) zero_le_two).trans h1
  rw [le_div_iff₀ hWpos] at h2
  calc _ ≤ axisAt β (20 * R) * (9 * W) :=
        mul_le_mul_of_nonneg_left (sum_axisAt_le_sum_increment hβ R) hg
    _ = 288 * (2 * (1 / 64 * axisAt β (20 * R)) * W) := by ring
    _ ≤ 288 * (C * K) := by gcongr
    _ = _ := by rw [hK]; ring

/-! ### The critical point -/

/-- **The prediction bound** for the critical 3D Ising model:
`g(20 R) ∑_{j ≤ R} (j + 2) g(j) ≤ C R² g(R)²` for all `R ≥ 1`. -/
theorem predictionBound : PredictionBound := by
  obtain ⟨C, hC, h⟩ := exists_prediction_subcritical
  refine ⟨C, hC, fun R hR => ?_⟩
  have hpos : 0 < Ising.betaC 3 := ising_betaC_pos (by omega)
  have hlim : ∀ n, Tendsto (fun m : ℕ => axisAt (Ising.betaC 3 - 1 / (m + 1 : ℝ)) n) atTop
      (𝓝 (axisG n)) := fun n => freePhysTwoPoint_tendsto_fromBelow hpos _
  refine le_of_tendsto_of_tendsto ((hlim (20 * R)).mul (tendsto_finsetSum _ fun j _ =>
    (hlim j).const_mul _)) (((hlim R).pow 2).const_mul _) ?_
  filter_upwards [eventually_sub_inv_nonneg hpos] with m hm
  exact h _ hm (isingSusc_summable_subcritical (by omega) hm (sub_inv_lt _ m)).1 R hR

/-- `c χ_R ≤ R³ g(R)` at every scale, for the critical 3D Ising model. -/
theorem critical_cube_mul_axis_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c * chi 3 R ≤ (R : ℝ) ^ 3 * axisG R :=
  cube_mul_axis_ge_of_prediction predictionBound

/-- `(1 + c) χ_n ≤ χ_{4 n}` for all `n ≥ 1`, for the critical 3D Ising model. -/
theorem critical_chi_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → (1 + c) * chi 3 n ≤ chi 3 (4 * n) :=
  chi_growth_of_prediction predictionBound

/-- **Every limit field of the critical 3D Ising model is correlated at positive distance**: along
every sequence of scales, there are two nonnegative tests with supports at positive distance and
positive covariance. For all pairs of nonzero nonnegative tests see `covariance_pos`. -/
theorem separated_pos {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}
    (hφ : Tendsto φ atTop atTop) (hμ : IsFieldLimit φ μ) :
    ∃ f g : Test 3, (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧
      (∃ δ > 0, ∀ y z, f y ≠ 0 → g z ≠ 0 → δ ≤ dist y z) ∧
      0 < ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ)) :=
  separated_pos_of_prediction predictionBound hφ hμ

end StatMech.Ising.Scaling.Field
