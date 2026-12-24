/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalBubble
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldPositive

/-!
# A bubble bound at one scale gives a uniform Gaussian defect at that scale

For the critical Ising model on `ℤ³` write `G` for the two-point function,
`B_n = ∑_{‖x‖_∞ ≤ n} G(x)²` for the bubble and `χ_n = ∑_{‖x‖_∞ ≤ n} G(x)`. If `n³ B_n ≤ C χ_n²` at
one scale `n` (`BubbleBound C n`), then for **all** sites `x₀, …, x₃` of the box of radius `A n`

  `G₀₁ G₂₃ + G₀₂ G₁₃ + G₀₃ G₁₂ - ⟨σ₀σ₁σ₂σ₃⟩ ≥ c (χ_n / n³)²`,

with `c > 0` depending only on `A` and `C` (`exists_defect_ge`).

## Proof

For distinct sites use the one-bubble inequality `critical_one_bubble` with a cube of side `n` at
distance `n` from the box. On the cube all the factors `G(x_i - z)` are comparable to `χ_n / n³`, by
monotonicity of `G` and `critical_cube_mul_axis_ge`. When two sites agree the defect is twice a
product of two values of `G`.

The argument is the one of T. C. Huang, *A one-bubble inequality and non-Gaussian limits of the
critical three-dimensional Ising model* (Hexagon preprint 2612.01421v1, not refereed), Section 5,
for the scales at which a geometric sum bounds the bubble.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.Contact StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.FourCurrents (Colour)
open StatMech.Ising.Scaling.AngularInduction (two_lt_three)

lemma mem_symBox3 {n : ℕ} {x : Site 3} (h0 : |x 0| ≤ n) (h1 : |x 1| ≤ n) (h2 : |x 2| ≤ n) :
    x ∈ symBox 3 n :=
  mem_symBox.mpr fun i => by fin_cases i <;> assumption

/-- The bubble `B_n = ∑_{‖x‖_∞ ≤ n} G(x)²` of the critical 3D Ising model. -/
noncomputable def critBubble (n : ℕ) : ℝ := ∑ x ∈ symBox 3 n, critG 3 x ^ 2

/-- The bubble bound `n³ B_n ≤ C χ_n²` at the scale `n`. -/
def BubbleBound (C : ℝ) (n : ℕ) : Prop := (n : ℝ) ^ 3 * critBubble n ≤ C * chi 3 n ^ 2

/-- The critical four-spin correlation. -/
noncomputable def fourCorr (x y z w : Site 3) : ℝ :=
  ∫ ω, spin ω x * spin ω y * spin ω z * spin ω w ∂(critFree 3)

/-- The Gaussian defect: the sum over the three pairings minus the four-spin correlation. -/
noncomputable def defect (x y z w : Site 3) : ℝ :=
  critG 3 (x - y) * critG 3 (z - w) + critG 3 (x - z) * critG 3 (y - w)
    + critG 3 (x - w) * critG 3 (y - z) - fourCorr x y z w

lemma critG_comm (x y : Site 3) : critG 3 (x - y) = critG 3 (y - x) := by
  rw [criticalTwoPoint_eq_integral two_lt_three, criticalTwoPoint_eq_integral two_lt_three]
  simp only [mul_comm]

lemma critG_self (x : Site 3) : critG 3 (x - x) = 1 := by
  rw [criticalTwoPoint_eq_integral two_lt_three]
  simp [spin_sq]

lemma defect_eq_ursellOf (x : Colour → Site 3) :
    defect (x (false, false)) (x (true, false)) (x (false, true)) (x (true, true))
      = -ursellOf (critCorr 3) x := by
  unfold defect ursellOf
  simp only [critCorr_pairSrc two_lt_three]
  rw [critCorr]
  simp only [spinProd_quadSrc]
  unfold fourCorr
  ring

/-- When two of the four sites agree, the defect is twice a product of two two-point functions. -/
lemma defect_of_coincide {q : ℝ} (hq : 0 ≤ q) {X : Fin 4 → Site 3}
    (hX : ∀ i j, q ≤ critG 3 (X i - X j)) (h : ¬ Function.Injective X) :
    2 * q ^ 2 ≤ defect (X 0) (X 1) (X 2) (X 3) := by
  have key : ∀ a b : Site 3, (∀ ω : ConfigSpace (Site 3),
      spin ω (X 0) * spin ω (X 1) * spin ω (X 2) * spin ω (X 3) = spin ω a * spin ω b) →
      fourCorr (X 0) (X 1) (X 2) (X 3) = critG 3 (a - b) := fun a b hab => by
    rw [criticalTwoPoint_eq_integral two_lt_three, fourCorr]
    simp only [hab]
  have hm : ∀ i j k l, q ^ 2 ≤ critG 3 (X i - X j) * critG 3 (X k - X l) := fun i j k l => by
    rw [sq]; exact mul_le_mul (hX i j) (hX k l) hq (hq.trans (hX i j))
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  have main : ∀ i j : Fin 4, i < j → X i = X j → 2 * q ^ 2 ≤ defect (X 0) (X 1) (X 2) (X 3) := by
    intro i j hlt hij
    unfold defect
    fin_cases i <;> fin_cases j <;> try exact absurd hlt (by decide)
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
    · rw [key (X 2) (X 3) fun ω => by rw [hij, spin_sq, one_mul], hij, critG_self]
      linarith [hm 1 2 1 3, hm 1 3 1 2]
    · rw [key (X 1) (X 3) fun ω => by
        rw [hij]; linear_combination (spin ω (X 1) * spin ω (X 3)) * spin_sq ω (X 2), hij,
        critG_self]
      linarith [hm 2 1 2 3, hm 2 3 1 2]
    · rw [key (X 1) (X 2) fun ω => by
        rw [hij]; linear_combination (spin ω (X 1) * spin ω (X 2)) * spin_sq ω (X 3), hij,
        critG_self]
      linarith [hm 3 1 2 3, hm 3 2 1 3]
    · rw [key (X 0) (X 3) fun ω => by
        rw [hij]; linear_combination (spin ω (X 0) * spin ω (X 3)) * spin_sq ω (X 2), hij,
        critG_self]
      linarith [hm 0 2 2 3]
    · rw [key (X 0) (X 2) fun ω => by
        rw [hij]; linear_combination (spin ω (X 0) * spin ω (X 2)) * spin_sq ω (X 3), hij,
        critG_self]
      linarith [hm 0 3 2 3, hm 0 3 3 2]
    · rw [key (X 0) (X 1) fun ω => by
        rw [hij]; linear_combination (spin ω (X 0) * spin ω (X 1)) * spin_sq ω (X 3), hij,
        critG_self]
      linarith [hm 0 3 1 3]
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact main i j hl hij
  · exact main j i hl hij.symm

/-! ## Comparison of `G` with `χ_n / n³` -/

/-- `G ≥ c χ_n / n³` on the box of radius `K n`. -/
lemma exists_critG_ge (K : ℕ) (hK : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ z ∈ symBox 3 (K * n), c * (chi 3 n / (n : ℝ) ^ 3) ≤ critG 3 z := by
  obtain ⟨c, hc, h⟩ := critical_cube_mul_axis_ge
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨c / (3 * K) ^ 3, by positivity, fun n hn z hz => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := h (3 * K * n) (Nat.mul_pos (by omega) hn)
  have h2 : chi 3 n ≤ chi 3 (3 * K * n) :=
    chi_mono two_lt_three (Nat.le_mul_of_pos_left _ (by omega))
  have h3 : axisG (3 * K * n) ≤ critG 3 z := by
    refine axisAt_le_twoPoint betaC_three_nonneg ?_
    have a := mem_symBox.mp hz
    have := a 0; have := a 1; have := a 2
    have e : ((3 * K * n : ℕ) : ℤ) = 3 * ((K * n : ℕ) : ℤ) := by push_cast; ring
    rw [e]; omega
  refine le_trans ?_ h3
  have h4 := (mul_le_mul_of_nonneg_left h2 hc.le).trans h1
  push_cast at h4
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  calc c * chi 3 n ≤ _ := h4
    _ = _ := by ring

/-- `G ≤ 27 χ_n / n³` at sup-distance at least `n`. -/
lemma critG_le_of_far {n : ℕ} (hn : 1 ≤ n) {z : Site 3} (hz : z ∉ symBox 3 (n - 1)) :
    critG 3 z ≤ 27 * (chi 3 n / (n : ℝ) ^ 3) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := critG_le_axisG hz
  rw [Nat.sub_add_cancel hn] at h1
  refine h1.trans ?_
  have h2 : ((symBox 3 (n / 3)).card : ℝ) * axisG n ≤ chi 3 n := by
    refine le_trans ?_ (chi_mono two_lt_three (Nat.div_le_self n 3))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => axisAt_le_twoPoint betaC_three_nonneg ?_
    have a := mem_symBox.mp hy
    have := a 0; have := a 1; have := a 2
    omega
  rw [card_symBox_real] at h2
  have h3 : (n : ℝ) / 3 ≤ 2 * ((n / 3 : ℕ) : ℝ) + 1 := by
    have : n ≤ 3 * (2 * (n / 3) + 1) := by omega
    have : (n : ℝ) ≤ 3 * (2 * ((n / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have h4 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 3)
    (axisG_nonneg n)).trans h2
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith [h4, (by ring : ((n : ℝ) / 3) ^ 3 * axisG n = axisG n * (n : ℝ) ^ 3 / 27)]

/-! ## The defect -/

lemma one_le_critBubble (n : ℕ) : 1 ≤ critBubble n := by
  have h0 : (0 : Site 3) ∈ symBox 3 n := mem_symBox.mpr fun i => by simp
  have e : critG 3 0 = 1 := by simpa using critG_self 0
  calc (1 : ℝ) = critG 3 0 ^ 2 := by rw [e, one_pow]
    _ ≤ _ := single_le_sum (f := fun x => critG 3 x ^ 2) (fun x _ => sq_nonneg _) h0

lemma BubbleBound.pos {C : ℝ} {n : ℕ} (h : BubbleBound C n) (hn : 1 ≤ n) : 0 < C := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < C * chi 3 n ^ 2 := lt_of_lt_of_le
    (mul_pos (by positivity) (lt_of_lt_of_le one_pos (one_le_critBubble n))) h
  exact pos_of_mul_pos_left h1 (sq_nonneg _)

/-- **A bubble bound at the scale `n` gives a uniform Gaussian defect on boxes of radius `A n`.** -/
theorem exists_defect_ge (A : ℕ) {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 1 ≤ n → BubbleBound C n → ∀ X : Fin 4 → Site 3, (∀ i, X i ∈ symBox 3 (A * n)) →
      c * (chi 3 n / (n : ℝ) ^ 3) ^ 2 ≤ defect (X 0) (X 1) (X 2) (X 3) := by
  classical
  obtain ⟨a, ha, hlow⟩ := exists_critG_ge (2 * A + 2) (by omega)
  refine ⟨min (2 * a ^ 2) (a ^ 8 / (4 * 27 ^ 4 * C)), lt_min (by positivity) (by positivity),
    fun n hn hB X hX => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hχ : 0 < chi 3 n := chi_pos two_lt_three n
  set q : ℝ := chi 3 n / (n : ℝ) ^ 3 with hq
  have hq0 : 0 < q := by positivity
  have hXX : ∀ i j, a * q ≤ critG 3 (X i - X j) := fun i j => hlow n hn _ <| by
    refine mem_symBox.mpr fun k => ?_
    have h1 := abs_le.mp (mem_symBox.mp (hX i) k)
    have h2 := abs_le.mp (mem_symBox.mp (hX j) k)
    have e : (((2 * A + 2) * n : ℕ) : ℤ) = 2 * ((A * n : ℕ) : ℤ) + 2 * n := by push_cast; ring
    rw [Pi.sub_apply, abs_le, e]
    constructor <;> omega
  by_cases hinj : Function.Injective X
  swap
  · refine le_trans ?_ (defect_of_coincide (by positivity) hXX hinj)
    calc _ ≤ 2 * a ^ 2 * q ^ 2 := by gcongr; exact min_le_left _ _
      _ = _ := by ring
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg q)) ?_
  -- the four marks as colours, and the cube
  let e : Colour → Fin 4 := fun p => bif p.2 then (bif p.1 then 3 else 2) else bif p.1 then 1 else 0
  have he : Function.Injective e := by decide
  let x : Colour → Site 3 := fun p => X (e p)
  have hx : Function.Injective x := hinj.comp he
  let Q : Finset (Site 3) := cubeAt ![((A + 1) * n : ℕ), 0, 0] n
  have hQ : ∀ z ∈ Q, (((A + 1) * n : ℕ) : ℤ) ≤ z 0 ∧ z 0 < ((A + 1) * n : ℕ) + n ∧
      0 ≤ z 1 ∧ z 1 < n ∧ 0 ≤ z 2 ∧ z 2 < n := fun z hz => by
    have h := mem_cubeAt.mp hz
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    omega
  have hcard : (Q.card : ℝ) = (n : ℝ) ^ 3 := by rw [card_cubeAt]; push_cast; rfl
  have eA : (((A + 1) * n : ℕ) : ℤ) = ((A * n : ℕ) : ℤ) + n := by push_cast; ring
  have hxz : ∀ i, ∀ z ∈ Q, a * q ≤ critG 3 (X i - z) := fun i z hz => hlow n hn _ <| by
    have hz := hQ z hz
    have hi := fun k => abs_le.mp (mem_symBox.mp (hX i) k)
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
    have e : (((2 * A + 2) * n : ℕ) : ℤ) = 2 * ((A * n : ℕ) : ℤ) + 2 * n := by push_cast; ring
    refine mem_symBox3 ?_ ?_ ?_ <;>
      · rw [Pi.sub_apply, abs_le, e]
        constructor <;> omega
  have hxz' : ∀ i, ∀ z ∈ Q, critG 3 (X i - z) ≤ 27 * q := fun i z hz => critG_le_of_far hn <| by
    intro h
    have h0 := abs_le.mp (mem_symBox.mp h 0)
    have h1 := abs_le.mp (mem_symBox.mp (hX i) 0)
    have hz := hQ z hz
    rw [Pi.sub_apply] at h0
    omega
  have hG := critG_nonneg (d := 3) (by norm_num)
  have h := critical_one_bubble two_lt_three hx (b := fun _ => 1) (fun _ => zero_le_one) Q
  have hL : (n : ℝ) ^ 3 * (a * q) ^ 4 ≤ ∑ z ∈ Q, (1 : ℝ) * ∏ p, critG 3 (x p - z) := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    rw [one_mul]
    calc (a * q) ^ 4 = ∏ _p : Colour, a * q := by simp [prod_const, card_univ]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hxz (e p) z hz
  have htree : ∀ p r, ∀ z ∈ Q, ∀ w ∈ Q, treeKernel (fun y z => critG 3 (y - z)) (x p) (x r) z w
      ≤ 2 * (27 * q) ^ 2 * critG 3 (z - w) := fun p r z hz w hw => by
    unfold treeKernel
    simp only
    rw [critG_comm w (x r), critG_comm z (x r), critG_comm w z]
    have h1 := mul_le_mul (hxz' (e p) z hz) (hxz' (e r) w hw) (hG _) (by positivity)
    have h2 := mul_le_mul (hxz' (e p) w hw) (hxz' (e r) z hz) (hG _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (hG (z - w))
    change critG 3 (x p - z) * _ * critG 3 (x r - w) + _ * _ * _ ≤ _
    change (critG 3 (x p - z) * critG 3 (x r - w) + critG 3 (x p - w) * critG 3 (x r - z)) * _
      ≤ _ at h3
    linarith
  have htree0 : ∀ p r z w, 0 ≤ treeKernel (fun y z => critG 3 (y - z)) (x p) (x r) z w :=
    fun p r z w => add_nonneg (mul_nonneg (mul_nonneg (hG _) (hG _)) (hG _))
      (mul_nonneg (mul_nonneg (hG _) (hG _)) (hG _))
  have hrow : ∀ z ∈ Q, ∑ w ∈ Q, critG 3 (z - w) ^ 2 ≤ critBubble n := fun z hz => by
    have hinj' : Set.InjOn (fun w => z - w) (Q : Set (Site 3)) := fun _ _ _ _ h =>
      sub_right_injective h
    rw [← sum_image (f := fun y => critG 3 y ^ 2) hinj']
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun w hw => ?_)
      fun _ _ _ => sq_nonneg _
    have hz := hQ z hz; have hw := hQ w hw
    refine mem_symBox3 ?_ ?_ ?_ <;>
      · rw [Pi.sub_apply, abs_le]
        constructor <;> omega
  have hS : bubbleSum (fun y z => critG 3 (y - z)) x (fun _ => 1) Q
      ≤ 8 * (27 * q) ^ 4 * ((n : ℝ) ^ 3 * critBubble n) := by
    calc _ ≤ ∑ z ∈ Q, ∑ w ∈ Q, 8 * (27 * q) ^ 4 * critG 3 (z - w) ^ 2 := by
          refine sum_le_sum fun z hz => sum_le_sum fun w hw => ?_
          have t := fun p r p' r' => mul_le_mul (htree p r z hz w hw) (htree p' r' z hz w hw)
            (htree0 _ _ _ _) (mul_nonneg (by positivity) (hG _))
          have t1 := t (false, false) (true, false) (false, true) (true, true)
          have t2 := t (false, false) (false, true) (true, false) (true, true)
          rw [one_mul, one_mul]
          refine (add_le_add t1 t2).trans (le_of_eq ?_)
          ring
      _ ≤ ∑ _z ∈ Q, 8 * (27 * q) ^ 4 * critBubble n := sum_le_sum fun z hz => by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hrow z hz) (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; ring
  have hS' : bubbleSum (fun y z => critG 3 (y - z)) x (fun _ => 1) Q
      ≤ 8 * (27 * q) ^ 4 * (C * ((n : ℝ) ^ 3 * q) ^ 2) := by
    refine hS.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : (n : ℝ) ^ 3 * q = chi 3 n := by rw [hq]; field_simp
    rw [this]; exact hB
  have hS0 : 0 ≤ bubbleSum (fun y z => critG 3 (y - z)) x (fun _ => 1) Q :=
    sum_nonneg fun z _ => sum_nonneg fun w _ => mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (htree0 _ _ _ _) (htree0 _ _ _ _))
        (mul_nonneg (htree0 _ _ _ _) (htree0 _ _ _ _)))
  have hD := defect_eq_ursellOf x
  change defect (X 0) (X 1) (X 2) (X 3) = _ at hD
  rw [← hD] at h
  have h1 := (pow_le_pow_left₀ (by positivity) hL 2).trans h
  have hD0 : 0 < defect (X 0) (X 1) (X 2) (X 3) := by
    by_contra hcon
    have : defect (X 0) (X 1) (X 2) (X 3) / 2 * bubbleSum (fun y z => critG 3 (y - z)) x
        (fun _ => 1) Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS0
    have : 0 < ((n : ℝ) ^ 3 * (a * q) ^ 4) ^ 2 := by positivity
    linarith
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hS' (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hp : 0 < (n : ℝ) ^ 6 * q ^ 6 := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  linarith [h2, (by ring : ((n : ℝ) ^ 3 * (a * q) ^ 4) ^ 2 = a ^ 8 * q ^ 2 * (n ^ 6 * q ^ 6)),
    (by ring : defect (X 0) (X 1) (X 2) (X 3) / 2 *
      (8 * (27 * q) ^ 4 * (C * ((n : ℝ) ^ 3 * q) ^ 2)) =
      defect (X 0) (X 1) (X 2) (X 3) * (4 * 27 ^ 4 * C) * (n ^ 6 * q ^ 6))]

end StatMech.Ising.Scaling.Field
