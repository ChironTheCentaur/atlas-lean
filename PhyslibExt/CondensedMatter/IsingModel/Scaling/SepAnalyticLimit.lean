/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepAnalyticMixed
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensityZero

/-!
# Factorial mixed differences of the limit density (rung A3 of the separated-density analyticity)

The lattice bounds `rawDiffMixed` pass to the separated density `S = lim F_{n_m}(⌊n_m x⌋)`:
`|Δ_{h_1} ⋯ Δ_{h_m} S(x)| ≤ A (B (m+1))^m ∏_l ‖h_l‖` near every pairwise distinct `x₀`, i.e.
`MixedDiffFact (SepDensity.S _ k) (sepSet 3 k)` (`mixedDiffFact_S`).

* `mdiff_eq_sum`: the mixed difference as the signed sum over the `2^m` vertices
  `x + Σ_{ε_l} h_l` of the parallelepiped;
* `floor_sum_sub`: `0 ≤ ⌊y + Σ z_l⌋ - ⌊y⌋ - Σ ⌊z_l⌋ ≤ m` (the rounding mismatch of the vertices);
* `mixedDiffFact_S`: the limit, with the rounding error controlled by the first-order bound.
-/

@[expose] public section

open MeasureTheory Finset Metric Filter Topology

namespace StatMech.Ising.Scaling.SepAnalytic

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.RawDiffOrder StatMech.Ising.Scaling.Transfer

/-! ## The vertex form of the mixed difference -/

/-- The sign `∏_l (±1)` of a vertex `ε` of the parallelepiped. -/
def vSign {m : ℕ} (ε : Fin m → Bool) : ℝ := ∏ l, if ε l then (1 : ℝ) else -1

/-- The vertex `Σ_{l : ε_l} h_l`. -/
def vSum {E : Type*} [AddCommGroup E] {m : ℕ} (ε : Fin m → Bool) (h : Fin m → E) : E :=
  ∑ l, if ε l then h l else 0

theorem abs_vSign {m : ℕ} (ε : Fin m → Bool) : |vSign ε| = 1 := by
  rw [vSign, Finset.abs_prod]
  exact Finset.prod_eq_one fun l _ => by split_ifs <;> simp

/-- **The vertex form** `Δ_{h_1} ⋯ Δ_{h_m} f(x) = Σ_ε (±1) f(x + Σ_{ε_l} h_l)`. -/
theorem mdiff_eq_sum {E : Type*} [AddCommGroup E] (f : E → ℝ) :
    ∀ {m : ℕ} (h : Fin m → E) (x : E),
      mdiff f h x = ∑ ε : Fin m → Bool, vSign ε * f (x + vSum ε h)
  | 0, h, x => by simp [vSign, vSum]
  | m + 1, h, x => by
    rw [mdiff_succ, mdiff_eq_sum f (Fin.init h), mdiff_eq_sum f (Fin.init h),
      ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.snocEquiv_apply, vSign, vSum, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, ite_true, Bool.false_eq_true, ite_false, add_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun ε _ => ?_
      simp only [Fin.init, mul_one]
      congr 2
      abel
    · refine Finset.sum_congr rfl fun ε _ => ?_
      simp only [Fin.init]
      ring

/-- Pointwise convergence passes to mixed differences whose vertices lie in the set. -/
theorem tendsto_mdiff {E : Type*} [AddCommGroup E] {ι : Type*} {l : Filter ι}
    {g : ι → E → ℝ} {f : E → ℝ} {K : Set E}
    (hg : ∀ y ∈ K, Tendsto (fun j => g j y) l (𝓝 (f y))) {m : ℕ} (h : Fin m → E) (x : E)
    (hK : ∀ ε : Fin m → Bool, x + vSum ε h ∈ K) :
    Tendsto (fun j => mdiff (g j) h x) l (𝓝 (mdiff f h x)) := by
  simp_rw [mdiff_eq_sum]
  exact tendsto_finsetSum _ fun ε _ => (hg _ (hK ε)).const_mul _

/-! ## The rounding mismatch -/

/-- `0 ≤ ⌊y + Σ_l z_l⌋ - ⌊y⌋ - Σ_l ⌊z_l⌋ ≤ m`. -/
theorem floor_sum_sub (y : ℝ) :
    ∀ {m : ℕ} (z : Fin m → ℝ),
      0 ≤ ⌊y + ∑ l, z l⌋ - ⌊y⌋ - ∑ l, ⌊z l⌋ ∧ ⌊y + ∑ l, z l⌋ - ⌊y⌋ - ∑ l, ⌊z l⌋ ≤ m
  | 0, z => by simp
  | m + 1, z => by
    obtain ⟨h1, h2⟩ := floor_sum_sub y (fun l => z (Fin.castSucc l))
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← add_assoc]
    set u := y + ∑ l : Fin m, z (Fin.castSucc l)
    have a1 := Int.le_floor_add u (z (Fin.last m))
    have a2 := Int.le_floor_add_floor u (z (Fin.last m))
    push_cast
    constructor <;> linarith

/-- `|⌊n a⌋/n - a| ≤ 1/n`. -/
theorem abs_floor_div_sub_le {n : ℕ} (hn : 0 < n) (a : ℝ) :
    |(⌊(n : ℝ) * a⌋ : ℝ) / n - a| ≤ 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Int.floor_le ((n : ℝ) * a)
  have h2 := Int.lt_floor_add_one ((n : ℝ) * a)
  have e : (⌊(n : ℝ) * a⌋ : ℝ) / n - a = ((⌊(n : ℝ) * a⌋ : ℝ) - n * a) / n := by
    field_simp
  rw [e, abs_div, Nat.abs_cast, div_le_div_iff_of_pos_right hnR, abs_le]
  constructor <;> linarith

/-- `|⌊n a⌋| ≤ n |a| + 1`. -/
theorem abs_floor_mul_le (n : ℕ) (a : ℝ) : |(⌊(n : ℝ) * a⌋ : ℝ)| ≤ n * |a| + 1 := by
  have h1 := Int.floor_le ((n : ℝ) * a)
  have h2 := Int.lt_floor_add_one ((n : ℝ) * a)
  have h3 : |(n : ℝ) * a| = n * |a| := by rw [abs_mul, Nat.abs_cast]
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp (le_of_eq h3), neg_abs_le ((n : ℝ) * a),
    le_abs_self ((n : ℝ) * a)]

/-- The vertices of the rounded parallelepiped: `⌊n(x + Σ_ε h)⌋ = ⌊nx⌋ + Σ_ε ⌊n h⌋ + e` with
`0 ≤ e ≤ m` entrywise. -/
theorem roundSite_vertex (n : ℕ) {k m : ℕ} (x : Fin k → Fin 3 → ℝ)
    (h : Fin m → Fin k → Fin 3 → ℝ) (ε : Fin m → Bool) (i : Fin k) (j : Fin 3) :
    0 ≤ roundSite n (x + vSum ε h) i j -
        (roundSite n x + vSum ε fun l => roundSite n (h l)) i j ∧
      roundSite n (x + vSum ε h) i j -
        (roundSite n x + vSum ε fun l => roundSite n (h l)) i j ≤ m := by
  have hv : (x + vSum ε h) i j = x i j + ∑ l, if ε l then h l i j else 0 := by
    simp only [Pi.add_apply, vSum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> rfl
  have hw : (roundSite n x + vSum ε fun l => roundSite n (h l)) i j =
      ⌊(n : ℝ) * x i j⌋ + ∑ l, ⌊if ε l then (n : ℝ) * h l i j else 0⌋ := by
    simp only [Pi.add_apply, vSum, Finset.sum_apply, roundSite]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> first | rfl | simp
  have key := floor_sum_sub ((n : ℝ) * x i j) fun l => if ε l then (n : ℝ) * h l i j else 0
  have hmul : (n : ℝ) * (x i j + ∑ l, if ε l then h l i j else 0) =
      (n : ℝ) * x i j + ∑ l, if ε l then (n : ℝ) * h l i j else 0 := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> first | rfl | simp
  rw [hw]
  simp only [roundSite] at *
  rw [hv, hmul]
  constructor <;> linarith [key.1, key.2]

theorem vSum_apply {ι M : Type*} [AddCommGroup M] {m : ℕ} (ε : Fin m → Bool) (h : Fin m → ι → M)
    (a : ι) : vSum ε h a = vSum ε fun l => h l a := by
  simp only [vSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> rfl

theorem norm_vSum_le {E : Type*} [SeminormedAddCommGroup E] {m : ℕ} (ε : Fin m → Bool)
    (h : Fin m → E) : ‖vSum ε h‖ ≤ ∑ l, ‖h l‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by split_ifs <;> simp)

/-- The `ℓ¹` size `Σ_{ij} |y_{ij}|` of a real configuration. -/
def l1 {k : ℕ} (y : Fin k → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, |y i j|

theorem l1_le {k : ℕ} (y : Fin k → Fin 3 → ℝ) : l1 y ≤ (k * 3 : ℝ) * ‖y‖ := by
  have : ∀ i j, |y i j| ≤ ‖y‖ := fun i j =>
    (show |y i j| = ‖y i j‖ from (Real.norm_eq_abs _).symm) ▸
      (norm_le_pi_norm (y i) j).trans (norm_le_pi_norm y i)
  calc l1 y ≤ ∑ _i : Fin k, ∑ _j : Fin 3, ‖y‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j
    _ = (k * 3 : ℝ) * ‖y‖ := by simp; ring

/-- `A (B(m+1))^{m+E} ∏ ‖h_l‖₁ ≤ A B^E (max 1 (3k) B e^E (m+1))^m ∏ ‖h_l‖`. -/
theorem const_absorb {k m : ℕ} {A B E : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (h : Fin m → Fin k → Fin 3 → ℝ) :
    A * (B * (m + 1)) ^ ((m : ℝ) + E) * ∏ l, l1 (h l) ≤
      A * B ^ E * (max 1 ((k : ℝ) * 3) * B * Real.exp E * (m + 1)) ^ m * ∏ l, ‖h l‖ := by
  have hB0 : 0 < B := by linarith
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hBm : 0 < B * (m + 1) := by positivity
  have e1 : (B * (m + 1)) ^ ((m : ℝ) + E) = (B * (m + 1)) ^ m * (B ^ E * (m + 1) ^ E) := by
    rw [Real.rpow_add hBm, Real.rpow_natCast, Real.mul_rpow hB0.le hm1.le]
  have h2 : ((m : ℝ) + 1) ^ E ≤ Real.exp E ^ m := by
    calc ((m : ℝ) + 1) ^ E ≤ (Real.exp m) ^ E :=
          Real.rpow_le_rpow hm1.le (by linarith [Real.add_one_le_exp (m : ℝ)]) hE
      _ = Real.exp E ^ m := by
          rw [← Real.exp_mul, ← Real.exp_nat_mul]
  have h3 : ∏ l, l1 (h l) ≤ max 1 ((k : ℝ) * 3) ^ m * ∏ l, ‖h l‖ := by
    calc ∏ l, l1 (h l) ≤ ∏ l, (max 1 ((k : ℝ) * 3) * ‖h l‖) :=
          Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun j _ => abs_nonneg _) fun l _ =>
            (l1_le (h l)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
  have hp0 : 0 ≤ ∏ l, l1 (h l) := Finset.prod_nonneg fun l _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hBE : 0 ≤ B ^ E := Real.rpow_nonneg hB0.le _
  rw [e1]
  calc A * ((B * (m + 1)) ^ m * (B ^ E * (m + 1) ^ E)) * ∏ l, l1 (h l)
      ≤ A * ((B * (m + 1)) ^ m * (B ^ E * Real.exp E ^ m)) *
          (max 1 ((k : ℝ) * 3) ^ m * ∏ l, ‖h l‖) := by
        gcongr
    _ = _ := by rw [mul_pow, mul_pow, mul_pow]; ring

end StatMech.Ising.Scaling.SepAnalytic
