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

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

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

/-! ## The limit -/

local notation "hd3" => (by norm_num : 2 < 3)

/-- **Factorial mixed differences of the separated density**: about every pairwise distinct
`x₀`, `|Δ_{h_1} ⋯ Δ_{h_m} S(x)| ≤ A (B (m+1))^m ∏_l ‖h_l‖` for `x` near `x₀`, small steps and
every order `m`, with `A, B` fixed once. -/
theorem mixedDiffFact_S [MomentScales 3] (k : ℕ) :
    MixedDiffFact (SepDensity.S (by norm_num : 2 < 3) k) (SepDensity.sepSet 3 k) := by
  intro x₀ hx₀
  obtain ⟨r₀, hr₀, ρ, hρ, A, B, E, hA, hB, hE, hmix⟩ := rawDiffMixed k x₀ hx₀
  have hB0 : 0 < B := by linarith
  -- zeroth and first order
  obtain ⟨N0, hN0⟩ := hmix 0
  obtain ⟨N1, hN1⟩ := hmix 1
  set C0 : ℝ := A * (B * (((0 : ℕ) : ℝ) + 1)) ^ (((0 : ℕ) : ℝ) + E)
  set C1 : ℝ := A * (B * (((1 : ℕ) : ℝ) + 1)) ^ (((1 : ℕ) : ℝ) + E)
  have hC0 : 0 ≤ C0 := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hC1 : 0 ≤ C1 := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hzero : ∀ n ≥ N0, ∀ X : Fin k → Site 3,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) → |normCorr 3 n k X| ≤ C0 := by
    intro n hn X hX
    have := hN0 n hn X hX (fun l => l.elim0) (fun l => l.elim0)
    rw [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    exact this
  have hfirst : ∀ n ≥ N1, ∀ X : Fin k → Site 3,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) → ∀ e : Fin k → Site 3,
      (∀ i j, |(e i j : ℝ)| ≤ ρ * n) →
        (n : ℝ) * |normCorr 3 n k (X + e) - normCorr 3 n k X| ≤ C1 * latNorm1 e := by
    intro n hn X hX e he
    have := hN1 n hn X hX (fun _ => e) (fun l i j => by rw [Nat.cast_one, one_mul]; exact he i j)
    have hm1 : mdiff (normCorr 3 n k) (fun _ : Fin 1 => e) X =
        normCorr 3 n k (X + e) - normCorr 3 n k X := rfl
    rw [hm1, pow_one, Fin.prod_univ_one] at this
    exact this
  -- the limit on the closed ball
  obtain ⟨Nρ, hNρ⟩ := exists_nat_gt ρ⁻¹
  have hρn : ∀ n : ℕ, Nρ ≤ n → 1 ≤ ρ * n := by
    intro n hn
    have : ρ⁻¹ < n := hNρ.trans_le (by exact_mod_cast hn)
    rw [inv_lt_iff_one_lt_mul₀ hρ] at this
    linarith
  set Nl := max (max N0 N1) Nρ
  have hlat1 : ∀ i : Fin k, ∀ j : Fin 3, latNorm1 (unitStep i j : Fin k → Site 3) = 1 := by
    intro i j
    have hinner : ∀ b, b ≠ i → ∑ j', |((unitStep i j b j' : ℤ) : ℝ)| = 0 := fun b hb => by
      simp [unitStep, Pi.single_eq_of_ne hb]
    have hii : ∑ j', |((unitStep i j i j' : ℤ) : ℝ)| = 1 := by
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [unitStep, Pi.single_eq_of_ne hb])
        (by simp)]
      simp [unitStep]
    rw [latNorm1, Finset.sum_eq_single i (fun b _ hb => hinner b hb) (by simp), hii]
  have hBl : ∀ n ≥ Nl, ∀ X : Fin k → Site 3,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) → |normCorr 3 n k X| ≤ max C0 C1 :=
    fun n hn X hX => (hzero n (le_of_max_le_left (le_of_max_le_left hn)) X hX).trans
      (le_max_left _ _)
  have hLl : ∀ n ≥ Nl, ∀ X : Fin k → Site 3, ∀ i j,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) →
      (fun i' => scalePt n ((X + unitStep i j) i')) ∈ closedBall x₀ (2 * r₀) →
      (n : ℝ) * |normCorr 3 n k (X + unitStep i j) - normCorr 3 n k X| ≤ max C0 C1 := by
    intro n hn X i j hX _
    have h1 := hρn n (le_of_max_le_right hn)
    refine (hfirst n (le_of_max_le_right (le_of_max_le_left hn)) X hX _ fun i' j' => ?_).trans ?_
    · have hu : |((unitStep i j i' j' : ℤ) : ℝ)| ≤ 1 := by
        by_cases hi : i' = i
        · subst hi
          by_cases hj : j' = j
          · subst hj; simp [unitStep]
          · simp [unitStep, Pi.single_eq_of_ne hj]
        · simp [unitStep, Pi.single_eq_of_ne hi]
      linarith
    · rw [hlat1, mul_one]; exact le_max_right _ _
  obtain ⟨f, -, hconv, -⟩ := lattice_limit_identify hd3 x₀ hr₀ (le_max_of_le_left hC0) Nl hBl hLl
  have hS : ∀ y ∈ closedBall x₀ r₀, Tendsto (fun j => roundedCorr 3 (isingSubseq hd3 j) k y)
      atTop (𝓝 (SepDensity.S hd3 k y)) := by
    intro y hy
    have ht := hconv.tendsto_at hy
    have e : SepDensity.S hd3 k y = f y := ht.limUnder_eq
    rw [e]; exact ht
  -- the witnesses
  set ρ' := min (ρ / 2) (r₀ / 2)
  have hρ' : 0 < ρ' := lt_min (by positivity) (by positivity)
  refine ⟨r₀ / 2, by positivity, A * B ^ E, max 1 ((k : ℝ) * 3) * B * Real.exp E, ρ', hρ',
    fun m h hh x hx => ?_⟩
  refine le_trans ?_ (const_absorb hA hB hE h)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hsumh : ∑ l, ‖h l‖ ≤ ρ' := by
    calc ∑ l, ‖h l‖ ≤ ∑ _l : Fin m, ρ' / (m + 1) := Finset.sum_le_sum fun l _ => hh l
      _ = m * ρ' / (m + 1) := by simp; ring
      _ ≤ ρ' := by rw [div_le_iff₀ hm1]; nlinarith
  have hxr : dist x x₀ < r₀ / 2 := mem_ball.mp hx
  have hvert : ∀ ε : Fin m → Bool, dist (x + vSum ε h) x₀ ≤ r₀ := by
    intro ε
    have h1 : dist (x + vSum ε h) x ≤ ∑ l, ‖h l‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact norm_vSum_le ε h
    have h2 : ρ' ≤ r₀ / 2 := min_le_right _ _
    linarith [dist_triangle (x + vSum ε h) x x₀]
  have hhij : ∀ l i j, |h l i j| ≤ ρ / 2 / (m + 1) := by
    intro l i j
    have := (norm_le_pi_norm (h l i) j).trans (norm_le_pi_norm (h l) i)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((hh l).trans (div_le_div_of_nonneg_right (min_le_left _ _) hm1.le))
  -- the lattice estimate at order m
  obtain ⟨Nm, hNm⟩ := hmix m
  set c : ℝ := (B * (m + 1)) ^ ((m : ℝ) + E)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  set G : ℝ → ℝ := fun t => A * c * ∏ l, (l1 (h l) + (k * 3 : ℝ) * t) +
    2 ^ m * (C1 * ((k * 3 : ℝ) * m)) * t
  have hGc : Continuous G := by
    refine (continuous_const.mul (continuous_finsetProd _ fun l _ =>
      continuous_const.add (continuous_const.mul continuous_id))).add
      (continuous_const.mul continuous_id)
  have hG0 : G 0 = A * c * ∏ l, l1 (h l) := by simp [G]
  have hinv : Tendsto (fun j => (1 : ℝ) / (isingSubseq hd3 j : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_isingSubseq hd3)
  have hGt : Tendsto (fun j => G (1 / (isingSubseq hd3 j : ℝ))) atTop
      (𝓝 (A * c * ∏ l, l1 (h l))) := by
    rw [← hG0]; exact (hGc.tendsto 0).comp hinv
  have hLt : Tendsto (fun j => |mdiff (roundedCorr 3 (isingSubseq hd3 j) k) h x|) atTop
      (𝓝 |mdiff (SepDensity.S hd3 k) h x|) :=
    (tendsto_mdiff (K := closedBall x₀ r₀) hS h x fun ε => mem_closedBall.2 (hvert ε)).abs
  refine le_of_tendsto_of_tendsto hLt hGt ?_
  set Nb : ℕ := max (max N1 Nm) (⌈((m : ℝ) + 1) / r₀ + 2 * m / ρ⌉₊ + 1)
  filter_upwards [(tendsto_isingSubseq hd3).eventually (eventually_ge_atTop Nb)] with j hj
  set n := isingSubseq hd3 j
  have hn1 : N1 ≤ n := le_of_max_le_left (le_of_max_le_left hj)
  have hnm : Nm ≤ n := le_of_max_le_right (le_of_max_le_left hj)
  have hnb : ((m : ℝ) + 1) / r₀ + 2 * m / ρ + 1 ≤ n := by
    have h2 : ((⌈((m : ℝ) + 1) / r₀ + 2 * m / ρ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast le_of_max_le_right hj
    push_cast at h2
    linarith [Nat.le_ceil (((m : ℝ) + 1) / r₀ + 2 * m / ρ)]
  have hnR : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ ((m : ℝ) + 1) / r₀ + 2 * m / ρ := by positivity
    linarith
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hnpos : (0 : ℝ) < n := by linarith
  have hmr : ((m : ℝ) + 1) / n ≤ r₀ := by
    rw [div_le_iff₀ hnpos]
    have : ((m : ℝ) + 1) / r₀ ≤ n := by
      have : (0 : ℝ) ≤ 2 * m / ρ := by positivity
      linarith
    rw [div_le_iff₀ hr₀] at this; linarith
  have hmρ : 2 * (m : ℝ) ≤ ρ * n := by
    have : 2 * (m : ℝ) / ρ ≤ n := by
      have : (0 : ℝ) ≤ ((m : ℝ) + 1) / r₀ := by positivity
      linarith
    rw [div_le_iff₀ hρ] at this; linarith
  -- the rounded data
  set X : Fin k → Site 3 := roundSite n x
  set w : Fin m → Fin k → Site 3 := fun l => roundSite n (h l)
  set F := normCorr 3 n k
  -- every lattice vertex, rescaled, is within (m+1)/n of the real vertex
  have hZ : ∀ ε : Fin m → Bool,
      (fun i => scalePt n ((X + vSum ε w) i)) ∈ closedBall x₀ (2 * r₀) := by
    intro ε
    have hent : dist (fun i => scalePt n ((X + vSum ε w) i)) (x + vSum ε h) ≤ (m + 1) / n := by
      refine (dist_pi_le_iff (by positivity)).2 fun i => (dist_pi_le_iff (by positivity)).2
        fun j => ?_
      rw [Real.dist_eq]
      have hZe : (((X + vSum ε w) i j : ℤ) : ℝ) = (⌊(n : ℝ) * x i j⌋ : ℝ) +
          ∑ l, if ε l then (⌊(n : ℝ) * h l i j⌋ : ℝ) else 0 := by
        rw [Pi.add_apply, Pi.add_apply, vSum_apply, vSum_apply]
        simp only [vSum]
        push_cast
        rfl
      have hxe : (x + vSum ε h) i j = x i j + ∑ l, if ε l then h l i j else 0 := by
        rw [Pi.add_apply, Pi.add_apply, vSum_apply, vSum_apply]; rfl
      change |(((X + vSum ε w) i j : ℤ) : ℝ) / n - (x + vSum ε h) i j| ≤ _
      rw [hZe, hxe]
      have e1 : ((⌊(n : ℝ) * x i j⌋ : ℝ) + ∑ l, if ε l then (⌊(n : ℝ) * h l i j⌋ : ℝ) else 0) / n -
          (x i j + ∑ l, if ε l then h l i j else 0) =
          ((⌊(n : ℝ) * x i j⌋ : ℝ) / n - x i j) +
            ∑ l, (if ε l then (⌊(n : ℝ) * h l i j⌋ : ℝ) / n - h l i j else 0) := by
        rw [add_div, Finset.sum_div, add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      have hs : |∑ l, (if ε l then (⌊(n : ℝ) * h l i j⌋ : ℝ) / n - h l i j else 0)| ≤ m / n := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l, |if ε l then (⌊(n : ℝ) * h l i j⌋ : ℝ) / n - h l i j else 0|
            ≤ ∑ _l : Fin m, 1 / (n : ℝ) := Finset.sum_le_sum fun l _ => by
              split_ifs
              · exact abs_floor_div_sub_le hn0 _
              · simp
          _ = m / n := by simp [div_eq_mul_inv]
      have := abs_floor_div_sub_le hn0 (x i j)
      rw [add_div]
      linarith
    rw [mem_closedBall]
    linarith [dist_triangle (fun i => scalePt n ((X + vSum ε w) i)) (x + vSum ε h) x₀,
      hvert ε]
  have hX : (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) := by
    have := hZ fun _ => false
    simpa [vSum] using this
  -- the order-m lattice bound
  have hw : ∀ l i j, (m : ℝ) * |(w l i j : ℝ)| ≤ ρ * n := by
    intro l i j
    have h1 : |(w l i j : ℝ)| ≤ n * |h l i j| + 1 := abs_floor_mul_le n _
    have h2 : (n : ℝ) * |h l i j| ≤ n * (ρ / 2 / (m + 1)) :=
      mul_le_mul_of_nonneg_left (hhij l i j) hnpos.le
    have h3 : (m : ℝ) * (n * (ρ / 2 / (m + 1))) ≤ ρ * n / 2 := by
      rw [show (m : ℝ) * (n * (ρ / 2 / (m + 1))) = (ρ * n / 2) * (m / (m + 1)) by
        field_simp]
      have : (m : ℝ) / (m + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
      have : 0 ≤ ρ * n / 2 := by positivity
      nlinarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hlat := hNm n hnm X hX w hw
  -- the rounding error at each vertex
  have hvx : ∀ ε : Fin m → Bool,
      |F (roundSite n (x + vSum ε h)) - F (X + vSum ε w)| ≤ C1 * ((k * 3 : ℝ) * m) / n := by
    intro ε
    set e : Fin k → Site 3 := roundSite n (x + vSum ε h) - (X + vSum ε w)
    have hYe : roundSite n (x + vSum ε h) = (X + vSum ε w) + e := by simp [e]
    have he : ∀ i j, 0 ≤ e i j ∧ e i j ≤ m := fun i j => roundSite_vertex n x h ε i j
    have he' : ∀ i j, |(e i j : ℝ)| ≤ ρ * n := by
      intro i j
      have := he i j
      rw [abs_le]
      constructor
      · have : (0 : ℝ) ≤ e i j := by exact_mod_cast this.1
        have : 0 ≤ ρ * n := by positivity
        linarith
      · have : (e i j : ℝ) ≤ m := by exact_mod_cast this.2
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
    have hl1 : latNorm1 e ≤ (k * 3 : ℝ) * m := by
      calc latNorm1 e ≤ ∑ _i : Fin k, ∑ _j : Fin 3, (m : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_of_nonneg (by exact_mod_cast (he i j).1)]; exact_mod_cast (he i j).2
        _ = (k * 3 : ℝ) * m := by simp; ring
    have := hfirst n hn1 _ (hZ ε) e he'
    rw [hYe, le_div_iff₀ hnpos, mul_comm]
    exact this.trans (mul_le_mul_of_nonneg_left hl1 hC1)
  -- assemble
  have hsplit : mdiff (roundedCorr 3 n k) h x =
      mdiff F w X + ∑ ε : Fin m → Bool,
        vSign ε * (F (roundSite n (x + vSum ε h)) - F (X + vSum ε w)) := by
    rw [mdiff_eq_sum, mdiff_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [roundedCorr, F, X]
    ring
  have herr : |∑ ε : Fin m → Bool,
      vSign ε * (F (roundSite n (x + vSum ε h)) - F (X + vSum ε w))| ≤
        2 ^ m * (C1 * ((k * 3 : ℝ) * m) / n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ε : Fin m → Bool, |vSign ε * (F (roundSite n (x + vSum ε h)) - F (X + vSum ε w))|
        ≤ ∑ _ε : Fin m → Bool, C1 * ((k * 3 : ℝ) * m) / n :=
          Finset.sum_le_sum fun ε _ => by rw [abs_mul, abs_vSign, one_mul]; exact hvx ε
      _ = 2 ^ m * (C1 * ((k * 3 : ℝ) * m) / n) := by
          simp [Finset.card_univ, Fintype.card_bool]
  have hprod : (∏ l, latNorm1 (w l)) / (n : ℝ) ^ m ≤ ∏ l, (l1 (h l) + (k * 3 : ℝ) * (1 / n)) := by
    have hpn : (n : ℝ) ^ m = ∏ _l : Fin m, (n : ℝ) := by simp
    rw [hpn, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod₀ (fun l _ => div_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => abs_nonneg _) hnpos.le) fun l _ => ?_
    rw [div_le_iff₀ hnpos]
    calc latNorm1 (w l) ≤ ∑ i, ∑ j, ((n : ℝ) * |h l i j| + 1) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_floor_mul_le n _
      _ = (l1 (h l) + (k * 3 : ℝ) * (1 / n)) * n := by
          simp only [l1, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
          field_simp
  have hlat' : |mdiff F w X| ≤ A * c * ∏ l, (l1 (h l) + (k * 3 : ℝ) * (1 / n)) := by
    have hnm' : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hnpos m
    rw [← le_div_iff₀' hnm'] at hlat
    refine hlat.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hA hc)
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have : G (1 / (n : ℝ)) = A * c * ∏ l, (l1 (h l) + (k * 3 : ℝ) * (1 / n)) +
      2 ^ m * (C1 * ((k * 3 : ℝ) * m)) * (1 / n) := rfl
  rw [this]
  have e2 : 2 ^ m * (C1 * ((k * 3 : ℝ) * m) / n) = 2 ^ m * (C1 * ((k * 3 : ℝ) * m)) * (1 / n) := by
    ring
  linarith

end StatMech.Ising.Scaling.SepAnalytic
