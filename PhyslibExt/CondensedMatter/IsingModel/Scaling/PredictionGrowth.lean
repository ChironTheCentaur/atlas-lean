/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SpreadDichotomy
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepUniformLattice

/-!
# Correlations of Every Limit Field from One Prediction Bound

`SpreadDichotomy` shows that every limit field of the critical 3D Ising model is correlated at
positive distance iff `χ_n = ∑_{‖x‖ ≤ n} G(x)` grows by a fixed factor across a fixed window at all
large scales. Here this growth is deduced from **one named inequality** for `g(n) = G(n e₀)`,

`PredictionBound`: `g(20 R) ∑_{j ≤ R} (j + 2) g(j) ≤ C R² g(R)²` for all `R ≥ 1`.

* `cube_mul_axis_ge_of_prediction`: then `c χ_R ≤ R³ g(R)` for **all** `R ≥ 1`. Put
  `a_R = R³ g(R) / χ_R`. The bound gives `a_{20 R} ≤ D a_R²`. If some `a_R` were smaller than
  `1 / (2 D)`, the numbers `a_{20^k R}` would decay doubly exponentially and `χ` would stay bounded,
  which is false at the critical point.
* `chi_growth_of_prediction`: then `(1 + c) χ_n ≤ χ_{4 n}` for all `n ≥ 1`.
* `separated_pos_of_prediction`: then **every** limit field, along **every** sequence of scales, has
  positive covariance between two nonnegative tests with supports at positive distance.

`PredictionBound` is **not proved here**. It is a hypothesis of these theorems. It is a step in the
proof of Theorem 16 of Y. Shmalo, *Strict power decay of critical Ising correlations in three
dimensions* (preprint, Zenodo 25190341, 2026), which uses an idea of
T. C. Huang (Hexagon preprint 2612.01421) and the correlation inequality of J. Ding, J. Song and
R. Sun for signed fields (arXiv:2107.09243). Both preprints are recent and not refereed.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law

/-- `g(n) = G(n e₀)`, the critical two-point function on an axis. -/
noncomputable def axisG (n : ℕ) : ℝ := critG 3 ![(n : ℤ), 0, 0]

/-- **The prediction bound** (a hypothesis, not proved here):
`g(20 R) ∑_{j ≤ R} (j + 2) g(j) ≤ C R² g(R)²` for all `R ≥ 1`. -/
def PredictionBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    axisG (20 * R) * ∑ j ∈ range (R + 1), ((j : ℝ) + 2) * axisG j ≤ C * (R : ℝ) ^ 2 * axisG R ^ 2

lemma axisG_nonneg (n : ℕ) : 0 ≤ axisG n := critG_nonneg (by norm_num) _

lemma critG_le_axisG {z : Site 3} {m : ℕ} (hz : z ∉ symBox 3 m) : critG 3 z ≤ axisG (m + 1) := by
  simp only [mem_symBox, not_forall, not_le] at hz
  obtain ⟨i, hi⟩ := hz
  exact critG_le_axis (m := m + 1) (i := i) (by push_cast; omega)

lemma card_symBox_real (n : ℕ) : ((symBox 3 n).card : ℝ) = (2 * n + 1) ^ 3 := by
  rw [card_symBox]; push_cast; ring

/-- The mass between two boxes, bounded by the axis value at the inner radius. -/
lemma chi_sub_le {m n : ℕ} (h : m ≤ n) :
    chi 3 n - chi 3 m ≤ ((2 * n + 1) ^ 3 - (2 * m + 1) ^ 3) * axisG (m + 1) := by
  have h1 := sum_sdiff (f := critG 3) (symBox_mono (d := 3) h)
  have h2 : chi 3 n - chi 3 m = ∑ z ∈ symBox 3 n \ symBox 3 m, critG 3 z := by
    rw [chi, chi, boxSum, boxSum]; linarith
  have h3 : ((symBox 3 n \ symBox 3 m).card : ℝ) = (2 * n + 1) ^ 3 - (2 * m + 1) ^ 3 := by
    rw [card_sdiff_of_subset (symBox_mono h), Nat.cast_sub (card_le_card (symBox_mono h)),
      card_symBox_real, card_symBox_real]
  rw [h2, ← h3, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun z hz => critG_le_axisG (mem_sdiff.mp hz).2

lemma axisG_anti {m n : ℕ} (h : m ≤ n) : axisG n ≤ axisG m :=
  critG_le_axis (z := ![(n : ℤ), 0, 0]) (m := m) (i := 0) (by simpa using h)

/-- `χ_R ≤ 27 (R + 1) ∑_{j ≤ R} (j + 2) g(j)`. -/
lemma chi_le_weighted (R : ℕ) :
    chi 3 R ≤ 27 * ((R : ℝ) + 1) * ∑ j ∈ range (R + 1), ((j : ℝ) + 2) * axisG j := by
  induction R with
  | zero =>
    have h0 : chi 3 0 = axisG 0 := by
      have hbox : symBox 3 0 = {(![0, 0, 0] : Site 3)} := by
        ext x
        rw [mem_symBox, mem_singleton]
        constructor
        · intro h; funext i; have := h i; fin_cases i <;> simpa using this
        · rintro rfl i; fin_cases i <;> simp
      rw [chi, boxSum, hbox, sum_singleton]; rfl
    have := axisG_nonneg 0
    rw [h0]
    simp
    linarith
  | succ R ih =>
    have h := chi_sub_le (Nat.le_succ R)
    have hg := axisG_nonneg (R + 1)
    have hS : 0 ≤ ∑ j ∈ range (R + 1), ((j : ℝ) + 2) * axisG j :=
      sum_nonneg fun j _ => mul_nonneg (by positivity) (axisG_nonneg j)
    rw [sum_range_succ]
    set S := ∑ j ∈ range (R + 1), ((j : ℝ) + 2) * axisG j
    push_cast at h ⊢
    have hR : (0 : ℝ) ≤ R := R.cast_nonneg
    have h2 : ((2 * ((R : ℝ) + 1) + 1) ^ 3 - (2 * R + 1) ^ 3) * axisG (R + 1) ≤
        27 * (R + 1 + 1) * ((R + 1 + 2) * axisG (R + 1)) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hg
      nlinarith
    nlinarith

/-- **Regularity at every scale from the prediction bound**: `c χ_R ≤ R³ g(R)` for all `R ≥ 1`. -/
theorem cube_mul_axis_ge_of_prediction (h : PredictionBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c * chi 3 R ≤ (R : ℝ) ^ 3 * axisG R := by
  obtain ⟨C, hC, hP⟩ := h
  set D : ℝ := 8000 * (54 * C)
  have hD : 0 < D := by positivity
  refine ⟨1 / (2 * D), by positivity, fun R₀ hR₀ => ?_⟩
  by_contra! hcon
  have hχ : ∀ n, 0 < chi 3 n := chi_pos (by norm_num)
  let a : ℕ → ℝ := fun R => (R : ℝ) ^ 3 * axisG R / chi 3 R
  have ha0 : ∀ R, 0 ≤ a R := fun R =>
    div_nonneg (mul_nonneg (by positivity) (axisG_nonneg R)) (hχ R).le
  -- the quadratic recursion
  have hrec : ∀ R, 1 ≤ R → a (20 * R) ≤ D * a R ^ 2 := fun R hR => by
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h1 := hP R hR
    have h2 := chi_le_weighted R
    set S := ∑ j ∈ range (R + 1), ((j : ℝ) + 2) * axisG j
    have hS : 0 ≤ S := sum_nonneg fun j _ => mul_nonneg (by positivity) (axisG_nonneg j)
    have h3 : chi 3 R ≤ 54 * R * S := h2.trans (by nlinarith)
    have h4 : axisG (20 * R) * chi 3 R ≤ 54 * C * (R : ℝ) ^ 3 * axisG R ^ 2 := by
      calc axisG (20 * R) * chi 3 R ≤ axisG (20 * R) * (54 * R * S) :=
            mul_le_mul_of_nonneg_left h3 (axisG_nonneg _)
        _ = 54 * R * (axisG (20 * R) * S) := by ring
        _ ≤ 54 * R * (C * (R : ℝ) ^ 2 * axisG R ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have h5 : chi 3 R ≤ chi 3 (20 * R) := chi_mono (by norm_num) (by omega)
    calc a (20 * R) ≤ ((20 * R : ℕ) : ℝ) ^ 3 * axisG (20 * R) / chi 3 R :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) (axisG_nonneg _)) (hχ R) h5
      _ = 8000 * (R : ℝ) ^ 3 * (axisG (20 * R) * chi 3 R) / chi 3 R ^ 2 := by
          have := (hχ R).ne'
          push_cast; field_simp; ring
      _ ≤ 8000 * (R : ℝ) ^ 3 * (54 * C * (R : ℝ) ^ 3 * axisG R ^ 2) / chi 3 R ^ 2 := by
          gcongr
      _ = D * a R ^ 2 := by simp only [D, a]; ring
  let r : ℕ → ℕ := fun k => 20 ^ k * R₀
  have hr1 : ∀ k, 1 ≤ r k := fun k => Nat.mul_pos (by positivity) hR₀
  have hrs : ∀ k, r (k + 1) = 20 * r k := fun k => by simp only [r]; ring
  have hsmall : ∀ k, D * a (r k) ≤ (1 / 2) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      have : a R₀ < 1 / (2 * D) := by rw [div_lt_iff₀ (hχ R₀)]; exact hcon
      rw [lt_div_iff₀ (by positivity)] at this
      simp only [r, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have h1 := hrec (r k) (hr1 k)
      rw [← hrs] at h1
      have h0 : 0 ≤ D * a (r k) := mul_nonneg hD.le (ha0 _)
      have h2 : D * a (r k) ≤ 1 / 2 := ih.trans (pow_le_of_le_one (by norm_num) (by norm_num)
        (Nat.succ_ne_zero k))
      calc D * a (r (k + 1)) ≤ (D * a (r k)) * (D * a (r k)) := by nlinarith
        _ ≤ (1 / 2) ^ (k + 1) * (1 / 2) := mul_le_mul ih h2 h0 (by positivity)
        _ = _ := by rw [pow_succ _ (k + 1)]
  -- hence `χ` stays bounded
  set E : ℝ := 41 ^ 3 / D
  have hE : 0 < E := by positivity
  have hbdd : ∀ k, chi 3 (r k) ≤ Real.exp (E * (1 - (1 / 2) ^ k)) * chi 3 R₀ := by
    intro k
    induction k with
    | zero => simp [r]
    | succ k ih =>
      have hrk : (1 : ℝ) ≤ r k := by exact_mod_cast hr1 k
      have h1 := chi_sub_le (m := r k) (n := 20 * r k) (by omega)
      have h2 : ((2 * ((20 * r k : ℕ) : ℝ) + 1) ^ 3 - (2 * (r k : ℝ) + 1) ^ 3) * axisG (r k + 1) ≤
          41 ^ 3 * ((r k : ℝ) ^ 3 * axisG (r k)) := by
        rw [← mul_assoc (41 ^ 3 : ℝ) ((r k : ℝ) ^ 3)]
        refine mul_le_mul ?_ (axisG_anti (Nat.le_succ _)) (axisG_nonneg _) (by positivity)
        have h3 : (2 * ((20 * r k : ℕ) : ℝ) + 1) ^ 3 ≤ (41 * r k) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3
        have h4 : (0 : ℝ) ≤ (2 * (r k : ℝ) + 1) ^ 3 := by positivity
        rw [mul_pow] at h3
        linarith
      have h3 : (r k : ℝ) ^ 3 * axisG (r k) = a (r k) * chi 3 (r k) :=
        (div_mul_cancel₀ _ (hχ _).ne').symm
      have h4 : 41 ^ 3 * a (r k) ≤ E * (1 / 2) ^ (k + 1) := by
        have := mul_le_mul_of_nonneg_left (hsmall k) hE.le
        refine le_trans (le_of_eq ?_) this
        simp only [E]; field_simp
      rw [h3] at h2
      rw [← hrs] at h1 h2
      have h5 : chi 3 (r (k + 1)) ≤ (E * (1 / 2) ^ (k + 1) + 1) * chi 3 (r k) := by
        have := mul_le_mul_of_nonneg_right h4 (hχ (r k)).le
        linarith
      calc chi 3 (r (k + 1)) ≤ (E * (1 / 2) ^ (k + 1) + 1) * chi 3 (r k) := h5
        _ ≤ Real.exp (E * (1 / 2) ^ (k + 1)) *
              (Real.exp (E * (1 - (1 / 2) ^ k)) * chi 3 R₀) :=
            mul_le_mul (Real.add_one_le_exp _) ih (hχ _).le (Real.exp_pos _).le
        _ = _ := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            rw [pow_succ]; ring
  have hle : ∀ k, chi 3 (r k) ≤ Real.exp E * chi 3 R₀ := fun k => (hbdd k).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      nlinarith)) (hχ _).le)
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun k => (Nat.lt_pow_self (by norm_num : 1 < 20)).le.trans (Nat.le_mul_of_pos_right _ hR₀))
    tendsto_id
  obtain ⟨k, hk⟩ := (((critical_boxSum_tendsto_atTop (d := 3) (by norm_num)).comp hr
    ).eventually_gt_atTop (Real.exp E * chi 3 R₀)).exists
  exact absurd (hle k) (not_le.mpr hk)

/-- **Growth of `χ` at every scale from the prediction bound**: `(1 + c) χ_n ≤ χ_{4 n}`. -/
theorem chi_growth_of_prediction (h : PredictionBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → (1 + c) * chi 3 n ≤ chi 3 (4 * n) := by
  obtain ⟨c, hc, hreg⟩ := cube_mul_axis_ge_of_prediction h
  refine ⟨c / 12 ^ 3, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hβ := betaC_three_nonneg
  -- every point of the large box is at least as correlated as `12 n e₀`
  have hpt : ∀ z ∈ symBox 3 (4 * n), axisG (12 * n) ≤ critG 3 z := fun z hz => by
    have h1 := freePhysTwoPoint_axis_le_orthant hβ ((4 * n : ℕ) : ℤ) ((4 * n : ℕ) : ℤ)
      ((4 * n : ℕ) : ℤ) (by positivity) (by positivity) (by positivity)
    have h2 : critG 3 ![((4 * n : ℕ) : ℤ), ((4 * n : ℕ) : ℤ), ((4 * n : ℕ) : ℤ)] ≤ critG 3 z := by
      refine freePhysTwoPoint_le_of_abs_le hβ fun k => ?_
      have := mem_symBox.mp hz k
      fin_cases k <;> simpa using this
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    rw [axisG]
    congr 2
    push_cast; ring
  have hle : n ≤ 4 * n := by omega
  have h1 := sum_sdiff (f := critG 3) (symBox_mono (d := 3) hle)
  have h2 : chi 3 (4 * n) - chi 3 n = ∑ z ∈ symBox 3 (4 * n) \ symBox 3 n, critG 3 z := by
    rw [chi, chi, boxSum, boxSum]; linarith
  have h3 : ((symBox 3 (4 * n) \ symBox 3 n).card : ℝ) =
      (2 * ((4 * n : ℕ) : ℝ) + 1) ^ 3 - (2 * n + 1) ^ 3 := by
    rw [card_sdiff_of_subset (symBox_mono hle), Nat.cast_sub (card_le_card (symBox_mono hle)),
      card_symBox_real, card_symBox_real]
  have h4 : ((symBox 3 (4 * n) \ symBox 3 n).card : ℝ) * axisG (12 * n) ≤
      chi 3 (4 * n) - chi 3 n := by
    rw [h2, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun z hz => hpt z (mem_sdiff.mp hz).1
  have h5 := hreg (12 * n) (by omega)
  have h6 : chi 3 n ≤ chi 3 (12 * n) := chi_mono (by norm_num) (by omega)
  have h7 : (n : ℝ) ^ 3 ≤ ((symBox 3 (4 * n) \ symBox 3 n).card : ℝ) := by
    rw [h3]; push_cast; nlinarith [pow_pos (lt_of_lt_of_le one_pos hn1) 3, sq_nonneg (n : ℝ)]
  have h8 := mul_le_mul_of_nonneg_right h7 (axisG_nonneg (12 * n))
  have h9 := mul_le_mul_of_nonneg_left h6 hc.le
  push_cast at h5
  rw [mul_pow] at h5
  have h10 : c / 12 ^ 3 * chi 3 n ≤ (n : ℝ) ^ 3 * axisG (12 * n) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Every limit field is correlated at positive distance, given the prediction bound**: along
every sequence of scales, two nonnegative tests with supports at positive distance have positive
covariance. No condition on the scales is needed. -/
theorem separated_pos_of_prediction (h : PredictionBound) {φ : ℕ → ℕ}
    {μ : ProbabilityMeasure (Test 3 → ℝ)} (hφ : Tendsto φ atTop atTop) (hμ : IsFieldLimit φ μ) :
    ∃ f g : Test 3, (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧
      (∃ δ > 0, ∀ y z, f y ≠ 0 → g z ≠ 0 → δ ≤ dist y z) ∧
      0 < ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ)) := by
  obtain ⟨c, hc, hgr⟩ := chi_growth_of_prediction h
  refine hμ.exists_separated_pos (by norm_num) hφ ⟨4, by norm_num, c, hc, Eventually.frequently ?_⟩
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  exact (mul_le_mul_of_nonneg_left (chi_mono (by norm_num) (Nat.div_le_self _ _))
    (by positivity)).trans (hgr _ hn)

end StatMech.Ising.Scaling.Field
