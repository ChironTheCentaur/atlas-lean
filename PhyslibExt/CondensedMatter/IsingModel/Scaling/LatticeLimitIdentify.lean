/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferSymmetry

/-!
# Identifying the Lattice Limit with the Limit Moments

Piece 4a of Qiu's `sec:raw` (arXiv:2612.26587, `transfer.tex`, last paragraph of
Section `sec:raw`). Write `F_n(X) = a_n^{-k/2} ⟨∏_i σ_{X_i}⟩_{β_c}` with `a_n = χ_n / n^d`
(`normCorr`), and `g_n(x) = F_n(⌊n x⌋)` for the rounded lattice values (`roundedCorr`).

* `fieldMoment_eq_sum`: exactly `⟨∏ Φ_n(f_i)⟩ = n^{-dk} ∑_X F_n(X) ∏ f_i(X_i/n)`
  (Qiu's display before "By moment convergence and Riemann summation").
* `integral_roundSite_eq`: the lattice sum is the integral of the step function on the cells
  `∏ [X/n, (X+1)/n)`.
* `exists_tendstoUniformlyOn_subseq`: given `|F_n| ≤ C` and `n |F_n(X + e_{ij}) - F_n(X)| ≤ C`
  on a sup ball (Qiu's `eq:rawdiff` at `m = 0, 1`), every sequence of scales has a
  subsequence along which `g_n` converges uniformly on the half ball (Arzelà–Ascoli; this
  replaces Qiu's Newton polynomial normal family, which is only needed for real analyticity).
* `isingMoment_eq_integral_of_tendstoUniformlyOn`: a uniform limit along a subsequence of
  `isingSubseq` is the moment density: `M_k^A(f) = ∫ f ∏ f_i` for product tests in the ball.
* `eqOn_of_integral_prod_eq`: such a density is unique on the open ball.
* `lattice_limit_identify` (main): under the two bounds, `g_n` converges uniformly on the
  closed ball along the **whole** `isingSubseq` to a continuous `f`, and `f` is the density of
  the limit moments on product tests supported in the ball.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open MeasureTheory Filter Topology Finset Metric
open scoped BoundedContinuousFunction
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ## The normalized correlations and their rounding -/

/-- The `k`-point spin correlation `⟨∏_{i<k} σ_{X_i}⟩_{β_c}` of the critical free state. -/
noncomputable def spinCorr (d k : ℕ) (X : Fin k → Site d) : ℝ :=
  ∫ ω, ∏ i, spin ω (X i) ∂(critFree d)

/-- **Qiu's normalized correlation** `F_n(X) = a_n^{-k/2} ⟨∏ σ_{X_i}⟩`, `a_n = χ_n / n^d`,
written as `n^{dk} / (n^d χ_n)^{k/2} ⟨∏ σ_{X_i}⟩`. -/
noncomputable def normCorr (d n k : ℕ) (X : Fin k → Site d) : ℝ :=
  (n : ℝ) ^ (d * k) / fieldNorm d n ^ k * spinCorr d k X

/-- The lattice rounding `⌊n x⌋` of a configuration `x ∈ (ℝ^d)^k`. -/
noncomputable def roundSite (n : ℕ) {k : ℕ} (x : Fin k → Fin d → ℝ) : Fin k → Site d :=
  fun i j => ⌊(n : ℝ) * x i j⌋

/-- The rounded lattice values `g_n(x) = F_n(⌊n x⌋)`. -/
noncomputable def roundedCorr (d n k : ℕ) (x : Fin k → Fin d → ℝ) : ℝ :=
  normCorr d n k (roundSite n x)

lemma continuous_prod_spin {k : ℕ} (X : Fin k → Site d) :
    Continuous fun ω : ConfigSpace (Site d) => ∏ i, spin ω (X i) :=
  continuous_finsetProd _ fun i _ => continuous_spin_apply (X i)

/-- **The exact lattice moment formula** (Qiu, display in `sec:raw`):
`⟨∏_i Φ_n^{A_i}(f_i)⟩ = n^{-dk} ∑_{X ∈ ∏ Q_{A_i n}} F_n(X) ∏_i f_i(X_i / n)`. -/
theorem fieldMoment_eq_sum (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (A : Fin k → ℕ)
    (f : Fin k → (Fin d → ℝ) → ℝ) :
    fieldMoment d n k A f = ((n : ℝ) ^ (d * k))⁻¹ *
      ∑ X ∈ Fintype.piFinset (fun i => symBox d (A i * n)),
        normCorr d n k X * ∏ i, f i (scalePt n (X i)) := by
  have hN : fieldNorm d n ≠ 0 := (fieldNorm_pos hd hn).ne'
  have hn0 : (n : ℝ) ^ (d * k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
  have hprod : ∀ ω, ∏ i, latticeField d (A i) n (f i) ω =
      (fieldNorm d n ^ k)⁻¹ * ∑ X ∈ Fintype.piFinset (fun i => symBox d (A i * n)),
        (∏ i, f i (scalePt n (X i))) * ∏ i, spin ω (X i) := by
    intro ω
    simp only [latticeField, rescaledSum, latticeWeighted, testWeights, div_eq_mul_inv]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_univ_sum, inv_pow,
      mul_comm]
    congr 1
    refine sum_congr rfl fun X _ => ?_
    rw [prod_mul_distrib]
  simp only [fieldMoment, hprod]
  rw [integral_const_mul, integral_finsetSum _ fun X _ =>
    (freeState_integrable_of_continuous (continuous_prod_spin X)).const_mul _]
  simp only [integral_const_mul, mul_sum]
  refine sum_congr rfl fun X _ => ?_
  simp only [normCorr, spinCorr]
  field_simp

/-! ## Lattice sums as integrals of step functions -/

/-- The cell `∏ [X/n, (X+1)/n)` of the configurations rounding to `X`. -/
lemma roundSite_eq_iff {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (x : Fin k → Fin d → ℝ)
    (X : Fin k → Site d) :
    roundSite n x = X ↔ x ∈ Set.pi Set.univ fun i => Set.pi Set.univ fun j =>
      Set.Ico ((X i j : ℝ) / n) ((X i j + 1 : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, funext_iff, roundSite,
    Int.floor_eq_iff, div_le_iff₀ hn', lt_div_iff₀ hn']
  constructor
  · intro h i j
    obtain ⟨h1, h2⟩ := h i j
    exact ⟨by linarith, by linarith⟩
  · intro h i j
    obtain ⟨h1, h2⟩ := h i j
    exact ⟨by linarith, by linarith⟩

lemma measurable_roundSite (n k : ℕ) :
    Measurable (roundSite (d := d) n (k := k)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  exact Int.measurable_floor.comp (measurable_const.mul
    ((measurable_pi_apply j).comp (measurable_pi_apply i)))

lemma volume_roundSite_cell {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (X : Fin k → Site d) :
    volume (roundSite n ⁻¹' {X} : Set (Fin k → Fin d → ℝ)) =
      ENNReal.ofReal (((n : ℝ) ^ (d * k))⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hset : (roundSite n ⁻¹' {X} : Set (Fin k → Fin d → ℝ)) =
      Set.pi Set.univ fun i => Set.pi Set.univ fun j =>
        Set.Ico ((X i j : ℝ) / n) ((X i j + 1 : ℝ) / n) := by
    ext x; simp [roundSite_eq_iff hn]
  rw [hset, volume_pi_pi]
  simp only [volume_pi_pi, Real.volume_Ico]
  have : ∀ i j, (X i j + 1 : ℝ) / n - X i j / n = (n : ℝ)⁻¹ := by
    intro i j; field_simp; ring
  simp only [this, prod_const, card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← pow_mul,
    inv_pow]

/-- **Lattice sums are integrals of step functions**:
`∫ G(⌊n x⌋) dx = n^{-dk} ∑_X G(X)` for `G` supported in a finite set. -/
theorem integral_roundSite_eq {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (S : Finset (Fin k → Site d))
    (G : (Fin k → Site d) → ℝ) (hG : ∀ X, X ∉ S → G X = 0) :
    ∫ x, G (roundSite n x) = ((n : ℝ) ^ (d * k))⁻¹ * ∑ X ∈ S, G X := by
  have hfun : (fun x => G (roundSite n x)) = fun x =>
      ∑ X ∈ S, (roundSite n ⁻¹' {X}).indicator (fun _ => G X) x := by
    funext x
    rw [sum_eq_single (roundSite n x)]
    · simp
    · intro X _ hX
      simp [Set.indicator, Ne.symm hX]
    · intro hx
      rw [hG _ hx]; simp
  have hmeas : ∀ X : Fin k → Site d,
      MeasurableSet (roundSite n ⁻¹' {X} : Set (Fin k → Fin d → ℝ)) :=
    fun X => measurable_roundSite n k (measurableSet_singleton X)
  rw [hfun, integral_finsetSum]
  · simp only [integral_indicator_const _ (hmeas _), measureReal_def, volume_roundSite_cell hn,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ (d * k))⁻¹), smul_eq_mul,
      mul_sum]
  · intro X _
    refine (integrable_indicator_iff (hmeas X)).mpr (integrableOn_const ?_)
    rw [volume_roundSite_cell hn]; exact ENNReal.ofReal_ne_top

/-! ## Lattice paths: from one-step bounds to an `ℓ¹` Lipschitz bound -/

/-- The unit step `e_{ij}` in `(ℤ^d)^k`. -/
def unitStep {k : ℕ} (i : Fin k) (j : Fin d) : Fin k → Site d := Pi.single i (Pi.single j 1)

/-- The `ℓ¹` distance on `(ℤ^d)^k`. -/
def latL1 {k : ℕ} (Z W : Fin k → Site d) : ℕ := ∑ i, ∑ j, (Z i j - W i j).natAbs

lemma latL1_comm {k : ℕ} (Z W : Fin k → Site d) : latL1 Z W = latL1 W Z := by
  unfold latL1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

lemma latL1_eq_zero {k : ℕ} {Z W : Fin k → Site d} (h : latL1 Z W = 0) : Z = W := by
  funext i j
  have hi := (sum_eq_zero_iff.mp h) i (mem_univ _)
  have hj := (sum_eq_zero_iff.mp hi) j (mem_univ _)
  omega

lemma unitStep_apply {k : ℕ} (i : Fin k) (j : Fin d) (i' : Fin k) (j' : Fin d) :
    unitStep i j i' j' = if i' = i ∧ j' = j then 1 else 0 := by
  unfold unitStep
  by_cases hi : i' = i
  · subst hi; by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hi]

lemma latL1_step {k : ℕ} (Z W : Fin k → Site d) (i : Fin k) (j : Fin d) (h : Z i j < W i j) :
    latL1 (Z + unitStep i j) W + 1 = latL1 Z W := by
  unfold latL1
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  have h1 : ∑ i' ∈ univ.erase i, ∑ j', ((Z + unitStep i j) i' j' - W i' j').natAbs =
      ∑ i' ∈ univ.erase i, ∑ j', (Z i' j' - W i' j').natAbs := by
    refine sum_congr rfl fun i' hi' => sum_congr rfl fun j' _ => ?_
    have : i' ≠ i := ne_of_mem_erase hi'
    simp [unitStep_apply, this]
  rw [h1, ← sum_erase_add _ _ (mem_univ j), ← sum_erase_add (univ : Finset (Fin d)) _ (mem_univ j)]
  have h2 : ∑ j' ∈ univ.erase j, ((Z + unitStep i j) i j' - W i j').natAbs =
      ∑ j' ∈ univ.erase j, (Z i j' - W i j').natAbs := by
    refine sum_congr rfl fun j' hj' => ?_
    have : j' ≠ j := ne_of_mem_erase hj'
    simp [unitStep_apply, this]
  rw [h2]
  have h3 : ((Z + unitStep i j) i j - W i j).natAbs + 1 = (Z i j - W i j).natAbs := by
    simp only [Pi.add_apply, unitStep_apply, and_self, ite_true]
    omega
  omega

/-- The sup-norm box `‖Z/n - x₀‖_∞ ≤ ρ`, coordinatewise. -/
def InBox (n : ℕ) {k : ℕ} (x₀ : Fin k → Fin d → ℝ) (ρ : ℝ) (Z : Fin k → Site d) : Prop :=
  ∀ i j, |(Z i j : ℝ) / n - x₀ i j| ≤ ρ

lemma inBox_iff (n : ℕ) {k : ℕ} (x₀ : Fin k → Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Z : Fin k → Site d) :
    InBox n x₀ ρ Z ↔ (fun i => scalePt n (Z i)) ∈ closedBall x₀ ρ := by
  simp only [InBox, mem_closedBall, dist_pi_le_iff hρ, Real.dist_eq, scalePt]

lemma inBox_step {n : ℕ} {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {ρ : ℝ} {Z W : Fin k → Site d}
    (hZ : InBox n x₀ ρ Z) (hW : InBox n x₀ ρ W) {i : Fin k} {j : Fin d} (h : Z i j < W i j) :
    InBox n x₀ ρ (Z + unitStep i j) := by
  intro i' j'
  by_cases hij : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hij
    simp only [Pi.add_apply, unitStep_apply, and_self, ite_true]
    have hz := hZ i' j'
    have hw := hW i' j'
    have hle : (Z i' j' : ℝ) + 1 ≤ W i' j' := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simpa using hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_le] at hz hw ⊢
    have e1 : ((Z i' j' + 1 : ℤ) : ℝ) / n = (Z i' j' : ℝ) / n + 1 / n := by push_cast; ring
    have m1 : (Z i' j' : ℝ) / n ≤ ((Z i' j' + 1 : ℤ) : ℝ) / n := by
      rw [e1]; have : (0 : ℝ) ≤ 1 / n := by positivity
      linarith
    have m2 : ((Z i' j' + 1 : ℤ) : ℝ) / n ≤ (W i' j' : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ hn'.le; push_cast; exact hle
    constructor <;> linarith
  · simpa [unitStep_apply, hij] using hZ i' j'

/-- **Path bound.** If one lattice step inside a coordinatewise box changes `F` by at most `c`,
then `|F Z - F W| ≤ c ‖Z - W‖₁` on the box. -/
theorem abs_sub_le_latL1 {n k : ℕ} {x₀ : Fin k → Fin d → ℝ} {ρ c : ℝ}
    (F : (Fin k → Site d) → ℝ)
    (hstep : ∀ Z i j, InBox n x₀ ρ Z → InBox n x₀ ρ (Z + unitStep i j) →
      |F (Z + unitStep i j) - F Z| ≤ c) :
    ∀ m : ℕ, ∀ Z W, latL1 Z W = m → InBox n x₀ ρ Z → InBox n x₀ ρ W →
      |F Z - F W| ≤ c * m := by
  intro m
  induction m with
  | zero =>
    intro Z W h _ _
    rw [latL1_eq_zero h]; simp
  | succ m ih =>
    intro Z W h hZ hW
    have hne : Z ≠ W := by rintro rfl; simp [latL1] at h
    obtain ⟨i, j, hij⟩ : ∃ i j, Z i j ≠ W i j := by
      by_contra hc; push Not at hc; exact hne (funext fun i => funext fun j => hc i j)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hZ' := inBox_step hZ hW hlt
      have hl : latL1 (Z + unitStep i j) W = m := by have := latL1_step Z W i j hlt; omega
      have h1 := ih _ _ hl hZ' hW
      have h2 := hstep Z i j hZ hZ'
      calc |F Z - F W| ≤ |F (Z + unitStep i j) - F Z| + |F (Z + unitStep i j) - F W| := by
            rw [abs_sub_comm (F (Z + unitStep i j)) (F Z)]; exact abs_sub_le _ _ _
        _ ≤ c + c * m := add_le_add h2 h1
        _ = c * (m + 1 : ℕ) := by push_cast; ring
    · have hW' := inBox_step hW hZ hgt
      have hl : latL1 Z (W + unitStep i j) = m := by
        have := latL1_step W Z i j hgt; have := latL1_comm Z W; rw [latL1_comm]; omega
      have h1 := ih _ _ hl hZ hW'
      have h2 := hstep W i j hW hW'
      calc |F Z - F W| ≤ |F Z - F (W + unitStep i j)| + |F (W + unitStep i j) - F W| :=
            abs_sub_le _ _ _
        _ ≤ c * m + c := add_le_add h1 h2
        _ = c * (m + 1 : ℕ) := by push_cast; ring

/-! ## Rounding estimates -/

lemma abs_floor_div_sub_le {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    |(⌊(n : ℝ) * a⌋ : ℝ) / n - a| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Int.floor_le ((n : ℝ) * a)
  have h2 := Int.lt_floor_add_one ((n : ℝ) * a)
  rw [abs_le]
  constructor
  · rw [← sub_nonneg]
    have : (⌊(n : ℝ) * a⌋ : ℝ) / n - a + 1 / n = ((⌊(n : ℝ) * a⌋ : ℝ) + 1 - n * a) / n := by
      field_simp; ring
    have : 0 ≤ ((⌊(n : ℝ) * a⌋ : ℝ) + 1 - n * a) / n := div_nonneg (by linarith) hn'.le
    linarith
  · have : (⌊(n : ℝ) * a⌋ : ℝ) / n - a = ((⌊(n : ℝ) * a⌋ : ℝ) - n * a) / n := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le

lemma dist_round_le {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (x : Fin k → Fin d → ℝ) :
    dist (fun i => scalePt n (roundSite n x i)) x ≤ 1 / n := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => (dist_pi_le_iff (by positivity)).mpr
    fun j => ?_
  rw [Real.dist_eq]
  exact abs_floor_div_sub_le hn (x i j)

lemma round_mem_closedBall {n : ℕ} (hn : 1 ≤ n) {k : ℕ} {x₀ x : Fin k → Fin d → ℝ} {r : ℝ}
    (hx : x ∈ closedBall x₀ r) (hnr : 1 / (n : ℝ) ≤ r) :
    (fun i => scalePt n (roundSite n x i)) ∈ closedBall x₀ (2 * r) := by
  rw [mem_closedBall] at hx ⊢
  calc _ ≤ dist (fun i => scalePt n (roundSite n x i)) x + dist x x₀ := dist_triangle _ _ _
    _ ≤ 1 / n + r := add_le_add (dist_round_le hn x) hx
    _ ≤ 2 * r := by linarith

lemma natAbs_floor_sub_le (a b : ℝ) : ((⌊a⌋ - ⌊b⌋).natAbs : ℝ) ≤ |a - b| + 1 := by
  have h1 := Int.floor_le a; have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b; have h4 := Int.lt_floor_add_one b
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  have h5 : |((⌊a⌋ : ℝ) - ⌊b⌋) - (a - b)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h6 := abs_sub_abs_le_abs_sub ((⌊a⌋ : ℝ) - ⌊b⌋) (a - b)
  linarith

lemma latL1_round_le {n : ℕ} {k : ℕ} (x y : Fin k → Fin d → ℝ) :
    (latL1 (roundSite n x) (roundSite n y) : ℝ) ≤ (d * k : ℕ) * (n * dist x y + 1) := by
  unfold latL1 roundSite
  push_cast
  have hb : ∀ i j, (((⌊(n : ℝ) * x i j⌋ - ⌊(n : ℝ) * y i j⌋).natAbs : ℕ) : ℝ) ≤
      n * dist x y + 1 := by
    intro i j
    refine (natAbs_floor_sub_le _ _).trans ?_
    have : |(n : ℝ) * x i j - n * y i j| ≤ n * dist x y := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      gcongr
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist (x i) (y i) j).trans (dist_le_pi_dist x y i)
    linarith
  calc (∑ i, ∑ j, (((⌊(n : ℝ) * x i j⌋ - ⌊(n : ℝ) * y i j⌋).natAbs : ℕ) : ℝ))
      ≤ ∑ _i : Fin k, ∑ _j : Fin d, ((n : ℝ) * dist x y + 1) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
    _ = _ := by simp [card_univ]; ring

/-- **Asymptotic Lipschitz bound for the rounded values**: on the ball, for `n ≥ N₀`,
`1/n ≤ r`, `|g_n(x) - g_n(y)| ≤ C d k (‖x - y‖ + 1/n)`. -/
theorem roundedCorr_sub_le {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {n : ℕ}
    (hn : 1 ≤ n) (hnr : 1 / (n : ℝ) ≤ r)
    (hL : ∀ X : Fin k → Site d, ∀ i j,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) →
      (fun i' => scalePt n ((X + unitStep i j) i')) ∈ closedBall x₀ (2 * r) →
      (n : ℝ) * |normCorr d n k (X + unitStep i j) - normCorr d n k X| ≤ C)
    {x y : Fin k → Fin d → ℝ} (hx : x ∈ closedBall x₀ r) (hy : y ∈ closedBall x₀ r) :
    |roundedCorr d n k x - roundedCorr d n k y| ≤ C * (d * k : ℕ) * (dist x y + 1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2r : (0 : ℝ) ≤ 2 * r := by linarith
  have hstep : ∀ Z i j, InBox n x₀ (2 * r) Z → InBox n x₀ (2 * r) (Z + unitStep i j) →
      |normCorr d n k (Z + unitStep i j) - normCorr d n k Z| ≤ C / n := by
    intro Z i j hZ hZ'
    rw [le_div_iff₀ hn', mul_comm]
    exact hL Z i j ((inBox_iff n x₀ h2r Z).mp hZ) ((inBox_iff n x₀ h2r _).mp hZ')
  have hC' : 0 ≤ C / n := div_nonneg hC hn'.le
  have hxb := (inBox_iff n x₀ h2r _).mpr (round_mem_closedBall hn hx hnr)
  have hyb := (inBox_iff n x₀ h2r _).mpr (round_mem_closedBall hn hy hnr)
  have := abs_sub_le_latL1 (normCorr d n k) hstep _ _ _ rfl hxb hyb
  unfold roundedCorr
  refine this.trans ?_
  calc C / n * (latL1 (roundSite n x) (roundSite n y) : ℕ)
      ≤ C / n * ((d * k : ℕ) * (n * dist x y + 1)) :=
        mul_le_mul_of_nonneg_left (latL1_round_le x y) hC'
    _ = C * (d * k : ℕ) * (dist x y + 1 / n) := by field_simp

/-! ## Arzelà–Ascoli for asymptotically Lipschitz sequences -/

section Ascoli

variable {α : Type*} [MetricSpace α] [CompactSpace α] [Nonempty α]

/-- **Discrete Arzelà–Ascoli.** A uniformly bounded sequence `G_m` on a compact metric space
with `|G_m x - G_m y| ≤ L d(x,y) + ε_m`, `ε_m → 0`, has a uniformly convergent subsequence.
Each `G_m` is replaced by its inf-convolution `h_m x = inf_y (G_m y + L d(x,y))`, which is
`L`-Lipschitz and within `ε_m` of `G_m`; Mathlib's Arzelà–Ascoli applies to the `h_m`. -/
theorem exists_tendstoUniformly_subseq_of_asympLipschitz (G : ℕ → α → ℝ) {B L E : ℝ}
    (hL : 0 ≤ L) (ε : ℕ → ℝ) (hε0 : ∀ m, 0 ≤ ε m) (hεE : ∀ m, ε m ≤ E)
    (hε : Tendsto ε atTop (𝓝 0)) (hB : ∀ m x, |G m x| ≤ B)
    (hG : ∀ m x y, |G m x - G m y| ≤ L * dist x y + ε m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : α →ᵇ ℝ,
      TendstoUniformly (fun m => G (φ m)) u atTop := by
  set h : ℕ → α → ℝ := fun m x => ⨅ y, G m y + L * dist x y with hh
  have hbdd : ∀ m x, BddBelow (Set.range fun y => G m y + L * dist x y) := by
    intro m x
    refine ⟨-B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := (abs_le.mp (hB m y)).1
    have : 0 ≤ L * dist x y := mul_nonneg hL dist_nonneg
    linarith
  have hle : ∀ m x, h m x ≤ G m x := by
    intro m x
    have := ciInf_le (hbdd m x) x
    simpa using this
  have hge : ∀ m x, G m x - ε m ≤ h m x := by
    intro m x
    refine le_ciInf fun y => ?_
    have := (abs_le.mp (hG m x y)).2
    linarith
  have hlip1 : ∀ m x x', h m x - L * dist x x' ≤ h m x' := by
    intro m x x'
    refine le_ciInf fun y => ?_
    have h1 := ciInf_le (hbdd m x) y
    have h2 := dist_triangle x x' y
    have : L * dist x y ≤ L * dist x x' + L * dist x' y := by nlinarith
    linarith
  have hlip : ∀ m, LipschitzWith (Real.toNNReal L) (h m) := by
    intro m
    refine LipschitzWith.of_dist_le' fun x x' => ?_
    rw [Real.dist_eq, abs_le]
    have := hlip1 m x x'
    have := hlip1 m x' x
    rw [dist_comm x' x] at this
    constructor <;> linarith
  set hb : ℕ → α →ᵇ ℝ := fun m =>
    BoundedContinuousFunction.mkOfCompact ⟨h m, (hlip m).continuous⟩ with hhb
  have hbapp : ∀ m x, hb m x = h m x := fun _ _ => rfl
  set A : Set (α →ᵇ ℝ) := Set.range hb
  have hcpt : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-(B + E)) (B + E)) isCompact_Icc A
      ?_ ?_
    · rintro f x ⟨m, rfl⟩
      rw [hbapp]
      have h1 := hle m x; have h2 := hge m x
      have h3 := abs_le.mp (hB m x); have h4 := hεE m; have h5 := hε0 m
      constructor <;> linarith
    · refine (LipschitzWith.uniformEquicontinuous (fun a : A => ((a : α →ᵇ ℝ) : α → ℝ))
        (Real.toNNReal L) fun a => ?_).equicontinuous
      obtain ⟨m, hm⟩ := a.2
      rw [← hm]
      exact hlip m
  obtain ⟨u, -, φ, hφ, hconv⟩ := hcpt.tendsto_subseq fun m => subset_closure ⟨m, rfl⟩
  refine ⟨φ, hφ, u, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have e1 := (Metric.tendsto_nhds.mp hconv) (δ / 2) (by positivity)
  have e2 := (Metric.tendsto_nhds.mp (hε.comp hφ.tendsto_atTop)) (δ / 2) (by positivity)
  filter_upwards [e1, e2] with m hm1 hm2
  intro x
  have d1 : dist (u x) (hb (φ m) x) ≤ dist (hb (φ m)) u := by
    rw [dist_comm]; exact BoundedContinuousFunction.dist_coe_le_dist x
  have d2 : dist (hb (φ m) x) (G (φ m) x) ≤ ε (φ m) := by
    rw [hbapp, Real.dist_eq, abs_le]
    have := hle (φ m) x; have := hge (φ m) x
    constructor <;> linarith
  simp only [Function.comp, Real.dist_eq, sub_zero] at hm1 hm2
  have := dist_triangle (u x) (hb (φ m) x) (G (φ m) x)
  have : ε (φ m) < δ / 2 := lt_of_abs_lt hm2
  linarith

end Ascoli

/-- **Arzelà–Ascoli for the rounded lattice values.** Under `|F_n| ≤ C` and
`n |F_n(X + e_{ij}) - F_n(X)| ≤ C` on the ball of radius `2r` for `n ≥ N₀`, every sequence of
scales `ν → ∞` has a subsequence along which `g_n = F_n(⌊n ·⌋)` converges uniformly on the closed
ball of radius `r`, to a function continuous there. -/
theorem exists_tendstoUniformlyOn_subseq {k : ℕ} (x₀ : Fin k → Fin d → ℝ) {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (N₀ : ℕ)
    (hB : ∀ n ≥ N₀, ∀ X : Fin k → Site d,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) → |normCorr d n k X| ≤ C)
    (hL : ∀ n ≥ N₀, ∀ X : Fin k → Site d, ∀ i j,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) →
      (fun i' => scalePt n ((X + unitStep i j) i')) ∈ closedBall x₀ (2 * r) →
      (n : ℝ) * |normCorr d n k (X + unitStep i j) - normCorr d n k X| ≤ C)
    (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : (Fin k → Fin d → ℝ) → ℝ,
      ContinuousOn f (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun m => roundedCorr d (ν (φ m)) k) f atTop (closedBall x₀ r) := by
  classical
  set K := closedBall x₀ r
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ r)
  have : Nonempty K := ⟨⟨x₀, mem_closedBall_self hr.le⟩⟩
  set M : ℕ := max (max N₀ 1) ⌈1 / r⌉₊
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hν.eventually_ge_atTop M)
  set ν' : ℕ → ℕ := fun m => ν (m + M₀)
  have hν'M : ∀ m, M ≤ ν' m := fun m => hM₀ _ (by omega)
  have hν'1 : ∀ m, 1 ≤ ν' m := fun m => le_trans (by omega) (hν'M m)
  have hν'N : ∀ m, N₀ ≤ ν' m := fun m => le_trans (by omega) (hν'M m)
  have hν'r : ∀ m, 1 / (ν' m : ℝ) ≤ r := by
    intro m
    have h1 : 1 / r ≤ (ν' m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (hν'M m))
    have h0 : (0 : ℝ) < ν' m := by exact_mod_cast hν'1 m
    rw [div_le_iff₀ h0]; rw [div_le_iff₀ hr] at h1; linarith
  set D : ℝ := ((d * k : ℕ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  set G : ℕ → K → ℝ := fun m x => roundedCorr d (ν' m) k x
  have hν'tend : Tendsto ν' atTop atTop := hν.comp (tendsto_add_atTop_nat M₀)
  have hεt : Tendsto (fun m => C * D * (1 / (ν' m : ℝ))) atTop (𝓝 0) := by
    have : Tendsto (fun m => 1 / (ν' m : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hν'tend))
    simpa using this.const_mul (C * D)
  obtain ⟨φ', hφ', u, hu⟩ := exists_tendstoUniformly_subseq_of_asympLipschitz G
    (L := C * D) (E := C * D) (B := C) (mul_nonneg hC hD) (fun m => C * D * (1 / (ν' m : ℝ)))
    (fun m => by positivity)
    (fun m => by
      have h0 : (0 : ℝ) < ν' m := by exact_mod_cast hν'1 m
      have : 1 / (ν' m : ℝ) ≤ 1 := by
        rw [div_le_one h0]; exact_mod_cast hν'1 m
      calc C * D * (1 / (ν' m : ℝ)) ≤ C * D * 1 :=
            mul_le_mul_of_nonneg_left this (mul_nonneg hC hD)
        _ = C * D := mul_one _)
    hεt
    (fun m x => hB _ (hν'N m) _ (round_mem_closedBall (hν'1 m) x.2 (hν'r m)))
    (fun m x y => by
      have := roundedCorr_sub_le hr hC (hν'1 m) (hν'r m) (hL _ (hν'N m)) x.2 y.2
      simp only [G, Subtype.dist_eq]
      linarith)
  refine ⟨fun m => φ' m + M₀, fun a b hab => by have := hφ' hab; simp only; omega,
    fun x => if hx : x ∈ K then u ⟨x, hx⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (fun x => if hx : x ∈ K then u ⟨x, hx⟩ else 0) = u := by
      funext x; simp [Set.domRestrict, x.2]
    rw [this]; exact u.continuous
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have : ((fun x => if hx : x ∈ K then u ⟨x, hx⟩ else 0) ∘ ((↑) : K → _)) = u := by
      funext x; simp [x.2]
    rw [this]
    exact hu

/-! ## Product tests supported in a sup ball -/

/-- `t` is a product test supported in the sup ball `closedBall x₀ s` (a product of cubes). -/
def ProdTestIn {k : ℕ} (x₀ : Fin k → Fin d → ℝ) (s : ℝ) (t : Fin k → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ i, Continuous (t i)) ∧ ∀ i y, t i y ≠ 0 → y ∈ closedBall (x₀ i) s

lemma prod_eq_zero_of_dist_gt {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s)
    {t : Fin k → (Fin d → ℝ) → ℝ} (ht : ∀ i y, t i y ≠ 0 → y ∈ closedBall (x₀ i) s)
    {y : Fin k → Fin d → ℝ} (hy : s < dist y x₀) : ∏ i, t i (y i) = 0 := by
  by_contra h
  have hall : ∀ i, y i ∈ closedBall (x₀ i) s := fun i =>
    ht i _ ((prod_ne_zero_iff.mp h) i (mem_univ _))
  have : dist y x₀ ≤ s := (dist_pi_le_iff hs).mpr fun i => mem_closedBall.mp (hall i)
  linarith

lemma continuous_mul_prod_of_continuousOn {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {r s : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) {f : (Fin k → Fin d → ℝ) → ℝ} (hf : ContinuousOn f (ball x₀ r))
    {t : Fin k → (Fin d → ℝ) → ℝ} (ht : ProdTestIn x₀ s t) :
    Continuous fun y => f y * ∏ i, t i (y i) := by
  have hT : Continuous fun y : Fin k → Fin d → ℝ => ∏ i, t i (y i) :=
    continuous_finsetProd _ fun i _ => (ht.1 i).comp (continuous_apply i)
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ ball x₀ r
  · exact ((hf.continuousAt (isOpen_ball.mem_nhds hy)).mul hT.continuousAt)
  · rw [mem_ball, not_lt] at hy
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [ball_mem_nhds y (sub_pos.mpr hsr)] with z hz
    rw [mem_ball] at hz
    have : s < dist z x₀ := by have := dist_triangle y z x₀; rw [dist_comm] at hz; linarith
    rw [prod_eq_zero_of_dist_gt hs ht.2 this, mul_zero]

lemma hasCompactSupport_mul_prod {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (f : (Fin k → Fin d → ℝ) → ℝ) {t : Fin k → (Fin d → ℝ) → ℝ}
    (ht : ∀ i y, t i y ≠ 0 → y ∈ closedBall (x₀ i) s) :
    HasCompactSupport fun y => f y * ∏ i, t i (y i) := by
  refine HasCompactSupport.intro (isCompact_closedBall x₀ s) fun y hy => ?_
  rw [mem_closedBall, not_le] at hy
  rw [prod_eq_zero_of_dist_gt hs ht hy, mul_zero]

/-! ## Identification of a uniform limit with the moment density -/

/-- **A uniform limit of the rounded values is the moment density** (Qiu: "By moment convergence
and Riemann summation, `f` equals the limiting moment density"). For any subsequence `ψ` of
`isingSubseq` along which `g_n → f` uniformly on the closed ball, and product tests supported in
a smaller sup ball, `M_k^A(t) = ∫ f(x) ∏_i t_i(x_i) dx`. -/
theorem isingMoment_eq_integral_of_tendstoUniformlyOn [MomentScales d] (hd : 2 < d) {k : ℕ}
    {x₀ : Fin k → Fin d → ℝ} {r s C : ℝ} (hs : 0 ≤ s) (hsr : s < r) (N₀ : ℕ)
    (hB : ∀ n ≥ N₀, ∀ X : Fin k → Site d,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) → |normCorr d n k X| ≤ C)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {f : (Fin k → Fin d → ℝ) → ℝ}
    (hconv : TendstoUniformlyOn (fun m => roundedCorr d (isingSubseq hd (ψ m)) k) f atTop
      (closedBall x₀ r))
    {A : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i) {t : Fin k → (Fin d → ℝ) → ℝ} (ht : ProdTestIn x₀ s t)
    (htA : ∀ i, SupportedIn (A i : ℝ) (t i)) :
    isingMoment hd k A t = ∫ x, f x * ∏ i, t i (x i) := by
  have hr : 0 < r := hs.trans_lt hsr
  set n : ℕ → ℕ := fun m => isingSubseq hd (ψ m) with hn
  have hntend : Tendsto n atTop atTop := (tendsto_isingSubseq hd).comp hψ.tendsto_atTop
  have L1 : Tendsto (fun m => fieldMoment d (n m) k A t) atTop (𝓝 (isingMoment hd k A t)) :=
    (tendsto_isingMoment hd ht.1 hA).comp hψ.tendsto_atTop
  -- the step integrands
  set Fm : ℕ → (Fin k → Fin d → ℝ) → ℝ := fun m x =>
    roundedCorr d (n m) k x * ∏ i, t i (scalePt (n m) (roundSite (n m) x i)) with hFm
  have L2 : ∀ m, 1 ≤ n m → fieldMoment d (n m) k A t = ∫ x, Fm m x := by
    intro m hm
    rw [fieldMoment_eq_sum (by omega) hm, ← integral_roundSite_eq hm
      (Fintype.piFinset fun i => symBox d (A i * n m))
      (fun X => normCorr d (n m) k X * ∏ i, t i (scalePt (n m) (X i)))]
    · rfl
    · intro X hX
      rw [Fintype.mem_piFinset] at hX
      push Not at hX
      obtain ⟨i, hi⟩ := hX
      have : t i (scalePt (n m) (X i)) = 0 := by
        by_contra h0
        exact hi (mem_symBox_of_supportedIn hm (htA i) h0)
      rw [prod_eq_zero (mem_univ i) this, mul_zero]
  -- bounds on the tests
  have hTi : ∀ i, ∃ T, ∀ y, ‖t i y‖ ≤ T := fun i =>
    (ht.1 i).bounded_above_of_compact_support
      (HasCompactSupport.intro (isCompact_closedBall (x₀ i) s) fun y hy => by
        by_contra h; exact hy (ht.2 i y h))
  choose T hT using hTi
  have hT0 : ∀ i, 0 ≤ T i := fun i => (norm_nonneg _).trans (hT i 0)
  have hprodle : ∀ y : Fin k → Fin d → ℝ, |∏ i, t i (y i)| ≤ ∏ i, T i := by
    intro y
    rw [abs_prod]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hT i _
  -- eventual threshold
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / (M : ℝ) < r - s ∧ 1 ≤ M := by
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (sub_pos.mpr hsr)
    refine ⟨M + 1, by push_cast; exact hM, by omega⟩
  have hev : ∀ᶠ m in atTop, max N₀ M ≤ n m := hntend.eventually_ge_atTop _
  have hgood : ∀ m, max N₀ M ≤ n m → 1 ≤ n m ∧ N₀ ≤ n m ∧ 1 / (n m : ℝ) < r - s := by
    intro m h
    refine ⟨by omega, by omega, lt_of_le_of_lt ?_ hM.1⟩
    have h0 : (0 : ℝ) < M := by exact_mod_cast hM.2
    exact one_div_le_one_div_of_le h0 (by exact_mod_cast le_trans (le_max_right _ _) h)
  have hzero : ∀ m, max N₀ M ≤ n m → ∀ x, r ≤ dist x x₀ → Fm m x = 0 := by
    intro m h x hx
    obtain ⟨h1, -, h3⟩ := hgood m h
    have hd' := dist_round_le h1 x
    have : s < dist (fun i => scalePt (n m) (roundSite (n m) x i)) x₀ := by
      have := dist_triangle x (fun i => scalePt (n m) (roundSite (n m) x i)) x₀
      rw [dist_comm] at hd'; linarith
    simp only [hFm]
    rw [prod_eq_zero_of_dist_gt hs ht.2 this, mul_zero]
  have L3 : Tendsto (fun m => ∫ x, Fm m x) atTop (𝓝 (∫ x, f x * ∏ i, t i (x i))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((closedBall x₀ r).indicator fun _ => C * ∏ i, T i) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun m => ?_
      have : Fm m = (fun X : Fin k → Site d =>
          normCorr d (n m) k X * ∏ i, t i (scalePt (n m) (X i))) ∘ roundSite (n m) := rfl
      rw [this]
      exact (measurable_of_countable _ |>.comp (measurable_roundSite _ _)).aestronglyMeasurable
    · filter_upwards [hev] with m hm
      refine Eventually.of_forall fun x => ?_
      obtain ⟨h1, h2, h3⟩ := hgood m hm
      by_cases hx : x ∈ closedBall x₀ r
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
        simp only [hFm, roundedCorr, abs_mul]
        have hC := hB _ h2 _ (round_mem_closedBall h1 hx (by linarith))
        exact mul_le_mul hC (hprodle _) (abs_nonneg _) ((abs_nonneg _).trans hC)
      · rw [mem_closedBall, not_le] at hx
        rw [hzero m hm x hx.le, Set.indicator_of_notMem (by rw [mem_closedBall, not_le]; exact hx)]
        simp
    · exact (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator
        measurableSet_closedBall
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : dist x x₀ < r
      · have hxb : x ∈ closedBall x₀ r := mem_closedBall.mpr hx.le
        have e1 : Tendsto (fun m => roundedCorr d (n m) k x) atTop (𝓝 (f x)) :=
          hconv.tendsto_at hxb
        have e2 : Tendsto (fun m => fun i => scalePt (n m) (roundSite (n m) x i)) atTop (𝓝 x) := by
          rw [tendsto_iff_dist_tendsto_zero]
          have h0 : Tendsto (fun m => 1 / (n m : ℝ)) atTop (𝓝 0) := by
            simpa [Function.comp_def, one_div] using
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hntend))
          refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
          filter_upwards [hntend.eventually_ge_atTop 1] with m hm
          exact dist_round_le hm x
        have hTc : Continuous fun y : Fin k → Fin d → ℝ => ∏ i, t i (y i) :=
          continuous_finsetProd _ fun i _ => (ht.1 i).comp (continuous_apply i)
        exact e1.mul ((hTc.tendsto x).comp e2)
      · push Not at hx
        have hlim : f x * ∏ i, t i (x i) = 0 := by
          rw [prod_eq_zero_of_dist_gt hs ht.2 (by linarith), mul_zero]
        rw [hlim]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with m hm
        exact (hzero m hm x hx).symm
  refine tendsto_nhds_unique L1 (L3.congr' ?_)
  filter_upwards [hev] with m hm
  exact (L2 m (hgood m hm).1).symm

/-! ## Uniqueness of the density -/

lemma le_of_integral_prod_eq {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {r : ℝ}
    {f₁ f₂ : (Fin k → Fin d → ℝ) → ℝ} (h₁ : ContinuousOn f₁ (ball x₀ r))
    (h₂ : ContinuousOn f₂ (ball x₀ r))
    (heq : ∀ s, 0 ≤ s → s < r → ∀ t, ProdTestIn x₀ s t →
      ∫ x, f₁ x * ∏ i, t i (x i) = ∫ x, f₂ x * ∏ i, t i (x i))
    {x : Fin k → Fin d → ℝ} (hx : x ∈ ball x₀ r) : f₁ x ≤ f₂ x := by
  by_contra hlt
  push Not at hlt
  set w := fun y => f₁ y - f₂ y
  have hw : ContinuousAt w x :=
    ((h₁.sub h₂).continuousAt (isOpen_ball.mem_nhds hx))
  obtain ⟨δ₁, hδ₁, hδw⟩ := Metric.continuousAt_iff.mp hw (w x / 2) (by simp [w]; linarith)
  rw [mem_ball] at hx
  set δ := min δ₁ ((r - dist x x₀) / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (by linarith)
  have hδr : dist x x₀ + δ < r := by
    have := min_le_right δ₁ ((r - dist x x₀) / 2); linarith
  set t : Fin k → (Fin d → ℝ) → ℝ := fun i y => max 0 (δ - dist y (x i)) with htdef
  have htest : ProdTestIn x₀ (dist x x₀ + δ) t := by
    refine ⟨fun i => continuous_const.max (continuous_const.sub (continuous_id.dist
      continuous_const)), fun i y hy => ?_⟩
    have : dist y (x i) < δ := by
      by_contra hc; push Not at hc
      exact hy (max_eq_left (by linarith))
    rw [mem_closedBall]
    have := dist_triangle y (x i) (x₀ i)
    have := dist_le_pi_dist x x₀ i
    linarith
  have hs0 : 0 ≤ dist x x₀ + δ := by have := dist_nonneg (x := x) (y := x₀); linarith
  have e := heq _ hs0 hδr t htest
  have c1 := continuous_mul_prod_of_continuousOn hs0 hδr h₁ htest
  have c2 := continuous_mul_prod_of_continuousOn hs0 hδr h₂ htest
  have k1 := hasCompactSupport_mul_prod hs0 f₁ htest.2
  have k2 := hasCompactSupport_mul_prod hs0 f₂ htest.2
  have hsub : ∫ y, (f₁ y * ∏ i, t i (y i) - f₂ y * ∏ i, t i (y i)) = 0 := by
    rw [integral_sub (c1.integrable_of_hasCompactSupport k1)
      (c2.integrable_of_hasCompactSupport k2), e, sub_self]
  have hT0 : ∀ y : Fin k → Fin d → ℝ, 0 ≤ ∏ i, t i (y i) :=
    fun y => prod_nonneg fun i _ => le_max_left _ _
  have hTsupp : ∀ y : Fin k → Fin d → ℝ, ∏ i, t i (y i) ≠ 0 → dist y x < δ := by
    intro y hy
    refine (dist_pi_lt_iff hδ0).mpr fun i => ?_
    have := (prod_ne_zero_iff.mp hy) i (mem_univ _)
    by_contra hc; push Not at hc
    exact this (max_eq_left (by linarith))
  have hpos : 0 < ∫ y, (f₁ y * ∏ i, t i (y i) - f₂ y * ∏ i, t i (y i)) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x) (c1.sub c2)
      (k1.sub k2) (fun y => ?_) ?_
    · simp only [Pi.zero_apply]
      rw [← sub_mul]
      by_cases hy : ∏ i, t i (y i) = 0
      · rw [hy, mul_zero]
      · have hdy := hTsupp y hy
        have := hδw (lt_of_lt_of_le hdy (min_le_left _ _))
        rw [Real.dist_eq, abs_lt] at this
        have : 0 ≤ f₁ y - f₂ y := by simp only [w] at this; linarith
        exact mul_nonneg this (hT0 y)
    · rw [← sub_mul]
      refine mul_ne_zero (by linarith) ?_
      refine (prod_pos fun i _ => ?_).ne'
      simp [htdef, hδ0]
  linarith

/-- **Uniqueness of the moment density** on an open sup ball: two functions continuous there
with equal integrals against every product test supported in a smaller sup ball agree. -/
theorem eqOn_of_integral_prod_eq {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {r : ℝ}
    {f₁ f₂ : (Fin k → Fin d → ℝ) → ℝ} (h₁ : ContinuousOn f₁ (ball x₀ r))
    (h₂ : ContinuousOn f₂ (ball x₀ r))
    (heq : ∀ s, 0 ≤ s → s < r → ∀ t, ProdTestIn x₀ s t →
      ∫ x, f₁ x * ∏ i, t i (x i) = ∫ x, f₂ x * ∏ i, t i (x i)) :
    Set.EqOn f₁ f₂ (ball x₀ r) := fun _ hx =>
  le_antisymm (le_of_integral_prod_eq h₁ h₂ heq hx)
    (le_of_integral_prod_eq h₂ h₁ (fun s hs hsr t ht => (heq s hs hsr t ht).symm) hx)

/-! ## The main theorem -/

lemma supportedIn_of_prodTestIn {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {s r : ℝ} (hsr : s ≤ r)
    {t : Fin k → (Fin d → ℝ) → ℝ} (ht : ProdTestIn x₀ s t) (i : Fin k) :
    SupportedIn ((⌈‖x₀‖ + r⌉₊ + 1 : ℕ) : ℝ) (t i) := by
  intro y hy j
  have h1 := mem_closedBall.mp (ht.2 i y hy)
  have h2 : |y j - x₀ i j| ≤ s := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist y (x₀ i) j).trans h1
  have h3 : |x₀ i j| ≤ ‖x₀‖ := by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (x₀ i) j).trans (norm_le_pi_norm x₀ i)
  have h4 := Nat.le_ceil (‖x₀‖ + r)
  have : |y j| ≤ |y j - x₀ i j| + |x₀ i j| := by
    have := abs_add_le (y j - x₀ i j) (x₀ i j); simpa using this
  push_cast
  linarith

/-- **Qiu's identification step (`sec:raw`, piece 4a).** Suppose that on the sup ball of radius
`2r` about `x₀`, for every `n ≥ N₀`,
* `|F_n(X)| ≤ C` (`eq:rawdiff` at `m = 0`), and
* `n |F_n(X + e_{ij}) - F_n(X)| ≤ C` (`eq:rawdiff` at `m = 1`).

Then the rounded lattice values `g_n(x) = F_n(⌊n x⌋)` converge uniformly on the closed ball of
radius `r` along the **whole** subsequence `isingSubseq` to a function `f` continuous there, and
`f` is the density of the limit moments of #1063: for every product test `t` supported in a
sup ball of radius `s < r` and box radii `A_i ≥ 1` with `t_i` supported in `[-A_i, A_i]^d`,
`M_k^A(t) = ∫ f(x) ∏_i t_i(x_i) dx`. All of `x₀, r, C, N₀` are explicit. -/
theorem lattice_limit_identify [MomentScales d]
    (hd : 2 < d) {k : ℕ} (x₀ : Fin k → Fin d → ℝ) {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (N₀ : ℕ)
    (hB : ∀ n ≥ N₀, ∀ X : Fin k → Site d,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) → |normCorr d n k X| ≤ C)
    (hL : ∀ n ≥ N₀, ∀ X : Fin k → Site d, ∀ i j,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) →
      (fun i' => scalePt n ((X + unitStep i j) i')) ∈ closedBall x₀ (2 * r) →
      (n : ℝ) * |normCorr d n k (X + unitStep i j) - normCorr d n k X| ≤ C) :
    ∃ f : (Fin k → Fin d → ℝ) → ℝ, ContinuousOn f (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun m => roundedCorr d (isingSubseq hd m) k) f atTop
        (closedBall x₀ r) ∧
      ∀ s, 0 ≤ s → s < r → ∀ A : Fin k → ℕ, (∀ i, 1 ≤ A i) →
        ∀ t : Fin k → (Fin d → ℝ) → ℝ, ProdTestIn x₀ s t →
          (∀ i, SupportedIn (A i : ℝ) (t i)) →
          isingMoment hd k A t = ∫ x, f x * ∏ i, t i (x i) := by
  obtain ⟨φ₀, hφ₀, f, hfc, hfconv⟩ :=
    exists_tendstoUniformlyOn_subseq x₀ hr hC N₀ hB hL (isingSubseq hd) (tendsto_isingSubseq hd)
  have hident : ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ {g : (Fin k → Fin d → ℝ) → ℝ},
      TendstoUniformlyOn (fun m => roundedCorr d (isingSubseq hd (ψ m)) k) g atTop
        (closedBall x₀ r) →
      ∀ s, 0 ≤ s → s < r → ∀ A : Fin k → ℕ, (∀ i, 1 ≤ A i) →
        ∀ t : Fin k → (Fin d → ℝ) → ℝ, ProdTestIn x₀ s t →
          (∀ i, SupportedIn (A i : ℝ) (t i)) →
          isingMoment hd k A t = ∫ x, g x * ∏ i, t i (x i) :=
    fun hψ _ hg s hs hsr A hA t ht htA =>
      isingMoment_eq_integral_of_tendstoUniformlyOn hd hs hsr N₀ hB hψ hg hA ht htA
  refine ⟨f, hfc, ?_, hident hφ₀ hfconv⟩
  -- convergence along the whole subsequence, by uniqueness of the density
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨φ₁, hφ₁, g, hgc, hgconv⟩ := exists_tendstoUniformlyOn_subseq x₀ hr hC N₀ hB hL
    (fun m => isingSubseq hd (ψ m)) ((tendsto_isingSubseq hd).comp hψ.tendsto_atTop)
  have hψφ : StrictMono (fun m => ψ (φ₁ m)) := hψ.comp hφ₁
  have hgid := hident hψφ hgconv
  set A₀ : Fin k → ℕ := fun _ => ⌈‖x₀‖ + r⌉₊ + 1
  have heqball : Set.EqOn f g (ball x₀ r) := by
    refine eqOn_of_integral_prod_eq (hfc.mono ball_subset_closedBall)
      (hgc.mono ball_subset_closedBall) fun s hs hsr t ht => ?_
    have htA := supportedIn_of_prodTestIn hsr.le ht
    rw [← hident hφ₀ hfconv s hs hsr A₀ (fun _ => Nat.le_add_left 1 _) t ht htA,
      ← hgid s hs hsr A₀ (fun _ => Nat.le_add_left 1 _) t ht htA]
  have heq : Set.EqOn f g (closedBall x₀ r) :=
    heqball.of_subset_closure hfc hgc ball_subset_closedBall
      (by rw [closure_ball x₀ hr.ne'])
  obtain ⟨m, hm⟩ := ((Metric.tendstoUniformlyOn_iff.mp hgconv) ε hε).exists_forall_of_atTop
  obtain ⟨x, hx, hxd⟩ := hψP (φ₁ m)
  have := hm m le_rfl x hx
  rw [← heq hx] at this
  exact absurd hxd (not_le.mpr this)

end StatMech.Ising.Scaling.Transfer
