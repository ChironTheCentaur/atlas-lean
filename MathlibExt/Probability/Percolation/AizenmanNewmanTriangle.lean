/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBoxRusso

/-!
# The Aizenman–Newman lower inequality `χ' ≥ c χ²`

The Aizenman–Newman theorem (`tri_AizenmanNewmanTheorem`) is the last hypothesis of `γ = 1`
under the triangle condition. This file reduces it, in the perturbative regime, to a one-step
lower increment bound for `χ` and a bound on the **neighbour triangle**
`W(p) = ∑_{e ~ 0} ∑_{a, b} τ_p(0, a) τ_p(a, b) τ_p(b, e)`.

## i. Overview

For a finite box, Russo's formula writes `χ'` as a sum of pivotal probabilities. An oriented edge
`(u, v)` is closed and pivotal for `{0 ↔ x}` when `C(0) = A ∋ u`, `v ∉ A` and `v ↔ x` off `A`.
Conditioning on `C(0) = A`, the off-`A` connection has probability `τ^A(v, x)`, and BK gives the
reversal `τ^A(v, x) ≥ τ(v, x) - ∑_{y ∈ A} τ(v, y) τ(y, x)`; the bracket is `≤ 0` when `v ∈ A`,
so the restriction `v ∉ A` can be dropped. Summing over `x`, `A` and `(u, v)`, and bounding
`ℙ(0 ↔ u, 0 ↔ y)` by the tree-graph bound `∑_z τ(0,z) τ(z,u) τ(z,y)`, gives
`χ' ≥ 2d χ² - W χ²`. The one-step form of this on `[p, q]` is `anT_IncrementLowerBound`:

  `χ(q) - χ(p) ≥ (q - p) (2d χ(p)² - w χ(q)²)` whenever `0 ≤ W(q) ≤ w`.

This file **proves** it (`anT_incrementLowerBound_of_box`) from the box inequality
`anT_BoxDerivLowerBound`, `χ_n'(t) ≥ 2d χ_k(t) χ_{n-k-1}(t) - W(t) χ(t)²` for `k + 1 ≤ n`, by
monotonicity of `χ_k` in `t`, the mean value theorem and the box limits `n → ∞`, then `k → ∞`.
The box inequality is in turn **proved** (`anT_boxDerivLowerBound_of`, section G) from two
named propositions, the probabilistic core of the Aizenman–Newman argument (Aizenman–Newman
1984, Section 6), which are **not proved here**:

* `anT_PivotalLowerBound`: in `Λ_n`, the edge `{u, v}` is pivotal for `{0 ↔ x}` with
  probability at least the BK-reversal weights `anT_edgeWeight` of its two orientations,
  `ℙ(0 ↔ u) ℙ(v ↔ x) - ∑_{y ∈ Λ_n} ℙ(0 ↔ u, 0 ↔ y) τ(v, y) τ(y, x)` (cluster conditioning,
  off-cluster independence and BK);
* `anT_TreeGraphBound`: `ℙ(0 ↔ u, 0 ↔ y) ≤ ∑_z τ(0, z) τ(z, u) τ(z, y)`.

From them, the main term `2d χ_k χ_{n-k-1}` comes from translating `Λ_k` inside `Λ_n`, and the
error term `W χ²` from translation invariance and the symmetry of `τ`. This file proves everything
downstream of the two named inputs:

* `anT_le_inv_sub_inv_of_increment`: a Dini-derivative comparison turning the one-step lower
  bound into the integrated form `(κ - w)(q - p) ≤ 1/f(p) - 1/f(q)` (the one-step bound loses a
  factor `f(p)/f(q)` that continuity removes);
* `anT_incrementLowerBound_of_box`: the one-step lower bound from the box inequality;
* `anT_boxDerivLowerBound_of`: the box inequality from the two named inputs;
* `anT_continuousOn_chi`: `χ` is continuous on `[p, q] ⊆ [0, p_c)`, from the proved Russo–BK
  increment bound;
* `anT_nbrTriangle_mono`: `W` is nondecreasing in `p`;
* `anT_aizenmanNewmanBound_of_small`: if `W(p_c) < 2d` then `tri_AizenmanNewmanBound d c 0`
  with `c = 2d - W(p_c) > 0`, on all of `[0, p_c)`;
* `anT_gamma_eq_one_of_small`: `γ = 1` for `d ≥ 2` from the increment bound and `W(p_c) < 2d`,
  with no other hypothesis.

### Scope: perturbative versus the full theorem

`W(p_c) < 2d` says the average over the `2d` neighbours `e` of the displaced triangle
`∇_{p_c}(e)` is `< 1`. In high dimension the lace expansion gives `∇_{p_c}(e) = O(1/d)` for
`e ≠ 0` (Hara–Slade 1990), so `W(p_c) = O(1)`, far below `2d`. The full Aizenman–Newman theorem
derives `c > 0` from `∇(p_c) < ∞` alone, by a truncation of the triangle; that step is **not done
here**, and `tri_AizenmanNewmanTheorem` keeps the triangle condition as its premise.

## ii. Key results

- `anT_le_inv_sub_inv_of_increment` : one-step lower bound to integrated `1/f` form
- `anT_continuousOn_chi` : continuity of `χ` below `p_c`
- `anT_nbrTriangle`, `anT_nbrTriangle_mono` : the neighbour triangle and its monotonicity
- `anT_IncrementLowerBound` : the one-step lower bound
- `anT_chiBox_monotoneOn`, `anT_chiBox_mono` : `χ_n` is monotone in `t` and in `n`
- `anT_BoxDerivLowerBound` : the box inequality
- `anT_incrementLowerBound_of_box` : the one-step lower bound from the box inequality
- `anT_PivotalLowerBound`, `anT_TreeGraphBound` : the two named inputs (not proved here)
- `anT_mainTerm_ge`, `anT_errorTerm_le` : main and error terms of the box inequality
- `anT_boxDerivLowerBound_of` : the box inequality from the two named inputs
- `anT_gamma_eq_one_of_pivotal_treeGraph` : `γ = 1` from the two inputs and `W(p_c) < 2d`
- `anT_aizenmanNewmanBound_of_small` : the Aizenman–Newman bound with `c = 2d - w`
- `anT_chi_le_of_small` : `χ(p) ≤ ((2d - w)(p_c - p))⁻¹`
- `anT_gamma_eq_one_of_small`, `anT_gamma_eq_one_of_box` : `γ = 1` when `W(p_c) < 2d`

## iii. References

- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation models*,
  J. Stat. Phys. 36 (1984) 107–143
- T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391
- M. Heydenreich, R. van der Hofstad, *Progress in high-dimensional percolation and random
  graphs*, Springer (2017), Chapter 4
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. From a one-step lower bound to the integrated `1/f` form -/

/-- **From the one-step lower bound to the integrated `1/f` form.** If `f > 0` is continuous on
every `[p, q] ⊆ [a, b)` and `f(q) - f(p) ≥ (q - p)(κ f(p)² - w f(q)²)` there, then
`(κ - w)(q - p) ≤ 1/f(p) - 1/f(q)` for `a ≤ p ≤ q < b`. -/
theorem anT_le_inv_sub_inv_of_increment {f : ℝ → ℝ} {a b κ w : ℝ}
    (hpos : ∀ t ∈ Ico a b, 0 < f t)
    (hcont : ∀ p q, a ≤ p → q < b → ContinuousOn f (Icc p q))
    (hinc : ∀ p q, a ≤ p → p ≤ q → q < b →
      (q - p) * (κ * f p ^ 2 - w * f q ^ 2) ≤ f q - f p)
    {p q : ℝ} (hap : a ≤ p) (hpq : p ≤ q) (hqb : q < b) :
    (κ - w) * (q - p) ≤ (f p)⁻¹ - (f q)⁻¹ := by
  have hmem : ∀ u ∈ Icc p q, u ∈ Ico a b := fun u hu => ⟨hap.trans hu.1, hu.2.trans_lt hqb⟩
  have hfc : ContinuousOn f (Icc p q) := hcont p q hap hqb
  set G : ℝ → ℝ := fun t => (f t)⁻¹ with hG
  have hGc : ContinuousOn G (Icc p q) :=
    hfc.inv₀ fun t ht => (hpos t (hmem t ht)).ne'
  have hbound := image_le_of_liminf_slope_right_le_deriv_boundary (f := G) (a := p) (b := q)
    hGc (B := fun t => G p - (κ - w) * (t - p)) (B' := fun _ => -(κ - w)) (by simp)
    ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))))
    (fun x _ => by
      have := ((hasDerivAt_id x).sub_const p).const_mul (κ - w)
      simpa using (this.const_sub (G p)).hasDerivWithinAt)
    (by
      intro x hx r hr
      have hxq := hx.2
      have hfx := hpos x (hmem x (Ico_subset_Icc_self hx))
      have hcw : ContinuousWithinAt f (Ioi x) x :=
        (hfc x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT hxq) fun z hz => ⟨hx.1.trans hz.1.le, hz.2.le⟩)
      have hlim : Tendsto (fun z => -κ * (f x / f z) + w * (f z / f x)) (𝓝[>] x)
          (𝓝 (-κ * (f x / f x) + w * (f x / f x))) :=
        ((tendsto_const_nhds.div hcw hfx.ne').const_mul _).add
          ((hcw.div_const _).const_mul _)
      rw [div_self hfx.ne'] at hlim
      have hev1 : ∀ᶠ z in 𝓝[>] x, -κ * (f x / f z) + w * (f z / f x) < r :=
        hlim.eventually (gt_mem_nhds (by linarith))
      have hev2 : ∀ᶠ z in 𝓝[>] x, slope G x z ≤ -κ * (f x / f z) + w * (f z / f x) := by
        filter_upwards [Ioo_mem_nhdsGT hxq] with z hz
        have hzm : z ∈ Ico a b := hmem z ⟨hx.1.trans hz.1.le, hz.2.le⟩
        have hfz := hpos z hzm
        have hxz : 0 < z - x := sub_pos.mpr hz.1
        have hinc' := hinc x z (hap.trans hx.1) hz.1.le (hz.2.trans hqb)
        rw [slope_def_field, hG]
        simp only
        have e1 : ((f z)⁻¹ - (f x)⁻¹) = (f x - f z) / (f x * f z) := by
          field_simp
        have e2 : -κ * (f x / f z) + w * (f z / f x) =
            (-κ * f x ^ 2 + w * f z ^ 2) / (f x * f z) := by
          field_simp
        rw [e1, e2, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hfxz := mul_pos hfx hfz
        nlinarith [mul_pos hfxz hfxz]
      exact ((hev1.and hev2).mono fun z h => lt_of_le_of_lt h.2 h.1).frequently)
    (right_mem_Icc.mpr hpq)
  simp only [hG] at hbound
  linarith

/-! ## B. Continuity of `χ` below `p_c` -/

/-- **`χ` is continuous on `[p, q] ⊆ [0, p_c)`**: it is Lipschitz there by the proved Russo–BK
increment bound `tri_chiIncrementBound`. -/
theorem anT_continuousOn_chi (hd : 0 < d) {p q : ℝ} (hp : 0 ≤ p) (hq : q < pc d) :
    ContinuousOn (tri_chi d) (Icc p q) := by
  rcases lt_or_ge q p with hqp | hpq
  · rw [Icc_eq_empty (not_le.mpr hqp)]; exact continuousOn_empty _
  have hC : (0 : ℝ) ≤ 2 * d := by positivity
  have hlip : LipschitzOnWith (Real.toNNReal (2 * d * tri_chi d q ^ 2)) (tri_chi d) (Icc p q) :=
    LipschitzOnWith.of_dist_le' (tri_dist_le_of_increment hC
      (fun t ht => tri_chi_pos hd ht.1 ht.2) (tri_chi_monotoneOn hd)
      (fun p q hp hpq hq => tri_chiIncrementBound hd p q hp hpq hq) hp hq)
  exact hlip.continuousOn

/-! ## C. The neighbour triangle -/

/-- **Neighbour triangle** `W(p) = ∑_{e ~ 0} ∇_p(e)`, where `∇_p(e) = ∑_{a, b} τ_p(0, a) τ_p(a, b)
τ_p(b, e)` is the triangle diagram displaced to the lattice neighbour `e = ±e_i` of the origin. It
is the error coefficient in `χ' ≥ (2d - W) χ²`. -/
noncomputable def anT_nbrTriangle (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∑ t : Fin d × Bool, ∑' a : Site d, ∑' b : Site d,
    ENNReal.ofReal (tri_conn d p (origin d) a) * ENNReal.ofReal (tri_conn d p a b) *
      ENNReal.ofReal (tri_conn d p b (coordShift (origin d) t.1 (stepSign t.2)))

/-- **`W` is nondecreasing** in `p ∈ [0, 1]`, because each `τ_p` is (`tri_conn_mono`). -/
theorem anT_nbrTriangle_mono {p q : ℝ} (hpq : p ≤ q) (hq1 : q ≤ 1) :
    anT_nbrTriangle d p ≤ anT_nbrTriangle d q := by
  unfold anT_nbrTriangle
  refine Finset.sum_le_sum fun _ _ => tsum_le_tsum fun a => tsum_le_tsum fun b => ?_
  have h := fun x y => ENNReal.ofReal_le_ofReal (tri_conn_mono (d := d) hpq hq1 x y)
  exact mul_le_mul' (mul_le_mul' (h _ _) (h _ _)) (h _ _)

/-! ## D. The one-step lower increment bound -/

/-- **One-step Aizenman–Newman lower bound** (proved from the box inequality in section E): for
`0 ≤ p ≤ q < p_c` and every real `w ≥ 0` with `W(q) ≤ w`,
`χ(q) - χ(p) ≥ (q - p) (2d χ(p)² - w χ(q)²)`. It is the integral over `[p, q]` of the box
inequality `χ_n' ≥ 2d χ_k χ_{n-k-1} - W χ²` from Russo's formula, the conditional independence
of the off-cluster connection given `C(0)`, the BK reversal `τ^A ≥ τ - ∑_{y ∈ A} τ τ`, and the
tree-graph bound (Aizenman–Newman 1984, Section 6). -/
def anT_IncrementLowerBound (d : ℕ) : Prop :=
  ∀ p q w : ℝ, 0 ≤ p → p ≤ q → q < pc d → 0 ≤ w → anT_nbrTriangle d q ≤ ENNReal.ofReal w →
    (q - p) * (2 * d * tri_chi d p ^ 2 - w * tri_chi d q ^ 2) ≤ tri_chi d q - tri_chi d p

/-! ## E. Reduction to the box inequality -/

/-- **Russo derivative of the box susceptibility**: `χ_n'(t)`, the expected number of pivotal edges
of `Λ_n` for `{0 ↔ x inside Λ_n}`, summed over `x ∈ Λ_n` (`tbr_hasDerivAt_chiBox`). -/
noncomputable def anT_chiBoxDeriv (d n : ℕ) (t : ℝ) : ℝ :=
  ∑ x ∈ boxFinset d n, ∑ e : ↥(edgesWithinFinset (boxFinset d n)),
    pivotalProb t ((edgesWithinFinset (boxFinset d n)).restrict ''
      withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x) e

/-- Russo's formula on the box, in terms of `anT_chiBoxDeriv`. -/
theorem anT_hasDerivAt_chiBox (n : ℕ) (t : ℝ) :
    HasDerivAt (tbr_chiBox d n) (anT_chiBoxDeriv d n t) t :=
  tbr_hasDerivAt_chiBox n t

/-- `χ_n' ≥ 0` on `[0, 1]`: each summand is the probability of a pivotality event. -/
theorem anT_chiBoxDeriv_nonneg (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ anT_chiBoxDeriv d n t := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun e _ => ?_
  have := tbr_pivotalProb_eq t.toNNReal ht'
    (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x) (edgesWithinFinset _)
    (withinConn_dependsOn _ (origin d) x) e.2
  rw [Real.coe_toNNReal _ ht0] at this
  rw [this]
  exact measureReal_nonneg

/-- **`χ_n` is nondecreasing in `t ∈ [0, 1]`**, by `χ_n' ≥ 0`. -/
theorem anT_chiBox_monotoneOn (n : ℕ) : MonotoneOn (tbr_chiBox d n) (Icc 0 1) := by
  have hdiff : Differentiable ℝ (tbr_chiBox d n) := fun t =>
    (tbr_hasDerivAt_chiBox n t).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(anT_hasDerivAt_chiBox n t).deriv]
  exact anT_chiBoxDeriv_nonneg n ht.1.le ht.2.le

/-- `χ_n(t) ≥ 0` for `t ∈ [0, 1]`. -/
theorem anT_chiBox_nonneg (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ tbr_chiBox d n t := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  rw [tbr_chiBox_eq ht0 ht' n]
  exact Finset.sum_nonneg fun _ _ => measureReal_nonneg

/-- **`χ_n` is nondecreasing in the box size** `n`, for `t ∈ [0, 1]`. -/
theorem anT_chiBox_mono {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tbr_chiBox d n t ≤ tbr_chiBox d m t := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  rw [tbr_chiBox_eq ht0 ht' n, tbr_chiBox_eq ht0 ht' m]
  have hbox : box d n ⊆ box d m := fun y hy i => (hy i).trans hnm
  have hsub : boxFinset d n ⊆ boxFinset d m := fun y hy =>
    mem_boxFinset.mpr (hbox (mem_boxFinset.mp hy))
  calc _ ≤ ∑ x ∈ boxFinset d n, (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (withinConnEvent d (boxFinset d m : Set (Site d)) (origin d) x) :=
        Finset.sum_le_sum fun x _ => measureReal_mono (by
          simp only [tbr_coe_boxFinset]; exact tbr_withinConnEvent_mono hbox _ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => measureReal_nonneg

/-- **The Aizenman–Newman box inequality** (proved in section G from the per-edge pivotal and
tree-graph bounds): for `0 ≤ t < p_c`,
`w ≥ 0` with `W(t) ≤ w` and `k + 1 ≤ n`, `χ_n'(t) ≥ 2d χ_k(t) χ_{n-k-1}(t) - w χ(t)²`. Main term:
an oriented edge `(u, v)` with `u ∈ Λ_{n-k-1}` is closed pivotal for `0 ↔ x` with weight at least
`τ_n(0, u) τ_n(v, x)` minus the BK reversal error, and `χ_n(v) ≥ χ_k` because `v + Λ_k ⊆ Λ_n`.
Error term: the tree-graph bound, summed by translation invariance into `W χ²`. -/
def anT_BoxDerivLowerBound (d : ℕ) : Prop :=
  ∀ t w : ℝ, 0 ≤ t → t < pc d → 0 ≤ w → anT_nbrTriangle d t ≤ ENNReal.ofReal w →
    ∀ n k : ℕ, k + 1 ≤ n →
      2 * d * tbr_chiBox d k t * tbr_chiBox d (n - k - 1) t - w * tri_chi d t ^ 2 ≤
        anT_chiBoxDeriv d n t

/-- **Integrated box lower bound.** Given the box inequality, on `[p, q]`
`χ_n(q) - χ_n(p) ≥ (q - p)(2d χ_k(p) χ_{n-k-1}(p) - w χ(q)²)`, by monotonicity in `t` and the
mean value theorem. -/
theorem anT_chiBox_increment_ge (hd : 0 < d) (hB : anT_BoxDerivLowerBound d) {p q w : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < pc d) (hw0 : 0 ≤ w)
    (hw : anT_nbrTriangle d q ≤ ENNReal.ofReal w) {n k : ℕ} (hkn : k + 1 ≤ n) :
    (q - p) * (2 * d * tbr_chiBox d k p * tbr_chiBox d (n - k - 1) p - w * tri_chi d q ^ 2) ≤
      tbr_chiBox d n q - tbr_chiBox d n p := by
  have hq1 : q ≤ 1 := hq.le.trans (tri_pc_le_one d)
  have hdiff : Differentiable ℝ (tbr_chiBox d n) := fun t =>
    (tbr_hasDerivAt_chiBox n t).differentiableAt
  have hbound : ∀ t ∈ interior (Icc p q),
      2 * d * tbr_chiBox d k p * tbr_chiBox d (n - k - 1) p - w * tri_chi d q ^ 2 ≤
        deriv (tbr_chiBox d n) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := hp.trans ht.1.le
    have htc : t < pc d := ht.2.trans hq
    have ht1 : t ≤ 1 := ht.2.le.trans hq1
    rw [(anT_hasDerivAt_chiBox n t).deriv]
    refine le_trans ?_ (hB t w ht0 htc hw0
      ((anT_nbrTriangle_mono ht.2.le hq1).trans hw) n k hkn)
    have hpt : p ∈ Icc (0 : ℝ) 1 := ⟨hp, hpq.trans hq1⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have h1 := anT_chiBox_monotoneOn (d := d) k hpt htI ht.1.le
    have h2 := anT_chiBox_monotoneOn (d := d) (n - k - 1) hpt htI ht.1.le
    have h3 : tri_chi d t ≤ tri_chi d q :=
      tri_chi_monotoneOn hd ⟨ht0, htc⟩ ⟨ht0.trans ht.2.le, hq⟩ ht.2.le
    have hk0 := anT_chiBox_nonneg (d := d) k hp (hpq.trans hq1)
    have hn0 := anT_chiBox_nonneg (d := d) (n - k - 1) hp (hpq.trans hq1)
    have hct := (tri_chi_pos hd ht0 htc).le
    have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
    have e1 : tbr_chiBox d k p * tbr_chiBox d (n - k - 1) p ≤
        tbr_chiBox d k t * tbr_chiBox d (n - k - 1) t := mul_le_mul h1 h2 hn0 (hk0.trans h1)
    have e2 : tri_chi d t ^ 2 ≤ tri_chi d q ^ 2 := pow_le_pow_left₀ hct h3 2
    nlinarith [mul_le_mul_of_nonneg_left e1 hd0, mul_le_mul_of_nonneg_left e2 hw0]
  have := (convex_Icc p q).mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
    hdiff.differentiableOn hbound p ⟨le_rfl, hpq⟩ q ⟨hpq, le_rfl⟩ hpq
  linarith

/-- **The one-step lower bound from the box inequality.** Let `n → ∞` (`χ_n(q) ≤ χ(q)`,
`χ_n(p) ↑ χ(p)`), then `k → ∞`. -/
theorem anT_incrementLowerBound_of_box (hd : 0 < d) (hB : anT_BoxDerivLowerBound d) :
    anT_IncrementLowerBound d := by
  intro p q w hp hpq hq hw0 hw
  have hpc : p < pc d := hpq.trans_lt hq
  have hq1 : q ≤ 1 := hq.le.trans (tri_pc_le_one d)
  have hp1 : p ≤ 1 := hpq.trans hq1
  have hχp := (tri_chi_pos hd hp hpc).le
  have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
  have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
  -- fixed `k`, let `n → ∞`
  have hk : ∀ k : ℕ, (q - p) * (2 * d * tbr_chiBox d k p * tri_chi d p - w * tri_chi d q ^ 2) ≤
      tri_chi d q - tri_chi d p := by
    intro k
    have hk0 := anT_chiBox_nonneg (d := d) k hp hp1
    set a := (q - p) * (2 * d) * tbr_chiBox d k p with ha
    have ha0 : 0 ≤ a := by positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := tbr_exists_chiBox_ge hd hp hpc
      (show 0 < ε / (1 + a) from div_pos hε (by linarith))
    set n := N + k + 1
    have hmono : ∀ m, N ≤ m → tri_chi d p - ε / (1 + a) ≤ tbr_chiBox d m p := fun m hm =>
      hN.trans (anT_chiBox_mono hm hp hp1)
    have h1 := anT_chiBox_increment_ge hd hB hp hpq hq hw0 hw (n := n) (k := k) (by omega)
    have h2 := tbr_chiBox_le hd (hp.trans hpq) hq n
    have h3 := hmono n (by omega)
    have h4 := hmono (n - k - 1) (by omega)
    have h5 : a * (tri_chi d p - ε / (1 + a)) ≤ a * tbr_chiBox d (n - k - 1) p :=
      mul_le_mul_of_nonneg_left h4 ha0
    have h6 : ε / (1 + a) * (1 + a) = ε := div_mul_cancel₀ _ (by linarith)
    have e : (q - p) * (2 * d * tbr_chiBox d k p * tbr_chiBox d (n - k - 1) p -
        w * tri_chi d q ^ 2) =
        a * tbr_chiBox d (n - k - 1) p - (q - p) * (w * tri_chi d q ^ 2) := by
      rw [ha]; ring
    rw [e] at h1
    nlinarith
  -- let `k → ∞`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set b := (q - p) * (2 * d) * tri_chi d p with hb
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨k, hK⟩ := tbr_exists_chiBox_ge hd hp hpc
    (show 0 < ε / (1 + b) from div_pos hε (by linarith))
  have h1 := hk k
  have h5 : b * (tri_chi d p - ε / (1 + b)) ≤ b * tbr_chiBox d k p :=
    mul_le_mul_of_nonneg_left hK hb0
  have h6 : ε / (1 + b) * (1 + b) = ε := div_mul_cancel₀ _ (by linarith)
  have e : (q - p) * (2 * d * tbr_chiBox d k p * tri_chi d p - w * tri_chi d q ^ 2) =
      b * tbr_chiBox d k p - (q - p) * (w * tri_chi d q ^ 2) := by rw [hb]; ring
  have e2 : (q - p) * (2 * d * tri_chi d p ^ 2 - w * tri_chi d q ^ 2) =
      b * tri_chi d p - (q - p) * (w * tri_chi d q ^ 2) := by rw [hb]; ring
  rw [e] at h1
  rw [e2]
  nlinarith

/-! ## F. The Aizenman–Newman bound and `γ = 1` in the perturbative regime -/

/-- **Aizenman–Newman bound from a small neighbour triangle.** If `W(p_c) ≤ w`, then
`(2d - w)(q - p) ≤ 1/χ(p) - 1/χ(q)` for `0 ≤ p ≤ q < p_c`, given the one-step lower bound. -/
theorem anT_aizenmanNewmanBound_of_small (hd : 0 < d) (hI : anT_IncrementLowerBound d) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : anT_nbrTriangle d (pc d) ≤ ENNReal.ofReal w) :
    tri_AizenmanNewmanBound d (2 * d - w) 0 := by
  intro p q hp hpq hq
  have hinc : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q < pc d →
      (q - p) * (2 * d * tri_chi d p ^ 2 - w * tri_chi d q ^ 2) ≤ tri_chi d q - tri_chi d p :=
    fun p q hp hpq hq => hI p q w hp hpq hq hw0
      ((anT_nbrTriangle_mono hq.le (tri_pc_le_one d)).trans hw)
  exact anT_le_inv_sub_inv_of_increment (κ := 2 * d) (fun t ht => tri_chi_pos hd ht.1 ht.2)
    (fun p q hp hq => anT_continuousOn_chi hd hp hq) hinc hp hpq hq

/-- **Mean-field upper bound from a small neighbour triangle.** If `W(p_c) ≤ w < 2d`, then
`χ(p) ≤ ((2d - w)(p_c - p))⁻¹` for `0 ≤ p < p_c`, given the one-step lower bound. -/
theorem anT_chi_le_of_small (hd : 0 < d) (hI : anT_IncrementLowerBound d) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : anT_nbrTriangle d (pc d) ≤ ENNReal.ofReal w) (hw2 : w < 2 * d) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < pc d) :
    tri_chi d p ≤ ((2 * d - w) * ((pc d : ℝ) - p))⁻¹ :=
  tri_le_of_le_inv_sub_inv (sub_pos.mpr hw2) (fun _ ht => tri_chi_pos hd ht.1 ht.2)
    (anT_aizenmanNewmanBound_of_small hd hI hw0 hw) hp0 hp

/-- **The Aizenman–Newman theorem, perturbative form.** If `W(p_c) < 2d`, the conclusion of
`tri_AizenmanNewmanTheorem` holds (with `c = 2d - W(p_c)`, `p₀ = 0`), whether or not the
triangle condition is assumed. -/
theorem anT_aizenmanNewmanTheorem_of_small (hd : 0 < d) (hI : anT_IncrementLowerBound d)
    (hW : anT_nbrTriangle d (pc d) < 2 * d) : tri_AizenmanNewmanTheorem d := by
  intro _
  have hfin : anT_nbrTriangle d (pc d) ≠ ⊤ := ne_top_of_lt hW
  refine ⟨2 * d - (anT_nbrTriangle d (pc d)).toReal, ?_, 0, le_rfl,
    by exact_mod_cast pc_pos hd, anT_aizenmanNewmanBound_of_small hd hI ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hfin).ge⟩
  have h2d : (2 * d : ℝ≥0∞) = ENNReal.ofReal (2 * d) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [h2d] at hW
  have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hW
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  linarith

/-- **`γ = 1` in the perturbative regime.** For `d ≥ 2`, the one-step lower bound and
`W(p_c) < 2d` give `log χ(p) / log (1 / (p_c - p)) → 1` as `p ↑ p_c`. The upper Russo–BK half
is the proved `tri_russoBKBound`; no triangle-condition hypothesis appears. -/
theorem anT_gamma_eq_one_of_small (hd : 2 ≤ d) (hI : anT_IncrementLowerBound d)
    (hW : anT_nbrTriangle d (pc d) < 2 * d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) := by
  have hd0 : 0 < d := by omega
  have hpos : (0 : ℝ) < pc d := by exact_mod_cast pc_pos hd0
  have hfin : anT_nbrTriangle d (pc d) ≠ ⊤ := ne_top_of_lt hW
  set w := (anT_nbrTriangle d (pc d)).toReal with hwdef
  have hw : anT_nbrTriangle d (pc d) ≤ ENNReal.ofReal w := (ENNReal.ofReal_toReal hfin).ge
  have hw2 : w < 2 * d := by
    have h2d : (2 * d : ℝ≥0∞) = ENNReal.ofReal (2 * d) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [h2d] at hW
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hW
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hc : 0 < 2 * (d : ℝ) - w := sub_pos.mpr hw2
  refine tri_log_ratio_tendsto_one (k₁ := (2 * d)⁻¹) (k₂ := (2 * d - w)⁻¹) (by positivity)
    (by positivity) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hpos] with p hp
    have h := tri_chi_ge_of_russoBK hd (tri_russoBKBound hd0) hp.1.le hp.2
    calc (2 * (d : ℝ))⁻¹ / ((pc d : ℝ) - p) = (2 * d * ((pc d : ℝ) - p))⁻¹ := by
          rw [div_eq_mul_inv, ← mul_inv]
      _ ≤ tri_chi d p := h
  · filter_upwards [Ioo_mem_nhdsLT hpos] with p hp
    calc tri_chi d p ≤ ((2 * d - w) * ((pc d : ℝ) - p))⁻¹ :=
          anT_chi_le_of_small hd0 hI ENNReal.toReal_nonneg hw hw2 hp.1.le hp.2
      _ = (2 * d - w)⁻¹ / ((pc d : ℝ) - p) := by rw [mul_inv, div_eq_mul_inv]

/-- **`γ = 1` from the box inequality.** For `d ≥ 2`, the Aizenman–Newman box inequality and
`W(p_c) < 2d` give `log χ(p) / log (1 / (p_c - p)) → 1` as `p ↑ p_c`. -/
theorem anT_gamma_eq_one_of_box (hd : 2 ≤ d) (hB : anT_BoxDerivLowerBound d)
    (hW : anT_nbrTriangle d (pc d) < 2 * d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_small hd (anT_incrementLowerBound_of_box (by omega) hB) hW

/-! ## G. The box inequality from the per-edge and tree-graph bounds -/

open StatMech.ConfigSpace in
/-- Translating a configuration by `-c` moves box connections by `c` (as in
`SlabBlockRenormalization`). -/
theorem anT_withinConn_add_shift (c : Site d)
    (A : Finset (Site d)) (ω : ConfigSpace (Sym2 (Site d))) (x y : Site d) :
    shift (Multiplicative.ofAdd (-c)) ω ∈ withinConnEvent d (A : Set (Site d)) x y ↔
      ω ∈ withinConnEvent d ((A.image (· + c) : Finset (Site d)) : Set (Site d))
        (x + c) (y + c) := by
  let g : Multiplicative (Site d) := Multiplicative.ofAdd (-c)
  have hadd_mem : ∀ z : Site d, z + c ∈ (A.image (· + c) : Finset (Site d)) ↔ z ∈ A := by
    intro z
    simp only [Finset.mem_image, add_left_inj, exists_eq_right]
  have hshift_adj : ∀ a b : Site d,
      (openSubgraph d (shift g ω)).Adj a b ↔ (openSubgraph d ω).Adj (a + c) (b + c) := by
    intro a b
    have h1 : (hypercubicLattice d).Adj a b ↔ (hypercubicLattice d).Adj (a + c) (b + c) := by
      simp only [hypercubicLattice_adj, Pi.add_apply]
      have hsub : ∀ i, a i + c i - (b i + c i) = a i - b i := fun i => by ring
      simp_rw [hsub]
    have h2 : shift g ω s(a, b) = ω s(a + c, b + c) := by
      rw [shift_apply]
      congr 1
      change g⁻¹ • s(a, b) = s(a + c, b + c)
      rw [smul_sym2_mk]
      have hinv : g⁻¹ = Multiplicative.ofAdd c := by
        simp [g, ← ofAdd_neg]
      have hsm : ∀ z : Site d, g⁻¹ • z = z + c := by
        intro z; funext i
        rw [hinv, smul_site_apply]
        change c i + z i = z i + c i
        ring
      rw [hsm, hsm]
    simp only [openSubgraph_adj, h1, h2]
  constructor
  · rintro ⟨hx, hy, ⟨p⟩⟩
    refine ⟨Finset.mem_coe.mpr ((hadd_mem x).mpr (Finset.mem_coe.mp hx)),
      Finset.mem_coe.mpr ((hadd_mem y).mpr (Finset.mem_coe.mp hy)), ?_⟩
    let f : openSubgraphInduce d (shift g ω) (A : Set (Site d)) →g
        openSubgraphInduce d ω ((A.image (· + c) : Finset (Site d)) : Set (Site d)) :=
      { toFun := fun u => ⟨u.1 + c, Finset.mem_coe.mpr ((hadd_mem u.1).mpr (Finset.mem_coe.mp u.2))⟩
        map_rel' := fun {u v} huv => by
          rw [openSubgraphInduce_adj] at huv ⊢
          exact (hshift_adj u.1 v.1).mp huv }
    exact ⟨p.map f⟩
  · rintro ⟨hx, hy, ⟨p⟩⟩
    have hxA : x ∈ A := (hadd_mem x).mp (Finset.mem_coe.mp hx)
    have hyA : y ∈ A := (hadd_mem y).mp (Finset.mem_coe.mp hy)
    refine ⟨Finset.mem_coe.mpr hxA, Finset.mem_coe.mpr hyA, ?_⟩
    let f : openSubgraphInduce d ω ((A.image (· + c) : Finset (Site d)) : Set (Site d)) →g
        openSubgraphInduce d (shift g ω) (A : Set (Site d)) :=
      { toFun := fun u => ⟨u.1 - c, Finset.mem_coe.mpr (by
          have hu := Finset.mem_coe.mp u.2
          rw [← hadd_mem (u.1 - c), sub_add_cancel]
          exact hu)⟩
        map_rel' := fun {u v} huv => by
          rw [openSubgraphInduce_adj] at huv ⊢
          exact (hshift_adj (u.1 - c) (v.1 - c)).mpr (by
            simpa only [sub_add_cancel] using huv) }
    have hpath := p.map f
    have hx' : f ⟨x + c, hx⟩ = ⟨x, Finset.mem_coe.mpr hxA⟩ := by ext; simp [f]
    have hy' : f ⟨y + c, hy⟩ = ⟨y, Finset.mem_coe.mpr hyA⟩ := by ext; simp [f]
    rw [hx', hy'] at hpath
    exact ⟨hpath⟩


/-- `{o ↔ x inside S}` is measurable for finite `S` (a cylinder event). -/
theorem anT_measurableSet_withinConn (S : Finset (Site d)) (o x : Site d) :
    MeasurableSet (withinConnEvent d (S : Set (Site d)) o x) := by
  rw [eq_cylinder_restrict_image _ _ (withinConn_dependsOn S o x)]
  exact MeasurableSet.cylinder _ (Set.toFinite _).measurableSet

/-- **Translation invariance of box connections.** -/
theorem anT_withinConn_shift_prob (p : ℝ≥0) (hp : p ≤ 1) (c : Site d) (A : Finset (Site d))
    (x y : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d ((A.image (· + c) : Finset (Site d)) : Set (Site d)) (x + c) (y + c)) =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (A : Set (Site d)) x y) := by
  set g : Multiplicative (Site d) := Multiplicative.ofAdd (-c)
  have hpres : MeasurePreserving (ConfigSpace.shift g)
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp)
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp) :=
    bernoulli_translationInvariant (G := Multiplicative (Site d)) p hp g
  have hset2 : withinConnEvent d ((A.image (· + c) : Finset (Site d)) : Set (Site d))
      (x + c) (y + c) = ConfigSpace.shift g ⁻¹' withinConnEvent d (A : Set (Site d)) x y := by
    ext ω; exact (anT_withinConn_add_shift c A ω x y).symm
  rw [hset2, hpres.measureReal_preimage (anT_measurableSet_withinConn A x y).nullMeasurableSet]

/-- `Λ_k + v ⊆ Λ_n` for `v ∈ Λ_{n-k}`. -/
theorem anT_add_mem_box {k n : ℕ} {z v : Site d} (hz : z ∈ box d k) (hv : v ∈ box d (n - k))
    (hkn : k ≤ n) : z + v ∈ box d n := by
  intro i
  have h1 : (z i).natAbs ≤ k := hz i
  have h2 : (v i).natAbs ≤ n - k := hv i
  have h3 : ((z + v) i).natAbs ≤ (z i).natAbs + (v i).natAbs := by
    rw [Pi.add_apply]; exact Int.natAbs_add_le _ _
  omega

/-- **Shifted boxes.** For `v ∈ Λ_{n-k}`, the box susceptibility `χ_k(t)` is at most the
susceptibility of `v` inside `Λ_n`. -/
theorem anT_chiBox_le_shift {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) {k n : ℕ} (hkn : k ≤ n)
    {v : Site d} (hv : v ∈ box d (n - k)) :
    tbr_chiBox d k t ≤ ∑ x ∈ boxFinset d n,
      (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (withinConnEvent d (boxFinset d n : Set (Site d)) v x) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  have himg : ((boxFinset d k).image (· + v) : Set (Site d)) ⊆ (boxFinset d n : Set (Site d)) := by
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact Finset.mem_coe.mpr (mem_boxFinset.mpr
      (anT_add_mem_box (mem_boxFinset.mp hz) hv hkn))
  have hinj : Set.InjOn (· + v) (boxFinset d k : Set (Site d)) := fun a _ b _ h =>
    add_right_cancel h
  have hov : origin d + v = v := by funext i; simp [origin]
  rw [tbr_chiBox_eq ht0 ht' k]
  calc ∑ x ∈ boxFinset d k, μ.real (withinConnEvent d (boxFinset d k : Set (Site d)) (origin d) x)
      = ∑ x ∈ boxFinset d k, μ.real (withinConnEvent d
          (((boxFinset d k).image (· + v) : Finset (Site d)) : Set (Site d)) v (x + v)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← anT_withinConn_shift_prob t.toNNReal ht' v (boxFinset d k) (origin d) x, hov]
    _ ≤ ∑ x ∈ boxFinset d k, μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) v (x + v)) :=
        Finset.sum_le_sum fun x _ => measureReal_mono (tbr_withinConnEvent_mono himg _ _)
    _ = ∑ y ∈ (boxFinset d k).image (· + v),
          μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) v y) :=
        (Finset.sum_image (f := fun y =>
          μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) v y))
          fun a ha b hb h => hinj ha hb h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by exact_mod_cast himg hy)
          fun _ _ _ => measureReal_nonneg

/-- The `2d` lattice neighbours `u ± e_i` of `u` are distinct. -/
theorem anT_coordShift_injective (u : Site d) :
    Function.Injective fun t : Fin d × Bool => coordShift u t.1 (stepSign t.2) := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  have hi := congrFun h i
  simp only [coordShift] at hi h
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self, add_right_inj] at hi
    cases b <;> cases b' <;> simp_all [stepSign]
  · rw [Function.update_self, Function.update_of_ne hij] at hi
    cases b <;> simp [stepSign] at hi

/-- A neighbour of a site of `Λ_m` lies in `Λ_{m+1}`. -/
theorem anT_coordShift_mem_box {m : ℕ} {u : Site d} (hu : u ∈ box d m) (i : Fin d) (b : Bool) :
    coordShift u i (stepSign b) ∈ box d (m + 1) := by
  intro j
  by_cases hij : j = i
  · subst hij
    have := hu j
    simp only [coordShift, Function.update_self, stepSign]
    cases b <;> simp <;> omega
  · simp only [coordShift, Function.update_of_ne hij]
    exact (hu j).trans (Nat.le_succ m)

open scoped Classical in
/-- **Main term of the box inequality.** For `k + 1 ≤ n`,
`2d χ_k χ_{n-k-1} ≤ ∑_{(u, v) ∈ Λ_n², u ~ v} ℙ(0 ↔ u in Λ_n) ∑_{x ∈ Λ_n} ℙ(v ↔ x in Λ_n)`. -/
theorem anT_mainTerm_ge {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) {k n : ℕ}
    (hkn : k + 1 ≤ n) :
    2 * d * tbr_chiBox d k t * tbr_chiBox d (n - k - 1) t ≤
      ∑ q ∈ (boxFinset d n ×ˢ boxFinset d n).filter
          (fun q => (hypercubicLattice d).Adj q.1 q.2),
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
            (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) q.1) *
          ∑ x ∈ boxFinset d n, (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
            (withinConnEvent d (boxFinset d n : Set (Site d)) q.2 x) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set S := boxFinset d n
  set T := boxFinset d (n - k - 1)
  set τS : Site d → Site d → ℝ := fun a b => μ.real (withinConnEvent d (S : Set (Site d)) a b)
  set χS : Site d → ℝ := fun v => ∑ x ∈ S, τS v x
  set φ : Site d × (Fin d × Bool) → Site d × Site d :=
    fun ut => (ut.1, coordShift ut.1 ut.2.1 (stepSign ut.2.2))
  have hτ0 : ∀ a b, 0 ≤ τS a b := fun _ _ => measureReal_nonneg
  have hTn : ∀ u ∈ T, u ∈ box d (n - k - 1) := fun u hu => mem_boxFinset.mp hu
  have hmaps : ∀ ut ∈ T ×ˢ (Finset.univ : Finset (Fin d × Bool)),
      φ ut ∈ (S ×ˢ S).filter (fun q => (hypercubicLattice d).Adj q.1 q.2) := by
    rintro ⟨u, i, b⟩ hut
    have hu := hTn u (Finset.mem_product.mp hut).1
    have hv : coordShift u i (stepSign b) ∈ box d (n - k) := by
      have := anT_coordShift_mem_box hu i b
      rwa [show n - k - 1 + 1 = n - k by omega] at this
    simp only [φ, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨mem_boxFinset.mpr fun j => (hu j).trans (by omega),
      mem_boxFinset.mpr fun j => (hv j).trans (by omega)⟩, adj_coordShift u i b⟩
  have hinj : ∀ a ∈ T ×ˢ (Finset.univ : Finset (Fin d × Bool)),
      ∀ b ∈ T ×ˢ (Finset.univ : Finset (Fin d × Bool)), φ a = φ b → a = b := by
    rintro ⟨u, t⟩ _ ⟨u', t'⟩ _ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have := anT_coordShift_injective u (a₁ := t) (a₂ := t') h2
    rw [this]
  have hk : ∀ ut ∈ T ×ˢ (Finset.univ : Finset (Fin d × Bool)),
      τS (origin d) ut.1 * tbr_chiBox d k t ≤ τS (origin d) (φ ut).1 * χS (φ ut).2 := by
    rintro ⟨u, i, b⟩ hut
    have hu := hTn u (Finset.mem_product.mp hut).1
    have hv : coordShift u i (stepSign b) ∈ box d (n - k) := by
      have := anT_coordShift_mem_box hu i b
      rwa [show n - k - 1 + 1 = n - k by omega] at this
    exact mul_le_mul_of_nonneg_left (anT_chiBox_le_shift ht0 ht' (by omega) hv) (hτ0 _ _)
  have hTS : (T : Set (Site d)) ⊆ (S : Set (Site d)) := fun u hu =>
    Finset.mem_coe.mpr (mem_boxFinset.mpr fun j => (hTn u hu j).trans (by omega))
  have hχT : tbr_chiBox d (n - k - 1) t ≤ ∑ u ∈ T, τS (origin d) u := by
    rw [tbr_chiBox_eq ht0 ht' (n - k - 1)]
    exact Finset.sum_le_sum fun u _ => measureReal_mono (tbr_withinConnEvent_mono hTS _ _)
  have hk0 : 0 ≤ tbr_chiBox d k t :=
    anT_chiBox_nonneg k ht0 (by rwa [Real.toNNReal_le_one] at ht')
  calc 2 * d * tbr_chiBox d k t * tbr_chiBox d (n - k - 1) t
      ≤ 2 * d * tbr_chiBox d k t * ∑ u ∈ T, τS (origin d) u :=
        mul_le_mul_of_nonneg_left hχT (by positivity)
    _ = ∑ ut ∈ T ×ˢ (Finset.univ : Finset (Fin d × Bool)),
          τS (origin d) ut.1 * tbr_chiBox d k t := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ∑ ut ∈ T ×ˢ (Finset.univ : Finset (Fin d × Bool)), τS (origin d) (φ ut).1 * χS (φ ut).2 :=
        Finset.sum_le_sum hk
    _ = ∑ q ∈ (T ×ˢ (Finset.univ : Finset (Fin d × Bool))).image φ, τS (origin d) q.1 * χS q.2 :=
        by rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq => by
            obtain ⟨ut, hut, rfl⟩ := Finset.mem_image.mp hq
            exact hmaps ut hut)
          fun q _ _ => mul_nonneg (hτ0 _ _) (Finset.sum_nonneg fun _ _ => hτ0 _ _)

/-- The BK-reversal weight of the oriented edge `(u, v)` for the target `x` in `Λ_n`:
`ℙ(0 ↔ u) ℙ(v ↔ x) - ∑_{y ∈ Λ_n} ℙ(0 ↔ u, 0 ↔ y) τ(v, y) τ(y, x)`, box connections inside `Λ_n`. -/
noncomputable def anT_edgeWeight (d n : ℕ) (t : ℝ) (ht' : t.toNNReal ≤ 1) (u v x : Site d) : ℝ :=
  (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
      (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) u) *
    (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
      (withinConnEvent d (boxFinset d n : Set (Site d)) v x) -
  ∑ y ∈ boxFinset d n, (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
      (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) u ∩
        withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) y) *
    tri_conn d t v y * tri_conn d t y x

/-- **Per-edge pivotal lower bound** (named, **not proved here**): in `Λ_n`, the edge `{u, v}` is
pivotal for `{0 ↔ x}` with probability at least `anT_edgeWeight` of `(u, v)` plus that of
`(v, u)`. Proof sketch (Aizenman–Newman 1984, Section 6): the oriented edge `(u, v)` is closed and
pivotal when `C(0) = A ∋ u`, `v ∉ A` and `v ↔ x` in `Λ_n \ A`; the two orientations are
disjoint. Conditioning on `C(0) = A` (the off-`A` connection is independent of it) and the BK
reversal `ℙ(v ↔ x off A) ≥ ℙ(v ↔ x) - ∑_{y ∈ A} τ(v, y) τ(y, x)` give the weight; the bracket is
`≤ 0` when `v ∈ A`, so summing over `A ∋ u` gives the stated form. -/
def anT_PivotalLowerBound (d : ℕ) : Prop :=
  ∀ (t : ℝ) (ht' : t.toNNReal ≤ 1) (n : ℕ) (u v x : Site d),
    (hypercubicLattice d).Adj u v → u ∈ boxFinset d n → v ∈ boxFinset d n →
      x ∈ boxFinset d n →
      anT_edgeWeight d n t ht' u v x + anT_edgeWeight d n t ht' v u x ≤
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          {ω | IsPivotal s(u, v) (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x) ω}

open scoped Classical in
/-- Summing a per-edge bound over the edges of `S`: one term per oriented edge. -/
theorem anT_sum_pivotal_ge (S : Finset (Site d)) (P : Sym2 (Site d) → ℝ) (g : Site d → Site d → ℝ)
    (hP0 : ∀ e, 0 ≤ P e)
    (hP : ∀ u v, (hypercubicLattice d).Adj u v → u ∈ S → v ∈ S → g u v + g v u ≤ P s(u, v)) :
    ∑ q ∈ (S ×ˢ S).filter (fun q => (hypercubicLattice d).Adj q.1 q.2), g q.1 q.2 ≤
      ∑ e ∈ edgesWithinFinset S, P e := by
  have hmaps : ∀ q ∈ (S ×ˢ S).filter (fun q => (hypercubicLattice d).Adj q.1 q.2),
      (fun q : Site d × Site d => s(q.1, q.2)) q ∈ edgesWithinFinset S := fun q hq =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.mp hq).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_edgesWithinFinset.mp he
  by_cases hab : (hypercubicLattice d).Adj a b
  · have hne : (a, b) ≠ (b, a) := fun h' => hab.ne (Prod.ext_iff.mp h').1
    have hfib : ((S ×ˢ S).filter (fun q => (hypercubicLattice d).Adj q.1 q.2)).filter
        (fun q => s(q.1, q.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; rcases h with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair hne]
    exact hP a b hab ha hb
  · have hfib : ((S ×ˢ S).filter (fun q => (hypercubicLattice d).Adj q.1 q.2)).filter
        (fun q => s(q.1, q.2) = s(a, b)) = ∅ := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and,
        Sym2.eq_iff]
      rintro ⟨_, huv⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hab huv
      · exact hab huv.symm
    rw [hfib, Finset.sum_empty]
    exact hP0 _

/-- `τ` is symmetric. -/
theorem anT_conn_comm (p : ℝ) (x y : Site d) : tri_conn d p x y = tri_conn d p y x := by
  unfold tri_conn
  split_ifs
  · congr 1; ext ω; exact connected_comm
  · rfl

/-- `τ(0, -x) = τ(0, x)`. -/
theorem anT_conn_neg (p : ℝ) (x : Site d) :
    tri_conn d p (origin d) (-x) = tri_conn d p (origin d) x := by
  have h := tbr_conn_sub p (origin d) x
  have h0 : origin d - x = -x := by funext i; simp [origin]
  rw [h0] at h
  rw [← h, anT_conn_comm]

/-- `u ± e_i = u + (0 ± e_i)`. -/
theorem anT_coordShift_eq_add (u : Site d) (i : Fin d) (δ : ℤ) :
    coordShift u i δ = u + coordShift (origin d) i δ := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [coordShift, origin]
  · simp [coordShift, origin, Function.update_of_ne hj]

/-- Translating the vertex `z` of the displaced triangle to the origin. -/
theorem anT_tsum_shift_triangle (p : ℝ) (z e : Site d) :
    ∑' u : Site d, ∑' y : Site d, ENNReal.ofReal (tri_conn d p z u) *
        ENNReal.ofReal (tri_conn d p z y) * ENNReal.ofReal (tri_conn d p (u + e) y) =
      ∑' a : Site d, ∑' b : Site d, ENNReal.ofReal (tri_conn d p (origin d) a) *
        ENNReal.ofReal (tri_conn d p a b) * ENNReal.ofReal (tri_conn d p b e) := by
  set f : Site d → ℝ≥0∞ := fun x => ENNReal.ofReal (tri_conn d p (origin d) x) with hf
  have hneg : ∀ x, f (-x) = f x := fun x => by simp only [hf, anT_conn_neg]
  have hτ : ∀ a b, ENNReal.ofReal (tri_conn d p a b) = f (b - a) := fun a b => by
    simp only [hf, tbr_conn_sub p b a]
  simp only [hτ]
  -- reindex `u = z + a`, `y = z + b`
  rw [← (Equiv.addLeft z).tsum_eq]
  simp only [Equiv.coe_addLeft]
  conv_lhs => arg 1; ext a; rw [← (Equiv.addLeft z).tsum_eq]
  simp only [Equiv.coe_addLeft]
  have e1 : ∀ a b : Site d, z + b - (z + a + e) = b - a - e := fun a b => by abel
  simp only [add_sub_cancel_left, e1]
  -- swap and reindex the inner sum by `c - e`
  rw [tsum_comm]
  refine tsum_congr fun a' => ?_
  rw [← (Equiv.subRight e).tsum_eq]
  simp only [Equiv.subRight_apply]
  refine tsum_congr fun c => ?_
  have e2 : a' - (c - e) - e = -(c - a') := by abel
  have e3 : c - e = -(e - c) := by abel
  have e4 : a' - origin d = a' := by funext i; simp [origin]
  rw [e2, hneg, e3, hneg, e4]
  ring

/-- **Tree-graph bound** (named, **not proved here**):
`ℙ(0 ↔ u, 0 ↔ y) ≤ ∑_z τ(0, z) τ(z, u) τ(z, y)` (Aizenman–Newman 1984, by BK applied to three
disjoint open paths from a branch point `z`). -/
def anT_TreeGraphBound (d : ℕ) : Prop :=
  ∀ (t : ℝ) (ht' : t.toNNReal ≤ 1) (u y : Site d),
    ENNReal.ofReal ((bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        ({ω | Connected d ω (origin d) u} ∩ {ω | Connected d ω (origin d) y})) ≤
      ∑' z : Site d, ENNReal.ofReal (tri_conn d t (origin d) z) *
        ENNReal.ofReal (tri_conn d t z u) * ENNReal.ofReal (tri_conn d t z y)

/-- One displaced direction of the error term: finite sums over `Λ_n` are at most `χ ∇(e)`. -/
theorem anT_errorDir_le (hd : 0 < d) {t : ℝ} (ht0 : 0 ≤ t) (htc : t < pc d) (e : Site d)
    (S : Finset (Site d)) :
    ∑ u ∈ S, ∑ y ∈ S, (∑' z : Site d, ENNReal.ofReal (tri_conn d t (origin d) z) *
        ENNReal.ofReal (tri_conn d t z u) * ENNReal.ofReal (tri_conn d t z y)) *
        ENNReal.ofReal (tri_conn d t (u + e) y) ≤
      ENNReal.ofReal (tri_chi d t) * ∑' a : Site d, ∑' b : Site d,
        ENNReal.ofReal (tri_conn d t (origin d) a) * ENNReal.ofReal (tri_conn d t a b) *
          ENNReal.ofReal (tri_conn d t b e) := by
  set T : Site d → Site d → ℝ≥0∞ := fun a b => ENNReal.ofReal (tri_conn d t a b) with hT
  have hχ : ENNReal.ofReal (tri_chi d t) = ∑' z, T (origin d) z := by
    rw [tri_chi, ENNReal.ofReal_tsum_of_nonneg (fun z => tri_conn_nonneg d t _ z)
      (tri_summable_conn hd ht0 htc)]
  calc ∑ u ∈ S, ∑ y ∈ S, (∑' z, T (origin d) z * T z u * T z y) * T (u + e) y
      ≤ ∑' u, ∑' y, ∑' z, T (origin d) z * T z u * T z y * T (u + e) y := by
        refine (Finset.sum_le_sum fun u _ => ?_).trans (sum_le_tsum _)
        refine (Finset.sum_le_sum fun y _ => ?_).trans (sum_le_tsum _)
        rw [ENNReal.tsum_mul_right]
    _ = ∑' z, T (origin d) z * ∑' u, ∑' y, T z u * T z y * T (u + e) y := by
        rw [tsum_congr fun u => tsum_comm, tsum_comm]
        refine tsum_congr fun z => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun u => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        ring
    _ = ∑' z, T (origin d) z * ∑' a, ∑' b, T (origin d) a * T a b * T b e :=
        tsum_congr fun z => by rw [anT_tsum_shift_triangle]
    _ = _ := by rw [ENNReal.tsum_mul_right, hχ]

open scoped Classical in
/-- **Error term of the box inequality.** Given the tree-graph bound and `W(t) ≤ w`, the BK
reversal error summed over targets, oriented edges and branch sites is at most `w χ(t)²`. -/
theorem anT_errorTerm_le (hd : 0 < d) (hT : anT_TreeGraphBound d) {t : ℝ} (ht0 : 0 ≤ t)
    (htc : t < pc d) (ht' : t.toNNReal ≤ 1) {w : ℝ} (hw0 : 0 ≤ w)
    (hW : anT_nbrTriangle d t ≤ ENNReal.ofReal w) (n : ℕ) :
    ∑ q ∈ (boxFinset d n ×ˢ boxFinset d n).filter (fun q => (hypercubicLattice d).Adj q.1 q.2),
      ∑ y ∈ boxFinset d n, (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) q.1 ∩
            withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) y) *
        tri_conn d t q.2 y * ∑ x ∈ boxFinset d n, tri_conn d t y x ≤ w * tri_chi d t ^ 2 := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set S := boxFinset d n
  set Q := (S ×ˢ S).filter (fun q => (hypercubicLattice d).Adj q.1 q.2)
  set m : Site d → Site d → ℝ := fun a b => μ.real
    (withinConnEvent d (S : Set (Site d)) (origin d) a ∩
      withinConnEvent d (S : Set (Site d)) (origin d) b)
  set T : Site d → Site d → ℝ≥0∞ := fun a b => ENNReal.ofReal (tri_conn d t a b)
  set G : Site d → Site d → ℝ≥0∞ := fun u y =>
    ∑' z, T (origin d) z * T z u * T z y
  set φ : Site d × (Fin d × Bool) → Site d × Site d :=
    fun ut => (ut.1, coordShift ut.1 ut.2.1 (stepSign ut.2.2))
  have hm0 : ∀ a b, 0 ≤ m a b := fun _ _ => measureReal_nonneg
  have hτ0 : ∀ a b, 0 ≤ tri_conn d t a b := fun a b => tri_conn_nonneg d t a b
  have hχ0 : 0 ≤ tri_chi d t := (tri_chi_pos hd ht0 htc).le
  have hmG : ∀ u y, ENNReal.ofReal (m u y) ≤ G u y := by
    intro u y
    refine le_trans (ENNReal.ofReal_le_ofReal (measureReal_mono ?_)) (hT t ht' u y)
    rintro ω ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
    exact ⟨h1.connected, h2.connected⟩
  have hinj : ∀ a ∈ S ×ˢ (Finset.univ : Finset (Fin d × Bool)),
      ∀ b ∈ S ×ˢ (Finset.univ : Finset (Fin d × Bool)), φ a = φ b → a = b := by
    rintro ⟨u, t⟩ _ ⟨u', t'⟩ _ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [anT_coordShift_injective u h2]
  have hQ : Q ⊆ (S ×ˢ (Finset.univ : Finset (Fin d × Bool))).image φ := by
    rintro ⟨u, v⟩ hq
    obtain ⟨⟨hu, _⟩, huv⟩ := by simpa [Q] using hq
    obtain ⟨i, b, rfl⟩ := adj_exists_dir huv
    exact Finset.mem_image.mpr ⟨(u, i, b), Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩
  have key : ENNReal.ofReal (∑ q ∈ Q, ∑ y ∈ S, m q.1 y * tri_conn d t q.2 y) ≤
      ENNReal.ofReal (w * tri_chi d t) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hm0 _ _) (hτ0 _ _)]
    calc ∑ q ∈ Q, ENNReal.ofReal (∑ y ∈ S, m q.1 y * tri_conn d t q.2 y)
        = ∑ q ∈ Q, ∑ y ∈ S, ENNReal.ofReal (m q.1 y) * T q.2 y := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hm0 _ _) (hτ0 _ _)]
          exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (hm0 _ _)
      _ ≤ ∑ q ∈ Q, ∑ y ∈ S, G q.1 y * T q.2 y :=
          Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun y _ => mul_le_mul' (hmG _ _) le_rfl
      _ ≤ ∑ q ∈ (S ×ˢ (Finset.univ : Finset (Fin d × Bool))).image φ,
            ∑ y ∈ S, G q.1 y * T q.2 y := Finset.sum_le_sum_of_subset hQ
      _ = ∑ ut ∈ S ×ˢ (Finset.univ : Finset (Fin d × Bool)),
            ∑ y ∈ S, G ut.1 y * T (ut.1 + coordShift (origin d) ut.2.1 (stepSign ut.2.2)) y := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun ut _ => ?_
          simp only [φ, anT_coordShift_eq_add ut.1]
      _ = ∑ s : Fin d × Bool, ∑ u ∈ S,
            ∑ y ∈ S, G u y * T (u + coordShift (origin d) s.1 (stepSign s.2)) y := by
          rw [Finset.sum_product, Finset.sum_comm]
      _ ≤ ∑ s : Fin d × Bool, ENNReal.ofReal (tri_chi d t) * ∑' a : Site d, ∑' b : Site d,
            T (origin d) a * T a b * T b (coordShift (origin d) s.1 (stepSign s.2)) :=
          Finset.sum_le_sum fun s _ => anT_errorDir_le hd ht0 htc _ S
      _ = ENNReal.ofReal (tri_chi d t) * anT_nbrTriangle d t := by
          rw [← Finset.mul_sum]; rfl
      _ ≤ ENNReal.ofReal (tri_chi d t) * ENNReal.ofReal w := mul_le_mul' le_rfl hW
      _ = ENNReal.ofReal (w * tri_chi d t) := by
          rw [← ENNReal.ofReal_mul hχ0, mul_comm]
  have hE : ∑ q ∈ Q, ∑ y ∈ S, m q.1 y * tri_conn d t q.2 y ≤ w * tri_chi d t :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
  calc ∑ q ∈ Q, ∑ y ∈ S, m q.1 y * tri_conn d t q.2 y * ∑ x ∈ S, tri_conn d t y x
      ≤ ∑ q ∈ Q, ∑ y ∈ S, m q.1 y * tri_conn d t q.2 y * tri_chi d t :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (tbr_sum_conn_le_chi hd ht0 htc S y)
            (mul_nonneg (hm0 _ _) (hτ0 _ _))
    _ = (∑ q ∈ Q, ∑ y ∈ S, m q.1 y * tri_conn d t q.2 y) * tri_chi d t := by
        simp only [Finset.sum_mul]
    _ ≤ (w * tri_chi d t) * tri_chi d t := mul_le_mul_of_nonneg_right hE hχ0
    _ = w * tri_chi d t ^ 2 := by ring

open scoped Classical in
/-- **The box inequality from the per-edge pivotal bound and the tree-graph bound.** -/
theorem anT_boxDerivLowerBound_of (hd : 0 < d) (hP : anT_PivotalLowerBound d)
    (hT : anT_TreeGraphBound d) : anT_BoxDerivLowerBound d := by
  intro t w ht0 htc hw0 hW n k hkn
  have ht1 : t ≤ 1 := htc.le.trans (tri_pc_le_one d)
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set S := boxFinset d n
  set Q := (S ×ˢ S).filter (fun q => (hypercubicLattice d).Adj q.1 q.2)
  set Wc : Site d → Site d → Set (ConfigSpace (Sym2 (Site d))) :=
    fun a b => withinConnEvent d (S : Set (Site d)) a b
  have hpiv : ∀ x, ∑ e : ↥(edgesWithinFinset S), pivotalProb t
      ((edgesWithinFinset S).restrict '' Wc (origin d) x) e =
      ∑ e ∈ edgesWithinFinset S, μ.real {ω | IsPivotal e (Wc (origin d) x) ω} := by
    intro x
    rw [← Finset.sum_coe_sort (edgesWithinFinset S)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := tbr_pivotalProb_eq t.toNNReal ht' (Wc (origin d) x) (edgesWithinFinset S)
      (withinConn_dependsOn S (origin d) x) e.2
    rwa [Real.coe_toNNReal _ ht0] at this
  have hstep : ∀ x ∈ S, ∑ q ∈ Q, anT_edgeWeight d n t ht' q.1 q.2 x ≤
      ∑ e ∈ edgesWithinFinset S, μ.real {ω | IsPivotal e (Wc (origin d) x) ω} :=
    fun x hx => anT_sum_pivotal_ge S _ (fun u v => anT_edgeWeight d n t ht' u v x)
      (fun _ => measureReal_nonneg) fun u v huv hu hv => hP t ht' n u v x huv hu hv hx
  have hsplit : ∑ x ∈ S, ∑ q ∈ Q, anT_edgeWeight d n t ht' q.1 q.2 x =
      ∑ q ∈ Q, μ.real (Wc (origin d) q.1) * ∑ x ∈ S, μ.real (Wc q.2 x) -
      ∑ q ∈ Q, ∑ y ∈ S, μ.real (Wc (origin d) q.1 ∩ Wc (origin d) y) *
        tri_conn d t q.2 y * ∑ x ∈ S, tri_conn d t y x := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [anT_edgeWeight, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have hmain := anT_mainTerm_ge (d := d) ht0 ht' hkn
  have herr := anT_errorTerm_le hd hT ht0 htc ht' hw0 hW n
  unfold anT_chiBoxDeriv
  calc 2 * d * tbr_chiBox d k t * tbr_chiBox d (n - k - 1) t - w * tri_chi d t ^ 2
      ≤ ∑ x ∈ S, ∑ q ∈ Q, anT_edgeWeight d n t ht' q.1 q.2 x := by
        rw [hsplit]; linarith
    _ ≤ ∑ x ∈ S, ∑ e ∈ edgesWithinFinset S, μ.real {ω | IsPivotal e (Wc (origin d) x) ω} :=
        Finset.sum_le_sum hstep
    _ = _ := (Finset.sum_congr rfl fun x _ => hpiv x).symm

/-- **`γ = 1` from the per-edge pivotal and tree-graph bounds.** For `d ≥ 2`, these two named
inputs and `W(p_c) < 2d` give `log χ(p) / log (1 / (p_c - p)) → 1` as `p ↑ p_c`. -/
theorem anT_gamma_eq_one_of_pivotal_treeGraph (hd : 2 ≤ d) (hP : anT_PivotalLowerBound d)
    (hT : anT_TreeGraphBound d) (hW : anT_nbrTriangle d (pc d) < 2 * d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_box hd (anT_boxDerivLowerBound_of (by omega) hP hT) hW

end Percolation

end StatMech
