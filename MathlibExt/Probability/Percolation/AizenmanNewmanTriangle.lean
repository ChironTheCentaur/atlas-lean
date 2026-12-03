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
inputs, the probabilistic core of the Aizenman–Newman argument (Aizenman–Newman 1984, Section 6),
and both inputs are **proved here** too:

* `anT_pivotalLowerBound` (section I): in `Λ_n`, the edge `{u, v}` is pivotal for `{0 ↔ x}` with
  probability at least the BK-reversal weights `anT_edgeWeight` of its two orientations,
  `ℙ(0 ↔ u) ℙ(v ↔ x) - ∑_{y ∈ Λ_n} ℙ(0 ↔ u, 0 ↔ y) τ(v, y) τ(y, x)`, by summing over the
  cluster `C(0) = K`, independence of `{C(0) = K}` and connections in `Λ_n \ K`, and BK;
* `anT_treeGraphBound` (section H): `ℙ(0 ↔ u, 0 ↔ y) ≤ ∑_z τ(0, z) τ(z, u) τ(z, y)`, from a
  branch point of two open paths and the three-event BK inequality.

From them, the main term `2d χ_k χ_{n-k-1}` comes from translating `Λ_k` inside `Λ_n`, and the
error term `W χ²` from translation invariance and the symmetry of `τ`. The end results
(section J) need only `W(p_c) < 2d`:

* `anT_aizenmanNewmanTheorem`: `tri_AizenmanNewmanTheorem d` from `W(p_c) < 2d`;
* `anT_gamma_eq_one`: `γ = 1` for `d ≥ 2` from `W(p_c) < 2d`, with no other hypothesis.

Along the way:

* `anT_le_inv_sub_inv_of_increment`: a Dini-derivative comparison turning the one-step lower
  bound into the integrated form `(κ - w)(q - p) ≤ 1/f(p) - 1/f(q)` (the one-step bound loses a
  factor `f(p)/f(q)` that continuity removes);
* `anT_incrementLowerBound_of_box`: the one-step lower bound from the box inequality;
* `anT_boxDerivLowerBound_of`: the box inequality from the two inputs;
* `anT_continuousOn_chi`: `χ` is continuous on `[p, q] ⊆ [0, p_c)`, from the proved Russo–BK
  increment bound;
* `anT_nbrTriangle_mono`: `W` is nondecreasing in `p`;
* `anT_aizenmanNewmanBound_of_small`: if `W(p_c) < 2d` then `tri_AizenmanNewmanBound d c 0`
  with `c = 2d - W(p_c) > 0`, on all of `[0, p_c)`;
* `anT_gamma_eq_one_of_small`: `γ = 1` for `d ≥ 2` from the increment bound and `W(p_c) < 2d`.

### Scope: the truncation (section K)

`W(p_c) < 2d` says the average over the `2d` neighbours `e` of the displaced triangle
`∇_{p_c}(e)` is `< 1`. In high dimension the lace expansion gives `∇_{p_c}(e) = O(1/d)` for
`e ≠ 0` (Hara–Slade 1990), so `W(p_c) = O(1)`, far below `2d`. Section K removes the
neighbour: replacing the pivotal edge `(u, u ± e_i)` by a straight bridge from `u` to the far
site `u + L e_i`, and paying for the bridge by finite energy (`t^L / L`, which multiplies the
main and the error term alike), gives

* `anT_aizenmanNewmanTheorem_of_far`: `tri_AizenmanNewmanTheorem d` from `∇_{p_c}(L e_i) < 1`
  for **one** `L ≥ 1` (`anT_FarOpenTriangleSmall`), with `p₀ = p_c / 2` and
  `c = (p₀^L / L)(1 - ∇_{p_c}(L e_i))`;
* `anT_gamma_eq_one_of_far`: `γ = 1` for `d ≥ 2` from the same hypothesis alone.

The remaining step from the bare triangle condition `∇(p_c) < ∞` is the open triangle condition
(only one far site with `∇ < 1` is needed), stated as `anT_FarOpenTriangle` and **proved** in
section L for `d ≥ 1` (`anT_farOpenTriangle`) by a real-space argument: `τ` is a positive definite
kernel (`anT_conn_posDef`: a sum over open clusters of squares), so Cauchy–Schwarz holds for
`⟨f, τ g⟩`; the parts of `∇(c)` with a vertex outside a large finite set are at most
`√(tail of ∇(0) · ∇(0))`, and the rest is a finite sum of `τ(a, b)` with `b - c` in that set,
which tends to `0` since `∑ τ(0, x)² ≤ ∇(0) < ∞`. Hence `anT_aizenmanNewmanTheorem_uncond` and
`anT_gamma_eq_one_of_triangleCondition`: the Aizenman–Newman theorem and `γ = 1` (`d ≥ 2`) from
the triangle condition alone.

## ii. Key results

- `anT_le_inv_sub_inv_of_increment` : one-step lower bound to integrated `1/f` form
- `anT_continuousOn_chi` : continuity of `χ` below `p_c`
- `anT_nbrTriangle`, `anT_nbrTriangle_mono` : the neighbour triangle and its monotonicity
- `anT_IncrementLowerBound` : the one-step lower bound
- `anT_chiBox_monotoneOn`, `anT_chiBox_mono` : `χ_n` is monotone in `t` and in `n`
- `anT_BoxDerivLowerBound` : the box inequality
- `anT_incrementLowerBound_of_box` : the one-step lower bound from the box inequality
- `anT_PivotalLowerBound`, `anT_TreeGraphBound` : the two inputs, as propositions
- `anT_treeGraphBound`, `anT_pivotalLowerBound` : the two inputs, proved
- `anT_mainTerm_ge`, `anT_errorTerm_le` : main and error terms of the box inequality
- `anT_boxDerivLowerBound_of` : the box inequality from the two inputs
- `anT_gamma_eq_one_of_pivotal_treeGraph` : `γ = 1` from the two inputs and `W(p_c) < 2d`
- `anT_aizenmanNewmanTheorem`, `anT_gamma_eq_one` : the end results, from `W(p_c) < 2d` alone
- `anT_aizenmanNewmanBound_of_small` : the Aizenman–Newman bound with `c = 2d - w`
- `anT_chi_le_of_small` : `χ(p) ≤ ((2d - w)(p_c - p))⁻¹`
- `anT_gamma_eq_one_of_small`, `anT_gamma_eq_one_of_box` : `γ = 1` when `W(p_c) < 2d`

- `anT_forceOpen_finiteEnergy` : `t^|G| ℙ(force_G ω ∈ A) ≤ ℙ(A)`
- `anT_offCluster_exists_pivotal`, `anT_bridge_sum_le` : a far bridge carries a pivotal edge
- `anT_openTriangle`, `anT_truncBoxDeriv` : the open triangle and the truncated box inequality
- `anT_truncIncrement` : the truncated one-step lower bound
- `anT_aizenmanNewmanTheorem_of_far`, `anT_gamma_eq_one_of_far` : from `∇_{p_c}(L e_i) < 1`
- `anT_FarOpenTriangle` : the open triangle condition, as a proposition
- `anT_aizenmanNewmanTheorem_of_farOpenTriangle`, `anT_gamma_eq_one_of_triangle` : the end
  results from the triangle condition and `anT_FarOpenTriangle`
- `anT_conn_posDef`, `anT_tsum_cauchySchwarz` : `τ` is positive definite; Cauchy–Schwarz
- `anT_openTriangle_far_lt_one`, `anT_farOpenTriangle` : the open triangle condition, proved
- `anT_aizenmanNewmanTheorem_uncond`, `anT_gamma_eq_one_of_triangleCondition` : the end results
  from the triangle condition alone

## iii. References

- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation models*,
  J. Stat. Phys. 36 (1984) 107–143
- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536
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

/-- **One-step Aizenman–Newman lower bound** (proved as `anT_incrementLowerBound`): for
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

/-- **The Aizenman–Newman box inequality** (proved as `anT_boxDerivLowerBound`): for `0 ≤ t < p_c`,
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

/-- **Per-edge pivotal lower bound** (proved as `anT_pivotalLowerBound`): in `Λ_n`, the edge
`{u, v}` is pivotal for `{0 ↔ x}` with probability at least `anT_edgeWeight` of `(u, v)` plus
that of `(v, u)`. Proof (Aizenman–Newman 1984, Section 6): `{u, v}` is pivotal when
`C(0) = A ∋ u` and `v ↔ x` in `Λ_n \ A`, and the two orientations are disjoint. Given
`C(0) = A`, the connection in `Λ_n \ A` is independent of it, and the BK reversal
`ℙ(v ↔ x in Λ_n \ A) ≥ ℙ(v ↔ x) - ∑_{y ∈ A} τ(v, y) τ(y, x)` gives the weight after summing
over `A ∋ u`. -/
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

/-- **Tree-graph bound** (proved as `anT_treeGraphBound`):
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

/-- **`γ = 1` from the per-edge pivotal and tree-graph bounds.** For `d ≥ 2`, these two
inputs and `W(p_c) < 2d` give `log χ(p) / log (1 / (p_c - p)) → 1` as `p ↑ p_c`. -/
theorem anT_gamma_eq_one_of_pivotal_treeGraph (hd : 2 ≤ d) (hP : anT_PivotalLowerBound d)
    (hT : anT_TreeGraphBound d) (hW : anT_nbrTriangle d (pc d) < 2 * d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_box hd (anT_boxDerivLowerBound_of (by omega) hP hT) hW

/-! ## H. The tree-graph bound -/

open scoped Classical in
/-- **Branch point.** A walk from `y` to a vertex of `p` reaches some `z ∈ p.support` along a walk
using no edge of `p`. -/
theorem anT_exists_branch {V : Type*} {G : SimpleGraph V} {a u : V}
    (p : G.Walk a u) : ∀ {y w : V} (_q : G.Walk y w), w ∈ p.support →
      ∃ z ∈ p.support, ∃ r : G.Walk y z, ∀ e ∈ r.edges, e ∉ p.edges
  | _, _, .nil, hw => ⟨_, hw, .nil, by simp⟩
  | y, w, .cons (v := y') hadj q, hw => by
      by_cases hy : y ∈ p.support
      · exact ⟨y, hy, .nil, by simp⟩
      · obtain ⟨z, hz, r, hr⟩ := anT_exists_branch p q hw
        refine ⟨z, hz, .cons hadj r, ?_⟩
        intro e he
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · intro hmem
          exact hy (p.fst_mem_support_of_mem_edges hmem)
        · exact hr e he

/-- The lattice edges used by a walk of the open subgraph induced on `S`. -/
def anT_walkEdges {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} {a b : S}
    (w : (openSubgraphInduce d ω S).Walk a b) : Set (Sym2 (Site d)) :=
  {e | ∃ f ∈ w.edges, Sym2.map Subtype.val f = e}

/-- An open walk inside `S` witnesses `{a ↔ b inside S}` on its own edges. -/
theorem anT_reachable_of_agreeOn_walk {S : Set (Site d)} {ω ω' : ConfigSpace (Sym2 (Site d))} :
    ∀ {a b : S} (w : (openSubgraphInduce d ω S).Walk a b), agreeOn (anT_walkEdges w) ω ω' →
      (openSubgraphInduce d ω' S).Reachable a b
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | a, _, .cons (v := c) hadj w, hag => by
      have hag' : agreeOn (anT_walkEdges w) ω ω' := fun e ⟨f, hf, hfe⟩ =>
        hag e ⟨f, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hf, hfe⟩
      have hmem : s((a : Site d), (c : Site d)) ∈ anT_walkEdges (.cons hadj w) :=
        ⟨s(a, c), by simp, by simp⟩
      have h1 : (openSubgraphInduce d ω' S).Adj a c := by
        rw [openSubgraphInduce_adj, openSubgraph_adj] at hadj ⊢
        exact ⟨hadj.1, by rw [hag _ hmem]; exact hadj.2⟩
      exact h1.reachable.trans (anT_reachable_of_agreeOn_walk w hag')

/-- An open walk inside `S` makes `{a ↔ b inside S}` occur on its edges. -/
theorem anT_occursOn_walk {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} {a b : S}
    (w : (openSubgraphInduce d ω S).Walk a b) :
    OccursOn (withinConnEvent d S a b) (anT_walkEdges w) ω := fun _ hag =>
  ⟨a.2, b.2, anT_reachable_of_agreeOn_walk w hag⟩

/-- Walks with no common edge have disjoint lattice edge sets. -/
theorem anT_walkEdges_disjoint {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {a b a' b' : S} (w : (openSubgraphInduce d ω S).Walk a b)
    (w' : (openSubgraphInduce d ω S).Walk a' b') (h : ∀ e ∈ w.edges, e ∉ w'.edges) :
    Disjoint (anT_walkEdges w) (anT_walkEdges w') := by
  rw [Set.disjoint_left]
  rintro e ⟨f, hf, rfl⟩ ⟨f', hf', hff⟩
  have : f' = f := Sym2.map.injective Subtype.val_injective hff
  subst this
  exact h f' hf hf'

/-- **Tree-graph inclusion.** If `o ↔ u` and `o ↔ y` inside `S`, some `z ∈ S` has
`{o ↔ z} □ ({z ↔ u} □ {z ↔ y})`, all inside `S`. -/
theorem anT_treeGraph_subset (S : Set (Site d)) (o u y : Site d) :
    withinConnEvent d S o u ∩ withinConnEvent d S o y ⊆
      ⋃ z ∈ S, disjointOccurrence (withinConnEvent d S o z)
        (disjointOccurrence (withinConnEvent d S z u) (withinConnEvent d S z y)) := by
  classical
  rintro ω ⟨⟨ho, hu, ⟨w1⟩⟩, ⟨ho', hy, ⟨w2⟩⟩⟩
  set p := w1.toPath
  obtain ⟨z, hz, r, hr⟩ := anT_exists_branch p.1 w2.reverse p.1.start_mem_support
  set p1 := p.1.takeUntil z hz
  set p2 := p.1.dropUntil z hz
  have hsplit : p.1.edges = p1.edges ++ p2.edges := by
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have hnd := p.2.edges_nodup
  rw [hsplit, List.nodup_append] at hnd
  have h12 : ∀ e ∈ p1.edges, e ∉ p2.edges := fun e he he' => hnd.2.2 e he e he' rfl
  have hr1 : ∀ e ∈ r.reverse.edges, e ∉ p1.edges := fun e he he' => by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact hr e he (by rw [hsplit]; exact List.mem_append_left _ he')
  have hr2 : ∀ e ∈ r.reverse.edges, e ∉ p2.edges := fun e he he' => by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact hr e he (by rw [hsplit]; exact List.mem_append_right _ he')
  refine Set.mem_biUnion z.2 ⟨anT_walkEdges p1, anT_walkEdges p2 ∪ anT_walkEdges r.reverse,
    ?_, anT_occursOn_walk p1, ?_⟩
  · exact Set.disjoint_union_right.mpr ⟨anT_walkEdges_disjoint p1 p2 h12,
      (anT_walkEdges_disjoint r.reverse p1 hr1).symm⟩
  · intro ω' hag
    refine ⟨anT_walkEdges p2, anT_walkEdges r.reverse,
      anT_walkEdges_disjoint p2 r.reverse fun e he he' => hr2 e he' he, ?_, ?_⟩
    · exact fun ω'' h'' => anT_occursOn_walk p2 ω''
        (agreeOn_trans (agreeOn_mono Set.subset_union_left hag) h'')
    · exact fun ω'' h'' => anT_occursOn_walk r.reverse ω''
        (agreeOn_trans (agreeOn_mono Set.subset_union_right hag) h'')

/-- **Tree-graph bound in a finite set**, by the three-event BK inequality. -/
theorem anT_treeGraph_finset (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (o u y : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) o u ∩ withinConnEvent d (S : Set (Site d)) o y) ≤
      ∑ z ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) o z) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) z u) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) z y) := by
  classical
  refine ibk_criterion_of_finite_dependsOn hp S (fun z => withinConnEvent d (S : Set (Site d)) o z)
    (fun z => withinConnEvent d (S : Set (Site d)) z u)
    (fun z => withinConnEvent d (S : Set (Site d)) z y) (edgesWithinFinset S)
    (fun z _ => withinConnEvent_dependsOn S o z) (fun z _ => withinConnEvent_dependsOn S z u)
    (fun z _ => withinConnEvent_dependsOn S z y) (fun z _ => isIncreasing_withinConnEvent _ o z)
    (fun z _ => isIncreasing_withinConnEvent _ z u) (fun z _ => isIncreasing_withinConnEvent _ z y)
    ?_
  refine (anT_treeGraph_subset (S : Set (Site d)) o u y).trans ?_
  intro ω hω
  simp only [Set.mem_iUnion] at hω ⊢
  obtain ⟨z, hz, h⟩ := hω
  exact ⟨z, Finset.mem_coe.mp hz, h⟩

/-- **The tree-graph bound** `ℙ(0 ↔ u, 0 ↔ y) ≤ ∑_z τ(0, z) τ(z, u) τ(z, y)`. -/
theorem anT_treeGraphBound : anT_TreeGraphBound d := by
  intro t ht' u y
  have ht1 : t ≤ 1 := by rwa [Real.toNNReal_le_one] at ht'
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set A : ℕ → Set (ConfigSpace (Sym2 (Site d))) := fun n =>
    withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) u ∩
      withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) y
  have hmono : Monotone A := fun m n hmn => by
    have hbox : (boxFinset d m : Set (Site d)) ⊆ (boxFinset d n : Set (Site d)) := by
      simp only [tbr_coe_boxFinset]; exact fun z hz i => (hz i).trans hmn
    exact Set.inter_subset_inter (tbr_withinConnEvent_mono hbox _ _)
      (tbr_withinConnEvent_mono hbox _ _)
  have hU : (⋃ n, A n) = {ω | Connected d ω (origin d) u} ∩ {ω | Connected d ω (origin d) y} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨n, ⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
      exact ⟨h1.connected, h2.connected⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n1, hn1⟩ := tbr_exists_box h1
      obtain ⟨n2, hn2⟩ := tbr_exists_box h2
      refine ⟨max n1 n2, ?_, ?_⟩
      · have hsub : withinConnEvent d (boxFinset d n1 : Set (Site d)) (origin d) u ⊆
            withinConnEvent d (boxFinset d (max n1 n2) : Set (Site d)) (origin d) u := by
          refine tbr_withinConnEvent_mono ?_ _ _
          simp only [tbr_coe_boxFinset]; exact fun z hz i => (hz i).trans (le_max_left _ _)
        exact hsub (by rwa [tbr_coe_boxFinset])
      · have hsub : withinConnEvent d (boxFinset d n2 : Set (Site d)) (origin d) y ⊆
            withinConnEvent d (boxFinset d (max n1 n2) : Set (Site d)) (origin d) y := by
          refine tbr_withinConnEvent_mono ?_ _ _
          simp only [tbr_coe_boxFinset]; exact fun z hz i => (hz i).trans (le_max_right _ _)
        exact hsub (by rwa [tbr_coe_boxFinset])
  rw [ofReal_measureReal (measure_ne_top _ _), ← hU, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  have hτ : ∀ a b, μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) a b) ≤
      tri_conn d t a b := fun a b => tbr_within_le_conn ht1 ht' _ a b
  calc ENNReal.ofReal (μ.real (A n))
      ≤ ENNReal.ofReal (∑ z ∈ boxFinset d n, tri_conn d t (origin d) z * tri_conn d t z u *
          tri_conn d t z y) := by
        refine ENNReal.ofReal_le_ofReal ((anT_treeGraph_finset _ ht' _ _ u y).trans ?_)
        refine Finset.sum_le_sum fun z _ => ?_
        have h0 : ∀ a b, 0 ≤ μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) a b) :=
          fun _ _ => measureReal_nonneg
        exact mul_le_mul (mul_le_mul (hτ _ _) (hτ _ _) (h0 _ _) (tri_conn_nonneg d t _ _))
          (hτ _ _) (h0 _ _) (mul_nonneg (tri_conn_nonneg d t _ _) (tri_conn_nonneg d t _ _))
    _ = ∑ z ∈ boxFinset d n, ENNReal.ofReal (tri_conn d t (origin d) z) *
          ENNReal.ofReal (tri_conn d t z u) * ENNReal.ofReal (tri_conn d t z y) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (mul_nonneg
          (tri_conn_nonneg d t _ _) (tri_conn_nonneg d t _ _)) (tri_conn_nonneg d t _ _)]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (tri_conn_nonneg d t _ _) (tri_conn_nonneg d t _ _)),
          ENNReal.ofReal_mul (tri_conn_nonneg d t _ _)]
    _ ≤ _ := sum_le_tsum _

/-! ## I. The per-edge pivotal bound -/

/-- An open walk inside `S` whose sites lie in `T` connects its endpoints inside `T`. -/
theorem anT_reachable_restrict {S T : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} :
    ∀ {a b : S} (w : (openSubgraphInduce d ω S).Walk a b) (hs : ∀ z ∈ w.support, (z : Site d) ∈ T),
      (openSubgraphInduce d ω T).Reachable ⟨a, hs a w.start_mem_support⟩
        ⟨b, hs b w.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj w', hs => by
      have hs' : ∀ z ∈ w'.support, (z : Site d) ∈ T := fun z hz =>
        hs z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
      have h1 : (openSubgraphInduce d ω T).Adj ⟨_, hs _ (SimpleGraph.Walk.start_mem_support _)⟩
          ⟨_, hs' _ w'.start_mem_support⟩ := by
        rw [openSubgraphInduce_adj] at hadj ⊢; exact hadj
      exact h1.reachable.trans (anT_reachable_restrict w' hs')

/-- **Avoiding a set or passing through it.** A connection inside `S` either avoids `K` or
passes through some `y ∈ K`, splitting into two edge-disjoint connections. -/
theorem anT_within_subset_avoid (S K : Finset (Site d)) (v x : Site d) :
    withinConnEvent d (S : Set (Site d)) v x ⊆
      withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x ∪
        ⋃ y ∈ K, disjointOccurrence (withinConnEvent d (S : Set (Site d)) v y)
          (withinConnEvent d (S : Set (Site d)) y x) := by
  classical
  rintro ω ⟨hv, hx, ⟨w⟩⟩
  set p := w.toPath
  by_cases h : ∃ y ∈ p.1.support, (y : Site d) ∈ K
  · obtain ⟨y, hy, hyK⟩ := h
    set p1 := p.1.takeUntil y hy
    set p2 := p.1.dropUntil y hy
    have hsplit : p.1.edges = p1.edges ++ p2.edges := by
      rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
    have hnd := p.2.edges_nodup
    rw [hsplit, List.nodup_append] at hnd
    refine Or.inr (Set.mem_biUnion hyK ⟨anT_walkEdges p1, anT_walkEdges p2,
      anT_walkEdges_disjoint p1 p2 fun e he he' => hnd.2.2 e he e he' rfl,
      anT_occursOn_walk p1, anT_occursOn_walk p2⟩)
  · push Not at h
    left
    have hv' : v ∈ ((S \ K : Finset (Site d)) : Set (Site d)) := by
      have := h _ p.1.start_mem_support
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨Finset.mem_coe.mp hv, this⟩
    have hx' : x ∈ ((S \ K : Finset (Site d)) : Set (Site d)) := by
      have := h _ p.1.end_mem_support
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨Finset.mem_coe.mp hx, this⟩
    refine ⟨hv', hx', ?_⟩
    have hs : ∀ z ∈ p.1.support, (z : Site d) ∈ ((S \ K : Finset (Site d)) : Set (Site d)) := by
      intro z hz
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨Finset.mem_coe.mp z.2, h z hz⟩
    exact anT_reachable_restrict p.1 hs

/-- Opening an edge gives a larger configuration. -/
theorem anT_le_setOpen (e : Sym2 (Site d)) (ω : ConfigSpace (Sym2 (Site d))) : ω ≤ setOpen e ω := by
  intro e'
  by_cases h : e' = e
  · subst h; simp
  · rw [setOpen_of_ne h]

/-- Closing an edge gives a smaller configuration. -/
theorem anT_setClosed_le (e : Sym2 (Site d)) (ω : ConfigSpace (Sym2 (Site d))) :
    setClosed e ω ≤ ω := by
  intro e'
  by_cases h : e' = e
  · subst h; simp
  · rw [setClosed_of_ne h]

/-- **BK reversal.** `ℙ(v ↔ x in S) ≤ ℙ(v ↔ x in S \ K) + ∑_{y ∈ K} ℙ(v ↔ y in S) ℙ(y ↔ x in S)`. -/
theorem anT_bk_reversal (p : ℝ≥0) (hp : p ≤ 1) (S K : Finset (Site d)) (v x : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) v x) ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x) +
        ∑ y ∈ K, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d (S : Set (Site d)) v y) *
          (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d (S : Set (Site d)) y x) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set W : Site d → Site d → Set (ConfigSpace (Sym2 (Site d))) :=
    fun a b => withinConnEvent d (S : Set (Site d)) a b
  calc μ.real (W v x)
      ≤ μ.real (withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x ∪
          ⋃ y ∈ K, disjointOccurrence (W v y) (W y x)) :=
        measureReal_mono (anT_within_subset_avoid S K v x)
    _ ≤ μ.real (withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x) +
          μ.real (⋃ y ∈ K, disjointOccurrence (W v y) (W y x)) := measureReal_union_le _ _
    _ ≤ _ := by
        gcongr
        refine (measureReal_biUnion_finset_le K _).trans (Finset.sum_le_sum fun y _ => ?_)
        exact ibk_inequality_of_finite_dependsOn hp (edgesWithinFinset S)
          (withinConnEvent_dependsOn S v y) (withinConnEvent_dependsOn S y x)
          (isIncreasing_withinConnEvent _ v y) (isIncreasing_withinConnEvent _ y x)

/-- `0 ↔ u inside S` means `u` is in the cluster of `0` inside `S`. -/
theorem anT_mem_within_iff_cluster {S : Set (Site d)} {o u : Site d}
    {ω : ConfigSpace (Sym2 (Site d))} :
    ω ∈ withinConnEvent d S o u ↔ u ∈ clusterWithin d ω S o :=
  ⟨fun ⟨ho, hu, h⟩ => ⟨hu, ho, h⟩, fun ⟨hu, ho, h⟩ => ⟨ho, hu, h⟩⟩

/-- `{C_S(0) = K}` is measurable (a cylinder event). -/
theorem anT_measurableSet_clusterEvent {S : Finset (Site d)} (hoS : origin d ∈ (S : Set (Site d)))
    (K : Finset (Site d)) :
    MeasurableSet (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) := by
  rw [eq_cylinder_restrict_image _ _ (clusterEvent_dependsOn (K := K) hoS)]
  exact MeasurableSet.cylinder _ (Set.toFinite _).measurableSet

/-- **Cluster decomposition.** Summing over the possible clusters `K ⊆ S` of the origin. -/
theorem anT_sum_clusterEvent (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d))
    (B : Set (ConfigSpace (Sym2 (Site d))))
    (hB : ∀ K ∈ S.powerset,
      MeasurableSet (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩ B)) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real B =
      ∑ K ∈ S.powerset, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩ B) := by
  classical
  have hcover : B = ⋃ K ∈ S.powerset,
      clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩ B := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right, exists_prop]
    refine ⟨fun hω => ⟨⟨S.filter (· ∈ clusterWithin d ω (S : Set (Site d)) (origin d)),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, hω⟩, fun h => h.2⟩
    change clusterWithin d ω (S : Set (Site d)) (origin d) = _
    ext y
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun hy => ⟨Finset.mem_coe.mp hy.1, hy⟩, fun hy => hy.2⟩
  have hdisj : (S.powerset : Set (Finset (Site d))).PairwiseDisjoint
      (fun K => clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩ B) := by
    intro K _ K' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hK, _⟩ ⟨hK', _⟩
    exact hne (Finset.coe_inj.mp ((hK : clusterWithin d ω _ _ = _).symm.trans hK'))
  conv_lhs => rw [hcover]
  exact measureReal_biUnion_finset hdisj hB

/-- On `{C_S(0) = K}`, `0 ↔ u inside S` iff `u ∈ K`. -/
theorem anT_within_iff_of_cluster {S : Set (Site d)} {K : Finset (Site d)} {u : Site d}
    {ω : ConfigSpace (Sym2 (Site d))} (hω : ω ∈ clusterEvent d S (origin d) (K : Set (Site d))) :
    ω ∈ withinConnEvent d S (origin d) u ↔ u ∈ K := by
  rw [anT_mem_within_iff_cluster, (hω : clusterWithin d ω S (origin d) = K), Finset.mem_coe]

/-- `∑_{K ∋ u, y} ℙ(C(0) = K) = ℙ(0 ↔ u, 0 ↔ y)`, all inside `S`. -/
theorem anT_sum_cluster_pair (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (u y : Site d) :
    ∑ K ∈ S.powerset.filter (fun K => u ∈ K ∧ y ∈ K),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) (origin d) u ∩
          withinConnEvent d (S : Set (Site d)) (origin d) y) := by
  classical
  have hpiece : ∀ K : Finset (Site d),
      clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩
        (withinConnEvent d (S : Set (Site d)) (origin d) u ∩
          withinConnEvent d (S : Set (Site d)) (origin d) y) =
      if u ∈ K ∧ y ∈ K then clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))
      else ∅ := by
    intro K
    ext ω
    split_ifs with h
    · exact ⟨fun h' => h'.1, fun h' => ⟨h', (anT_within_iff_of_cluster h').mpr h.1,
        (anT_within_iff_of_cluster h').mpr h.2⟩⟩
    · simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro h' hu hy
      exact h ⟨(anT_within_iff_of_cluster h').mp hu, (anT_within_iff_of_cluster h').mp hy⟩
  rw [anT_sum_clusterEvent p hp S _ fun K _ => by
    rw [hpiece K]; split_ifs
    · exact anT_measurableSet_clusterEvent hoS K
    · exact MeasurableSet.empty]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [hpiece K]
  split_ifs <;> simp

/-- The event that `u` is in the cluster `C` of the origin inside `S` and `v ↔ x` inside
`S \ C`. -/
def anT_offClusterEvent (S : Finset (Site d)) (u v x : Site d) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | u ∈ clusterWithin d ω (S : Set (Site d)) (origin d) ∧
    ω ∈ withinConnEvent d ((S : Set (Site d)) \ clusterWithin d ω (S : Set (Site d)) (origin d))
      v x}

/-- On `{C_S(0) = K}`, `F_{u,v}` is `{u ∈ K}` and `v ↔ x inside S \ K`. -/
theorem anT_clusterEvent_inter_offCluster (S K : Finset (Site d)) (u v x : Site d) :
    clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩
        anT_offClusterEvent S u v x =
      if u ∈ K then clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩
        withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x else ∅ := by
  ext ω
  simp only [Set.mem_inter_iff, anT_offClusterEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hK, hu, hc⟩
    have hK' : clusterWithin d ω (S : Set (Site d)) (origin d) = K := hK
    rw [hK'] at hu hc
    simp only [Finset.mem_coe.mp hu, ↓reduceIte]
    exact ⟨hK, by rwa [Finset.coe_sdiff]⟩
  · intro h
    split_ifs at h with hu
    · obtain ⟨hK, hc⟩ := h
      have hK' : clusterWithin d ω (S : Set (Site d)) (origin d) = K := hK
      refine ⟨hK, by rw [hK']; exact Finset.mem_coe.mpr hu, ?_⟩
      rw [hK', ← Finset.coe_sdiff]; exact hc
    · exact absurd h (Set.notMem_empty ω)

/-- Edges touching `K` are not edges of `S \ K`. -/
theorem anT_disjoint_incident_sdiff (S K : Finset (Site d)) :
    Disjoint (incidentWithinFinset K S) (edgesWithinFinset (S \ K)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨a, haK, b, _, rfl⟩ := mem_incidentWithinFinset.mp he
  obtain ⟨c, hc, c', hc', hcc⟩ := mem_edgesWithinFinset.mp he'
  rcases Sym2.eq_iff.mp hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (Finset.mem_sdiff.mp hc).2 haK
  · exact (Finset.mem_sdiff.mp hc').2 haK

/-- **Off-cluster lower bound.** For `t ∈ [0, 1]` and `0 ∈ S`,
`ℙ(0 ↔ u) ℙ(v ↔ x) - ∑_{y ∈ S} ℙ(0 ↔ u, 0 ↔ y) τ(v, y) τ(y, x) ≤ ℙ(F_{u,v})`, all connections
inside `S` except `τ`. -/
theorem anT_offCluster_ge {t : ℝ} (ht' : t.toNNReal ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (u v x : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (withinConnEvent d (S : Set (Site d)) (origin d) u) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (withinConnEvent d (S : Set (Site d)) v x) -
      ∑ y ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (withinConnEvent d (S : Set (Site d)) (origin d) u ∩
            withinConnEvent d (S : Set (Site d)) (origin d) y) *
        tri_conn d t v y * tri_conn d t y x ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (anT_offClusterEvent S u v x) := by
  classical
  have ht1 : t ≤ 1 := by rwa [Real.toNNReal_le_one] at ht'
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set E : Finset (Site d) → Set (ConfigSpace (Sym2 (Site d))) := fun K =>
    clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))
  set f : Site d → ℝ := fun y => tri_conn d t v y * tri_conn d t y x
  set P := S.powerset
  have hf0 : ∀ y, 0 ≤ f y := fun y => mul_nonneg (tri_conn_nonneg d t _ _) (tri_conn_nonneg d t _ _)
  have hindep : ∀ K : Finset (Site d), μ.real (E K ∩
      withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x) =
      μ.real (E K) * μ.real (withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x) :=
    fun K => indep_cylinder_inf _ ht' _ _ (incidentWithinFinset K S) (edgesWithinFinset (S \ K))
      (anT_disjoint_incident_sdiff S K) (clusterEvent_dependsOn hoS)
      (withinConn_dependsOn (S \ K) v x)
  have hrev : ∀ K ∈ P, μ.real (withinConnEvent d (S : Set (Site d)) v x) -
      ∑ y ∈ S, (if y ∈ K then f y else 0) ≤
      μ.real (withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x) := by
    intro K hK
    have hKS := Finset.mem_powerset.mp hK
    have h1 := anT_bk_reversal t.toNNReal ht' S K v x
    have h2 : ∑ y ∈ K, μ.real (withinConnEvent d (S : Set (Site d)) v y) *
        μ.real (withinConnEvent d (S : Set (Site d)) y x) ≤
          ∑ y ∈ S, (if y ∈ K then f y else 0) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hKS]
      exact Finset.sum_le_sum fun y _ => mul_le_mul (tbr_within_le_conn ht1 ht' _ _ _)
        (tbr_within_le_conn ht1 ht' _ _ _) measureReal_nonneg (tri_conn_nonneg d t _ _)
    linarith
  have hpair := fun y => anT_sum_cluster_pair t.toNNReal ht' hoS u y
  have hsingle : ∑ K ∈ P.filter (fun K => u ∈ K), μ.real (E K) =
      μ.real (withinConnEvent d (S : Set (Site d)) (origin d) u) := by
    have := hpair u
    simp only [and_self, Set.inter_self] at this
    exact this
  calc _ = ∑ K ∈ P.filter (fun K => u ∈ K), μ.real (E K) *
          (μ.real (withinConnEvent d (S : Set (Site d)) v x) -
            ∑ y ∈ S, (if y ∈ K then f y else 0)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsingle, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hpair y, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun K _ => ?_
        by_cases hu : u ∈ K <;> by_cases hy : y ∈ K <;> simp [hu, hy, f, E, μ, mul_assoc]
    _ ≤ ∑ K ∈ P.filter (fun K => u ∈ K), μ.real (E K) *
          μ.real (withinConnEvent d ((S \ K : Finset (Site d)) : Set (Site d)) v x) :=
        Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left
          (hrev K (Finset.mem_filter.mp hK).1) measureReal_nonneg
    _ = ∑ K ∈ P, μ.real (E K ∩ anT_offClusterEvent S u v x) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [anT_clusterEvent_inter_offCluster]
        split_ifs
        · exact (hindep K).symm
        · simp
    _ = μ.real (anT_offClusterEvent S u v x) := by
        refine (anT_sum_clusterEvent _ ht' S _ fun K _ => ?_).symm
        rw [anT_clusterEvent_inter_offCluster]
        split_ifs
        · exact (anT_measurableSet_clusterEvent hoS K).inter (anT_measurableSet_withinConn _ v x)
        · exact MeasurableSet.empty

/-- `F_{u,v}` is measurable: on each `{C(0) = K}` it is a box connection event. -/
theorem anT_measurableSet_offCluster {S : Finset (Site d)} (hoS : origin d ∈ (S : Set (Site d)))
    (u v x : Site d) : MeasurableSet (anT_offClusterEvent S u v x) := by
  classical
  have hcover : anT_offClusterEvent S u v x = ⋃ K ∈ S.powerset,
      clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩
        anT_offClusterEvent S u v x := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right, exists_prop]
    refine ⟨fun hω => ⟨⟨S.filter (· ∈ clusterWithin d ω (S : Set (Site d)) (origin d)),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, hω⟩, fun h => h.2⟩
    change clusterWithin d ω (S : Set (Site d)) (origin d) = _
    ext y
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun hy => ⟨Finset.mem_coe.mp hy.1, hy⟩, fun hy => hy.2⟩
  rw [hcover]
  refine Finset.measurableSet_biUnion _ fun K _ => ?_
  rw [anT_clusterEvent_inter_offCluster]
  split_ifs
  · exact (anT_measurableSet_clusterEvent hoS K).inter (anT_measurableSet_withinConn _ v x)
  · exact MeasurableSet.empty

/-- On `F_{u,v}` the edge `{u, v}` is pivotal for `{0 ↔ x inside S}`: opening it joins the
cluster of `0` to `x` through `v`, while with it closed `x` stays outside the cluster. -/
theorem anT_offCluster_subset_pivotal {S : Finset (Site d)} {u v x : Site d}
    (huv : (hypercubicLattice d).Adj u v) :
    anT_offClusterEvent S u v x ⊆
      {ω | IsPivotal s(u, v) (withinConnEvent d (S : Set (Site d)) (origin d) x) ω} := by
  rintro ω ⟨⟨huS, hoS, h0u⟩, hv', hx', hvx⟩
  have hvS : v ∈ (S : Set (Site d)) := hv'.1
  have hxS : x ∈ (S : Set (Site d)) := hx'.1
  have hinc := isIncreasing_withinConnEvent (d := d) (S : Set (Site d))
  have hopen : setOpen s(u, v) ω ∈ withinConnEvent d (S : Set (Site d)) (origin d) x := by
    obtain ⟨_, _, h1⟩ := hinc (origin d) u (anT_le_setOpen s(u, v) ω) ⟨hoS, huS, h0u⟩
    have hvx' : ω ∈ withinConnEvent d (S : Set (Site d)) v x :=
      tbr_withinConnEvent_mono Set.sdiff_subset v x ⟨hv', hx', hvx⟩
    obtain ⟨_, _, h2⟩ := hinc v x (anT_le_setOpen s(u, v) ω) hvx'
    have hadj : (openSubgraphInduce d (setOpen s(u, v) ω) (S : Set (Site d))).Adj
        ⟨u, huS⟩ ⟨v, hvS⟩ := by
      rw [openSubgraphInduce_adj, openSubgraph_adj]
      exact ⟨huv, setOpen_self _ _⟩
    exact ⟨hoS, hxS, (h1.trans hadj.reachable).trans h2⟩
  have hclosed : setClosed s(u, v) ω ∉ withinConnEvent d (S : Set (Site d)) (origin d) x := by
    intro hc
    have hω := hinc (origin d) x (anT_setClosed_le s(u, v) ω) hc
    exact hx'.2 (anT_mem_within_iff_cluster.mp hω)
  intro heq
  exact hclosed (heq ▸ hopen)

/-- **The per-edge pivotal lower bound**, proved. -/
theorem anT_pivotalLowerBound : anT_PivotalLowerBound d := by
  intro t ht' n u v x huv hu hv hx
  set S := boxFinset d n
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  have hoS : origin d ∈ (S : Set (Site d)) :=
    Finset.mem_coe.mpr (mem_boxFinset.mpr fun i => by simp [origin])
  have h1 := anT_offCluster_ge ht' hoS u v x
  have h2 := anT_offCluster_ge ht' hoS v u x
  have hdisj : Disjoint (anT_offClusterEvent S u v x) (anT_offClusterEvent S v u x) := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, hv', _, _⟩ ⟨hvC, _⟩
    exact hv'.2 hvC
  have hsub : anT_offClusterEvent S u v x ∪ anT_offClusterEvent S v u x ⊆
      {ω | IsPivotal s(u, v) (withinConnEvent d (S : Set (Site d)) (origin d) x) ω} := by
    refine Set.union_subset (anT_offCluster_subset_pivotal huv) ?_
    rw [Sym2.eq_swap]
    exact anT_offCluster_subset_pivotal huv.symm
  have hU := measureReal_union (μ := μ) hdisj (anT_measurableSet_offCluster hoS v u x)
  unfold anT_edgeWeight
  calc _ ≤ μ.real (anT_offClusterEvent S u v x) + μ.real (anT_offClusterEvent S v u x) :=
        add_le_add h1 h2
    _ = μ.real (anT_offClusterEvent S u v x ∪ anT_offClusterEvent S v u x) := hU.symm
    _ ≤ _ := measureReal_mono hsub

/-! ## J. The Aizenman–Newman bound from a small neighbour triangle -/

/-- **The Aizenman–Newman box inequality**, unconditional for `d ≥ 1`. -/
theorem anT_boxDerivLowerBound (hd : 0 < d) : anT_BoxDerivLowerBound d :=
  anT_boxDerivLowerBound_of hd anT_pivotalLowerBound anT_treeGraphBound

/-- **The one-step Aizenman–Newman lower bound**, unconditional for `d ≥ 1`:
`χ(q) - χ(p) ≥ (q - p)(2d χ(p)² - w χ(q)²)` for `0 ≤ p ≤ q < p_c` and `0 ≤ W(q) ≤ w`. -/
theorem anT_incrementLowerBound (hd : 0 < d) : anT_IncrementLowerBound d :=
  anT_incrementLowerBound_of_box hd (anT_boxDerivLowerBound hd)

/-- **The Aizenman–Newman theorem from a small neighbour triangle.** If `W(p_c) < 2d`, the
conclusion of `tri_AizenmanNewmanTheorem` holds, with `c = 2d - W(p_c)` and `p₀ = 0`. -/
theorem anT_aizenmanNewmanTheorem (hd : 0 < d) (hW : anT_nbrTriangle d (pc d) < 2 * d) :
    tri_AizenmanNewmanTheorem d :=
  anT_aizenmanNewmanTheorem_of_small hd (anT_incrementLowerBound hd) hW

/-- **`γ = 1` from a small neighbour triangle.** For `d ≥ 2`, `W(p_c) < 2d` alone gives
`log χ(p) / log (1 / (p_c - p)) → 1` as `p ↑ p_c`. -/
theorem anT_gamma_eq_one (hd : 2 ≤ d) (hW : anT_nbrTriangle d (pc d) < 2 * d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_small hd (anT_incrementLowerBound (by omega)) hW

/-! ## K. Truncation: the Aizenman–Newman bound from a far open triangle

`W(p_c) < 2d` is needed in section J because the error term of the box inequality carries the
open triangle `∇(e)` at a *neighbour* `e`, which contains short loops. Here the neighbour `v` of
`u` is replaced by the far site `w = u + L e_i`: the main term is `χ²` and the error term is
`∇(L e_i) χ²`, and the straight bridge `u → w` is turned into one pivotal edge by forcing a
prefix of it open, which costs `t^L` per configuration and `L` in multiplicity
(`anT_forceOpen_finiteEnergy`, `anT_offCluster_exists_pivotal`, `anT_bridge_sum_le`). The cost
multiplies the main and the error term alike, so only `∇_{p_c}(L e_i) < 1` is needed. -/

open scoped Classical in
/-- The configuration `ω` with every edge of `G` forced open. -/
noncomputable def anT_forceOpen (G : Finset (Sym2 (Site d))) (ω : ConfigSpace (Sym2 (Site d))) :
    ConfigSpace (Sym2 (Site d)) := fun e => if e ∈ G then true else ω e

theorem anT_le_forceOpen (G : Finset (Sym2 (Site d))) (ω : ConfigSpace (Sym2 (Site d))) :
    ω ≤ anT_forceOpen G ω := by
  intro e
  unfold anT_forceOpen
  split_ifs <;> simp

theorem anT_forceOpen_insert (G : Finset (Sym2 (Site d))) (f : Sym2 (Site d))
    (ω : ConfigSpace (Sym2 (Site d))) :
    anT_forceOpen (insert f G) ω = setOpen f (anT_forceOpen G ω) := by
  funext e
  by_cases hef : e = f
  · subst hef; simp [anT_forceOpen, setOpen]
  · simp [anT_forceOpen, setOpen, hef]

/-- **Finite energy.** Forcing the edges of `G` open costs at most a factor `t^|G|`:
`t^|G| ℙ(force_G ω ∈ A) ≤ ℙ(A)` for an event `A` depending on finitely many edges. -/
theorem anT_forceOpen_finiteEnergy (t : ℝ≥0) (ht : t ≤ 1) (G T : Finset (Sym2 (Site d)))
    (A : Set (ConfigSpace (Sym2 (Site d))))
    (hA : _root_.DependsOn (A.indicator (fun _ => (1 : ℝ))) (T : Set (Sym2 (Site d)))) :
    (t : ℝ) ^ G.card *
        (bernoulliProductMeasure (E := Sym2 (Site d)) t ht).real {ω | anT_forceOpen G ω ∈ A} ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) t ht).real A := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t ht
  set O : Set (ConfigSpace (Sym2 (Site d))) :=
    (G : Set (Sym2 (Site d))).pi (fun _ => ({true} : Set Bool))
  set B : Set (ConfigSpace (Sym2 (Site d))) := {ω | anT_forceOpen G ω ∈ A}
  have hO : _root_.DependsOn (O.indicator (fun _ => (1 : ℝ))) (G : Set (Sym2 (Site d))) := by
    intro ω ω' h
    have hiff : ω ∈ O ↔ ω' ∈ O := by
      simp only [O, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun h' e he => (h e he) ▸ h' e he, fun h' e he => (h e he).symm ▸ h' e he⟩
    by_cases hω : ω ∈ O
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h' => hω (hiff.mpr h'))]
  have hB : _root_.DependsOn (B.indicator (fun _ => (1 : ℝ)))
      ((T \ G : Finset _) : Set (Sym2 (Site d))) := by
    intro ω ω' h
    have hag : ∀ e ∈ (T : Set (Sym2 (Site d))), anT_forceOpen G ω e = anT_forceOpen G ω' e := by
      intro e he
      unfold anT_forceOpen
      by_cases heG : e ∈ G
      · simp [heG]
      · simp only [heG, ite_false]
        exact h e (by simp [heG, Finset.mem_coe.mp he])
    have := hA hag
    have hiff : ω ∈ B ↔ ω' ∈ B := by
      by_cases h1 : anT_forceOpen G ω ∈ A <;> by_cases h2 : anT_forceOpen G ω' ∈ A <;>
        simp_all [Set.indicator_of_mem, Set.indicator_of_notMem, B]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h' => hω (hiff.mpr h'))]
  have hind := indep_cylinder_inf t ht O B G (T \ G) Finset.disjoint_sdiff hO hB
  have hOμ : μ.real O = (t : ℝ) ^ G.card := by
    rw [measureReal_def, cylinder_all_open t ht G]
    simp
  have hsub : O ∩ B ⊆ A := by
    rintro ω ⟨hωO, hωB⟩
    have heq : anT_forceOpen G ω = ω := by
      funext e
      unfold anT_forceOpen
      split_ifs with he
      · exact (hωO e (Finset.mem_coe.mpr he)).symm
      · rfl
    simpa [B, heq] using hωB
  rw [← hOμ, ← hind]
  exact measureReal_mono hsub

/-- `u + j e_i + e_i = u + (j + 1) e_i`. -/
theorem anT_coordShift_succ (u : Site d) (i : Fin d) (j : ℕ) :
    coordShift (coordShift u i j) i (stepSign true) = coordShift u i ((j + 1 : ℕ) : ℤ) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [coordShift, stepSign]; ring
  · simp [coordShift, Function.update_of_ne hk]

/-- `u + j e_i ∈ Λ_{m + j}` for `u ∈ Λ_m`. -/
theorem anT_coordShift_nat_mem_box {m : ℕ} {u : Site d} (hu : u ∈ box d m) (i : Fin d) (j : ℕ) :
    coordShift u i j ∈ box d (m + j) := by
  intro k
  by_cases hk : k = i
  · subst hk
    have := hu k
    simp only [coordShift, Function.update_self]
    omega
  · simp only [coordShift, Function.update_of_ne hk]
    exact (hu k).trans (Nat.le_add_right m j)

/-- The `j`-th edge `{u + j e_i, u + (j + 1) e_i}` of the straight path from `u` along `e_i`. -/
def anT_lineEdge (u : Site d) (i : Fin d) (j : ℕ) : Sym2 (Site d) :=
  s(coordShift u i j, coordShift u i ((j + 1 : ℕ) : ℤ))

theorem anT_lineEdge_injective (i : Fin d) (j : ℕ) :
    Function.Injective fun u : Site d => anT_lineEdge u i j := by
  intro u u' h
  simp only [anT_lineEdge, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · funext k
    have := congrFun h1 k
    by_cases hk : k = i
    · subst hk; simpa [coordShift] using this
    · simpa [coordShift, Function.update_of_ne hk] using this
  · have a := congrFun h1 i
    have b := congrFun h2 i
    simp [coordShift] at a b
    omega


theorem anT_withinConn_trans {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} {a b c : Site d}
    (h1 : ω ∈ withinConnEvent d S a b) (h2 : ω ∈ withinConnEvent d S b c) :
    ω ∈ withinConnEvent d S a c := by
  obtain ⟨ha, _, r1⟩ := h1
  obtain ⟨_, hc, r2⟩ := h2
  exact ⟨ha, hc, r1.trans r2⟩

theorem anT_withinConn_of_open {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} {a b : Site d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : (hypercubicLattice d).Adj a b) (hω : ω s(a, b) = true) :
    ω ∈ withinConnEvent d S a b := by
  refine ⟨ha, hb, SimpleGraph.Adj.reachable ?_⟩
  rw [openSubgraphInduce_adj, openSubgraph_adj]
  exact ⟨hab, hω⟩

/-- The edges `f_0, …, f_{j-1}` of the straight path from `u` along `e_i`. -/
noncomputable def anT_lineEdges (u : Site d) (i : Fin d) (j : ℕ) : Finset (Sym2 (Site d)) :=
  (Finset.range j).image (anT_lineEdge u i)

theorem anT_lineEdges_succ (u : Site d) (i : Fin d) (j : ℕ) :
    anT_lineEdges u i (j + 1) = insert (anT_lineEdge u i j) (anT_lineEdges u i j) := by
  classical
  simp [anT_lineEdges, Finset.range_add_one, Finset.image_insert]

theorem anT_card_lineEdges_le (u : Site d) (i : Fin d) (j : ℕ) : (anT_lineEdges u i j).card ≤ j :=
  Finset.card_image_le.trans (Finset.card_range j).le

/-- **A pivotal edge on the bridge.** If `u ∈ C_S(0)` and `w = u + L e_i ↔ x` inside `S \ C_S(0)`,
and the straight path from `u` to `w` lies in `S`, then for some `j < L`, after forcing
`f_0, …, f_{j-1}` open, the edge `f_j` is pivotal for `{0 ↔ x inside S}`. -/
theorem anT_offCluster_exists_pivotal {S : Finset (Site d)} {u x : Site d} {i : Fin d} {L : ℕ}
    (hL : 1 ≤ L) (hline : ∀ j ≤ L, coordShift u i j ∈ (S : Set (Site d)))
    {ω : ConfigSpace (Sym2 (Site d))} (hω : ω ∈ anT_offClusterEvent S u (coordShift u i L) x) :
    ∃ j < L, IsPivotal (anT_lineEdge u i j)
      (withinConnEvent d (S : Set (Site d)) (origin d) x)
      (anT_forceOpen (anT_lineEdges u i j) ω) := by
  classical
  obtain ⟨huC, hv', hx', hvx⟩ := hω
  set Wx := withinConnEvent d (S : Set (Site d)) (origin d) x
  set g : ℕ → ConfigSpace (Sym2 (Site d)) := fun j => anT_forceOpen (anT_lineEdges u i j) ω
  have hinc := isIncreasing_withinConnEvent (d := d) (S : Set (Site d))
  have hg0 : g 0 = ω := by
    funext e; simp [g, anT_forceOpen, anT_lineEdges]
  have hgs : ∀ j, g (j + 1) = setOpen (anT_lineEdge u i j) (g j) := fun j => by
    simp only [g]; rw [anT_lineEdges_succ, anT_forceOpen_insert]
  have hnot : ω ∉ Wx := fun h => hx'.2 (anT_mem_within_iff_cluster.mp h)
  -- after opening all `L` edges, `0 ↔ x`
  have hlineConn : ∀ j ≤ L, g L ∈ withinConnEvent d (S : Set (Site d)) u (coordShift u i j) := by
    intro j hj
    induction j with
    | zero =>
      have hu0 : coordShift u i ((0 : ℕ) : ℤ) = u := by funext k; simp [coordShift]
      rw [hu0]
      exact ⟨huC.1, huC.1, SimpleGraph.Reachable.refl _⟩
    | succ j ih =>
      refine anT_withinConn_trans (ih (by omega)) ?_
      have hadj := adj_coordShift (coordShift u i j) i true
      rw [anT_coordShift_succ] at hadj
      refine anT_withinConn_of_open (hline j (by omega)) (hline (j + 1) hj) hadj ?_
      have hmem : anT_lineEdge u i j ∈ anT_lineEdges u i L :=
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      change anT_forceOpen (anT_lineEdges u i L) ω (anT_lineEdge u i j) = true
      unfold anT_forceOpen
      simp only [hmem, ↓reduceIte]
  have hgL : g L ∈ Wx := by
    have h0u : g L ∈ withinConnEvent d (S : Set (Site d)) (origin d) u :=
      hinc (origin d) u (anT_le_forceOpen _ ω) (anT_mem_within_iff_cluster.mpr huC)
    have hwx : g L ∈ withinConnEvent d (S : Set (Site d)) (coordShift u i L) x :=
      hinc _ x (anT_le_forceOpen _ ω)
        (tbr_withinConnEvent_mono Set.sdiff_subset _ x ⟨hv', hx', hvx⟩)
    exact anT_withinConn_trans (anT_withinConn_trans h0u (hlineConn L le_rfl)) hwx
  have hex : ∃ j, g (j + 1) ∈ Wx := ⟨L - 1, by rwa [show L - 1 + 1 = L by omega]⟩
  set j₀ := Nat.find hex with hj₀
  have hj₀s : g (j₀ + 1) ∈ Wx := Nat.find_spec hex
  have hj₀n : g j₀ ∉ Wx := by
    rcases Nat.eq_zero_or_pos j₀ with h | h
    · rw [h, hg0]; exact hnot
    · have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
      rwa [show j₀ - 1 + 1 = j₀ by omega] at this
  have hj₀L : j₀ < L := by
    have := Nat.find_min' hex (show g (L - 1 + 1) ∈ Wx by rwa [show L - 1 + 1 = L by omega])
    omega
  refine ⟨j₀, hj₀L, ?_⟩
  rw [isPivotal_iff_of_isIncreasing (hinc (origin d) x)]
  refine ⟨fun hc => hj₀n (hinc (origin d) x ?_ hc), ?_⟩
  · intro e
    unfold setClosed
    by_cases he : e = anT_lineEdge u i j₀
    · subst he; simp
    · simp [Function.update_of_ne he, g]
  · rw [← hgs]; exact hj₀s


/-- Membership in an event whose indicator depends on `T` is decided on `T`. -/
theorem anT_mem_iff_of_dependsOn {A : Set (ConfigSpace (Sym2 (Site d)))} {T : Set (Sym2 (Site d))}
    (hA : _root_.DependsOn (A.indicator (fun _ => (1 : ℝ))) T) {ω ω' : ConfigSpace (Sym2 (Site d))}
    (h : ∀ e ∈ T, ω e = ω' e) : ω ∈ A ↔ ω' ∈ A := by
  have := hA h
  by_cases h1 : ω ∈ A <;> by_cases h2 : ω' ∈ A <;> simp_all

/-- Pivotality for `{0 ↔ x inside S}` depends only on the edges of `S`. -/
theorem anT_dependsOn_pivotal (S : Finset (Site d)) (e : Sym2 (Site d)) (x : Site d) :
    _root_.DependsOn
      ({ω | IsPivotal e (withinConnEvent d (S : Set (Site d)) (origin d) x) ω}.indicator
        (fun _ => (1 : ℝ))) (edgesWithinFinset S : Set (Sym2 (Site d))) := by
  intro ω ω' h
  have hW := withinConn_dependsOn S (origin d) x
  have hO : setOpen e ω ∈ withinConnEvent d (S : Set (Site d)) (origin d) x ↔
      setOpen e ω' ∈ withinConnEvent d (S : Set (Site d)) (origin d) x :=
    anT_mem_iff_of_dependsOn hW fun f hf => by
      by_cases hfe : f = e
      · subst hfe; simp
      · simp [setOpen_of_ne hfe, h f hf]
  have hC : setClosed e ω ∈ withinConnEvent d (S : Set (Site d)) (origin d) x ↔
      setClosed e ω' ∈ withinConnEvent d (S : Set (Site d)) (origin d) x :=
    anT_mem_iff_of_dependsOn hW fun f hf => by
      by_cases hfe : f = e
      · subst hfe; simp
      · simp [setClosed_of_ne hfe, h f hf]
  have hP : IsPivotal e (withinConnEvent d (S : Set (Site d)) (origin d) x) ω ↔
      IsPivotal e (withinConnEvent d (S : Set (Site d)) (origin d) x) ω' := by
    unfold IsPivotal; rw [hO, hC]
  set P := {ω : ConfigSpace (Sym2 (Site d)) |
    IsPivotal e (withinConnEvent d (S : Set (Site d)) (origin d) x) ω} with hPdef
  have hP' : ω ∈ P ↔ ω' ∈ P := hP
  by_cases h1 : ω ∈ P
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hP'.mp h1)]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 => h1 (hP'.mpr h2))]

/-- **Bridge counting.** For `t ∈ [0, 1]`, a finite set `U` of starts whose straight paths of
length `L ≥ 1` along `e_i` lie in `S`, and a target `x`:
`t^L ∑_{u ∈ U} ℙ(F_{u, u + L e_i}^x) ≤ L ∑_{e ∈ E(S)} ℙ(e pivotal for 0 ↔ x inside S)`. -/
theorem anT_bridge_sum_le {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) {S : Finset (Site d)}
    (U : Finset (Site d)) {i : Fin d} {L : ℕ} (hL : 1 ≤ L)
    (hline : ∀ u ∈ U, ∀ j ≤ L, coordShift u i j ∈ (S : Set (Site d))) (x : Site d) :
    t ^ L * ∑ u ∈ U, (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (anT_offClusterEvent S u (coordShift u i L) x) ≤
      L * ∑ e ∈ edgesWithinFinset S,
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        {ω | IsPivotal e (withinConnEvent d (S : Set (Site d)) (origin d) x) ω} := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set Piv : Sym2 (Site d) → Set (ConfigSpace (Sym2 (Site d))) := fun e =>
    {ω | IsPivotal e (withinConnEvent d (S : Set (Site d)) (origin d) x) ω}
  have ht1 : t ≤ 1 := by rwa [Real.toNNReal_le_one] at ht'
  have htt : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht0
  -- one start
  have hone : ∀ u ∈ U, t ^ L * μ.real (anT_offClusterEvent S u (coordShift u i L) x) ≤
      ∑ j ∈ Finset.range L, μ.real (Piv (anT_lineEdge u i j)) := by
    intro u hu
    have hsub : anT_offClusterEvent S u (coordShift u i L) x ⊆
        ⋃ j ∈ Finset.range L,
          {ω | anT_forceOpen (anT_lineEdges u i j) ω ∈ Piv (anT_lineEdge u i j)} := by
      intro ω hω
      obtain ⟨j, hj, hp⟩ := anT_offCluster_exists_pivotal hL (hline u hu) hω
      exact Set.mem_biUnion (Finset.mem_range.mpr hj) hp
    calc t ^ L * μ.real (anT_offClusterEvent S u (coordShift u i L) x)
        ≤ t ^ L * ∑ j ∈ Finset.range L,
            μ.real {ω | anT_forceOpen (anT_lineEdges u i j) ω ∈ Piv (anT_lineEdge u i j)} :=
          mul_le_mul_of_nonneg_left ((measureReal_mono hsub (measure_ne_top μ _)).trans
            (measureReal_biUnion_finset_le _ _)) (pow_nonneg ht0 L)
      _ = ∑ j ∈ Finset.range L, t ^ L *
            μ.real {ω | anT_forceOpen (anT_lineEdges u i j) ω ∈ Piv (anT_lineEdge u i j)} :=
          Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun j hj => by
          have hc : (anT_lineEdges u i j).card ≤ L :=
            (anT_card_lineEdges_le u i j).trans (Finset.mem_range.mp hj).le
          have hfe := anT_forceOpen_finiteEnergy t.toNNReal ht' (anT_lineEdges u i j)
            (edgesWithinFinset S) (Piv (anT_lineEdge u i j)) (anT_dependsOn_pivotal S _ x)
          rw [htt] at hfe
          refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0 ht1 hc)
            measureReal_nonneg) hfe
  -- the `j`-th edges of different starts are different edges of `S`
  have hcol : ∀ j ∈ Finset.range L, ∑ u ∈ U, μ.real (Piv (anT_lineEdge u i j)) ≤
      ∑ e ∈ edgesWithinFinset S, μ.real (Piv e) := by
    intro j hj
    have hjL := Finset.mem_range.mp hj
    rw [← Finset.sum_image (f := fun e => μ.real (Piv e))
      fun a _ b _ h => anT_lineEdge_injective i j h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => measureReal_nonneg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgesWithinFinset.mpr ⟨_, Finset.mem_coe.mp (hline u hu j hjL.le), _,
      Finset.mem_coe.mp (hline u hu (j + 1) hjL), rfl⟩
  calc t ^ L * ∑ u ∈ U, μ.real (anT_offClusterEvent S u (coordShift u i L) x)
      = ∑ u ∈ U, t ^ L * μ.real (anT_offClusterEvent S u (coordShift u i L) x) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ u ∈ U, ∑ j ∈ Finset.range L, μ.real (Piv (anT_lineEdge u i j)) := Finset.sum_le_sum hone
    _ = ∑ j ∈ Finset.range L, ∑ u ∈ U, μ.real (Piv (anT_lineEdge u i j)) := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range L, ∑ e ∈ edgesWithinFinset S, μ.real (Piv e) := Finset.sum_le_sum hcol
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]


/-- **Open triangle** `∇_p(c) = ∑_{a, b} τ_p(0, a) τ_p(a, b) τ_p(b, c)`, the triangle diagram with
one vertex displaced to `c`. -/
noncomputable def anT_openTriangle (d : ℕ) (p : ℝ) (c : Site d) : ℝ≥0∞ :=
  ∑' a : Site d, ∑' b : Site d, ENNReal.ofReal (tri_conn d p (origin d) a) *
    ENNReal.ofReal (tri_conn d p a b) * ENNReal.ofReal (tri_conn d p b c)

/-- `∇_p(c)` is nondecreasing in `p ∈ [0, 1]`. -/
theorem anT_openTriangle_mono {p q : ℝ} (hpq : p ≤ q) (hq1 : q ≤ 1) (c : Site d) :
    anT_openTriangle d p c ≤ anT_openTriangle d q c := by
  unfold anT_openTriangle
  refine tsum_le_tsum fun a => tsum_le_tsum fun b => ?_
  have h := fun x y => ENNReal.ofReal_le_ofReal (tri_conn_mono (d := d) hpq hq1 x y)
  exact mul_le_mul' (mul_le_mul' (h _ _) (h _ _)) (h _ _)

open scoped Classical in
/-- **The truncated box inequality.** For `0 ≤ t < p_c`, `L ≥ 1`, `k + L ≤ n` and
`∇_t(L e_i) ≤ w`: `t^L (χ_k χ_{n-k-L} - w χ²) ≤ L χ_n'(t)`. Main term and error term as in the
box inequality, with the neighbour `v = u ± e_i` replaced by the far site `u + L e_i`; the
bridge between them costs `t^L / L` (`anT_bridge_sum_le`). -/
theorem anT_truncBoxDeriv (hd : 0 < d) {t w : ℝ} (ht0 : 0 ≤ t) (htc : t < pc d) (hw0 : 0 ≤ w)
    (i : Fin d) {L : ℕ} (hL : 1 ≤ L)
    (hW : anT_openTriangle d t (coordShift (origin d) i L) ≤ ENNReal.ofReal w) {n k : ℕ}
    (hkn : k + L ≤ n) :
    t ^ L * (tbr_chiBox d k t * tbr_chiBox d (n - k - L) t - w * tri_chi d t ^ 2) ≤
      L * anT_chiBoxDeriv d n t := by
  have ht1 : t ≤ 1 := htc.le.trans (tri_pc_le_one d)
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set S := boxFinset d n
  set T := boxFinset d (n - k - L)
  set e := coordShift (origin d) i L
  set τS : Site d → Site d → ℝ := fun a b => μ.real (withinConnEvent d (S : Set (Site d)) a b)
  set m : Site d → Site d → ℝ := fun a b => μ.real
    (withinConnEvent d (S : Set (Site d)) (origin d) a ∩
      withinConnEvent d (S : Set (Site d)) (origin d) b)
  set Tc : Site d → Site d → ℝ≥0∞ := fun a b => ENNReal.ofReal (tri_conn d t a b)
  set G : Site d → Site d → ℝ≥0∞ := fun u y => ∑' z, Tc (origin d) z * Tc z u * Tc z y
  have hoS : origin d ∈ (S : Set (Site d)) :=
    Finset.mem_coe.mpr (mem_boxFinset.mpr fun j => by simp [origin])
  have hτ0 : ∀ a b, 0 ≤ tri_conn d t a b := fun a b => tri_conn_nonneg d t a b
  have hm0 : ∀ a b, 0 ≤ m a b := fun _ _ => measureReal_nonneg
  have hχ0 : 0 ≤ tri_chi d t := (tri_chi_pos hd ht0 htc).le
  have hw : ∀ u : Site d, coordShift u i L = u + e := fun u => anT_coordShift_eq_add u i L
  have hline : ∀ u ∈ T, ∀ j ≤ L, coordShift u i j ∈ (S : Set (Site d)) := by
    intro u hu j hj
    have := anT_coordShift_nat_mem_box (mem_boxFinset.mp hu) i j
    exact Finset.mem_coe.mpr (mem_boxFinset.mpr fun l => (this l).trans (by omega))
  have hTS : (T : Set (Site d)) ⊆ (S : Set (Site d)) := fun u hu =>
    Finset.mem_coe.mpr (mem_boxFinset.mpr fun j =>
      ((mem_boxFinset.mp (Finset.mem_coe.mp hu)) j).trans (by omega))
  -- A. bridges are pivotal edges
  have hpiv : ∀ x, ∑ f : ↥(edgesWithinFinset S), pivotalProb t
      ((edgesWithinFinset S).restrict '' withinConnEvent d (S : Set (Site d)) (origin d) x) f =
      ∑ f ∈ edgesWithinFinset S,
        μ.real {ω | IsPivotal f (withinConnEvent d (S : Set (Site d)) (origin d) x) ω} := by
    intro x
    rw [← Finset.sum_coe_sort (edgesWithinFinset S)]
    refine Finset.sum_congr rfl fun f _ => ?_
    have := tbr_pivotalProb_eq t.toNNReal ht' (withinConnEvent d (S : Set (Site d)) (origin d) x)
      (edgesWithinFinset S) (withinConn_dependsOn S (origin d) x) f.2
    rwa [Real.coe_toNNReal _ ht0] at this
  have hA : t ^ L * ∑ x ∈ S, ∑ u ∈ T, μ.real (anT_offClusterEvent S u (coordShift u i L) x) ≤
      L * anT_chiBoxDeriv d n t := by
    unfold anT_chiBoxDeriv
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hpiv x]
    exact anT_bridge_sum_le ht0 ht' T hL hline x
  -- B. main term minus error term
  have hoff : ∀ u x, τS (origin d) u * τS (coordShift u i L) x -
      ∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y * tri_conn d t y x ≤
      μ.real (anT_offClusterEvent S u (coordShift u i L) x) :=
    fun u x => anT_offCluster_ge ht' hoS u _ x
  have hmain : tbr_chiBox d k t * tbr_chiBox d (n - k - L) t ≤
      ∑ u ∈ T, τS (origin d) u * ∑ x ∈ S, τS (coordShift u i L) x := by
    have hk0 : 0 ≤ tbr_chiBox d k t := anT_chiBox_nonneg k ht0 ht1
    have hχT : tbr_chiBox d (n - k - L) t ≤ ∑ u ∈ T, τS (origin d) u := by
      rw [tbr_chiBox_eq ht0 ht' (n - k - L)]
      exact Finset.sum_le_sum fun u _ => measureReal_mono (tbr_withinConnEvent_mono hTS _ _)
    calc tbr_chiBox d k t * tbr_chiBox d (n - k - L) t
        ≤ tbr_chiBox d k t * ∑ u ∈ T, τS (origin d) u := mul_le_mul_of_nonneg_left hχT hk0
      _ = ∑ u ∈ T, τS (origin d) u * tbr_chiBox d k t := by rw [Finset.mul_sum]; simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun u hu => by
          refine mul_le_mul_of_nonneg_left (anT_chiBox_le_shift ht0 ht' (by omega) ?_)
            measureReal_nonneg
          have := anT_coordShift_nat_mem_box (mem_boxFinset.mp hu) i L
          rwa [show n - k - L + L = n - k by omega] at this
  have hmG : ∀ u y, ENNReal.ofReal (m u y) ≤ G u y := by
    intro u y
    refine le_trans (ENNReal.ofReal_le_ofReal (measureReal_mono ?_)) (anT_treeGraphBound t ht' u y)
    rintro ω ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
    exact ⟨h1.connected, h2.connected⟩
  have herr : ∑ u ∈ T, ∑ y ∈ S,
      m u y * tri_conn d t (coordShift u i L) y * ∑ x ∈ S, tri_conn d t y x ≤
      w * tri_chi d t ^ 2 := by
    have key : ENNReal.ofReal (∑ u ∈ T, ∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y) ≤
        ENNReal.ofReal (w * tri_chi d t) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hm0 _ _) (hτ0 _ _)]
      calc ∑ u ∈ T, ENNReal.ofReal (∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y)
          = ∑ u ∈ T, ∑ y ∈ S, ENNReal.ofReal (m u y) * Tc (u + e) y := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hm0 _ _) (hτ0 _ _)]
            exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.ofReal_mul (hm0 _ _), hw]
        _ ≤ ∑ u ∈ S, ∑ y ∈ S, ENNReal.ofReal (m u y) * Tc (u + e) y :=
            Finset.sum_le_sum_of_subset
              (fun u hu => Finset.mem_coe.mp (hTS (Finset.mem_coe.mpr hu)))
        _ ≤ ∑ u ∈ S, ∑ y ∈ S, G u y * Tc (u + e) y :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => mul_le_mul' (hmG _ _) le_rfl
        _ ≤ ENNReal.ofReal (tri_chi d t) * anT_openTriangle d t e := anT_errorDir_le hd ht0 htc e S
        _ ≤ ENNReal.ofReal (tri_chi d t) * ENNReal.ofReal w := mul_le_mul' le_rfl hW
        _ = ENNReal.ofReal (w * tri_chi d t) := by rw [← ENNReal.ofReal_mul hχ0, mul_comm]
    have hE := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
    calc ∑ u ∈ T, ∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y * ∑ x ∈ S, tri_conn d t y x
        ≤ ∑ u ∈ T, ∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y * tri_chi d t :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (tbr_sum_conn_le_chi hd ht0 htc S y)
              (mul_nonneg (hm0 _ _) (hτ0 _ _))
      _ = (∑ u ∈ T, ∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y) * tri_chi d t := by
          simp only [Finset.sum_mul]
      _ ≤ (w * tri_chi d t) * tri_chi d t := mul_le_mul_of_nonneg_right hE hχ0
      _ = w * tri_chi d t ^ 2 := by ring
  have hB : tbr_chiBox d k t * tbr_chiBox d (n - k - L) t - w * tri_chi d t ^ 2 ≤
      ∑ x ∈ S, ∑ u ∈ T, μ.real (anT_offClusterEvent S u (coordShift u i L) x) := by
    have hsplit : ∑ x ∈ S, ∑ u ∈ T, (τS (origin d) u * τS (coordShift u i L) x -
        ∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y * tri_conn d t y x) =
        ∑ u ∈ T, τS (origin d) u * ∑ x ∈ S, τS (coordShift u i L) x -
        ∑ u ∈ T, ∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y *
          ∑ x ∈ S, tri_conn d t y x := by
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    calc _ ≤ ∑ x ∈ S, ∑ u ∈ T, (τS (origin d) u * τS (coordShift u i L) x -
          ∑ y ∈ S, m u y * tri_conn d t (coordShift u i L) y * tri_conn d t y x) := by
          rw [hsplit]; linarith
      _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => hoff u x
  calc t ^ L * (tbr_chiBox d k t * tbr_chiBox d (n - k - L) t - w * tri_chi d t ^ 2)
      ≤ t ^ L * ∑ x ∈ S, ∑ u ∈ T, μ.real (anT_offClusterEvent S u (coordShift u i L) x) :=
        mul_le_mul_of_nonneg_left hB (pow_nonneg ht0 L)
    _ ≤ _ := hA


/-- **Integrated truncated box bound.** For `0 ≤ p₀ ≤ p ≤ q < p_c`, `L ≥ 1`, `∇_q(L e_i) ≤ w` and
`k + L ≤ n`, with `κ = p₀^L / L`:
`χ_n(q) - χ_n(p) ≥ (q - p)(κ χ_k(p) χ_{n-k-L}(p) - κ w χ(q)²)`. On `[p, q]` the bracket of the
truncated box inequality is at least its value at the corners; `t^L ≥ p₀^L` is used only when
that value is nonnegative, and `χ_n' ≥ 0` otherwise. -/
theorem anT_truncChiBox_increment_ge (hd : 0 < d) {p₀ p q w : ℝ} (hp₀ : 0 ≤ p₀) (hp₀p : p₀ ≤ p)
    (hpq : p ≤ q) (hq : q < pc d) (hw0 : 0 ≤ w) (i : Fin d) {L : ℕ} (hL : 1 ≤ L)
    (hW : anT_openTriangle d q (coordShift (origin d) i L) ≤ ENNReal.ofReal w) {n k : ℕ}
    (hkn : k + L ≤ n) :
    (q - p) * (p₀ ^ L / L * tbr_chiBox d k p * tbr_chiBox d (n - k - L) p -
        p₀ ^ L / L * w * tri_chi d q ^ 2) ≤ tbr_chiBox d n q - tbr_chiBox d n p := by
  have hp : 0 ≤ p := hp₀.trans hp₀p
  have hq1 : q ≤ 1 := hq.le.trans (tri_pc_le_one d)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hdiff : Differentiable ℝ (tbr_chiBox d n) := fun t =>
    (tbr_hasDerivAt_chiBox n t).differentiableAt
  set B₀ := tbr_chiBox d k p * tbr_chiBox d (n - k - L) p - w * tri_chi d q ^ 2 with hB₀
  have hbound : ∀ t ∈ interior (Icc p q),
      p₀ ^ L / L * tbr_chiBox d k p * tbr_chiBox d (n - k - L) p -
          p₀ ^ L / L * w * tri_chi d q ^ 2 ≤
        deriv (tbr_chiBox d n) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := hp.trans ht.1.le
    have htc : t < pc d := ht.2.trans hq
    have ht1 : t ≤ 1 := ht.2.le.trans hq1
    rw [(anT_hasDerivAt_chiBox n t).deriv]
    have hD := anT_truncBoxDeriv hd ht0 htc hw0 i hL
      ((anT_openTriangle_mono ht.2.le hq1 _).trans hW) hkn
    have hD0 := anT_chiBoxDeriv_nonneg (d := d) n ht0 ht1
    have hpt : p ∈ Icc (0 : ℝ) 1 := ⟨hp, hpq.trans hq1⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have h1 := anT_chiBox_monotoneOn (d := d) k hpt htI ht.1.le
    have h2 := anT_chiBox_monotoneOn (d := d) (n - k - L) hpt htI ht.1.le
    have h3 : tri_chi d t ≤ tri_chi d q :=
      tri_chi_monotoneOn hd ⟨ht0, htc⟩ ⟨ht0.trans ht.2.le, hq⟩ ht.2.le
    have hk0 := anT_chiBox_nonneg (d := d) k hp (hpq.trans hq1)
    have hn0 := anT_chiBox_nonneg (d := d) (n - k - L) hp (hpq.trans hq1)
    have hct := (tri_chi_pos hd ht0 htc).le
    have e1 : tbr_chiBox d k p * tbr_chiBox d (n - k - L) p ≤
        tbr_chiBox d k t * tbr_chiBox d (n - k - L) t := mul_le_mul h1 h2 hn0 (hk0.trans h1)
    have e2 : tri_chi d t ^ 2 ≤ tri_chi d q ^ 2 := pow_le_pow_left₀ hct h3 2
    have hBt : B₀ ≤ tbr_chiBox d k t * tbr_chiBox d (n - k - L) t - w * tri_chi d t ^ 2 := by
      rw [hB₀]; nlinarith [mul_le_mul_of_nonneg_left e2 hw0]
    have eq : p₀ ^ L / L * tbr_chiBox d k p * tbr_chiBox d (n - k - L) p -
        p₀ ^ L / L * w * tri_chi d q ^ 2 = (p₀ ^ L * B₀) / L := by rw [hB₀]; ring
    rw [eq, div_le_iff₀ hL0]
    rcases le_or_gt 0 B₀ with hB | hB
    · have hpow : p₀ ^ L ≤ t ^ L := pow_le_pow_left₀ hp₀ (hp₀p.trans ht.1.le) L
      calc p₀ ^ L * B₀ ≤ t ^ L * B₀ := mul_le_mul_of_nonneg_right hpow hB
        _ ≤ t ^ L * (tbr_chiBox d k t * tbr_chiBox d (n - k - L) t - w * tri_chi d t ^ 2) :=
          mul_le_mul_of_nonneg_left hBt (pow_nonneg ht0 L)
        _ ≤ L * anT_chiBoxDeriv d n t := hD
        _ = anT_chiBoxDeriv d n t * L := mul_comm _ _
    · have : p₀ ^ L * B₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp₀ L) hB.le
      exact this.trans (mul_nonneg hD0 hL0.le)
  have := (convex_Icc p q).mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
    hdiff.differentiableOn hbound p ⟨le_rfl, hpq⟩ q ⟨hpq, le_rfl⟩ hpq
  linarith

/-- **The truncated one-step lower bound.** For `0 ≤ p₀ ≤ p ≤ q < p_c`, `L ≥ 1` and
`∇_q(L e_i) ≤ w`, with `κ = p₀^L / L`: `χ(q) - χ(p) ≥ (q - p)(κ χ(p)² - κ w χ(q)²)`. Let `n → ∞`,
then `k → ∞`, as in `anT_incrementLowerBound_of_box`. -/
theorem anT_truncIncrement (hd : 0 < d) {p₀ p q w : ℝ} (hp₀ : 0 ≤ p₀) (hp₀p : p₀ ≤ p)
    (hpq : p ≤ q) (hq : q < pc d) (hw0 : 0 ≤ w) (i : Fin d) {L : ℕ} (hL : 1 ≤ L)
    (hW : anT_openTriangle d q (coordShift (origin d) i L) ≤ ENNReal.ofReal w) :
    (q - p) * (p₀ ^ L / L * tri_chi d p ^ 2 - p₀ ^ L / L * w * tri_chi d q ^ 2) ≤
      tri_chi d q - tri_chi d p := by
  have hp : 0 ≤ p := hp₀.trans hp₀p
  have hpc : p < pc d := hpq.trans_lt hq
  have hq1 : q ≤ 1 := hq.le.trans (tri_pc_le_one d)
  have hp1 : p ≤ 1 := hpq.trans hq1
  have hχp := (tri_chi_pos hd hp hpc).le
  set κ : ℝ := p₀ ^ L / L with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
  -- fixed `k`, let `n → ∞`
  have hk : ∀ k : ℕ, (q - p) * (κ * tbr_chiBox d k p * tri_chi d p - κ * w * tri_chi d q ^ 2) ≤
      tri_chi d q - tri_chi d p := by
    intro k
    have hk0 := anT_chiBox_nonneg (d := d) k hp hp1
    set a := (q - p) * κ * tbr_chiBox d k p with ha
    have ha0 : 0 ≤ a := by positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := tbr_exists_chiBox_ge hd hp hpc
      (show 0 < ε / (1 + a) from div_pos hε (by linarith))
    set n := N + k + L
    have hmono : ∀ m, N ≤ m → tri_chi d p - ε / (1 + a) ≤ tbr_chiBox d m p := fun m hm =>
      hN.trans (anT_chiBox_mono hm hp hp1)
    have h1 := anT_truncChiBox_increment_ge hd hp₀ hp₀p hpq hq hw0 i hL hW (n := n) (k := k)
      (by omega)
    have h2 := tbr_chiBox_le hd (hp.trans hpq) hq n
    have h3 := hmono n (by omega)
    have h4 := hmono (n - k - L) (by omega)
    have h5 : a * (tri_chi d p - ε / (1 + a)) ≤ a * tbr_chiBox d (n - k - L) p :=
      mul_le_mul_of_nonneg_left h4 ha0
    have h6 : ε / (1 + a) * (1 + a) = ε := div_mul_cancel₀ _ (by linarith)
    have e : (q - p) * (κ * tbr_chiBox d k p * tbr_chiBox d (n - k - L) p -
        κ * w * tri_chi d q ^ 2) =
        a * tbr_chiBox d (n - k - L) p - (q - p) * (κ * w * tri_chi d q ^ 2) := by
      rw [ha]; ring
    rw [e] at h1
    nlinarith
  -- let `k → ∞`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set b := (q - p) * κ * tri_chi d p with hb
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨k, hK⟩ := tbr_exists_chiBox_ge hd hp hpc
    (show 0 < ε / (1 + b) from div_pos hε (by linarith))
  have h1 := hk k
  have h5 : b * (tri_chi d p - ε / (1 + b)) ≤ b * tbr_chiBox d k p :=
    mul_le_mul_of_nonneg_left hK hb0
  have h6 : ε / (1 + b) * (1 + b) = ε := div_mul_cancel₀ _ (by linarith)
  have e : (q - p) * (κ * tbr_chiBox d k p * tri_chi d p - κ * w * tri_chi d q ^ 2) =
      b * tbr_chiBox d k p - (q - p) * (κ * w * tri_chi d q ^ 2) := by rw [hb]; ring
  have e2 : (q - p) * (κ * tri_chi d p ^ 2 - κ * w * tri_chi d q ^ 2) =
      b * tri_chi d p - (q - p) * (κ * w * tri_chi d q ^ 2) := by rw [hb]; ring
  rw [e] at h1
  rw [e2]
  nlinarith


/-- **Far open triangle hypothesis**: some open triangle `∇_{p_c}(L e_i)`, `L ≥ 1`, is `< 1`. -/
def anT_FarOpenTriangleSmall (d : ℕ) : Prop :=
  ∃ (i : Fin d) (L : ℕ), 1 ≤ L ∧ anT_openTriangle d (pc d) (coordShift (origin d) i L) < 1

/-- **Aizenman–Newman bound from a far open triangle.** If `∇_{p_c}(L e_i) ≤ w` with `L ≥ 1`, then
for every `0 ≤ p₀`, `κ (1 - w)(q - p) ≤ 1/χ(p) - 1/χ(q)` for `p₀ ≤ p ≤ q < p_c`, `κ = p₀^L / L`. -/
theorem anT_aizenmanNewmanBound_of_far (hd : 0 < d) {p₀ w : ℝ} (hp₀ : 0 ≤ p₀) (hw0 : 0 ≤ w)
    (i : Fin d) {L : ℕ} (hL : 1 ≤ L)
    (hW : anT_openTriangle d (pc d) (coordShift (origin d) i L) ≤ ENNReal.ofReal w) :
    tri_AizenmanNewmanBound d (p₀ ^ L / L * (1 - w)) p₀ := by
  intro p q hp hpq hq
  have h := anT_le_inv_sub_inv_of_increment (f := tri_chi d) (a := p₀) (b := pc d)
    (κ := p₀ ^ L / L) (w := p₀ ^ L / L * w)
    (fun t ht => tri_chi_pos hd (hp₀.trans ht.1) ht.2)
    (fun p q hp hq => anT_continuousOn_chi hd (hp₀.trans hp) hq)
    (fun p q hp hpq hq => anT_truncIncrement hd hp₀ hp hpq hq hw0 i hL
      ((anT_openTriangle_mono hq.le (tri_pc_le_one d) _).trans hW)) hp hpq hq
  calc p₀ ^ L / L * (1 - w) * (q - p) = (p₀ ^ L / L - p₀ ^ L / L * w) * (q - p) := by ring
    _ ≤ _ := h

/-- **The Aizenman–Newman theorem from a far open triangle.** If `∇_{p_c}(L e_i) < 1` for some
`L ≥ 1`, the conclusion of `tri_AizenmanNewmanTheorem` holds (`p₀ = p_c / 2`,
`c = (p₀^L / L)(1 - ∇_{p_c}(L e_i))`), whether or not the triangle condition is assumed. -/
theorem anT_aizenmanNewmanTheorem_of_far (hd : 0 < d) (hF : anT_FarOpenTriangleSmall d) :
    tri_AizenmanNewmanTheorem d := by
  intro _
  obtain ⟨i, L, hL, hlt⟩ := hF
  have hfin : anT_openTriangle d (pc d) (coordShift (origin d) i L) ≠ ⊤ := ne_top_of_lt hlt
  set w := (anT_openTriangle d (pc d) (coordShift (origin d) i L)).toReal with hwdef
  have hw : anT_openTriangle d (pc d) (coordShift (origin d) i L) ≤ ENNReal.ofReal w :=
    (ENNReal.ofReal_toReal hfin).ge
  have hw1 : w < 1 := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hlt
    simpa using this
  have hpos : (0 : ℝ) < pc d := by exact_mod_cast pc_pos hd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨(pc d / 2 : ℝ) ^ L / L * (1 - w), ?_, pc d / 2, by positivity, by linarith,
    anT_aizenmanNewmanBound_of_far hd (by positivity) ENNReal.toReal_nonneg i hL hw⟩
  have : (0 : ℝ) < 1 - w := by linarith
  positivity

/-- **`γ = 1` from a far open triangle.** For `d ≥ 2`, `∇_{p_c}(L e_i) < 1` for some `L ≥ 1`
gives `log χ(p) / log (1 / (p_c - p)) → 1` as `p ↑ p_c`, with no other hypothesis. -/
theorem anT_gamma_eq_one_of_far (hd : 2 ≤ d) (hF : anT_FarOpenTriangleSmall d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) := by
  have hd0 : 0 < d := by omega
  have hpos : (0 : ℝ) < pc d := by exact_mod_cast pc_pos hd0
  obtain ⟨i, L, hL, hlt⟩ := hF
  have hfin : anT_openTriangle d (pc d) (coordShift (origin d) i L) ≠ ⊤ := ne_top_of_lt hlt
  set w := (anT_openTriangle d (pc d) (coordShift (origin d) i L)).toReal with hwdef
  have hw : anT_openTriangle d (pc d) (coordShift (origin d) i L) ≤ ENNReal.ofReal w :=
    (ENNReal.ofReal_toReal hfin).ge
  have hw1 : w < 1 := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hlt
    simpa using this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set p₀ : ℝ := pc d / 2 with hp₀
  have hp₀0 : 0 < p₀ := by positivity
  have hp₀c : p₀ < pc d := by linarith
  set c : ℝ := p₀ ^ L / L * (1 - w) with hc
  have hc0 : 0 < c := by
    have : (0 : ℝ) < 1 - w := by linarith
    positivity
  have hAN := anT_aizenmanNewmanBound_of_far hd0 hp₀0.le ENNReal.toReal_nonneg i hL hw
  refine tri_log_ratio_tendsto_one (k₁ := (2 * d)⁻¹) (k₂ := c⁻¹) (by positivity)
    (by positivity) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hpos] with p hp
    have h := tri_chi_ge_of_russoBK hd (tri_russoBKBound hd0) hp.1.le hp.2
    calc (2 * (d : ℝ))⁻¹ / ((pc d : ℝ) - p) = (2 * d * ((pc d : ℝ) - p))⁻¹ := by
          rw [div_eq_mul_inv, ← mul_inv]
      _ ≤ tri_chi d p := h
  · filter_upwards [Ioo_mem_nhdsLT hp₀c] with p hp
    calc tri_chi d p ≤ (c * ((pc d : ℝ) - p))⁻¹ :=
          tri_le_of_le_inv_sub_inv hc0 (fun _ ht => tri_chi_pos hd0 (hp₀0.le.trans ht.1) ht.2)
            hAN hp.1.le hp.2
      _ = c⁻¹ / ((pc d : ℝ) - p) := by rw [mul_inv, div_eq_mul_inv]

/-- **The open triangle condition, weak form** (Aizenman–Newman 1984; Barsky–Aizenman 1991, for
`ℤ^d`): the triangle condition `∇(p_c) < ∞` gives an open triangle `∇_{p_c}(L e_i) < 1` at some
`L ≥ 1`; it follows from `∇_{p_c}(x) → 0` as `|x| → ∞`. Proved for `d ≥ 1` below
(`anT_farOpenTriangle`). -/
def anT_FarOpenTriangle (d : ℕ) : Prop :=
  tri_TriangleCondition d → anT_FarOpenTriangleSmall d

/-- **The Aizenman–Newman theorem from the open triangle condition.** -/
theorem anT_aizenmanNewmanTheorem_of_farOpenTriangle (hd : 0 < d) (hF : anT_FarOpenTriangle d) :
    tri_AizenmanNewmanTheorem d := fun hT => anT_aizenmanNewmanTheorem_of_far hd (hF hT) hT

/-- **`γ = 1` from the triangle condition and the open triangle condition** (`d ≥ 2`). -/
theorem anT_gamma_eq_one_of_triangle (hd : 2 ≤ d) (hF : anT_FarOpenTriangle d)
    (hT : tri_TriangleCondition d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_far hd (hF hT)

/-! ## L. The open triangle condition from the triangle condition

Real-space proof (no Fourier analysis), following the operator idea of Kozma: `τ` is a positive
definite kernel, so Cauchy–Schwarz holds for the form `⟨f, τ g⟩`; split the triangle `∇(c)` by
whether the first vertex `a` or the last vertex `b` lies outside a large finite set `S` (each
piece is at most `√(tail · ∇(0))` by Cauchy–Schwarz) or both lie inside `S` (a finite sum of
connection probabilities `τ(a, b)` with `b - c ∈ S`, which tends to `0` as `c → ∞` since
`∑ τ(0, x)² ≤ ∇(0) < ∞`). -/

/-- **Sum of an equivalence kernel is a sum of squares.** For an equivalence relation `r` and real
weights `φ`, `∑_{x, y ∈ U} φ x φ y [r x y] ≥ 0` (it equals `∑_{classes} (∑ φ)²`). -/
theorem anT_sum_equiv_nonneg {α : Type*} {r : α → α → Prop} [DecidableRel r]
    (hr : Equivalence r) (U : Finset α) (φ : α → ℝ) :
    0 ≤ ∑ x ∈ U, ∑ y ∈ U, φ x * φ y * (if r x y then 1 else 0) := by
  classical
  set g : α → Finset α := fun x => U.filter (r x) with hgdef
  have hg : ∀ x, ∀ y ∈ U, (r x y ↔ g y = g x) := by
    intro x y hy
    constructor
    · intro hxy
      ext z
      simp only [hgdef, Finset.mem_filter]
      exact and_congr_right fun _ => ⟨fun h => hr.trans hxy h, fun h => hr.trans (hr.symm hxy) h⟩
    · intro h
      have hmem : y ∈ g y := Finset.mem_filter.2 ⟨hy, hr.refl y⟩
      rw [h] at hmem
      exact (Finset.mem_filter.1 hmem).2
  set G : Finset α → ℝ := fun c => ∑ y ∈ U.filter (fun y => g y = c), φ y with hG
  have h1 : ∀ x ∈ U, ∑ y ∈ U, φ x * φ y * (if r x y then 1 else 0) = φ x * G (g x) := by
    intro x _
    simp only [hG, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases h : r x y
    · simp only [h, (hg x y hy).1 h, ite_true]; ring
    · have h' : ¬ g y = g x := fun h' => h ((hg x y hy).2 h')
      simp only [h, h', ite_false]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to (s := U) (t := U.image g) (g := g)
    (fun x hx => Finset.mem_image_of_mem g hx)]
  refine Finset.sum_nonneg fun c _ => ?_
  have : ∑ x ∈ U with g x = c, φ x * G (g x) = G c * G c := by
    rw [hG, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [this]
  exact mul_self_nonneg _

/-- **`τ` is positive definite**: `∑_{x, y ∈ U} φ(x) φ(y) τ(x, y) = 𝔼 ∑_K (∑_{x ∈ K ∩ U} φ x)² ≥ 0`,
the sum running over the open clusters `K`. -/
theorem anT_conn_posDef (p : ℝ) (U : Finset (Site d)) (φ : Site d → ℝ) :
    0 ≤ ∑ x ∈ U, ∑ y ∈ U, φ x * φ y * tri_conn d p x y := by
  classical
  unfold tri_conn
  split_ifs with hp
  · set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp
    set I : Site d → Site d → ConfigSpace (Sym2 (Site d)) → ℝ := fun x y =>
      {ω | Connected d ω x y}.indicator 1 with hI
    have hint : ∀ x y, Integrable (I x y) μ := fun x y =>
      (integrable_const (1 : ℝ)).indicator (measurableSet_connected x y)
    have hreal : ∀ x y, μ.real {ω | Connected d ω x y} = ∫ ω, I x y ω ∂μ := fun x y =>
      (integral_indicator_one (measurableSet_connected x y)).symm
    have hsum : ∑ x ∈ U, ∑ y ∈ U, φ x * φ y * μ.real {ω | Connected d ω x y} =
        ∫ ω, ∑ x ∈ U, ∑ y ∈ U, φ x * φ y * I x y ω ∂μ := by
      rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
        (hint x y).const_mul _]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => (hint x y).const_mul _]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul, hreal]
    rw [hsum]
    refine integral_nonneg fun ω => ?_
    have h := anT_sum_equiv_nonneg (connected_equivalence ω) U φ
    convert h using 4 with x _ y _
    simp only [hI, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  · simp

/-- **Cauchy–Schwarz for the form `⟨f, τ g⟩`** on a finite set, from `anT_conn_posDef`. -/
theorem anT_conn_cauchySchwarz (p : ℝ) (U : Finset (Site d)) (f g : Site d → ℝ) :
    (∑ x ∈ U, ∑ y ∈ U, f x * g y * tri_conn d p x y) ^ 2 ≤
      (∑ x ∈ U, ∑ y ∈ U, f x * f y * tri_conn d p x y) *
        (∑ x ∈ U, ∑ y ∈ U, g x * g y * tri_conn d p x y) := by
  set B := ∑ x ∈ U, ∑ y ∈ U, f x * g y * tri_conn d p x y
  set Qf := ∑ x ∈ U, ∑ y ∈ U, f x * f y * tri_conn d p x y
  set Qg := ∑ x ∈ U, ∑ y ∈ U, g x * g y * tri_conn d p x y
  have hsym : ∑ x ∈ U, ∑ y ∈ U, g x * f y * tri_conn d p x y = B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [anT_conn_comm]; ring
  have key : ∀ t : ℝ, 0 ≤ Qf * (t * t) + (2 * B) * t + Qg := by
    intro t
    have h := anT_conn_posDef p U (fun x => t * f x + g x)
    have e : ∑ x ∈ U, ∑ y ∈ U, (t * f x + g x) * (t * f y + g y) * tri_conn d p x y =
        ∑ x ∈ U, ∑ y ∈ U, ((t * t) * (f x * f y * tri_conn d p x y) +
          t * (f x * g y * tri_conn d p x y) + t * (g x * f y * tri_conn d p x y) +
          g x * g y * tri_conn d p x y) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e] at h
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [hsym] at h
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith

/-- `τ` is translation invariant: `τ(u + c, v + c) = τ(u, v)`. -/
theorem anT_conn_add_add (p : ℝ) (u v c : Site d) :
    tri_conn d p (u + c) (v + c) = tri_conn d p u v := by
  rw [tbr_conn_sub p (v + c) (u + c), tbr_conn_sub p v u, add_sub_add_right_eq_sub]

/-- `τ ≤ 1`. -/
theorem anT_conn_le_one (p : ℝ) (x y : Site d) : tri_conn d p x y ≤ 1 := by
  unfold tri_conn
  split_ifs
  · exact measureReal_le_one
  · exact zero_le_one

/-- **Cauchy–Schwarz for `⟨f, τ g⟩` with infinite sums**: for finite-valued `f, g ≥ 0`,
`(∑_{a,b} f(a) τ(a,b) g(b))² ≤ (∑_{a,b} f(a) τ(a,b) f(b)) (∑_{a,b} g(a) τ(a,b) g(b))`. -/
theorem anT_tsum_cauchySchwarz (p : ℝ) (f g : Site d → ℝ≥0∞) (hf : ∀ a, f a ≠ ⊤)
    (hg : ∀ a, g a ≠ ⊤) :
    (∑' a : Site d, ∑' b : Site d, f a * ENNReal.ofReal (tri_conn d p a b) * g b) ^ 2 ≤
      (∑' a : Site d, ∑' b : Site d, f a * ENNReal.ofReal (tri_conn d p a b) * f b) *
        (∑' a : Site d, ∑' b : Site d, g a * ENNReal.ofReal (tri_conn d p a b) * g b) := by
  set τ' : Site d → Site d → ℝ≥0∞ := fun a b => ENNReal.ofReal (tri_conn d p a b) with hτ'
  -- finite sums are `ofReal` of real sums
  have hfin : ∀ (U : Finset (Site d)) (u v : Site d → ℝ≥0∞), (∀ a, u a ≠ ⊤) → (∀ a, v a ≠ ⊤) →
      ∑ a ∈ U, ∑ b ∈ U, u a * τ' a b * v b =
        ENNReal.ofReal (∑ a ∈ U, ∑ b ∈ U, (u a).toReal * (v b).toReal * tri_conn d p a b) := by
    intro U u v hu hv
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      have := tri_conn_nonneg d p a b; positivity]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => by have := tri_conn_nonneg d p a b; positivity]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hu a), ENNReal.ofReal_toReal (hv b)]
    simp only [hτ']; ring
  have hle : ∀ (U : Finset (Site d)) (u : Site d → ℝ≥0∞),
      ∑ a ∈ U, ∑ b ∈ U, u a * τ' a b * u b ≤ ∑' a, ∑' b, u a * τ' a b * u b :=
    fun U u => (Finset.sum_le_sum fun a _ => sum_le_tsum U).trans (sum_le_tsum U)
  have hU : ∀ U : Finset (Site d), (∑ a ∈ U, ∑ b ∈ U, f a * τ' a b * g b) ^ 2 ≤
      (∑' a, ∑' b, f a * τ' a b * f b) * (∑' a, ∑' b, g a * τ' a b * g b) := by
    intro U
    refine le_trans ?_ (mul_le_mul' (hle U f) (hle U g))
    rw [hfin U f g hf hg, hfin U f f hf hf, hfin U g g hg hg, ← ENNReal.ofReal_pow
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
        have := tri_conn_nonneg d p a b; positivity),
      ← ENNReal.ofReal_mul (anT_conn_posDef p U _)]
    exact ENNReal.ofReal_le_ofReal (anT_conn_cauchySchwarz p U _ _)
  set F : Site d × Site d → ℝ≥0∞ := fun q => f q.1 * τ' q.1 q.2 * g q.2 with hF
  have hT : ∑' a, ∑' b, f a * τ' a b * g b = ⨆ s : Finset (Site d × Site d), ∑ q ∈ s, F q := by
    rw [← tsum_eq_iSup_sum]
    exact tsum_prod.symm
  change (∑' a, ∑' b, f a * τ' a b * g b) ^ 2 ≤ _
  rw [hT, sq, ENNReal.iSup_mul]
  refine iSup_le fun s => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun s' => ?_
  classical
  set U := (s ∪ s').image Prod.fst ∪ (s ∪ s').image Prod.snd
  have hsub : ∀ t ⊆ s ∪ s', t ⊆ U ×ˢ U := fun t ht q hq =>
    Finset.mem_product.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ht hq)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ht hq))⟩
  calc (∑ q ∈ s, F q) * (∑ q ∈ s', F q) ≤ (∑ q ∈ U ×ˢ U, F q) * (∑ q ∈ U ×ˢ U, F q) :=
        mul_le_mul' (Finset.sum_le_sum_of_subset (hsub s Finset.subset_union_left))
          (Finset.sum_le_sum_of_subset (hsub s' Finset.subset_union_right))
    _ = (∑ a ∈ U, ∑ b ∈ U, f a * τ' a b * g b) ^ 2 := by rw [← sq, Finset.sum_product]
    _ ≤ _ := hU U

theorem anT_ennreal_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  push Not at hc
  exact absurd h (not_le.2 (by rw [sq, sq]; exact ENNReal.mul_lt_mul hc hc))

theorem anT_ennreal_lt_of_sq_lt {a b : ℝ≥0∞} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.2 (pow_le_pow_left' hc 2))

/-- The weighted triangle `Q_h = ∑_{u, u'} (h u τ(0,u)) τ(u,u') (h u' τ(0,u'))`. -/
noncomputable def anT_weightTriangle (d : ℕ) (p : ℝ) (h : Site d → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' u : Site d, ∑' u' : Site d, (h u * ENNReal.ofReal (tri_conn d p (origin d) u)) *
    ENNReal.ofReal (tri_conn d p u u') * (h u' * ENNReal.ofReal (tri_conn d p (origin d) u'))

/-- Translating the weighted form by `c`. -/
theorem anT_weightTriangle_shift (p : ℝ) (h : Site d → ℝ≥0∞) (c : Site d) :
    ∑' b : Site d, ∑' b' : Site d, (h (b - c) * ENNReal.ofReal (tri_conn d p b c)) *
      ENNReal.ofReal (tri_conn d p b b') * (h (b' - c) * ENNReal.ofReal (tri_conn d p b' c)) =
      anT_weightTriangle d p h := by
  have hc : ∀ u : Site d, tri_conn d p (u + c) c = tri_conn d p (origin d) u := fun u => by
    have e : origin d + c = c := by funext i; simp [origin]
    have h := anT_conn_add_add p u (origin d) c
    rw [e] at h
    rw [h, anT_conn_comm]
  unfold anT_weightTriangle
  rw [← (Equiv.addRight c).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← (Equiv.addRight c).tsum_eq]
  refine tsum_congr fun u' => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, hc, anT_conn_add_add]

/-- The tail `∑_{u ∉ S} m(u)` dominates the weighted form with weight `1_{u ∉ S}`. -/
theorem anT_weightTriangle_le_tail (p : ℝ) (S : Finset (Site d)) :
    anT_weightTriangle d p (fun u => if u ∈ S then 0 else 1) ≤
      ∑' u : Site d, (if u ∈ S then 0 else 1) * ∑' u' : Site d,
        ENNReal.ofReal (tri_conn d p (origin d) u) * ENNReal.ofReal (tri_conn d p u u') *
          ENNReal.ofReal (tri_conn d p (origin d) u') := by
  unfold anT_weightTriangle
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u' => ?_
  have h1 : (if u' ∈ S then (0 : ℝ≥0∞) else 1) ≤ 1 := by split_ifs <;> simp
  calc (if u ∈ S then (0 : ℝ≥0∞) else 1) * ENNReal.ofReal (tri_conn d p (origin d) u) *
        ENNReal.ofReal (tri_conn d p u u') *
        ((if u' ∈ S then 0 else 1) * ENNReal.ofReal (tri_conn d p (origin d) u'))
      ≤ (if u ∈ S then (0 : ℝ≥0∞) else 1) * ENNReal.ofReal (tri_conn d p (origin d) u) *
        ENNReal.ofReal (tri_conn d p u u') * (1 * ENNReal.ofReal (tri_conn d p (origin d) u')) := by
        gcongr
    _ = _ := by ring

/-- **The open triangle tends to `0`**: if `∇_p(0) < ∞` (`p ≤ 1`), then for every `ε > 0` there is a
finite set `S` and a bound: `∇_p(c)` is below `ε`-dependent pieces. Concretely: for `p ≤ 1` with
`∇_p(0) < ∞`, every coordinate direction `i` has some `L ≥ 1` with `∇_p(L e_i) < 1`. -/
theorem anT_openTriangle_far_lt_one {p : ℝ} (hp1 : p ≤ 1) (hT : tri_triangle d p < ⊤)
    (i : Fin d) : ∃ L : ℕ, 1 ≤ L ∧ anT_openTriangle d p (coordShift (origin d) i L) < 1 := by
  classical
  set τ' : Site d → Site d → ℝ≥0∞ := fun a b => ENNReal.ofReal (tri_conn d p a b) with hτ'
  have hτ1 : ∀ a b, τ' a b ≤ 1 := fun a b => ENNReal.ofReal_le_one.2 (anT_conn_le_one p a b)
  have hτtop : ∀ a b, τ' a b ≠ ⊤ := fun a b => ENNReal.ofReal_ne_top
  set one : Site d → ℝ≥0∞ := fun _ => 1 with hone
  set Q0 := anT_weightTriangle d p one with hQ0
  have hQ0eq : Q0 = tri_triangle d p := by
    simp only [hQ0, anT_weightTriangle, tri_triangle, hone, one_mul]
    exact tsum_congr fun a => tsum_congr fun b => by rw [anT_conn_comm p (origin d) b]
  have hQ0top : Q0 ≠ ⊤ := by rw [hQ0eq]; exact hT.ne
  -- the bubble is finite, so `τ(0, x) → 0`
  have hbub : ∑' a : Site d, τ' (origin d) a ^ 2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top hQ0top (tsum_le_tsum fun a => ?_)
    refine le_trans ?_ (le_tsum _ a)
    simp only [hone, one_mul, hτ', tri_conn_self hp1, ENNReal.ofReal_one, mul_one, sq, le_refl]
  have hdecay : Tendsto (fun x => τ' (origin d) x) cofinite (𝓝 0) := by
    have h2 := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hbub
    rw [ENNReal.tendsto_nhds_zero] at h2 ⊢
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun x => le_top
    filter_upwards [h2 (ε ^ 2) (by positivity)] with x hx
    exact anT_ennreal_le_of_sq_le hx
  -- the tail of `∇(0)` tends to `0`
  set m : Site d → ℝ≥0∞ := fun u => ∑' u', τ' (origin d) u * τ' u u' * τ' (origin d) u' with hm
  have hmQ : ∑' u, m u = Q0 := by
    simp only [hm, hQ0, anT_weightTriangle, hone, one_mul, hτ']
  set hS : Finset (Site d) → Site d → ℝ≥0∞ := fun S u => if u ∈ S then 0 else 1 with hhS
  have hStop : ∀ S u, hS S u ≠ ⊤ := fun S u => by simp only [hhS]; split_ifs <;> simp
  have htail : Tendsto (fun S : Finset (Site d) => anT_weightTriangle d p (hS S) * Q0) atTop
      (𝓝 0) := by
    have h0 := ENNReal.tendsto_tsum_compl_atTop_zero (f := m) (by rw [hmQ]; exact hQ0top)
    have hle : ∀ S : Finset (Site d), anT_weightTriangle d p (hS S) ≤ ∑' b : {x // x ∉ S}, m b := by
      intro S
      refine (anT_weightTriangle_le_tail p S).trans (le_of_eq ?_)
      rw [show (∑' b : {x // x ∉ S}, m b) = ∑' u, {x | x ∉ S}.indicator m u from
        tsum_subtype {x | x ∉ S} m]
      refine tsum_congr fun u => ?_
      by_cases hu : u ∈ S <;> simp [hu, hm, hτ']
    have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => zero_le) hle
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hQ0top)
  obtain ⟨S, hSsmall⟩ := (htail.eventually (gt_mem_nhds
    (ENNReal.pow_pos (show (0 : ℝ≥0∞) < 1 / 3 by simp) 2))).exists
  have hP1 : ∀ c, (∑' a, ∑' b, (hS S a * τ' (origin d) a) * τ' a b * (one (b - c) * τ' b c))
      < 1 / 3 := by
    intro c
    refine anT_ennreal_lt_of_sq_lt (lt_of_le_of_lt ?_ hSsmall)
    refine (anT_tsum_cauchySchwarz p _ _ (fun a => ENNReal.mul_ne_top (hStop S a) (hτtop _ _))
      (fun b => ENNReal.mul_ne_top ENNReal.one_ne_top (hτtop _ _))).trans (le_of_eq ?_)
    rw [anT_weightTriangle_shift p one c]
    rfl
  have hP2 : ∀ c, (∑' a, ∑' b, (one a * τ' (origin d) a) * τ' a b * (hS S (b - c) * τ' b c))
      < 1 / 3 := by
    intro c
    refine anT_ennreal_lt_of_sq_lt (lt_of_le_of_lt ?_ hSsmall)
    refine (anT_tsum_cauchySchwarz p _ _ (fun a => ENNReal.mul_ne_top ENNReal.one_ne_top
      (hτtop _ _)) (fun b => ENNReal.mul_ne_top (hStop S _) (hτtop _ _))).trans (le_of_eq ?_)
    rw [anT_weightTriangle_shift p (hS S) c, mul_comm]
    rfl
  have hP3 : ∀ c, ∑' a, ∑' b, (if a ∈ S ∧ b - c ∈ S then τ' a b else 0) =
      ∑ a ∈ S, ∑ v ∈ S, τ' a (v + c) := by
    intro c
    rw [tsum_eq_sum (s := S) (fun a ha => by simp [ha])]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← (Equiv.addRight c).tsum_eq, tsum_eq_sum (s := S) (fun v hv => by simp [hv])]
    exact Finset.sum_congr rfl fun v hv => by simp [ha, hv]
  have hlim : Tendsto (fun L : ℕ => ∑ a ∈ S, ∑ v ∈ S, τ' a (v + coordShift (origin d) i L))
      atTop (𝓝 0) := by
    have hinj : Function.Injective (fun L : ℕ => coordShift (origin d) i (L : ℤ)) := by
      intro L L' h
      have := congrFun h i
      simpa [coordShift, origin] using this
    have hcs : Tendsto (fun L : ℕ => coordShift (origin d) i (L : ℤ)) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
    rw [show (0 : ℝ≥0∞) = ∑ a ∈ S, ∑ v ∈ S, 0 by simp]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun v _ => ?_
    have hsh : Tendsto (fun x : Site d => v - a + x) cofinite cofinite :=
      (add_right_injective (v - a)).tendsto_cofinite
    refine (hdecay.comp (hsh.comp hcs)).congr fun L => ?_
    simp only [Function.comp_apply, hτ']
    rw [tbr_conn_sub p (v + _) a]
    congr 2
    abel
  obtain ⟨L, hL1, hLsmall⟩ := ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds
    (show (0 : ℝ≥0∞) < 1 / 3 by simp)))).exists
  refine ⟨L, hL1, ?_⟩
  set c := coordShift (origin d) i (L : ℤ) with hc
  have hdec : anT_openTriangle d p c ≤
      (∑' a, ∑' b, (hS S a * τ' (origin d) a) * τ' a b * (one (b - c) * τ' b c)) +
      (∑' a, ∑' b, (one a * τ' (origin d) a) * τ' a b * (hS S (b - c) * τ' b c)) +
      ∑' a, ∑' b, (if a ∈ S ∧ b - c ∈ S then τ' a b else 0) := by
    unfold anT_openTriangle
    rw [← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    rw [← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun b => ?_
    have hT : τ' (origin d) a * τ' a b * τ' b c ≤ τ' a b := by
      calc τ' (origin d) a * τ' a b * τ' b c ≤ 1 * τ' a b * 1 := by
            gcongr
            · exact hτ1 _ _
            · exact hτ1 _ _
        _ = τ' a b := by ring
    by_cases ha : a ∈ S
    · by_cases hb : b - c ∈ S
      · simp only [hhS, hone, ha, hb, ite_true, and_self, zero_mul, mul_zero, zero_add]
        exact hT
      · simp only [hhS, hone, ha, hb, ite_true, ite_false, and_false, zero_mul, one_mul, zero_add,
          add_zero]
        exact le_rfl
    · simp only [hhS, hone, ha, ite_false, false_and, one_mul, add_zero]
      exact le_add_right le_rfl
  calc anT_openTriangle d p c ≤ _ := hdec
    _ < 1 / 3 + 1 / 3 + 1 / 3 :=
        ENNReal.add_lt_add (ENNReal.add_lt_add (hP1 c) (hP2 c)) (by rw [hP3 c]; exact hLsmall)
    _ = 1 := ENNReal.add_thirds 1

/-- **The open triangle condition holds** (`d ≥ 1`): the triangle condition `∇(p_c) < ∞` gives
`∇_{p_c}(L e_i) < 1` for some `L ≥ 1`. -/
theorem anT_farOpenTriangle (hd : 0 < d) : anT_FarOpenTriangle d := fun hT => by
  obtain ⟨L, hL, h⟩ := anT_openTriangle_far_lt_one (tri_pc_le_one d) hT ⟨0, hd⟩
  exact ⟨⟨0, hd⟩, L, hL, h⟩

/-- **The Aizenman–Newman theorem, unconditionally** (`d ≥ 1`): the triangle condition gives
`χ'(p) ≥ c χ(p)²` in the integrated form of `tri_AizenmanNewmanTheorem`. -/
theorem anT_aizenmanNewmanTheorem_uncond (hd : 0 < d) : tri_AizenmanNewmanTheorem d :=
  anT_aizenmanNewmanTheorem_of_farOpenTriangle hd (anT_farOpenTriangle hd)

/-- **`γ = 1` from the triangle condition alone** (`d ≥ 2`). -/
theorem anT_gamma_eq_one_of_triangleCondition (hd : 2 ≤ d) (hT : tri_TriangleCondition d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_triangle hd (anT_farOpenTriangle (by omega)) hT

end Percolation

end StatMech
