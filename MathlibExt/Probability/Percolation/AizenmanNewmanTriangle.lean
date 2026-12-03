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
The box inequality is a **named proposition here**, the probabilistic core of the
Aizenman–Newman argument (Aizenman–Newman 1984, Section 6). This file proves everything
downstream of it:

* `anT_le_inv_sub_inv_of_increment`: a Dini-derivative comparison turning the one-step lower
  bound into the integrated form `(κ - w)(q - p) ≤ 1/f(p) - 1/f(q)` (the one-step bound loses a
  factor `f(p)/f(q)` that continuity removes);
* `anT_incrementLowerBound_of_box`: the one-step lower bound from the box inequality;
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
- `anT_BoxDerivLowerBound` : the named box inequality (not proved here)
- `anT_incrementLowerBound_of_box` : the one-step lower bound from the box inequality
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

/-- **The Aizenman–Newman box inequality** (named, **not proved here**): for `0 ≤ t < p_c`,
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

end Percolation

end StatMech
