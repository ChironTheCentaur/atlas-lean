/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.OneBubble
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GaussianMomentBound

/-!
# The one-bubble inequality at the critical point

The one-bubble inequality of `OneBubble`, on the critical free state of the nearest-neighbour Ising
model on `ℤ^d`, `d ≥ 3` (`critical_one_bubble`). The finite boxes with free boundary converge to
this state, and both sides of the inequality involve finitely many correlations.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open scoped symmDiff
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Sharpness
open StatMech.Ising.Scaling.Transfer
open StatMech.Ising.FourCurrents hiding Site star flip

variable {d : ℕ}

/-- Two products of three two-point functions, the walks `a, z, w, b` and `a, w, z, b`. -/
def treeKernel {S : Type*} (g : S → S → ℝ) (a b z w : S) : ℝ :=
  g a z * g z w * g w b + g a w * g w z * g z b

/-- The right side of the one-bubble inequality for the two-point function `g`. -/
noncomputable def bubbleSum {S : Type*} (g : S → S → ℝ) (x : Colour → S) (b : S → ℝ)
    (B : Finset S) : ℝ :=
  ∑ z ∈ B, ∑ w ∈ B, b z * b w *
    (treeKernel g (x (false, false)) (x (true, false)) z w
        * treeKernel g (x (false, true)) (x (true, true)) z w
      + treeKernel g (x (false, false)) (x (false, true)) z w
        * treeKernel g (x (true, false)) (x (true, true)) z w)

/-- The truncated four-point function in terms of the correlations `c`. -/
noncomputable def ursellOf {S : Type*} [DecidableEq S] (c : Finset S → ℝ) (x : Colour → S) : ℝ :=
  c (quadSrc (x (false, false)) (x (true, false)) (x (false, true)) (x (true, true)))
    - c (pairSrc (x (false, false)) (x (true, false)))
      * c (pairSrc (x (false, true)) (x (true, true)))
    - c (pairSrc (x (false, false)) (x (false, true)))
      * c (pairSrc (x (true, false)) (x (true, true)))
    - c (pairSrc (x (false, false)) (x (true, true)))
      * c (pairSrc (x (true, false)) (x (false, true)))

/-- The free correlations at the critical point in the box of radius `n`. -/
noncomputable def boxCorr (d n : ℕ) (A : Finset (Site d)) : ℝ :=
  ∫ ω, spinProd A ω ∂(freeMeasure d n (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))

lemma twoPt_box {n : ℕ} (a b : {v // v ∈ boxFinset d n}) :
    twoPt (graphS d (boxFinset d n)) (Ising.betaC d) (fun _ => 1) a b
      = boxCorr d n (pairSrc a.1 b.1) := by
  rw [boxCorr, integral_freeMeasure_eq_expectationJ _ (pairSrc_subset a.2 b.2), ← subtype_pairSrc]
  rfl

lemma ursell4_box {n : ℕ} (x : Colour → {v // v ∈ boxFinset d n}) :
    ursell4 (graphS d (boxFinset d n)) (Ising.betaC d) (fun _ => 1) (x (false, false))
      (x (true, false)) (x (false, true)) (x (true, true))
      = ursellOf (boxCorr d n) fun q => (x q).1 := by
  unfold ursell4 ursellOf
  simp only [twoPt_box]
  congr 3
  rw [boxCorr, integral_freeMeasure_eq_expectationJ, fourPt, quadSrc, quadSrc, subtype_pairSrc
    (x (false, false)), subtype_symmDiff_pairSrc]
  intro y hy
  rcases Finset.mem_symmDiff.mp hy with ⟨h, _⟩ | ⟨h, _⟩
  · exact pairSrc_subset (x _).2 (x _).2 h
  · exact pairSrc_subset (x _).2 (x _).2 h

lemma sum_box {n : ℕ} {B : Finset (Site d)} (hB : B ⊆ boxFinset d n) (F : Site d → ℝ) :
    ∑ z : {v // v ∈ boxFinset d n}, (if z.1 ∈ B then F z.1 else 0) = ∑ z ∈ B, F z := by
  rw [Finset.sum_coe_sort (boxFinset d n) fun z => if z ∈ B then F z else 0,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB]

/-- The one-bubble inequality in a box with free boundary. -/
lemma box_one_bubble {n : ℕ} {x : Colour → Site d} (hx : Function.Injective x) {b : Site d → ℝ}
    (hb : ∀ z, 0 ≤ b z) {B : Finset (Site d)} (hB : B ⊆ boxFinset d n)
    (hxn : ∀ q, x q ∈ boxFinset d n) :
    (∑ z ∈ B, b z * ∏ q, boxCorr d n (pairSrc (x q) z)) ^ 2
      ≤ -ursellOf (boxCorr d n) x / 2
        * bubbleSum (fun y z => boxCorr d n (pairSrc y z)) x b B := by
  classical
  have h := one_bubble (graphS d (boxFinset d n)) (betaC_nonneg d) (J := fun _ => 1)
    (fun _ _ => zero_le_one) (x := fun q => ⟨x q, hxn q⟩)
    (fun i j hij => hx (congrArg Subtype.val hij))
    (b := fun z => if z.1 ∈ B then b z.1 else 0)
    (fun z => by split_ifs; exacts [hb _, le_rfl])
  have h4 := ursell4_box (d := d) (n := n) fun q => ⟨x q, hxn q⟩
  simp only at h4
  rw [h4] at h
  convert h using 2
  · rw [← sum_box hB]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [twoPt_box, ite_mul, zero_mul]
  · unfold treePairs bubbleSum
    rw [← Finset.sum_add_distrib, ← sum_box hB]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    by_cases hz : z.1 ∈ B
    · rw [ite_eq_left hz, ← sum_box hB]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w.1 ∈ B
      · simp only [hz, hw, ite_true, k2Tree, twoPt_box, treeKernel, FourCurrents.flip]
        ring
      · simp [hw]
    · simp [hz]

/-- **The one-bubble inequality** for the critical free state on `ℤ^d`. -/
theorem critCorr_one_bubble {x : Colour → Site d} (hx : Function.Injective x) {b : Site d → ℝ}
    (hb : ∀ z, 0 ≤ b z) (B : Finset (Site d)) :
    (∑ z ∈ B, b z * ∏ q, critCorr d (pairSrc (x q) z)) ^ 2
      ≤ -ursellOf (critCorr d) x / 2
        * bubbleSum (fun y z => critCorr d (pairSrc y z)) x b B := by
  have ht : ∀ A : Finset (Site d), Tendsto (fun n => boxCorr d n A) atTop (𝓝 (critCorr d A)) :=
    fun A => tendsto_freeBox A
  have hU : Tendsto (fun n => ursellOf (boxCorr d n) x) atTop (𝓝 (ursellOf (critCorr d) x)) :=
    (((ht _).sub ((ht _).mul (ht _))).sub ((ht _).mul (ht _))).sub ((ht _).mul (ht _))
  have hT : ∀ a b z w, Tendsto (fun n => treeKernel (fun y z => boxCorr d n (pairSrc y z)) a b z w)
      atTop (𝓝 (treeKernel (fun y z => critCorr d (pairSrc y z)) a b z w)) := fun a b z w =>
    (((ht _).mul (ht _)).mul (ht _)).add (((ht _).mul (ht _)).mul (ht _))
  have hS : Tendsto (fun n => bubbleSum (fun y z => boxCorr d n (pairSrc y z)) x b B) atTop
      (𝓝 (bubbleSum (fun y z => critCorr d (pairSrc y z)) x b B)) :=
    tendsto_finsetSum B fun z _ => tendsto_finsetSum B fun w _ => Tendsto.const_mul _
      (((hT _ _ _ _).mul (hT _ _ _ _)).add ((hT _ _ _ _).mul (hT _ _ _ _)))
  refine le_of_tendsto_of_tendsto
    ((tendsto_finsetSum B fun z _ => (tendsto_finsetProd univ fun q _ => ht _).const_mul _).pow 2)
    ((hU.neg.div_const 2).mul hS) ?_
  filter_upwards [eventually_subset_boxFinset B, eventually_subset_boxFinset (univ.image x)]
    with n h1 h2
  exact box_one_bubble hx hb h1 fun q => h2 (Finset.mem_image_of_mem x (Finset.mem_univ q))

lemma critCorr_pairSrc (hd : 2 < d) (x y : Site d) :
    critCorr d (pairSrc x y) = critG d (x - y) := by
  rw [criticalTwoPoint_eq_integral hd, critCorr]
  simp only [spinProd_pairSrc]

/-- **The one-bubble inequality at the critical point**, in terms of `G = critG d`. -/
theorem critical_one_bubble (hd : 2 < d) {x : Colour → Site d} (hx : Function.Injective x)
    {b : Site d → ℝ} (hb : ∀ z, 0 ≤ b z) (B : Finset (Site d)) :
    (∑ z ∈ B, b z * ∏ q, critG d (x q - z)) ^ 2
      ≤ -ursellOf (critCorr d) x / 2 * bubbleSum (fun y z => critG d (y - z)) x b B := by
  have h := critCorr_one_bubble hx hb B
  simpa only [critCorr_pairSrc hd] using h

end StatMech.Ising.Scaling.Field
