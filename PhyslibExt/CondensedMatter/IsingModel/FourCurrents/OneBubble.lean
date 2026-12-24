/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.Visits
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK2AndQuantitativeSubgraph

/-!
# The one-bubble inequality on finite graphs

For a ferromagnetic Ising model on a finite graph, four different sites `x` and a weight `b ≥ 0`
on the sites, `one_bubble` bounds the truncated four-point function `U₄ ≤ 0` away from zero:

`(∑ z, b z ∏ q, G (x q) z)² ≤ (-U₄ / 2) ∑ z w, b z b w (T₁ z w T₂ z w + T₃ z w T₄ z w)`,

where each `T` is a sum of two products of three two-point functions, one of which is `G z w`
(`k2Tree`). The sum on the right is of the size of one bubble `∑ z w, G z w ²`; the tree graph
bound of Aizenman gives an upper bound on `-U₄` without it.

This is Theorem 4.2 of T. C. Huang, *A one-bubble inequality and non-Gaussian limits of the critical
three-dimensional Ising model* (Hexagon preprint 2612.01421v1, not refereed), with two of the three
pairings of the marks and another constant. A bound of the same form with another proof is equation
(3.8) of Chang, Liu, Ma and Xu (arXiv 2612.02172, not refereed). The bound on two visits
(`Triviality.dce_k2_le`) goes back to Aizenman and Duminil-Copin (Ann. of Math. 194 (2021)).
-/

@[expose] public section

namespace StatMech.Ising.FourCurrents

open Finset
open scoped symmDiff
open StatMech.Sharpness StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising.Triviality

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Name the end points of the edge copies. -/
lemma exists_endsOf (m : ↥G.edgeFinset → ℕ) :
    ∃ u v : Copy G m → V, endsOf u v = endsM G m ∧ ∀ e, u e ≠ v e := by
  refine ⟨fun e => (Quot.out (endsM G m e)).1, fun e => (Quot.out (endsM G m e)).2, ?_, ?_⟩
  · funext e
    exact Quot.out_eq (endsM G m e)
  · intro e h
    refine endsM_not_isDiag G m e ?_
    rw [← Quot.out_eq (endsM G m e)]
    exact h

variable (β : ℝ) (J : Sym2 V → ℝ)

lemma currentSum_eq (A : Finset V) :
    currentSum G β J A = currentSum G β J ∅ * expectationJ G β J A := by
  rw [current_representation, mul_div_cancel₀ _ (currentSum_empty_pos G β J).ne']

/-- Colourings with given sources, summed over the total current. -/
lemma hasSum_sources (S : Colour → Finset V) :
    HasSum (fun m => weight G β J (ofEdgeFun G m) * pairCount (endsM G m) S fun _ _ => True)
      (currentSum G β J ∅ ^ 4 * ∏ q, expectationJ G β J (S q)) := by
  classical
  have h := hasSum_colourings G β J S fun _ _ => True
  have e : ∀ (A B : Finset V) (i : DecidablePred fun _ : Current V => True),
      @Triviality.doubleCurrentEventSum V _ _ G _ β J A B (fun _ => True) i
        = currentSum G β J A * currentSum G β J B := fun A B i => by
    rw [← dce_true_ws]
    congr!
  have h' : (∏ q, expectationJ G β J (S q)) * currentSum G β J ∅ ^ 4
      = ∏ q, currentSum G β J (S q) := by
    rw [Finset.prod_congr rfl fun q _ => currentSum_eq G β J (S q), Finset.prod_mul_distrib,
      Finset.prod_const, mul_comm]
    rfl
  convert h using 1
  rw [mul_comm, h']
  simp only [Fintype.prod_prod_type, Fintype.prod_bool]
  refine Eq.trans ?_ (congrArg₂ (· * ·) (e _ _ _).symm (e _ _ _).symm)
  ring

/-! ### Meeting colourings and the Ursell function -/

omit [Fintype V] in
lemma marks_eq_quadSrc {x : Colour → V} (hx : Function.Injective x) :
    marks x = quadSrc (x (false, false)) (x (true, false)) (x (false, true)) (x (true, true)) := by
  have hne : ∀ {i j : Colour}, i ≠ j → x i ≠ x j := fun h h' => h (hx h')
  rw [quadSrc, pairSrc_of_ne (hne (by decide)), pairSrc_of_ne (hne (by decide)), marks,
    show (univ : Finset Colour) = {(false, false), (true, false)} ∆ {(false, true), (true, true)}
      from by decide, Finset.image_symmDiff _ _ hx]
  simp [Finset.image_insert]

lemma markSet_split_eq {x : Colour → V} (hx : Function.Injective x) {h i j : Colour}
    (h0 : ({k | split h k = (false, false)} : Finset Colour) = {(false, false), h})
    (h1 : ({k | split h k = (true, false)} : Finset Colour) = {i, j})
    (hh : (false, false) ≠ h) (hij : i ≠ j) :
    markSet x (split h) (false, false) = pairSrc (x (false, false)) (x h)
      ∧ markSet x (split h) (true, false) = pairSrc (x i) (x j) := by
  have hne : ∀ {i j : Colour}, i ≠ j → x i ≠ x j := fun h h' => h (hx h')
  rw [markSet_eq_image hx, markSet_eq_image hx, h0, h1, pairSrc_of_ne (hne hh),
    pairSrc_of_ne (hne hij)]
  simp [Finset.image_insert]

/-- **The sum over the total current of the number of meeting colourings is `-U₄ / 2`**, up to the
normalisation. -/
theorem hasSum_meetCount {x : Colour → V} (hx : Function.Injective x)
    (u v : ∀ m : ↥G.edgeFinset → ℕ, Copy G m → V)
    (huv : ∀ m, endsOf (u m) (v m) = endsM G m ∧ ∀ e, u m e ≠ v m e) :
    HasSum (fun m => weight G β J (ofEdgeFun G m) * meetCount (u m) (v m) x)
      (currentSum G β J ∅ ^ 4 * (-ursell4 G β J (x (false, false)) (x (true, false))
        (x (false, true)) (x (true, true)) / 2)) := by
  have key : ∀ p : Colour → Colour,
      HasSum (fun m => weight G β J (ofEdgeFun G m) * colourCount (u m) (v m) x p)
        (currentSum G β J ∅ ^ 4 * ∏ q, expectationJ G β J (markSet x p q)) := fun p => by
    refine (hasSum_sources G β J (markSet x p)).congr_fun fun m => ?_
    rw [colourCount_eq (huv m).2, (huv m).1]
  have hZ : expectationJ G β J ∅ = 1 := by
    rw [current_representation, div_self (currentSum_empty_pos G β J).ne']
  have hL := key together
  have h1 := key (split (true, false))
  have h2 := key (split (false, true))
  have h3 := key (split (true, true))
  obtain ⟨-, -, a1, b1⟩ := markSet_split hx (true, false)
  obtain ⟨-, -, a2, b2⟩ := markSet_split hx (false, true)
  obtain ⟨-, -, a3, b3⟩ := markSet_split hx (true, true)
  obtain ⟨c1, d1⟩ := markSet_split_eq hx (h := (true, false)) (i := (false, true))
    (j := (true, true)) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c2, d2⟩ := markSet_split_eq hx (h := (false, true)) (i := (true, false))
    (j := (true, true)) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c3, d3⟩ := markSet_split_eq hx (h := (true, true)) (i := (true, false))
    (j := (false, true)) (by decide) (by decide) (by decide) (by decide)
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, a1, b1, c1, d1, a2, b2, c2, d2, a3, b3, c3,
    d3, hZ, markSet_together hx, marks_eq_quadSrc hx, Prod.mk.injEq, Bool.true_eq_false,
    and_false, and_true, ite_true, ite_false, one_mul] at hL h1 h2 h3
  have h := (((h1.add h2).add h3).sub hL).div_const 2
  convert h using 1
  · funext m
    have h := colourCount_together_add (huv m).2 hx
    have h' : (colourCount (u m) (v m) x together + 2 * meetCount (u m) (v m) x : ℝ)
        = colourCount (u m) (v m) x (split (true, false))
          + colourCount (u m) (v m) x (split (false, true))
          + colourCount (u m) (v m) x (split (true, true)) := by exact_mod_cast h
    linear_combination weight G β J (ofEdgeFun G m) / 2 * h'
  · unfold ursell4 fourPt twoPt
    ring

/-! ### Pairs of visits -/

/-- The bound on the pairs of visits, for one way to pair the marks. -/
noncomputable def treePairs (y : Colour → V) (b : V → ℝ) : ℝ :=
  ∑ z, ∑ w, b z * b w * (k2Tree G β J (y (false, false)) (y (true, false)) z w
    * k2Tree G β J (y (false, true)) (y (true, true)) z w)

variable {β J} in
/-- **Pairs of visits, summed over the total current.** -/
theorem hasSum_visitPairs (hβ : 0 ≤ β) (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (y : Colour → V)
    {b : V → ℝ} (hb : ∀ z, 0 ≤ b z) :
    ∃ s ≤ currentSum G β J ∅ ^ 4 * treePairs G β J y b,
      HasSum (fun m => weight G β J (ofEdgeFun G m) * visitPairs (endsM G m) y b) s := by
  classical
  set P : V → V → Bool → Current V → Prop := fun z w a n =>
    CurrentConnected G n (y (false, a)) z ∧ CurrentConnected G n (y (false, a)) w with hP
  set D : V → V → Bool → ℝ := fun z w a =>
    Triviality.doubleCurrentEventSum G β J (pairing y (false, a)) (pairing y (true, a))
      (P z w a) with hD
  have hD0 : ∀ z w a, 0 ≤ D z w a := fun z w a =>
    doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _
  have hD1 : ∀ z w a, D z w a
      ≤ currentSum G β J ∅ ^ 2 * k2Tree G β J (y (false, a)) (y (true, a)) z w := fun z w a => by
    have := dce_k2_le G hβ hJ (y (false, a)) (y (true, a)) z w
    cases a <;> (simp only [k2Tree]; exact this)
  refine ⟨∑ z, ∑ w, b z * b w * (D z w false * D z w true), ?_, ?_⟩
  · unfold treePairs
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul (hD1 z w false) (hD1 z w true) (hD0 z w true)
      ((hD0 z w false).trans (hD1 z w false))
    calc b z * b w * (D z w false * D z w true) ≤ b z * b w * _ :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (hb z) (hb w))
      _ = _ := by ring
  · unfold visitPairs
    have h : ∀ z w, HasSum (fun m => b z * b w * (weight G β J (ofEdgeFun G m)
        * pairCount (endsM G m) (pairing y)
          fun a K => Visit (endsM G m) y z a K ∧ Visit (endsM G m) y w a K))
        (b z * b w * (D z w false * D z w true)) := fun z w => by
      refine HasSum.mul_left _ ?_
      have h := hasSum_colourings G β J (pairing y) (P z w)
      convert h using 4
      simp only [hP, Visit, connK_iff]
    refine (hasSum_sum fun z _ => hasSum_sum fun w _ => h z w).congr_fun fun m => ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring

/-! ### The inequality -/

/-- Cauchy–Schwarz for sums of series. -/
lemma sq_le_mul_of_hasSum {ι : Type*} {f g h : ι → ℝ} {a b c : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (hh : HasSum h c) (hg0 : ∀ i, 0 ≤ g i) (hh0 : ∀ i, 0 ≤ h i)
    (hle : ∀ i, f i ^ 2 ≤ g i * h i) : a ^ 2 ≤ b * c :=
  le_of_tendsto_of_tendsto' (Filter.Tendsto.pow hf 2) (Filter.Tendsto.mul hg hh) fun s =>
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => hg0 i) (fun i _ => hh0 i)
      fun i _ => hle i

variable {β J} in
/-- **The one-bubble inequality** on a finite graph. -/
theorem one_bubble (hβ : 0 ≤ β) (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {x : Colour → V}
    (hx : Function.Injective x) {b : V → ℝ} (hb : ∀ z, 0 ≤ b z) :
    (∑ z, b z * ∏ q, twoPt G β J (x q) z) ^ 2
      ≤ -ursell4 G β J (x (false, false)) (x (true, false)) (x (false, true)) (x (true, true)) / 2
        * (treePairs G β J x b + treePairs G β J (flip x) b) := by
  choose u v huv using exists_endsOf G
  have hZ := pow_pos (currentSum_empty_pos G β J) 4
  have hw : ∀ m, 0 ≤ weight G β J (ofEdgeFun G m) := fun m => weight_nonneg_of_ferro G hβ hJ _
  have hf : HasSum (fun m => weight G β J (ofEdgeFun G m)
      * ∑ z, b z * pairCount (endsM G m) (star x z) fun _ _ => True)
      (currentSum G β J ∅ ^ 4 * ∑ z, b z * ∏ q, twoPt G β J (x q) z) := by
    have h := hasSum_sum (s := univ) fun z _ => (hasSum_sources G β J (star x z)).mul_left (b z)
    convert h using 1
    · funext m
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold star twoPt
      ring
  obtain ⟨s, hs, hsum⟩ := hasSum_visitPairs G hβ hJ x hb
  obtain ⟨s', hs', hsum'⟩ := hasSum_visitPairs G hβ hJ (flip x) hb
  have hq : ∀ (m) (y : Colour → V), 0 ≤ visitPairs (endsM G m) y b := fun m y =>
    Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (hb z) (hb w)) (Nat.cast_nonneg _)
  have h := sq_le_mul_of_hasSum hf (hasSum_meetCount G β J hx u v huv) (hsum.add hsum')
    (fun m => mul_nonneg (hw m) (Nat.cast_nonneg _))
    (fun m => add_nonneg (mul_nonneg (hw m) (hq m _)) (mul_nonneg (hw m) (hq m _)))
    fun m => by
      have h := sq_visits_le (huv m).2 hx hb
      rw [(huv m).1] at h
      calc _ = weight G β J (ofEdgeFun G m) ^ 2 * _ := mul_pow _ _ _
        _ ≤ weight G β J (ofEdgeFun G m) ^ 2 * _ :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
  have hU : 0 ≤ -ursell4 G β J (x (false, false)) (x (true, false)) (x (false, true))
      (x (true, true)) / 2 := by
    have := lebowitz_ursell4_nonpos G hβ hJ (x (false, false)) (x (true, false)) (x (false, true))
      (x (true, true))
    linarith
  refine le_of_mul_le_mul_left ?_ (mul_pos hZ hZ)
  calc _ = (currentSum G β J ∅ ^ 4 * ∑ z, b z * ∏ q, twoPt G β J (x q) z) ^ 2 := by ring
    _ ≤ _ := h
    _ ≤ (currentSum G β J ∅ ^ 4 * (-ursell4 G β J (x (false, false)) (x (true, false))
        (x (false, true)) (x (true, true)) / 2)) * (currentSum G β J ∅ ^ 4 * treePairs G β J x b
          + currentSum G β J ∅ ^ 4 * treePairs G β J (flip x) b) :=
        mul_le_mul_of_nonneg_left (add_le_add hs hs') (mul_nonneg hZ.le hU)
    _ = _ := by ring

end StatMech.Ising.FourCurrents
