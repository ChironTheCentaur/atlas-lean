/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleRussoBK
public import MathlibExt.Probability.Percolation.SurfaceReassembly
public import MathlibExt.Probability.Percolation.TranslationInvariance
public import MathlibExt.Probability.Configuration.CylinderDeriv

/-!
# The Russo–BK bound `χ' ≤ 2d χ²` and unconditional `γ ≥ 1`

For Bernoulli bond percolation on `ℤ^d` (`d ≥ 1`) and `0 ≤ p ≤ q < p_c`, this file proves the
increment bound `χ(q) - χ(p) ≤ 2d (q - p) χ(q)²` (`tri_chiIncrementBound`). With the reductions of
`TriangleExponents` this makes the Russo–BK bound and `γ ≥ 1` unconditional for `d ≥ 2`, and
leaves the Aizenman–Newman theorem as the only hypothesis of `γ = 1` under the triangle condition.

## i. Overview

On the box `Λ_n` the susceptibility `χ_n(t) = ∑_{x ∈ Λ_n} ℙ_t(0 ↔ x inside Λ_n)` is a polynomial
in `t`. Russo's formula (`hasDerivAt_realProb_cylinder_pivotal`) writes `χ_n'(t)` as the sum of
the probabilities that an edge of `Λ_n` is pivotal, and these finite weights are the lattice
pivotal probabilities (`tbr_pivotalProb_eq`). An edge `{a, b}` is pivotal for `{0 ↔ x}` with
probability at most `τ(0,a) τ(b,x) + τ(0,b) τ(a,x)` by BK (`trb_pivotal_prob_le`); non-edges are
never pivotal. Summing over unordered edges gives one term per oriented edge, translation
invariance bounds the `x`-sum by `χ`, and the degree `2d` gives `χ_n'(t) ≤ 2d χ(t)²`. The mean
value theorem on `[p, q]` and monotonicity of `χ` give the bound for `χ_n`, and the box limit
`χ_n(q) → χ(q)` (with `χ_n(p) ≤ χ(p)`) passes it to `χ`.

## ii. Key results

- `tbr_pivotalProb_eq` : finite pivotal weights of a cylinder event are lattice probabilities
- `tbr_sum_pivotal_le` : summed over the edges of `S`, one BK term per oriented edge
- `tbr_hasDerivAt_chiBox`, `tbr_deriv_chiBox_le` : Russo's formula and `χ_n' ≤ 2d χ²`
- `tbr_chiBox_increment` : `χ_n(q) - χ_n(p) ≤ 2d (q - p) χ(q)²`
- `tbr_exists_chiBox_ge` : box limit `χ(q) - ε ≤ χ_n(q)` for some `n`
- `tri_chiIncrementBound` : `χ(q) - χ(p) ≤ 2d (q - p) χ(q)²`, unconditional for `d ≥ 1`
- `tri_russoBKBound` : `χ(p)⁻¹ - χ(q)⁻¹ ≤ 2d (q - p)`
- `tri_gamma_ge_one_uncond` : `γ ≥ 1` for `d ≥ 2`, no hypotheses
- `tri_gamma_eq_one_of_triangle_AN` : `γ = 1` from the triangle condition and Aizenman–Newman

## iii. Table of contents

- A. Pivotal weights on the box are lattice probabilities
- B. Translation invariance and the lattice degree
- C. Exhausting `ℤ^d` by boxes
- D. Russo's formula and the BK bound on a box
- E. The mean value theorem and the box limit
- F. The increment bound and unconditional `γ ≥ 1`

## iv. References

- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation models*,
  J. Stat. Phys. 36 (1984) 107–143
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Sections 2.4 and 6.3
- L. Russo, *On the critical percolation probabilities*, Z. Wahrsch. Verw. Gebiete 56 (1981),
  229–237
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Pivotal weights on the box are lattice probabilities -/

/-- Restricting to `F` commutes with opening a coordinate of `F`. -/
theorem tbr_restrict_setOpen {E : Type*} [DecidableEq E] (F : Finset E) {e : E} (he : e ∈ F)
    (ω : ConfigSpace E) : F.restrict (setOpen e ω) = setOpen ⟨e, he⟩ (F.restrict ω) := by
  funext j
  by_cases hj : (j : E) = e
  · have : j = ⟨e, he⟩ := Subtype.ext hj
    subst this
    simp [setOpen, Finset.restrict]
  · have hj' : j ≠ ⟨e, he⟩ := fun h => hj (congrArg Subtype.val h)
    simp [setOpen, Finset.restrict, Function.update_of_ne hj, Function.update_of_ne hj']

/-- Restricting to `F` commutes with closing a coordinate of `F`. -/
theorem tbr_restrict_setClosed {E : Type*} [DecidableEq E] (F : Finset E) {e : E} (he : e ∈ F)
    (ω : ConfigSpace E) : F.restrict (setClosed e ω) = setClosed ⟨e, he⟩ (F.restrict ω) := by
  funext j
  by_cases hj : (j : E) = e
  · have : j = ⟨e, he⟩ := Subtype.ext hj
    subst this
    simp [setClosed, Finset.restrict]
  · have hj' : j ≠ ⟨e, he⟩ := fun h => hj (congrArg Subtype.val h)
    simp [setClosed, Finset.restrict, Function.update_of_ne hj, Function.update_of_ne hj']

/-- **Pivotal weights are probabilities.** For an event `A` depending only on the coordinates in
`F` and `e ∈ F`, the finite pivotal weight of `e` for the projection of `A` is the probability
that `e` is pivotal for `A`. -/
theorem tbr_pivotalProb_eq {E : Type*} [Countable E] [DecidableEq E] (p : ℝ≥0) (hp : p ≤ 1)
    (A : Set (ConfigSpace E)) (F : Finset E)
    (hA : _root_.DependsOn (A.indicator (fun _ => (1 : ℝ))) (F : Set E)) {e : E} (he : e ∈ F) :
    pivotalProb (p : ℝ) (F.restrict '' A) ⟨e, he⟩ =
      (bernoulliProductMeasure (E := E) p hp).real {ω | IsPivotal e A ω} := by
  set B := F.restrict '' A
  have hAB : A = cylinder F B := eq_cylinder_restrict_image A F hA
  have hset : {ω | IsPivotal e A ω} = cylinder F {η | IsPivotal ⟨e, he⟩ B η} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_cylinder, IsPivotal]
    rw [hAB]
    simp only [mem_cylinder, tbr_restrict_setOpen F he, tbr_restrict_setClosed F he]
  rw [hset, realProb_cylinder, finiteRealProb_eq_prob]
  rfl

/-- An unordered pair of non-adjacent sites is never pivotal for a connection event inside `S`:
it is not an edge of the lattice. -/
theorem tbr_not_pivotal_of_not_adj {S : Set (Site d)} {o x a b : Site d}
    (hab : ¬ (hypercubicLattice d).Adj a b) (ω : ConfigSpace (Sym2 (Site d))) :
    ¬ IsPivotal s(a, b) (withinConnEvent d S o x) ω := by
  have hG : openSubgraph d (setOpen s(a, b) ω) = openSubgraph d (setClosed s(a, b) ω) := by
    ext u v
    simp only [openSubgraph_adj]
    refine and_congr_right fun huv => ?_
    have hne : s(u, v) ≠ s(a, b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab huv
      · exact hab huv.symm
    simp [setOpen, setClosed, Function.update_of_ne hne]
  intro h
  apply h
  simp only [withinConnEvent, ConnectedWithin, openSubgraphInduce, Set.mem_ofPred_eq, hG]

/-! ## B. Translation invariance and the lattice degree -/

/-- **Translation invariance of connections.** `ℙ_p(y ↔ x) = ℙ_p(0 ↔ x - y)`. -/
theorem tbr_conn_sub (p : ℝ) (x y : Site d) :
    tri_conn d p y x = tri_conn d p (origin d) (x - y) := by
  unfold tri_conn
  split_ifs with hp
  · set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp
    set g : Multiplicative (Site d) := Multiplicative.ofAdd (-y)
    have hpres : MeasurePreserving (ConfigSpace.shift g) μ μ :=
      bernoulli_translationInvariant (G := Multiplicative (Site d)) p.toNNReal hp g
    have hset : {ω : ConfigSpace (Sym2 (Site d)) | Connected d ω y x} =
        ConfigSpace.shift g ⁻¹' {ω | Connected d ω (origin d) (x - y)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have hgy : g • y = origin d := by funext i; change -y i + y i = (0 : ℤ); ring
      have hgx : g • x = x - y := by funext i; change -y i + x i = x i - y i; ring
      rw [← hgy, ← hgx, connected_shift]
    rw [hset, hpres.measureReal_preimage (measurableSet_connected _ _).nullMeasurableSet]
  · rfl

/-- **Sums over a finite set of a translate are at most `χ`.** -/
theorem tbr_sum_conn_le_chi (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (S : Finset (Site d)) (y : Site d) :
    ∑ x ∈ S, tri_conn d p y x ≤ tri_chi d p := by
  have hinj : Set.InjOn (fun x : Site d => x - y) S := fun a _ b _ h => sub_left_inj.mp h
  calc ∑ x ∈ S, tri_conn d p y x = ∑ z ∈ S.image (fun x => x - y), tri_conn d p (origin d) z := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun x _ => tbr_conn_sub p x y
    _ ≤ tri_chi d p :=
        (tri_summable_conn hd hp0 hp).sum_le_tsum _ (fun z _ => tri_conn_nonneg d p _ z)

open scoped Classical in
/-- **The lattice degree is `2d`.** For `f ≥ 0`, `∑_{b ∈ S, b ~ a} f(b) ≤ ∑_{i, ±} f(a ± e_i)`. -/
theorem tbr_sum_adj_le (S : Finset (Site d)) (a : Site d) (f : Site d → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ b ∈ S, (if (hypercubicLattice d).Adj a b then f b else 0) ≤
      ∑ t : Fin d × Bool, f (coordShift a t.1 (stepSign t.2)) := by
  rw [← Finset.sum_filter]
  calc ∑ b ∈ S.filter (fun b => (hypercubicLattice d).Adj a b), f b
      ≤ ∑ b ∈ (Finset.univ : Finset (Fin d × Bool)).image
          (fun t => coordShift a t.1 (stepSign t.2)), f b := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _)
        intro b hb
        obtain ⟨i, s, rfl⟩ := adj_coordShift_sr a b (Finset.mem_filter.mp hb).2
        exact Finset.mem_image.mpr ⟨(i, s), Finset.mem_univ _, rfl⟩
    _ ≤ _ := Finset.sum_image_le_of_nonneg (fun _ _ => hf _)

/-! ## C. Exhausting `ℤ^d` by boxes -/

/-- Connections inside `S` persist inside any larger `S'`. -/
theorem tbr_withinConnEvent_mono {S S' : Set (Site d)} (h : S ⊆ S') (o x : Site d) :
    withinConnEvent d S o x ⊆ withinConnEvent d S' o x := by
  rintro ω ⟨ho, hx, hc⟩
  exact ⟨h ho, h hx, hc.map (SimpleGraph.induceHomOfLE (openSubgraph d ω) h).toHom⟩

/-- An open walk whose sites lie in `S` connects its endpoints inside `S`. -/
theorem tbr_reachable_induce {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} :
    ∀ {a b : Site d} (w : (openSubgraph d ω).Walk a b) (hs : ∀ v ∈ w.support, v ∈ S),
      (openSubgraphInduce d ω S).Reachable ⟨a, hs a w.start_mem_support⟩
        ⟨b, hs b w.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj w', hs => by
      have hs' : ∀ z ∈ w'.support, z ∈ S := fun z hz =>
        hs z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
      have h1 : (openSubgraphInduce d ω S).Adj ⟨_, hs _ (SimpleGraph.Walk.start_mem_support _)⟩
          ⟨_, hs' _ w'.start_mem_support⟩ := hadj
      exact h1.reachable.trans (tbr_reachable_induce w' hs')

/-- An open connection lies in a box: its endpoints are connected inside `Λ_n` for some `n`. -/
theorem tbr_exists_box {ω : ConfigSpace (Sym2 (Site d))} {o x : Site d}
    (h : Connected d ω o x) : ∃ n, ω ∈ withinConnEvent d (box d n) o x := by
  classical
  obtain ⟨w⟩ := h
  refine ⟨w.support.toFinset.sup supNorm, ?_⟩
  have hs : ∀ v ∈ w.support, v ∈ box d (w.support.toFinset.sup supNorm) := fun v hv =>
    supNorm_le_iff.mp (Finset.le_sup (f := supNorm) (List.mem_toFinset.mpr hv))
  exact ⟨_, _, tbr_reachable_induce w hs⟩

/-! ## D. Russo's formula and the BK bound on a box -/

/-- Connections inside `S` are lattice connections: `ℙ_p(o ↔ x inside S) ≤ τ_p(o, x)`. -/
theorem tbr_within_le_conn {p : ℝ} (hp1 : p ≤ 1) (hp' : p.toNNReal ≤ 1) (S : Set (Site d))
    (o x : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp').real
      (withinConnEvent d S o x) ≤ tri_conn d p o x := by
  rw [tri_conn_of_le_one hp1]
  exact measureReal_mono fun ω ⟨_, _, hc⟩ => ConnectedWithin.connected hc

open scoped Classical in
/-- **Summing pivotal probabilities over the edges of `S`.** Each edge `{a, b}` of the lattice
is pivotal for `{o ↔ x inside S}` with probability at most `τ(o,a) τ(b,x) + τ(o,b) τ(a,x)`;
summing over unordered edges gives one term per oriented edge. -/
theorem tbr_sum_pivotal_le (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (o x : Site d) :
    ∑ e ∈ edgesWithinFinset S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | IsPivotal e (withinConnEvent d (S : Set (Site d)) o x) ω} ≤
      ∑ q ∈ S ×ˢ S, (if (hypercubicLattice d).Adj q.1 q.2 then
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d (S : Set (Site d)) o q.1) *
          (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d (S : Set (Site d)) q.2 x) else 0) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set W : Site d → Site d → Set (ConfigSpace (Sym2 (Site d))) :=
    fun a b => withinConnEvent d (S : Set (Site d)) a b
  set h : Site d × Site d → ℝ := fun q =>
    if (hypercubicLattice d).Adj q.1 q.2 then μ.real (W o q.1) * μ.real (W q.2 x) else 0
  have hh : ∀ q, 0 ≤ h q := fun q => by
    simp only [h]; split_ifs <;> positivity
  have hmaps : ∀ q ∈ S ×ˢ S, (fun q : Site d × Site d => s(q.1, q.2)) q ∈ edgesWithinFinset S :=
    fun q hq => Finset.mem_image_of_mem _ hq
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_edgesWithinFinset.mp he
  by_cases hab : (hypercubicLattice d).Adj a b
  · have hne : (a, b) ≠ (b, a) := fun h' => hab.ne (Prod.ext_iff.mp h').1
    have hsub : ({(a, b), (b, a)} : Finset (Site d × Site d)) ⊆
        (S ×ˢ S).filter (fun q => s(q.1, q.2) = s(a, b)) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · simp [ha, hb]
      · simp [ha, hb]
    calc μ.real {ω | IsPivotal s(a, b) (W o x) ω}
        ≤ μ.real (W o a) * μ.real (W b x) + μ.real (W o b) * μ.real (W a x) :=
          trb_pivotal_prob_le p hp S o x a b
      _ = ∑ q ∈ ({(a, b), (b, a)} : Finset (Site d × Site d)), h q := by
          rw [Finset.sum_pair hne]
          simp only [h, ite_eq_left hab, ite_eq_left hab.symm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hh q)
  · have h0 : {ω | IsPivotal s(a, b) (W o x) ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω => tbr_not_pivotal_of_not_adj hab ω
    rw [h0, measureReal_empty]
    exact Finset.sum_nonneg fun q _ => hh q

/-- The susceptibility of the box `Λ_n`: `χ_n(t) = ∑_{x ∈ Λ_n} ℙ_t(0 ↔ x inside Λ_n)`, written
as a polynomial in `t` (the finite weights of the projected events). -/
noncomputable def tbr_chiBox (d n : ℕ) (t : ℝ) : ℝ :=
  ∑ x ∈ boxFinset d n, prob t ((edgesWithinFinset (boxFinset d n)).restrict ''
    withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x)

/-- For `t ∈ [0, 1]`, `χ_n(t)` is the sum of the box connection probabilities. -/
theorem tbr_chiBox_eq {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (n : ℕ) :
    tbr_chiBox d n t = ∑ x ∈ boxFinset d n,
      (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x) := by
  unfold tbr_chiBox
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [realProb_cylinder_eq_prob t.toNNReal ht' _ _ (withinConn_dependsOn _ _ _),
    Real.coe_toNNReal _ ht0]

/-- **Russo's formula on the box.** `χ_n` is differentiable with derivative the expected number
of pivotal edges, summed over the targets `x ∈ Λ_n`. -/
theorem tbr_hasDerivAt_chiBox (n : ℕ) (t : ℝ) :
    HasDerivAt (tbr_chiBox d n)
      (∑ x ∈ boxFinset d n, ∑ e : ↥(edgesWithinFinset (boxFinset d n)),
        pivotalProb t ((edgesWithinFinset (boxFinset d n)).restrict ''
          withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x) e) t := by
  unfold tbr_chiBox
  exact HasDerivAt.fun_sum fun x _ => hasDerivAt_realProb_cylinder_pivotal _
    (isIncreasing_withinConnEvent _ _ _) _ t

/-- **The Russo–BK differential inequality on the box.** For `0 ≤ t < p_c`,
`χ_n'(t) ≤ 2d χ(t)²`. -/
theorem tbr_deriv_chiBox_le (hd : 0 < d) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < pc d) (n : ℕ) :
    (∑ x ∈ boxFinset d n, ∑ e : ↥(edgesWithinFinset (boxFinset d n)),
        pivotalProb t ((edgesWithinFinset (boxFinset d n)).restrict ''
          withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x) e) ≤
      2 * d * tri_chi d t ^ 2 := by
  classical
  have ht1 : t ≤ 1 := ht.le.trans (tri_pc_le_one d)
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set S := boxFinset d n
  set F := edgesWithinFinset S
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set W : Site d → Site d → Set (ConfigSpace (Sym2 (Site d))) :=
    fun a b => withinConnEvent d (S : Set (Site d)) a b
  set τ := tri_conn d t
  set χ := tri_chi d t
  have hτ : ∀ a b, 0 ≤ τ a b := fun a b => tri_conn_nonneg d t a b
  have hχ : 0 ≤ χ := (tri_chi_pos hd ht0 ht).le
  have hW : ∀ a b, μ.real (W a b) ≤ τ a b := fun a b => tbr_within_le_conn ht1 ht' _ a b
  have hpiv : ∀ x, ∑ e : ↥F, pivotalProb t (F.restrict '' W (origin d) x) e =
      ∑ e ∈ F, μ.real {ω | IsPivotal e (W (origin d) x) ω} := by
    intro x
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := tbr_pivotalProb_eq t.toNNReal ht' (W (origin d) x) F
      (withinConn_dependsOn S (origin d) x) e.2
    rwa [Real.coe_toNNReal _ ht0] at this
  calc (∑ x ∈ S, ∑ e : ↥F, pivotalProb t (F.restrict '' W (origin d) x) e)
      = ∑ x ∈ S, ∑ e ∈ F, μ.real {ω | IsPivotal e (W (origin d) x) ω} :=
        Finset.sum_congr rfl fun x _ => hpiv x
    _ ≤ ∑ x ∈ S, ∑ a ∈ S, ∑ b ∈ S,
          (if (hypercubicLattice d).Adj a b then τ (origin d) a * τ b x else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine (tbr_sum_pivotal_le t.toNNReal ht' S (origin d) x).trans ?_
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · exact mul_le_mul (hW _ _) (hW _ _) measureReal_nonneg (hτ _ _)
        · exact le_rfl
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ x ∈ S,
          (if (hypercubicLattice d).Adj a b then τ (origin d) a * τ b x else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, (if (hypercubicLattice d).Adj a b then τ (origin d) a * χ else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (tbr_sum_conn_le_chi hd ht0 ht S b) (hτ _ _)
        · simp
    _ ≤ ∑ a ∈ S, ∑ _s : Fin d × Bool, τ (origin d) a * χ :=
        Finset.sum_le_sum fun a _ =>
          tbr_sum_adj_le S a (fun _ => τ (origin d) a * χ) (fun _ => mul_nonneg (hτ _ _) hχ)
    _ = 2 * d * χ * ∑ a ∈ S, τ (origin d) a := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        push_cast; ring
    _ ≤ 2 * d * χ * χ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (tri_summable_conn hd ht0 ht).sum_le_tsum _ (fun z _ => hτ _ z)
    _ = 2 * d * χ ^ 2 := by ring

/-! ## E. The mean value theorem and the box limit -/

/-- **Integrated box bound.** For `0 ≤ p ≤ q < p_c`, `χ_n(q) - χ_n(p) ≤ 2d (q - p) χ(q)²`. -/
theorem tbr_chiBox_increment (hd : 0 < d) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < pc d)
    (n : ℕ) :
    tbr_chiBox d n q - tbr_chiBox d n p ≤ 2 * d * (q - p) * tri_chi d q ^ 2 := by
  have hdiff : Differentiable ℝ (tbr_chiBox d n) := fun t =>
    (tbr_hasDerivAt_chiBox n t).differentiableAt
  have hbound : ∀ t ∈ interior (Icc p q), deriv (tbr_chiBox d n) t ≤ 2 * d * tri_chi d q ^ 2 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := hp.trans ht.1.le
    have htc : t < pc d := ht.2.trans hq
    rw [(tbr_hasDerivAt_chiBox n t).deriv]
    refine (tbr_deriv_chiBox_le hd ht0 htc n).trans ?_
    have hmono : tri_chi d t ≤ tri_chi d q :=
      tri_chi_monotoneOn hd ⟨ht0, htc⟩ ⟨ht0.trans ht.2.le, hq⟩ ht.2.le
    have h0 : 0 ≤ tri_chi d t := (tri_chi_pos hd ht0 htc).le
    gcongr
  have := (convex_Icc p q).image_sub_le_mul_sub_of_deriv_le hdiff.continuous.continuousOn
    hdiff.differentiableOn hbound p ⟨le_rfl, hpq⟩ q ⟨hpq, le_rfl⟩ hpq
  linarith

/-- `χ_n(p) ≤ χ(p)` for `0 ≤ p < p_c`. -/
theorem tbr_chiBox_le (hd : 0 < d) {p : ℝ} (hp : 0 ≤ p) (hpc : p < pc d) (n : ℕ) :
    tbr_chiBox d n p ≤ tri_chi d p := by
  have hp1 : p ≤ 1 := hpc.le.trans (tri_pc_le_one d)
  have hp' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  rw [tbr_chiBox_eq hp hp' n]
  calc _ ≤ ∑ x ∈ boxFinset d n, tri_conn d p (origin d) x :=
        Finset.sum_le_sum fun x _ => tbr_within_le_conn hp1 hp' _ _ _
    _ ≤ _ := (tri_summable_conn hd hp hpc).sum_le_tsum _ (fun z _ => tri_conn_nonneg d p _ z)

theorem tbr_coe_boxFinset (n : ℕ) : (boxFinset d n : Set (Site d)) = box d n := by
  ext x; simp

/-- **Box connections converge.** `ℙ_p(0 ↔ x inside Λ_n) → ℙ_p(0 ↔ x)` as `n → ∞`. -/
theorem tbr_tendsto_within (p : ℝ≥0) (hp : p ≤ 1) (x : Site d) :
    Tendsto (fun n => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x)) atTop
      (𝓝 ((bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | Connected d ω (origin d) x})) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set s : ℕ → Set (ConfigSpace (Sym2 (Site d))) :=
    fun n => withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x
  have hmono : Monotone s := fun m n hmn => by
    simp only [s, tbr_coe_boxFinset]
    exact tbr_withinConnEvent_mono (show box d m ⊆ box d n from fun y hy i => (hy i).trans hmn) _ _
  have hU : (⋃ n, s n) = {ω | Connected d ω (origin d) x} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, s, tbr_coe_boxFinset]
    exact ⟨fun ⟨_, _, _, hc⟩ => ConnectedWithin.connected hc, tbr_exists_box⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

/-- **Box limit from below.** For `0 ≤ q < p_c` and `ε > 0`, some box has `χ(q) - ε ≤ χ_n(q)`. -/
theorem tbr_exists_chiBox_ge (hd : 0 < d) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < pc d) {ε : ℝ}
    (hε : 0 < ε) : ∃ n, tri_chi d q - ε ≤ tbr_chiBox d n q := by
  classical
  have hq1 : q ≤ 1 := hq.le.trans (tri_pc_le_one d)
  have hq' : q.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) q.toNNReal hq'
  set τ := fun x => tri_conn d q (origin d) x
  set P : ℕ → Site d → ℝ := fun n x =>
    μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x)
  have hs := (tri_summable_conn hd hq0 hq).hasSum
  obtain ⟨T, hT⟩ := (hs.eventually (lt_mem_nhds (by linarith :
    tri_chi d q - ε / 2 < tri_chi d q))).exists
  have hlim : Tendsto (fun n => ∑ x ∈ T, P n x) atTop (𝓝 (∑ x ∈ T, τ x)) := by
    refine tendsto_finsetSum _ fun x _ => ?_
    have := tbr_tendsto_within q.toNNReal hq' x
    simp only [τ, tri_conn_of_le_one hq1]
    exact this
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (by linarith :
    ∑ x ∈ T, τ x - ε / 2 < ∑ x ∈ T, τ x))).exists
  refine ⟨n, ?_⟩
  rw [tbr_chiBox_eq hq0 hq' n]
  have hP0 : ∀ m x, 0 ≤ P m x := fun _ _ => measureReal_nonneg
  have hsub : ∑ x ∈ T, P n x ≤ ∑ x ∈ boxFinset d n, P n x := by
    rw [← Finset.sum_filter_of_ne (p := fun x => x ∈ boxFinset d n) ?_]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ => hP0 _ _)
    · intro x _ hx
      by_contra hxS
      apply hx
      have : withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨_, hxm, _⟩ => hxS hxm
      simp only [P, this, measureReal_empty]
  change tri_chi d q - ε ≤ ∑ x ∈ boxFinset d n, P n x
  linarith

/-! ## F. The increment bound and unconditional `γ ≥ 1` -/

/-- **The Russo–BK increment bound.** For `d ≥ 1` and `0 ≤ p ≤ q < p_c`,
`χ(q) - χ(p) ≤ 2d (q - p) χ(q)²`. -/
theorem tri_chiIncrementBound (hd : 0 < d) : tri_ChiIncrementBound d := by
  intro p q hp hpq hq
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := tbr_exists_chiBox_ge hd (hp.trans hpq) hq hε
  have h1 := tbr_chiBox_increment hd hp hpq hq n
  have h2 := tbr_chiBox_le hd hp (hpq.trans_lt hq) n
  linarith

/-- **The Russo–BK bound** `χ(p)⁻¹ - χ(q)⁻¹ ≤ 2d (q - p)` holds for every `d ≥ 1`. -/
theorem tri_russoBKBound (hd : 0 < d) : tri_RussoBKBound d :=
  tri_russoBKBound_of_increment hd (tri_chiIncrementBound hd)

/-- **`γ ≥ 1` unconditionally.** For `d ≥ 2` and every `ε > 0`, eventually as `p ↑ p_c`,
`log χ(p) / log (1 / (p_c - p)) ≥ 1 - ε`. -/
theorem tri_gamma_ge_one_uncond (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[<] (pc d : ℝ),
      1 - ε ≤ Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)) :=
  tri_gamma_ge_one_of_increment hd (tri_chiIncrementBound (by omega)) hε

/-- **`γ = 1` under the triangle condition.** For `d ≥ 2`, the triangle condition
`∇(p_c) < ∞` and the Aizenman–Newman theorem (kept as a hypothesis) give
`log χ(p) / log (1 / (p_c - p)) → 1` as `p ↑ p_c`. -/
theorem tri_gamma_eq_one_of_triangle_AN (hd : 2 ≤ d) (hAN : tri_AizenmanNewmanTheorem d)
    (hT : tri_TriangleCondition d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) :=
  tri_gamma_eq_one_of_triangle_of_russoBK hd (tri_russoBKBound (by omega)) hAN hT

end Percolation

end StatMech
