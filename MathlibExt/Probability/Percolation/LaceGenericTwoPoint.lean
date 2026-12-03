/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.HighDimTriangleFourier

/-!
# Bond percolation on a general graph on `ℤ^d`: the two-point function

The first rung (R2a) of the lace-expansion programme for the triangle condition (packet P37).
The expansion is carried out for a translation-invariant graph `G` on `ℤ^d`. The
nearest-neighbour lattice and the spread-out graph `htc_soGraph d L` are the two cases of
interest.

## Main definitions

* `lce_conn G p x y`: `ℙ_p(x ↔ y)` in the open subgraph of `G`. For `G = hypercubicLattice d`
  this is `tri_conn d` (`lce_conn_hyper`). For the spread-out graph it is `htc_soConn d L`
  (`lce_soConn_eq`).
* `lce_TransInv G`: `G` is invariant under translations.
* `lce_chi G`: the susceptibility.
* `lce_pT G`: the susceptibility critical point `p_T = sup {p : χ(p) < ∞}`.

## Main results

* `lce_conn_mono`: monotonicity in `p`, by the threshold coupling.
* `lce_measurableSet_reach`: connection events are measurable.
* `lce_conn_sub` and `lce_conn_neg`: translation invariance and evenness.
* `lce_summable_of_lt_pT`: `x ↦ τ_p(0, x)` is summable for `0 ≤ p < p_T`.

## Scope

Identifying `p_T` with the percolation threshold `criticalProb G` needs sharpness for `G`. It is
not proved here for general `G`. (For the hypercubic lattice the repository has it through
`summable_connProb_of_lt_pc`.)
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StatMech.Percolation

open StatMech.Lattice StatMech.ConfigSpace

variable {d : ℕ}

/-! ## A. Bond percolation on a general graph on `ℤ^d` -/

/-- The open subgraph of `G` in the configuration `ω`. -/
abbrev lce_open (G : SimpleGraph (Site d)) (ω : ConfigSpace (Sym2 (Site d))) :
    SimpleGraph (Site d) :=
  MathlibExt.Probability.ProductBondPercolation.openSubgraph G ω

/-- Connection probability `τ^G_p(x, y) = ℙ_p(x ↔ y in G)` (`0` for `p > 1`). -/
def lce_conn (G : SimpleGraph (Site d)) (p : ℝ) (x y : Site d) : ℝ :=
  if hp : p.toNNReal ≤ 1 then
    (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp).real
      {ω | y ∈ MathlibExt.Probability.ProductBondPercolation.gcluster G ω x}
  else 0

/-- The spread-out connection probability is the generic one for the spread-out graph. -/
theorem lce_soConn_eq (L : ℕ) : htc_soConn d L = lce_conn (htc_soGraph d L) := rfl

/-- The nearest-neighbour open subgraph is the generic one for the hypercubic lattice. -/
theorem lce_open_hyper (ω : ConfigSpace (Sym2 (Site d))) :
    lce_open (hypercubicLattice d) ω = openSubgraph d ω := by
  ext x y
  simp only [lce_open, MathlibExt.Probability.ProductBondPercolation.openSubgraph,
    SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, openSubgraph_adj]
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1.ne⟩, h.1⟩⟩

/-- The nearest-neighbour connection probability is the generic one for the hypercubic
lattice. -/
theorem lce_conn_hyper : tri_conn d = lce_conn (hypercubicLattice d) := by
  funext p x y
  unfold tri_conn lce_conn
  split_ifs
  · congr 1; ext ω
    change Connected d ω x y ↔ (lce_open (hypercubicLattice d) ω).Reachable x y
    rw [lce_open_hyper]; rfl
  · rfl

variable (G : SimpleGraph (Site d))

theorem lce_conn_nonneg (p : ℝ) (x y : Site d) : 0 ≤ lce_conn G p x y := by
  unfold lce_conn; split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

theorem lce_conn_le_one (p : ℝ) (x y : Site d) : lce_conn G p x y ≤ 1 := by
  unfold lce_conn; split_ifs
  · exact measureReal_le_one
  · exact zero_le_one

theorem lce_conn_comm (p : ℝ) (x y : Site d) : lce_conn G p x y = lce_conn G p y x := by
  unfold lce_conn; split_ifs
  · congr 1; ext ω; exact ⟨fun h => h.symm, fun h => h.symm⟩
  · rfl

theorem lce_conn_of_le_one {p : ℝ} (hp1 : p ≤ 1) (x y : Site d) :
    lce_conn G p x y = (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal
      (by rwa [Real.toNNReal_le_one])).real {ω | (lce_open G ω).Reachable x y} := by
  have h : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  simp only [lce_conn, h, dite_true]
  rfl

theorem lce_conn_self {p : ℝ} (hp1 : p ≤ 1) (x : Site d) : lce_conn G p x x = 1 := by
  rw [lce_conn_of_le_one G hp1]
  have : {ω : ConfigSpace (Sym2 (Site d)) | (lce_open G ω).Reachable x x} = univ :=
    eq_univ_of_forall fun _ => SimpleGraph.Reachable.refl x
  rw [this, probReal_univ]

/-! ## B. Measurability and monotonicity -/

theorem lce_measurableSet_openAdj (x y : Site d) :
    MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | (lce_open G ω).Adj x y} := by
  by_cases h : G.Adj x y
  · have heq : {ω : ConfigSpace (Sym2 (Site d)) | (lce_open G ω).Adj x y}
        = {ω | ω s(x, y) = true} := by
      ext ω
      simp only [lce_open, MathlibExt.Probability.ProductBondPercolation.openSubgraph,
        SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨fun hh => hh.1.1, fun hh => ⟨⟨hh, h.ne⟩, h⟩⟩
    rw [heq]
    exact measurableSet_eq_fun (measurable_pi_apply s(x, y)) measurable_const
  · have heq : {ω : ConfigSpace (Sym2 (Site d)) | (lce_open G ω).Adj x y} = ∅ := by
      ext ω
      simp only [lce_open, MathlibExt.Probability.ProductBondPercolation.openSubgraph,
        SimpleGraph.inf_adj, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hh => h hh.2
    rw [heq]; exact MeasurableSet.empty

theorem lce_measurableSet_isChain (l : List (Site d)) :
    MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | List.IsChain (lce_open G ω).Adj l} := by
  induction l with
  | nil => simp [List.IsChain.nil]
  | cons a l ih =>
      cases l with
      | nil => simp [List.IsChain.singleton]
      | cons b l' =>
          have heq : {ω : ConfigSpace (Sym2 (Site d)) |
              List.IsChain (lce_open G ω).Adj (a :: b :: l')} =
              {ω | (lce_open G ω).Adj a b} ∩
                {ω | List.IsChain (lce_open G ω).Adj (b :: l')} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, List.isChain_cons_cons]
          rw [heq]
          exact (lce_measurableSet_openAdj G a b).inter ih

theorem lce_measurableSet_reach (x y : Site d) :
    MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | (lce_open G ω).Reachable x y} := by
  classical
  have heq : {ω : ConfigSpace (Sym2 (Site d)) | (lce_open G ω).Reachable x y}
      = ⋃ l : List (Site d), ({ω | List.IsChain (lce_open G ω).Adj (x :: l)}
            ∩ (if (x :: l).getLast (List.cons_ne_nil _ _) = y then Set.univ else ∅)) := by
    ext ω
    rw [Set.mem_ofPred_eq, SimpleGraph.reachable_iff_reflTransGen]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨l, hchain, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h
      exact ⟨l, hchain, by rw [ite_eq_left (by simpa using hlast)]; trivial⟩
    · rintro ⟨l, hchain, hlast⟩
      refine List.relationReflTransGen_of_exists_isChain_cons l hchain ?_
      by_cases hh : (x :: l).getLast (List.cons_ne_nil _ _) = y
      · exact hh
      · rw [ite_eq_right hh] at hlast; exact absurd hlast (Set.notMem_empty _)
  rw [heq]
  refine MeasurableSet.iUnion fun l => (lce_measurableSet_isChain G (x :: l)).inter ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

theorem lce_open_mono {ω ω' : ConfigSpace (Sym2 (Site d))} (h : ω ≤ ω') :
    lce_open G ω ≤ lce_open G ω' := by
  intro x y hxy
  simp only [lce_open, MathlibExt.Probability.ProductBondPercolation.openSubgraph,
    SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hxy ⊢
  refine ⟨⟨?_, hxy.1.2⟩, hxy.2⟩
  have := h s(x, y)
  rw [hxy.1.1] at this
  revert this; cases ω' s(x, y) <;> simp

/-- **Monotonicity in `p`** (threshold coupling). -/
theorem lce_conn_mono {p q : ℝ} (hpq : p ≤ q) (hq1 : q ≤ 1) (x y : Site d) :
    lce_conn G p x y ≤ lce_conn G q x y := by
  have hp1 : p ≤ 1 := hpq.trans hq1
  rw [lce_conn_of_le_one G hp1, lce_conn_of_le_one G hq1]
  have hp' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  have hq' : q.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  have hle : p.toNNReal ≤ q.toNNReal := Real.toNNReal_le_toNNReal hpq
  have hA := lce_measurableSet_reach G x y
  rw [← map_uniformProduct_threshConfig hp', ← map_uniformProduct_threshConfig hq',
    map_measureReal_apply (measurable_threshConfig _) hA,
    map_measureReal_apply (measurable_threshConfig _) hA]
  exact measureReal_mono fun u hu => hu.mono (lce_open_mono G (threshConfig_mono hle u))

/-! ## C. Translation invariance -/

/-- `G` is invariant under the translations of `ℤ^d`. -/
def lce_TransInv (G : SimpleGraph (Site d)) : Prop :=
  ∀ (g : Multiplicative (Site d)) (x y : Site d), G.Adj (g • x) (g • y) ↔ G.Adj x y

theorem lce_transInv_so (L : ℕ) : lce_TransInv (htc_soGraph d L) :=
  htc_soGraph_adj_smul L

variable {G}

theorem lce_open_adj_shift (hG : lce_TransInv G) (g : Multiplicative (Site d))
    (ω : ConfigSpace (Sym2 (Site d))) (x y : Site d) :
    (lce_open G (shift g ω)).Adj (g • x) (g • y) ↔ (lce_open G ω).Adj x y := by
  simp only [lce_open, MathlibExt.Probability.ProductBondPercolation.openSubgraph,
    SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, hG g,
    shift_apply_smul, ne_eq, smul_left_cancel_iff]

theorem lce_reach_shift (hG : lce_TransInv G) (g : Multiplicative (Site d))
    (ω : ConfigSpace (Sym2 (Site d))) (x y : Site d) :
    (lce_open G (shift g ω)).Reachable (g • x) (g • y) ↔ (lce_open G ω).Reachable x y := by
  let F : lce_open G ω →g lce_open G (shift g ω) :=
    { toFun := fun a => g • a, map_rel' := fun {a b} h => (lce_open_adj_shift hG g ω a b).mpr h }
  let B : lce_open G (shift g ω) →g lce_open G ω :=
    { toFun := fun a => g⁻¹ • a
      map_rel' := fun {a b} h => by
        have h' := (lce_open_adj_shift hG g ω (g⁻¹ • a) (g⁻¹ • b)).mp
        simp only [smul_inv_smul] at h'
        exact h' h }
  constructor
  · intro h
    have h2 := SimpleGraph.Reachable.map B h
    change (lce_open G ω).Reachable (g⁻¹ • g • x) (g⁻¹ • g • y) at h2
    simp only [inv_smul_smul] at h2
    exact h2
  · intro h
    exact SimpleGraph.Reachable.map F h

/-- **Translation invariance.** `τ^G_p(x, y) = τ^G_p(0, y - x)`. -/
theorem lce_conn_sub (hG : lce_TransInv G) (p : ℝ) (x y : Site d) :
    lce_conn G p x y = lce_conn G p (origin d) (y - x) := by
  unfold lce_conn
  split_ifs with hp
  · set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp
    set g : Multiplicative (Site d) := Multiplicative.ofAdd (-x)
    set e := MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Site d) => Bool)
      (MulAction.toPerm (β := Sym2 (Site d)) g)
    have he : ⇑e = shift g := by
      rw [shift_eq_piCongrLeft]; rfl
    have hmap : μ.map e = μ := by
      rw [he]; exact (bernoulli_translationInvariant (G := Multiplicative (Site d))
        p.toNNReal hp g).map_eq
    have hset : {ω : ConfigSpace (Sym2 (Site d)) |
        y ∈ MathlibExt.Probability.ProductBondPercolation.gcluster G ω x} =
        e ⁻¹' {ω | (y - x) ∈ MathlibExt.Probability.ProductBondPercolation.gcluster
          G ω (origin d)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, he]
      have hgx : g • x = origin d := by funext i; change -x i + x i = (0 : ℤ); ring
      have hgy : g • y = y - x := by funext i; change -x i + y i = y i - x i; ring
      change (lce_open G ω).Reachable x y ↔ (lce_open G (shift g ω)).Reachable _ _
      rw [← hgx, ← hgy, lce_reach_shift hG]
    rw [hset, Measure.real, Measure.real, ← MeasurableEquiv.map_apply, hmap]
  · rfl

/-- `τ^G_p(0, -x) = τ^G_p(0, x)`. -/
theorem lce_conn_neg (hG : lce_TransInv G) (p : ℝ) (x : Site d) :
    lce_conn G p (origin d) (-x) = lce_conn G p (origin d) x := by
  rw [lce_conn_comm, lce_conn_sub hG p (-x) (origin d)]
  congr 1; funext i; simp [origin]

/-! ## D. The susceptibility critical point `p_T` -/

variable (G) in
/-- Susceptibility `χ^G(p) = ∑_x τ^G_p(0, x)` (a real `tsum`, `0` if not summable). -/
def lce_chi (G : SimpleGraph (Site d)) (p : ℝ) : ℝ := ∑' x : Site d, lce_conn G p (origin d) x

variable (G) in
/-- The **susceptibility critical point** `p_T(G) = sup {p ∈ [0, 1] : χ^G(p) < ∞}`. For the
hypercubic lattice it equals `p_c` by sharpness (Menshikov; Aizenman–Barsky; Duminil-Copin–Tassion);
for a general graph this file does not identify the two. -/
def lce_pT (G : SimpleGraph (Site d)) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ Summable fun x : Site d => lce_conn G p (origin d) x}

theorem lce_bddAbove_pT_set :
    BddAbove {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ Summable fun x : Site d => lce_conn G p (origin d) x} :=
  ⟨1, fun _ hp => hp.2.1⟩

theorem lce_pT_le_one : lce_pT G ≤ 1 := by
  by_cases hne : {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧
      Summable fun x : Site d => lce_conn G p (origin d) x}.Nonempty
  · exact csSup_le hne fun _ hp => hp.2.1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [lce_pT, hne, Real.sSup_empty]; exact zero_le_one

/-- **Summability below `p_T`.** -/
theorem lce_summable_of_lt_pT {p : ℝ} (hp0 : 0 ≤ p) (hp : p < lce_pT G) :
    Summable fun x : Site d => lce_conn G p (origin d) x := by
  obtain ⟨q, ⟨_, hq1, hqs⟩, hpq⟩ := exists_lt_of_lt_csSup
    (by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [lce_pT, hne, Real.sSup_empty] at hp
      linarith) hp
  exact hqs.of_nonneg_of_le (fun x => lce_conn_nonneg G p _ x)
    fun x => lce_conn_mono G hpq.le hq1 _ x

end StatMech.Percolation
