/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceBoxMeasureBridge

/-!
# Lace expansion, part G2: the box limit, proved

Packet P37-G2. P37-E2 (`LaceBoxLimit.lean`) reduced `lbc_BoxLimit d` to two named `Prop`s about
the `Λ_n → ℤ^d` limit of P37-B's finite-volume lace expansion. This file proves both, for every
`d ≥ 1` and `0 ≤ p < p_c(d)`, with no new hypothesis:

* `lbp_boxConvergence : lbx_BoxConvergence d`: every box coefficient `Π^{(N)}_{p,Λ_n}(0, x)`
  converges as `n → ∞`;
* `lbp_xSpaceIdentity : lbx_XSpaceIdentity d`: the `ℤ^d` `M`-step identity with its remainder
  bound;
* `lbp_boxLimit : lbc_BoxLimit d` and `lbp_highDimPercolation`, the P37 capstone from the `ℤ^d`
  diagram sums `lzd_ZdDiagramSums` alone.

## Route

* **Transfer** (§A). For an injective map `ι : V → W` of site sets and configurations agreeing
  along `ι`, once every site connected to `ι w` lies in the image of `ι`, the events `w ↔ c`,
  `w ↔ c` off `A`, through `A`, pivotal bonds, Slade's `E'(w, x; A)` and the cluster with a bond
  closed all agree (`lbp_Ep_iff`, `lbp_image_clus`). It is applied to `Λ_n ⊆ ℤ^d`, where
  `lbm_proj` (P37-G1) and `lbp_nn` (the `ℤ^d` configuration) agree along the inclusion.
* **Stabilization** (§B). Below `p_c`, `χ(p) < ∞`, so by a union bound over the tail of `χ`,
  almost surely the cluster of any site lies in some box (`lbp_ae_cluster_in_box`). From then
  on every box event above equals its `ℤ^d` version.
* **Domination without BK** (§C). Dropping the event `E'` to `{w ↔ u}` and using
  `τ_{Λ_n} ≤ τ` (P37-G1), `0 ≤ F_N ≤ (2dpχ)^N` uniformly in `n` (`lbp_Fb_bound`).
* **Induction on `N`** (§D). `F_{N+1}(B, w) = p ∑_u ∑_e 𝔼[1{E'(w,u;B)} F_N(C̃, u + e)]`; each
  expectation is an integral over the `ℤ^d` product measure (P37-G1's bridge) whose integrand
  stabilizes a.s. to `1{E'} · F_N(C̃_{ℤ^d}, u + e)`, and `F_N(C, ·)` converges for each fixed `C`
  by induction: dominated convergence per bond, then Tannery over `u ∈ ℤ^d` (`lbp_Fb_tendsto`).
* **Identity** (§E, §F). `τ_{Λ_n} → τ` by the same stabilization; P37-B's identity and remainder
  bound on `Λ_n`, rewritten as `ℤ^d` step sums (`lbp_sum_boxQ`), pass to the limit by Tannery
  with the dominator `C · τ(u + e, x)`; the remainder is defined as the limit of the box
  remainders.

## References

* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), §3.3 and §5.1.
* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Finset Relation

namespace StatMech.Percolation

open StatMech.Lattice

/-! ## A. Transferring the lace events along an injective map of site sets -/

section Transfer

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- `α` on `V` and `β` on `W` agree along `ι`: `α {a, c} = β {ι a, ι c}`. -/
def lbp_Agree (ι : V → W) (α : LeiCfg V) (β : LeiCfg W) : Prop :=
  ∀ a c, α s(a, c) = β s(ι a, ι c)

/-- Every site connected to `a` in `β` lies in the image of `ι`. -/
def lbp_Inside (ι : V → W) (β : LeiCfg W) (a : W) : Prop :=
  ∀ z, lei_conn β a z → z ∈ range ι

variable {ι : V → W} {α : LeiCfg V} {β : LeiCfg W}

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_inside_mono {β' : LeiCfg W} (h : lei_le β' β) {a : W} (hI : lbp_Inside ι β a) :
    lbp_Inside ι β' a := fun z hz => hI z (lei_conn_mono h hz)

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_inside_trans {a b : W} (hI : lbp_Inside ι β a) (hab : lei_conn β a b) :
    lbp_Inside ι β b := fun z hz => hI z (hab.trans hz)

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_step_iff (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {A : Set V} {B : Set W}
    (hAB : ∀ a, a ∈ A ↔ ι a ∈ B) (a c : V) :
    lei_step α A a c ↔ lei_step β B (ι a) (ι c) := by
  simp only [lei_step, hAB, hι.ne_iff, hA a c]

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_rt_map (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {A : Set V} {B : Set W}
    (hAB : ∀ a, a ∈ A ↔ ι a ∈ B) {a c : V} (h : ReflTransGen (lei_step α A) a c) :
    ReflTransGen (lei_step β B) (ι a) (ι c) :=
  ReflTransGen.lift ι (fun _ _ h => (lbp_step_iff hι hA hAB _ _).1 h) _ _ h

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_rt_lift (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {A : Set V} {B : Set W}
    (hAB : ∀ a, a ∈ A ↔ ι a ∈ B) {a : V} (hI : lbp_Inside ι β (ι a)) {z : W}
    (h : ReflTransGen (lei_step β B) (ι a) z) :
    ∃ c, ι c = z ∧ ReflTransGen (lei_step α A) a c := by
  induction h with
  | refl => exact ⟨a, rfl, ReflTransGen.refl⟩
  | @tail y z hy hs ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    have hz : lei_conn β (ι a) z :=
      lei_rt_mono (fun _ h => h) (empty_subset B) (hy.tail hs)
    obtain ⟨c, rfl⟩ := hI z hz
    exact ⟨c, rfl, hb.tail ((lbp_step_iff hι hA hAB b c).2 hs)⟩

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_rt_iff (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {A : Set V} {B : Set W}
    (hAB : ∀ a, a ∈ A ↔ ι a ∈ B) {a : V} (hI : lbp_Inside ι β (ι a)) (c : V) :
    ReflTransGen (lei_step α A) a c ↔ ReflTransGen (lei_step β B) (ι a) (ι c) := by
  refine ⟨lbp_rt_map hι hA hAB, fun h => ?_⟩
  obtain ⟨c', hc', h'⟩ := lbp_rt_lift hι hA hAB hI h
  rwa [hι hc'] at h'

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_conn_map (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {a c : V}
    (h : lei_conn α a c) : lei_conn β (ι a) (ι c) :=
  lbp_rt_map hι hA (fun _ => by simp) h

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_conn_iff (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {a : V}
    (hI : lbp_Inside ι β (ι a)) (c : V) : lei_conn α a c ↔ lei_conn β (ι a) (ι c) :=
  lbp_rt_iff hι hA (fun _ => by simp) hI c

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_connOff_iff (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {A : Set V}
    {B : Set W} (hAB : ∀ a, a ∈ A ↔ ι a ∈ B) {a : V} (hI : lbp_Inside ι β (ι a)) (c : V) :
    lei_connOff α A a c ↔ lei_connOff β B (ι a) (ι c) := by
  simp only [lei_connOff, hAB, lbp_rt_iff hι hA hAB hI c]

omit [DecidableEq V] [DecidableEq W] in
theorem lbp_thru_iff (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {A : Set V}
    {B : Set W} (hAB : ∀ a, a ∈ A ↔ ι a ∈ B) {a : V} (hI : lbp_Inside ι β (ι a)) (c : V) :
    lei_thru α A a c ↔ lei_thru β B (ι a) (ι c) := by
  simp only [lei_thru, lbp_conn_iff hι hA hI c, lbp_connOff_iff hι hA hAB hI c]

theorem lbp_agree_close (hι : Function.Injective ι) (hA : lbp_Agree ι α β) (b : Sym2 V) :
    lbp_Agree ι (lei_close α b) (lei_close β (b.map ι)) := by
  intro a c
  have hm : s(ι a, ι c) = (s(a, c) : Sym2 V).map ι := by simp
  by_cases h : s(a, c) = b
  · subst h; rw [hm, lei_close_self, lei_close_self]
  · have h' : s(ι a, ι c) ≠ b.map ι := by
      rw [hm]; exact fun he => h (Sym2.map.injective hι he)
    rw [lei_close_ne h, lei_close_ne h', hA a c]

theorem lbp_piv_iff (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {a : V}
    (hI : lbp_Inside ι β (ι a)) (c u v : V) :
    lei_piv α a c u v ↔ lei_piv β (ι a) (ι c) (ι u) (ι v) := by
  have hA' := lbp_agree_close hι hA s(u, v)
  rw [Sym2.map_mk] at hA'
  have hI' : lbp_Inside ι (lei_close β s(ι u, ι v)) (ι a) := lbp_inside_mono (lei_close_le _ _) hI
  unfold lei_piv
  rw [hι.ne_iff, hA u v, lbp_conn_iff hι hA' hI' u, lbp_conn_iff hι hA' hI' c]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, lbp_conn_map hι hA' h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, h1, h2, ?_, h4⟩
    have hv : lbp_Inside ι β (ι v) := by
      refine lbp_inside_trans hI ((lei_conn_mono (lei_close_le _ _) h2).tail ?_)
      exact ⟨by simp, by simp, hι.ne h0, h1⟩
    exact (lbp_conn_iff hι hA' (lbp_inside_mono (lei_close_le _ _) hv) c).2 h3

omit [DecidableEq V] in
/-- A pivotal bond for a connection from inside the image has both ends in the image. -/
theorem lbp_piv_range {a : V} (hI : lbp_Inside ι β (ι a)) {c' u' v' : W}
    (h : lei_piv β (ι a) c' u' v') : u' ∈ range ι ∧ v' ∈ range ι := by
  obtain ⟨h0, h1, h2, -, -⟩ := h
  have hu : lei_conn β (ι a) u' := lei_conn_mono (lei_close_le _ _) h2
  exact ⟨hI u' hu, hI v' (hu.tail ⟨by simp, by simp, h0, h1⟩)⟩

theorem lbp_Ep_iff (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {A : Set V} {B : Set W}
    (hAB : ∀ a, a ∈ A ↔ ι a ∈ B) {w : V} (hI : lbp_Inside ι β (ι w)) (x : V) :
    lei_Ep α A w x ↔ lei_Ep β B (ι w) (ι x) := by
  unfold lei_Ep
  rw [lbp_thru_iff hι hA hAB hI x]
  refine and_congr_right fun _ => ⟨fun h u' v' hp => ?_, fun h u v hp => ?_⟩
  · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := lbp_piv_range hI hp
    rw [← lbp_thru_iff hι hA hAB hI u]
    exact h u v ((lbp_piv_iff hι hA hI x u v).2 hp)
  · rw [lbp_thru_iff hι hA hAB hI u]
    exact h _ _ ((lbp_piv_iff hι hA hI x u v).1 hp)

/-- The cluster with a bond closed is carried onto the cluster in `β`. -/
theorem lbp_image_clus (hι : Function.Injective ι) (hA : lbp_Agree ι α β) {w : V}
    (hI : lbp_Inside ι β (ι w)) (b : Sym2 V) :
    ι '' lei_clus α b w = lei_clus β (b.map ι) (ι w) := by
  have hA' := lbp_agree_close hι hA b
  have hI' : lbp_Inside ι (lei_close β (b.map ι)) (ι w) := lbp_inside_mono (lei_close_le _ _) hI
  ext z
  simp only [lei_clus, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact lbp_conn_map hι hA' hc
  · intro hz
    obtain ⟨c, rfl⟩ := hI' z hz
    exact ⟨c, (lbp_conn_iff hι hA' hI' c).2 hz, rfl⟩

end Transfer

/-! ## B. The box inside `ℤ^d` -/

section Box

variable {d : ℕ}

open Classical in
/-- A `ℤ^d` configuration as a configuration of all pairs of sites: nearest-neighbour bonds read
`ω`, every other pair is closed. -/
def lbp_nn (ω : ConfigSpace (Sym2 (Site d))) : LeiCfg (Site d) :=
  fun e => if e ∈ (hypercubicLattice d).edgeSet then ω e else false

theorem lbp_boxGraph_adj {n : ℕ} (a c : lbc_Box d n) :
    (lbc_boxGraph d n).Adj a c ↔ (hypercubicLattice d).Adj a.1 c.1 := Iff.rfl

open Classical in
theorem lbp_agree (n : ℕ) (ω : ConfigSpace (Sym2 (Site d))) :
    lbp_Agree (Subtype.val : lbc_Box d n → Site d) (lbm_proj d n ω) (lbp_nn ω) := by
  intro a c
  have e1 : s(a, c) ∈ (lbc_boxGraph d n).edgeSet ↔
      s(a.1, c.1) ∈ (hypercubicLattice d).edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]; rfl
  simp only [lbm_proj, lbp_nn, Sym2.map_mk]
  exact if_congr e1 rfl rfl

theorem lbp_conn_imp {ω : ConfigSpace (Sym2 (Site d))} {a c : Site d}
    (h : lei_conn (lbp_nn ω) a c) : Connected d ω a c := by
  induction h with
  | refl => exact connected_refl ω _
  | tail _ hst ih =>
    obtain ⟨-, -, -, hω⟩ := hst
    unfold lbp_nn at hω
    split_ifs at hω with he
    exact ih.trans (SimpleGraph.Adj.reachable ((openSubgraph_adj _ _ _).2 ⟨he, hω⟩))

theorem lbp_conn_of_connected {ω : ConfigSpace (Sym2 (Site d))} {a c : Site d}
    (h : Connected d ω a c) : lei_conn (lbp_nn ω) a c := by
  unfold Connected at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  refine ReflTransGen.lift id (fun b c hbc => ?_) a c h
  rw [openSubgraph_adj] at hbc
  refine ⟨Set.notMem_empty _, Set.notMem_empty _, hbc.1.ne, ?_⟩
  have h1 : s(b, c) ∈ (hypercubicLattice d).edgeSet := hbc.1
  simp only [lbp_nn, id, h1, ↓reduceIte, hbc.2]

theorem lbp_conn_iff_connected (ω : ConfigSpace (Sym2 (Site d))) (a c : Site d) :
    lei_conn (lbp_nn ω) a c ↔ Connected d ω a c :=
  ⟨lbp_conn_imp, lbp_conn_of_connected⟩

theorem lbp_inside_of {n : ℕ} {ω : ConfigSpace (Sym2 (Site d))} {a : Site d}
    (h : ∀ z, Connected d ω a z → z ∈ box d n) :
    lbp_Inside (Subtype.val : lbc_Box d n → Site d) (lbp_nn ω) a :=
  fun z hz => ⟨⟨z, h z (lbp_conn_imp hz)⟩, rfl⟩

/-- `ℙ_p(a ↔ ·)` is summable below `p_c`. -/
theorem lbp_summable_conn (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (a : Site d) :
    Summable fun z => tri_conn d p a z := by
  have h := (tri_summable_conn hd hp0 hp).comp_injective (sub_left_injective (b := a))
  refine h.congr fun z => ?_
  simp only [Function.comp_apply]
  exact (tbr_conn_sub p z a).symm

/-- **Below `p_c` every cluster is almost surely inside a box.** -/
theorem lbp_ae_cluster_in_box (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (hp1 : p.toNNReal ≤ 1) (a : Site d) :
    ∀ᵐ ω ∂bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1,
      ∃ m, ∀ z, Connected d ω a z → z ∈ box d m := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1
  have hp1' : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hτ : ∀ z, μ {ω | Connected d ω a z} = ENNReal.ofReal (tri_conn d p a z) := fun z => by
    rw [tri_conn_of_le_one hp1', ofReal_measureReal]
  have hs := lbp_summable_conn hd hp0 hp a
  set t : ℕ → ℝ := fun m => ∑' z, (box d m)ᶜ.indicator (fun z => tri_conn d p a z) z
  have ht : Tendsto t atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑' _ : Site d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence hs (fun z => ?_) (Eventually.of_forall
      fun m z => ?_)
    · obtain ⟨R, hR⟩ := finite_subset_box {z} (Set.finite_singleton z)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop R] with m hm
      rw [Set.indicator_of_notMem (by simpa using box_mono d hm (hR rfl))]
    · rw [Real.norm_eq_abs]
      by_cases hz : z ∈ (box d m)ᶜ
      · rw [Set.indicator_of_mem hz, abs_of_nonneg (tri_conn_nonneg _ _ _ _)]
      · rw [Set.indicator_of_notMem hz, abs_zero]; exact tri_conn_nonneg _ _ _ _
  have key : ∀ m, μ {ω | ¬∃ m, ∀ z, Connected d ω a z → z ∈ box d m} ≤
      ENNReal.ofReal (t m) := fun m => by
    have hsub : {ω | ¬∃ m, ∀ z, Connected d ω a z → z ∈ box d m} ⊆
        ⋃ z : ↥(box d m)ᶜ, {ω | Connected d ω a z} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_exists, not_forall] at hω
      obtain ⟨z, hz, hzm⟩ := hω m
      exact Set.mem_iUnion.2 ⟨⟨z, hzm⟩, hz⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq ?_)
    simp_rw [hτ]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => tri_conn_nonneg _ _ _ _) (hs.subtype _)]
    congr 1
    exact tsum_subtype (box d m)ᶜ (fun z => tri_conn d p a z)
  have hl := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hl
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto hl (Eventually.of_forall key)) bot_le

/-! ### Nearest neighbours are the `2d` unit steps -/

theorem lbp_step_apply (e : Fin d × Bool) (i : Fin d) :
    lbx_step e i = if i = e.1 then (if e.2 then 1 else -1) else 0 := by
  simp [lbx_step, Pi.single_apply]

theorem lbp_adj_add_step (u : Site d) (e : Fin d × Bool) :
    (hypercubicLattice d).Adj u (u + lbx_step e) := by
  obtain ⟨i, b⟩ := e
  rw [hypercubicLattice_adj]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [lbp_step_apply, hj]) (by simp)]
  cases b <;> simp [lbp_step_apply]

theorem lbp_adj_iff (u v : Site d) :
    (hypercubicLattice d).Adj u v ↔ ∃ e, v = u + lbx_step e := by
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => he ▸ lbp_adj_add_step u e⟩
  rw [hypercubicLattice_adj] at h
  have hs : ∑ i, (v i - u i).natAbs = 1 := by
    rw [← h]; exact Finset.sum_congr rfl fun i _ => by rw [← Int.natAbs_neg, neg_sub]
  obtain ⟨i, hi⟩ : ∃ i, v i - u i ≠ 0 := by
    by_contra hc; push Not at hc; simp [hc] at hs
  have hz : ∀ j, j ≠ i → v j - u j = 0 := by
    intro j hj
    have h2 := Finset.sum_le_sum_of_subset (f := fun k => (v k - u k).natAbs)
      (Finset.subset_univ {i, j})
    rw [Finset.sum_pair (Ne.symm hj), hs] at h2
    have : 0 < (v i - u i).natAbs := Int.natAbs_pos.2 hi
    exact Int.natAbs_eq_zero.1 (by omega)
  have hi1 : (v i - u i).natAbs = 1 := by
    have h2 := Finset.single_le_sum (f := fun k => (v k - u k).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hs] at h2
    have : 0 < (v i - u i).natAbs := Int.natAbs_pos.2 hi
    omega
  refine ⟨(i, decide (v i - u i = 1)), funext fun j => ?_⟩
  simp only [Pi.add_apply, lbp_step_apply]
  by_cases hj : j = i
  · subst hj
    rcases Int.natAbs_eq_iff.1 hi1 with h1 | h1 <;> simp at h1 <;> simp [h1] <;> omega
  · simp only [hj, ↓reduceIte, add_zero]
    have := hz j hj; omega

theorem lbp_step_injective : Function.Injective (lbx_step (d := d)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi := congrFun h i
  simp only [lbp_step_apply, ↓reduceIte] at hi
  by_cases hij : i = j
  · subst hij; cases b <;> cases c <;> simp_all
  · rw [ite_eq_right_iff.2 (fun h => absurd h hij)] at hi; cases b <;> simp at hi

open Classical in
/-- **Box bond sums as `ℤ^d` step sums.** -/
theorem lbp_sum_boxQ (n : ℕ) (p : ℝ) (F : lbc_Box d n → lbc_Box d n → ℝ) :
    ∑ u, ∑ v, lbc_boxQ d n p s(u, v) * F u v = p * ∑' u : Site d, ∑ e : Fin d × Bool,
      (if h : u ∈ box d n ∧ u + lbx_step e ∈ box d n then F ⟨u, h.1⟩ ⟨_, h.2⟩ else 0) := by
  have hin : ∀ u : lbc_Box d n, ∑ v, lbc_boxQ d n p s(u, v) * F u v =
      p * ∑ e : Fin d × Bool, (if h : u.1 + lbx_step e ∈ box d n then F u ⟨_, h⟩ else 0) := by
    intro u
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun e _ he => (⟨u.1 + lbx_step e, by
      by_contra hc; exact he (by simp [hc])⟩ : lbc_Box d n)) (fun _ _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro e₁ _ _ e₂ _ _ h
      exact lbp_step_injective (add_left_cancel (congrArg Subtype.val h))
    · intro v _ hv
      have hadj : (hypercubicLattice d).Adj u.1 v.1 := by
        by_contra hc
        exact hv (by rw [lbm_boxQ_of_not_mem (by rwa [SimpleGraph.mem_edgeSet]), zero_mul])
      obtain ⟨e, he⟩ := (lbp_adj_iff _ _).1 hadj
      have hm : u.1 + lbx_step e ∈ box d n := he ▸ v.2
      have hv' := hv
      rw [lbm_boxQ_of_mem ((SimpleGraph.mem_edgeSet _).2 hadj)] at hv'
      have hvv : (⟨_, hm⟩ : lbc_Box d n) = v := Subtype.ext he.symm
      refine ⟨e, Finset.mem_univ _, ?_, hvv⟩
      rw [dite_eq_left hm, hvv]; exact hv'
    · intro e _ he
      have hm : u.1 + lbx_step e ∈ box d n := by by_contra hc; exact he (by simp [hc])
      simp only [hm, ↓reduceDIte]
      rw [lbm_boxQ_of_mem ((SimpleGraph.mem_edgeSet _).2
        ((lbp_boxGraph_adj _ _).2 (lbp_adj_add_step u.1 e)))]
  simp_rw [hin, ← Finset.mul_sum]
  congr 1
  have hinj : Function.Injective (Subtype.val : lbc_Box d n → Site d) := Subtype.val_injective
  rw [← hinj.tsum_eq (f := fun u : Site d => ∑ e : Fin d × Bool,
      (if h : u ∈ box d n ∧ u + lbx_step e ∈ box d n then F ⟨u, h.1⟩ ⟨_, h.2⟩ else 0)),
    tsum_fintype]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
    by_cases h : u.1 + lbx_step e ∈ box d n
    · rw [dite_eq_left h, dite_eq_left ⟨u.2, h⟩]
    · rw [dite_eq_right h, dite_eq_right fun h' => h h'.2]
  · intro u hu
    by_contra hc
    exact hu (Finset.sum_eq_zero fun e _ => dite_eq_right fun h => hc ⟨⟨u, h.1⟩, rfl⟩)

end Box

/-! ## C. The box functions `F_N` and their bounds -/

section Bounds

variable {d : ℕ}

open Classical in
/-- `F_N(B, w)` on `Λ_n` with target `x` (P37-B's `lei_F`), read on `ℤ^d`; `0` unless
`w, x ∈ Λ_n`. -/
def lbp_Fb (d : ℕ) (p : ℝ) (n N : ℕ) (x : Site d) (B : Set (Site d)) (w : Site d) : ℝ :=
  if h : w ∈ box d n ∧ x ∈ box d n then
    lei_F (lbc_boxQ d n p) ⟨x, h.2⟩ N {b | b.1 ∈ B} ⟨w, h.1⟩
  else 0

theorem lbp_lei_F_eq {n : ℕ} (p : ℝ) (N : ℕ) (a b : lbc_Box d n) (C : Set (lbc_Box d n)) :
    lei_F (lbc_boxQ d n p) a N C b = lbp_Fb d p n N a.1 (Subtype.val '' C) b.1 := by
  unfold lbp_Fb
  rw [dite_eq_left ⟨b.2, a.2⟩]
  congr 1
  ext z
  simp [Subtype.val_injective.mem_set_image]

theorem lbp_ind_le_one (P : Prop) : lei_ind P ≤ 1 := by
  unfold lei_ind; split_ifs <;> norm_num

/-- `χ(p) = ∑_z τ_p(0, z)`, as used for the bounds. -/
def lbp_chi (d : ℕ) (p : ℝ) : ℝ := ∑' z : Site d, tri_conn d p (origin d) z

/-- The crude bound `F_N ≤ (2 d p χ)^N`. -/
def lbp_M (d : ℕ) (p : ℝ) (N : ℕ) : ℝ := (2 * d * p * lbp_chi d p) ^ N

theorem lbp_tsum_conn (p : ℝ) (a : Site d) :
    ∑' z, tri_conn d p a z = lbp_chi d p := by
  unfold lbp_chi
  rw [← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [tbr_conn_sub]; simp

theorem lbp_chi_nonneg (p : ℝ) : 0 ≤ lbp_chi d p :=
  tsum_nonneg fun _ => tri_conn_nonneg _ _ _ _

/-- One term of `lei_K`: `0 ≤ 𝔼[1{E'(w,u;A)} Φ] ≤ τ(w, u) M` when `0 ≤ Φ ≤ M`. -/
theorem lbp_K_term_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Φ : Set (lbc_Box d n) →
    lbc_Box d n → ℝ} {M : ℝ} (hΦ0 : ∀ B y, 0 ≤ Φ B y) (hΦ : ∀ B y, Φ B y ≤ M)
    (A : Set (lbc_Box d n)) (w u v : lbc_Box d n) :
    0 ≤ lei_E (lbc_boxQ d n p) (fun ω => lei_ind (lei_Ep ω A w u) * Φ (lei_clus ω s(u, v) w) v) ∧
    lei_E (lbc_boxQ d n p) (fun ω => lei_ind (lei_Ep ω A w u) * Φ (lei_clus ω s(u, v) w) v) ≤
      tri_conn d p w.1 u.1 * M := by
  have hq := lzd_boxQ_mem (d := d) n hp0 hp1
  have hM : 0 ≤ M := (hΦ0 ∅ w).trans (hΦ ∅ w)
  refine ⟨lei_E_nonneg hq fun _ => mul_nonneg (lei_ind_nonneg _) (hΦ0 _ _), ?_⟩
  have h1 : lei_E (lbc_boxQ d n p) (fun ω => lei_ind (lei_Ep ω A w u) *
      Φ (lei_clus ω s(u, v) w) v) ≤
        lei_E (lbc_boxQ d n p) fun ω => lei_ind (lei_conn ω w u) * M := by
    refine lei_E_le hq fun ω => ?_
    refine mul_le_mul ?_ (hΦ _ _) (hΦ0 _ _) (lei_ind_nonneg _)
    by_cases h : lei_Ep ω A w u
    · rw [lei_ind_pos h, lei_ind_pos h.1.1]
    · rw [lei_ind_neg h]; exact lei_ind_nonneg _
  refine h1.trans ?_
  rw [lei_E_mul_const]
  exact mul_le_mul_of_nonneg_right (lbm_boxTauLe d n p hp0 hp1 w u) hM

open Classical in
/-- The `(u, u + e)` term of `F_{N+1}(B, w)` on `Λ_n`, read on `ℤ^d`. -/
def lbp_T (d : ℕ) (p : ℝ) (n N : ℕ) (x : Site d) (B : Set (Site d)) (w u : Site d)
    (e : Fin d × Bool) : ℝ :=
  if h : u ∈ box d n ∧ u + lbx_step e ∈ box d n ∧ w ∈ box d n then
    lei_E (lbc_boxQ d n p) fun η => lei_ind (lei_Ep η {b | b.1 ∈ B} ⟨w, h.2.2⟩ ⟨u, h.1⟩) *
      lbp_Fb d p n N x (Subtype.val '' lei_clus η s(⟨u, h.1⟩, ⟨_, h.2.1⟩) ⟨w, h.2.2⟩)
        (u + lbx_step e)
  else 0

/-- **The recursion** `F_{N+1}(B, w) = p ∑_u ∑_e T(u, e)` on `Λ_n`. -/
theorem lbp_Fb_succ {n : ℕ} (p : ℝ) (N : ℕ) {x w : Site d} (hw : w ∈ box d n)
    (hx : x ∈ box d n) (B : Set (Site d)) :
    lbp_Fb d p n (N + 1) x B w = p * ∑' u, ∑ e, lbp_T d p n N x B w u e := by
  conv_lhs => rw [lbp_Fb, dite_eq_left ⟨hw, hx⟩]
  change lei_K _ _ _ _ = _
  unfold lei_K
  simp_rw [lbp_lei_F_eq p N ⟨x, hx⟩]
  rw [lbp_sum_boxQ n p (fun u v => lei_E (lbc_boxQ d n p) fun η =>
    lei_ind (lei_Ep η {b | b.1 ∈ B} ⟨w, hw⟩ u) *
      lbp_Fb d p n N x (Subtype.val '' lei_clus η s(u, v) ⟨w, hw⟩) v.1)]
  congr 1
  refine tsum_congr fun u => Finset.sum_congr rfl fun e _ => ?_
  unfold lbp_T
  by_cases h : u ∈ box d n ∧ u + lbx_step e ∈ box d n
  · rw [dite_eq_left h, dite_eq_left ⟨h.1, h.2, hw⟩]
  · rw [dite_eq_right h, dite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]

theorem lbp_lei_P_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : LeiCfg (lbc_Box d n) → Prop) : lei_P (lbc_boxQ d n p) P ≤ 1 := by
  have hq := lzd_boxQ_mem (d := d) n hp0 hp1
  calc lei_P (lbc_boxQ d n p) P ≤ lei_E (lbc_boxQ d n p) fun _ => 1 :=
        lei_E_le hq fun _ => lbp_ind_le_one _
    _ = 1 := by simp [lei_E, lei_sum_wt]

/-- **The crude bound** `0 ≤ F_N ≤ (2 d p χ)^N`, uniform in `n`, `x`, `B`, `w`, and the
matching bound `0 ≤ T(u, e) ≤ τ(w, u) (2 d p χ)^N` on the terms. -/
theorem lbp_Fb_bound (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (N : ℕ) :
    (∀ n x B w, 0 ≤ lbp_Fb d p n N x B w ∧ lbp_Fb d p n N x B w ≤ lbp_M d p N) ∧
    (∀ n x B w u e, 0 ≤ lbp_T d p n N x B w u e ∧
      lbp_T d p n N x B w u e ≤ tri_conn d p w u * lbp_M d p N) := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hT : ∀ N, (∀ n x B w, 0 ≤ lbp_Fb d p n N x B w ∧ lbp_Fb d p n N x B w ≤ lbp_M d p N) →
      ∀ n x B w u e, 0 ≤ lbp_T d p n N x B w u e ∧
        lbp_T d p n N x B w u e ≤ tri_conn d p w u * lbp_M d p N := by
    intro N hF n x B w u e
    unfold lbp_T
    split_ifs with h
    · exact lbp_K_term_le (n := n) hp0 hp1 (Φ := fun C y => lbp_Fb d p n N x (Subtype.val '' C) y.1)
        (fun _ _ => (hF _ _ _ _).1) (fun _ _ => (hF _ _ _ _).2) _ ⟨w, h.2.2⟩ ⟨u, h.1⟩ ⟨_, h.2.1⟩
    · exact ⟨le_rfl, mul_nonneg (tri_conn_nonneg _ _ _ _) (pow_nonneg (by
        have := lbp_chi_nonneg (d := d) p; positivity) _)⟩
  induction N with
  | zero =>
    refine ⟨fun n x B w => ?_, hT 0 fun n x B w => ?_⟩ <;>
    · unfold lbp_Fb
      split_ifs with h
      · exact ⟨lei_P_nonneg (lzd_boxQ_mem n hp0 hp1) _, by
          rw [lbp_M, pow_zero]; exact lbp_lei_P_le_one hp0 hp1 _⟩
      · simp [lbp_M]
  | succ N ih =>
    refine ⟨fun n x B w => ?_, hT (N + 1) fun n x B w => ?_⟩ <;>
    · by_cases h : w ∈ box d n ∧ x ∈ box d n
      · rw [lbp_Fb_succ p N h.1 h.2]
        have hb := ih.2 n x B w
        have hs : Summable fun u => ∑ e : Fin d × Bool, tri_conn d p w u * lbp_M d p N :=
          summable_sum fun e _ => (lbp_summable_conn hd hp0 hp w).mul_right _
        have hs' : Summable fun u => ∑ e, lbp_T d p n N x B w u e :=
          Summable.of_nonneg_of_le (fun u => Finset.sum_nonneg fun e _ => (hb u e).1)
            (fun u => Finset.sum_le_sum fun e _ => (hb u e).2) hs
        refine ⟨mul_nonneg hp0 (tsum_nonneg fun u => Finset.sum_nonneg fun e _ => (hb u e).1), ?_⟩
        refine (mul_le_mul_of_nonneg_left (hs'.tsum_le_tsum
          (fun u => Finset.sum_le_sum fun e _ => (hb u e).2) hs) hp0).trans_eq ?_
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [tsum_mul_left, tsum_mul_right, lbp_tsum_conn, lbp_M, lbp_M, pow_succ]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        push_cast; ring
      · unfold lbp_Fb; rw [dite_eq_right h]
        exact ⟨le_rfl, pow_nonneg (by have := lbp_chi_nonneg (d := d) p; positivity) _⟩

end Bounds

/-! ## D. Convergence of the box functions -/

section Limit

variable {d : ℕ}

theorem lbp_eventually_mem (a : Site d) : ∀ᶠ n in atTop, a ∈ box d n := by
  obtain ⟨R, hR⟩ := finite_subset_box {a} (Set.finite_singleton a)
  filter_upwards [eventually_ge_atTop R] with n hn
  exact box_mono d hn (hR rfl)

theorem lbp_measurable_comp (n : ℕ) (G : LeiCfg (lbc_Box d n) → ℝ) :
    Measurable fun ω => G (lbm_proj d n ω) :=
  (measurable_of_countable G).comp (lbm_measurable_proj n)

/-- **Dominated convergence for box expectations.** If the box integrands are uniformly bounded
and, read through `lbm_proj`, converge almost surely, the box expectations converge. -/
theorem lbp_tendsto_E {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p.toNNReal ≤ 1)
    {G : ∀ n, LeiCfg (lbc_Box d n) → ℝ} {M : ℝ} (hG : ∀ n η, |G n η| ≤ M)
    (hlim : ∀ᵐ ω ∂bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1,
      ∃ L, Tendsto (fun n => G n (lbm_proj d n ω)) atTop (𝓝 L)) :
    ∃ L, Tendsto (fun n => lei_E (lbc_boxQ d n p) (G n)) atTop (𝓝 L) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1
  refine ⟨∫ ω, limUnder atTop (fun n => G n (lbm_proj d n ω)) ∂μ, ?_⟩
  simp_rw [lbm_lei_E_eq_integral _ hp0 hp1]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (lbp_measurable_comp n (G n)).aestronglyMeasurable) (integrable_const M)
    (fun n => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hG n _) ?_
  filter_upwards [hlim] with ω hω
  exact tendsto_nhds_limUnder hω

/-- Dominated convergence for box expectations, with the almost-sure limit named. -/
theorem lbp_tendsto_E_to {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p.toNNReal ≤ 1)
    {G : ∀ n, LeiCfg (lbc_Box d n) → ℝ} {M : ℝ} (hG : ∀ n η, |G n η| ≤ M)
    {f : ConfigSpace (Sym2 (Site d)) → ℝ}
    (hlim : ∀ᵐ ω ∂bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1,
      Tendsto (fun n => G n (lbm_proj d n ω)) atTop (𝓝 (f ω))) :
    Tendsto (fun n => lei_E (lbc_boxQ d n p) (G n)) atTop
      (𝓝 (∫ ω, f ω ∂bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1)) := by
  simp_rw [lbm_lei_E_eq_integral _ hp0 hp1]
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (lbp_measurable_comp n (G n)).aestronglyMeasurable) (integrable_const M)
    (fun n => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hG n _) hlim

theorem lbp_mem_lei_clus_map {n : ℕ} (u v : lbc_Box d n) :
    (s(u, v) : Sym2 (lbc_Box d n)).map Subtype.val = s(u.1, v.1) := Sym2.map_mk _ _ _

open Classical in
/-- **The box functions converge**: for `0 ≤ p < p_c`, every `F_N(B, w)` on `Λ_n` with target
`x` converges as `n → ∞`. -/
theorem lbp_Fb_tendsto (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (N : ℕ) :
    ∀ x B w, ∃ L, Tendsto (fun n => lbp_Fb d p n N x B w) atTop (𝓝 L) := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hp1' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  have hAB : ∀ (n : ℕ) (B : Set (Site d)) (a : lbc_Box d n), a ∈ {b : lbc_Box d n | b.1 ∈ B} ↔
      Subtype.val a ∈ B := fun _ _ _ => Iff.rfl
  induction N with
  | zero =>
    intro x B w
    set G : ∀ n, LeiCfg (lbc_Box d n) → ℝ := fun n η =>
      if h : w ∈ box d n ∧ x ∈ box d n then
        lei_ind (lei_Ep η {b | b.1 ∈ B} ⟨w, h.1⟩ ⟨x, h.2⟩) else 0
    have hFG : ∀ n, lbp_Fb d p n 0 x B w = lei_E (lbc_boxQ d n p) (G n) := fun n => by
      unfold lbp_Fb
      by_cases h : w ∈ box d n ∧ x ∈ box d n
      · simp only [G, dite_eq_left h]; rfl
      · simp only [G, dite_eq_right h]; exact (lei_E_zero _).symm
    simp_rw [hFG]
    refine lbp_tendsto_E hp0 hp1' (M := 1) (fun n η => ?_) ?_
    · simp only [G]; split_ifs
      · rw [abs_of_nonneg (lei_ind_nonneg _)]; exact lbp_ind_le_one _
      · simp
    filter_upwards [lbp_ae_cluster_in_box hd hp0 hp hp1' w] with ω ⟨m, hm⟩
    refine ⟨lei_ind (lei_Ep (lbp_nn ω) B w x), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop m, lbp_eventually_mem w, lbp_eventually_mem x]
      with n hn hwn hxn
    simp only [G, dite_eq_left (And.intro hwn hxn)]
    refine lei_ind_congr ((lbp_Ep_iff Subtype.val_injective (lbp_agree n ω) (hAB n B)
      (w := ⟨w, hwn⟩) (lbp_inside_of fun z hz => box_mono d hn (hm z hz)) ⟨x, hxn⟩)).symm
  | succ N ih =>
    intro x B w
    obtain ⟨hF, hT⟩ := lbp_Fb_bound hd hp0 hp N
    have hTt : ∀ u e, ∃ L, Tendsto (fun n => lbp_T d p n N x B w u e) atTop (𝓝 L) := by
      intro u e
      set H : ∀ n, LeiCfg (lbc_Box d n) → ℝ := fun n η =>
        if h : u ∈ box d n ∧ u + lbx_step e ∈ box d n ∧ w ∈ box d n then
          lei_ind (lei_Ep η {b | b.1 ∈ B} ⟨w, h.2.2⟩ ⟨u, h.1⟩) *
            lbp_Fb d p n N x (Subtype.val '' lei_clus η s(⟨u, h.1⟩, ⟨_, h.2.1⟩) ⟨w, h.2.2⟩)
              (u + lbx_step e)
        else 0
      have hTH : ∀ n, lbp_T d p n N x B w u e = lei_E (lbc_boxQ d n p) (H n) := fun n => by
        unfold lbp_T
        by_cases h : u ∈ box d n ∧ u + lbx_step e ∈ box d n ∧ w ∈ box d n
        · simp only [H, dite_eq_left h]
        · simp only [H, dite_eq_right h]; exact (lei_E_zero _).symm
      simp_rw [hTH]
      refine lbp_tendsto_E hp0 hp1' (M := lbp_M d p N) (fun n η => ?_) ?_
      · simp only [H]; split_ifs
        · rw [abs_of_nonneg (mul_nonneg (lei_ind_nonneg _) (hF _ _ _ _).1)]
          exact (mul_le_of_le_one_left (hF _ _ _ _).1 (lbp_ind_le_one _)).trans (hF _ _ _ _).2
        · rw [abs_zero]; exact (hF 0 x B w).1.trans (hF 0 x B w).2
      filter_upwards [lbp_ae_cluster_in_box hd hp0 hp hp1' w] with ω ⟨m, hm⟩
      obtain ⟨L, hL⟩ := ih x (lei_clus (lbp_nn ω) s(u, u + lbx_step e) w) (u + lbx_step e)
      refine ⟨lei_ind (lei_Ep (lbp_nn ω) B w u) * L, (hL.const_mul _).congr' ?_⟩
      filter_upwards [eventually_ge_atTop m, lbp_eventually_mem u,
        lbp_eventually_mem (u + lbx_step e), lbp_eventually_mem w] with n hn hun hen hwn
      have hI : lbp_Inside (Subtype.val : lbc_Box d n → Site d) (lbp_nn ω) w :=
        lbp_inside_of fun z hz => box_mono d hn (hm z hz)
      simp only [H, dite_eq_left (And.intro hun (And.intro hen hwn))]
      rw [lbp_image_clus Subtype.val_injective (lbp_agree n ω) (w := ⟨w, hwn⟩) hI,
        lbp_mem_lei_clus_map]
      congr 1
      exact lei_ind_congr (lbp_Ep_iff Subtype.val_injective (lbp_agree n ω) (hAB n B)
        (w := ⟨w, hwn⟩) hI ⟨u, hun⟩).symm
    choose g hg using hTt
    have hs : Summable fun u => ∑ e : Fin d × Bool, tri_conn d p w u * lbp_M d p N :=
      summable_sum fun e _ => (lbp_summable_conn hd hp0 hp w).mul_right _
    refine ⟨p * ∑' u, ∑ e, g u e, ?_⟩
    refine (((tendsto_tsum_of_dominated_convergence hs
      (fun u => tendsto_finsetSum _ fun e _ => hg u e)
      (Eventually.of_forall fun n u => ?_))).const_mul p).congr' ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun e _ => (hT n x B w u e).1)]
      exact Finset.sum_le_sum fun e _ => (hT n x B w u e).2
    · filter_upwards [lbp_eventually_mem w, lbp_eventually_mem x] with n hwn hxn
      exact (lbp_Fb_succ p N hwn hxn B).symm

end Limit

/-! ## E. The two-point function, the coefficients, and the two `Prop`s -/

section Props

variable {d : ℕ}

open Classical in
/-- The box two-point function `τ_{Λ_n}(a, c)` read on `ℤ^d`, `0` unless `a, c ∈ Λ_n`. -/
def lbp_taub (d : ℕ) (p : ℝ) (n : ℕ) (a c : Site d) : ℝ :=
  if h : a ∈ box d n ∧ c ∈ box d n then lei_tau (lbc_boxQ d n p) ⟨a, h.1⟩ ⟨c, h.2⟩ else 0

theorem lbp_tau_box {n : ℕ} (p : ℝ) (a c : lbc_Box d n) :
    lei_tau (lbc_boxQ d n p) a c = lbp_taub d p n a.1 c.1 := by
  unfold lbp_taub; rw [dite_eq_left ⟨a.2, c.2⟩]

theorem lbp_taub_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (a c : Site d) :
    0 ≤ lbp_taub d p n a c ∧ lbp_taub d p n a c ≤ tri_conn d p a c := by
  unfold lbp_taub
  split_ifs with h
  · exact ⟨lei_P_nonneg (lzd_boxQ_mem n hp0 hp1) _, lbm_boxTauLe d n p hp0 hp1 _ _⟩
  · exact ⟨le_rfl, tri_conn_nonneg _ _ _ _⟩

open Classical in
/-- **`τ_{Λ_n} → τ`**: the box two-point function converges to `ℙ_p(a ↔ c)`. -/
theorem lbp_taub_tendsto (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (a c : Site d) :
    Tendsto (fun n => lbp_taub d p n a c) atTop (𝓝 (tri_conn d p a c)) := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hp1' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set G : ∀ n, LeiCfg (lbc_Box d n) → ℝ := fun n η =>
    if h : a ∈ box d n ∧ c ∈ box d n then lei_ind (lei_conn η ⟨a, h.1⟩ ⟨c, h.2⟩) else 0
  have hG : ∀ n, lbp_taub d p n a c = lei_E (lbc_boxQ d n p) (G n) := fun n => by
    unfold lbp_taub
    by_cases h : a ∈ box d n ∧ c ∈ box d n
    · simp only [G, dite_eq_left h]; rfl
    · simp only [G, dite_eq_right h]; exact (lei_E_zero _).symm
  have hint : ∫ ω, lei_ind (Connected d ω a c) ∂bernoulliProductMeasure (E := Sym2 (Site d))
      p.toNNReal hp1' = tri_conn d p a c := by
    rw [tri_conn_of_le_one hp1, ← integral_indicator_one (measurableSet_connected a c)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [lei_ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [hG]
  rw [← hint]
  refine lbp_tendsto_E_to hp0 hp1' (M := 1) (fun n η => ?_) ?_
  · simp only [G]; split_ifs
    · rw [abs_of_nonneg (lei_ind_nonneg _)]; exact lbp_ind_le_one _
    · simp
  filter_upwards [lbp_ae_cluster_in_box hd hp0 hp hp1' a] with ω ⟨m, hm⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m, lbp_eventually_mem a, lbp_eventually_mem c]
    with n hn han hcn
  simp only [G, dite_eq_left (And.intro han hcn)]
  refine lei_ind_congr ?_
  rw [lbp_conn_iff Subtype.val_injective (lbp_agree n ω) (a := ⟨a, han⟩)
    (lbp_inside_of fun z hz => box_mono d hn (hm z hz)) ⟨c, hcn⟩]
  exact (lbp_conn_iff_connected ω a c).symm

/-- `Π^{(N)}_{Λ_n}(0, x) = F_N(ℤ^d, 0) - δ_{N,0} δ_{0,x}` for `x ∈ Λ_n`. -/
theorem lbp_PiBox_eq (p : ℝ) {n N : ℕ} {x : Site d} (hx : x ∈ box d n) :
    lbc_PiBox d p n N x = lbp_Fb d p n N x univ 0 - if N = 0 then lbx_delta x else 0 := by
  unfold lbc_PiBox lbp_Fb lei_Pi
  rw [dite_eq_left hx, dite_eq_left ⟨lbc_zero_mem_box d n, hx⟩]
  have hU : {b : lbc_Box d n | b.1 ∈ (univ : Set (Site d))} = univ := by ext; simp
  rw [hU]
  congr 1
  split_ifs
  · simp only [lei_delta, lbx_delta, Subtype.mk.injEq]
    exact if_congr eq_comm rfl rfl
  · rfl

/-- **`lbx_BoxConvergence` holds** (`d ≥ 1`). -/
theorem lbp_boxConvergence (hd : 0 < d) : lbx_BoxConvergence d := by
  intro p hp0 hp N x
  obtain ⟨L, hL⟩ := lbp_Fb_tendsto hd hp0 hp N x univ 0
  refine ⟨L - if N = 0 then lbx_delta x else 0, (hL.sub_const _).congr' ?_⟩
  filter_upwards [lbp_eventually_mem x] with n hxn
  exact (lbp_PiBox_eq p hxn).symm

theorem lbp_tendsto_Pi (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (N : ℕ) (x : Site d) :
    Tendsto (fun n => lbc_PiBox d p n N x) atTop (𝓝 (lbc_Pi d p N x)) := by
  obtain ⟨L, hL⟩ := lbp_boxConvergence hd p hp0 hp N x
  rw [lbc_Pi, hL.limUnder_eq]; exact hL

theorem lbp_PiBox_abs_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (n N : ℕ)
    (x : Site d) : |lbc_PiBox d p n N x| ≤ lbp_M d p N + 1 := by
  by_cases hx : x ∈ box d n
  · rw [lbp_PiBox_eq p hx]
    have h := (lbp_Fb_bound hd hp0 hp N).1 n x univ 0
    have hδ : 0 ≤ lbx_delta x ∧ lbx_delta x ≤ 1 := by unfold lbx_delta; split_ifs <;> norm_num
    rw [abs_le]; constructor <;> split_ifs <;> linarith [h.1, h.2, hδ.1, hδ.2]
  · unfold lbc_PiBox; rw [dite_eq_right hx, abs_zero]
    linarith [(lbp_Fb_bound hd hp0 hp N).1 n x univ 0]

end Props

/-! ## F. The `ℤ^d` identity -/

section Identity

variable {d : ℕ}

theorem lbp_summable_steps (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (C : ℝ)
    (x : Site d) :
    Summable fun u => ∑ e : Fin d × Bool, C * tri_conn d p (u + lbx_step e) x := by
  refine summable_sum fun e _ => Summable.mul_left C ?_
  have h := (lbp_summable_conn hd hp0 hp x).comp_injective (add_left_injective (lbx_step e))
  exact h.congr fun u => htc_conn_comm p _ _

open Classical in
/-- **Tannery for the step sums** `∑_u ∑_e a_n(u) τ_{Λ_n}(u + e, x)`. -/
theorem lbp_tendsto_stepSum (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    {a : ℕ → Site d → ℝ} {A : Site d → ℝ} {C : ℝ}
    (ha : ∀ u, Tendsto (fun n => a n u) atTop (𝓝 (A u))) (hC : ∀ n u, |a n u| ≤ C)
    (x : Site d) :
    Tendsto (fun n => ∑' u, ∑ e : Fin d × Bool, (if u ∈ box d n ∧ u + lbx_step e ∈ box d n then
      a n u * lbp_taub d p n (u + lbx_step e) x else 0)) atTop
      (𝓝 (∑' u, ∑ e : Fin d × Bool, A u * tri_conn d p (u + lbx_step e) x)) := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hs := lbp_summable_steps hd hp0 hp C x
  refine tendsto_tsum_of_dominated_convergence hs (fun u => tendsto_finsetSum _ fun e _ => ?_)
    (Eventually.of_forall fun n u => ?_)
  · refine ((ha u).mul (lbp_taub_tendsto hd hp0 hp _ x)).congr' ?_
    filter_upwards [lbp_eventually_mem u, lbp_eventually_mem (u + lbx_step e)] with n hu he
    simp only [hu, he, and_self, ↓reduceIte]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    have hb := lbp_taub_bound hp0 hp1 n (u + lbx_step e) x
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact mul_le_mul (hC n u) hb.2 hb.1 ((abs_nonneg _).trans (hC n u))
    · rw [norm_zero]; exact mul_nonneg ((abs_nonneg _).trans (hC 0 u)) (tri_conn_nonneg _ _ _ _)

/-- `Π_M` on `Λ_n`, read on `ℤ^d`. -/
def lbp_PiMb (d : ℕ) (p : ℝ) (n M : ℕ) (u : Site d) : ℝ :=
  ∑ N ∈ range (M + 1), (-1) ^ N * lbc_PiBox d p n N u

theorem lbp_Pi_box {n : ℕ} (p : ℝ) (N : ℕ) (u : lbc_Box d n) :
    lei_Pi (lbc_boxQ d n p) ⟨0, lbc_zero_mem_box d n⟩ u N = lbc_PiBox d p n N u.1 := by
  unfold lbc_PiBox; rw [dite_eq_left u.2]

theorem lbp_PiM_box {n : ℕ} (p : ℝ) (M : ℕ) (u : lbc_Box d n) :
    lei_PiM (lbc_boxQ d n p) ⟨0, lbc_zero_mem_box d n⟩ u M = lbp_PiMb d p n M u.1 := by
  unfold lei_PiM lbp_PiMb; simp_rw [lbp_Pi_box]

theorem lbp_delta_box {n : ℕ} (u : lbc_Box d n) :
    lei_delta ⟨0, lbc_zero_mem_box d n⟩ u = lbx_delta u.1 := by
  simp only [lei_delta, lbx_delta, Subtype.ext_iff]
  exact if_congr eq_comm rfl rfl

open Classical in
/-- **P37-B's identity on `Λ_n`, read on `ℤ^d`.** -/
theorem lbp_box_identity (p : ℝ) {n : ℕ} (M : ℕ) {x : Site d} (hx : x ∈ box d n) :
    lbp_taub d p n 0 x = lbx_delta x + lbp_PiMb d p n M x +
      p * ∑' u, ∑ e : Fin d × Bool, (if u ∈ box d n ∧ u + lbx_step e ∈ box d n then
        (lbx_delta u + lbp_PiMb d p n M u) * lbp_taub d p n (u + lbx_step e) x else 0) +
      (-1) ^ (M + 1) * lei_R (lbc_boxQ d n p) ⟨0, lbc_zero_mem_box d n⟩ ⟨x, hx⟩ M := by
  have h := lei_laceExpansionIdentity (lbc_boxQ d n p) ⟨0, lbc_zero_mem_box d n⟩ ⟨x, hx⟩ M
  simp_rw [lbp_tau_box, lbp_PiM_box, lbp_delta_box, mul_assoc] at h
  rw [lbp_sum_boxQ n p (fun u v => (lbx_delta u.1 + lbp_PiMb d p n M u.1) *
    lbp_taub d p n v.1 x)] at h
  rw [h]
  congr 3

open Classical in
/-- P37-B's remainder bound on `Λ_n`, read on `ℤ^d`. -/
theorem lbp_box_R_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (M : ℕ) {x : Site d}
    (hx : x ∈ box d n) :
    lei_R (lbc_boxQ d n p) ⟨0, lbc_zero_mem_box d n⟩ ⟨x, hx⟩ M ≤ lbc_PiBox d p n (M + 1) x +
      p * ∑' u, ∑ e : Fin d × Bool, (if u ∈ box d n ∧ u + lbx_step e ∈ box d n then
        lbc_PiBox d p n (M + 1) u * lbp_taub d p n (u + lbx_step e) x else 0) := by
  have h := lei_R_le (lzd_boxQ_mem n hp0 hp1) ⟨0, lbc_zero_mem_box d n⟩ ⟨x, hx⟩ M
  simp_rw [lbp_tau_box, lbp_Pi_box, mul_assoc] at h
  rw [lbp_sum_boxQ n p (fun u v => lbc_PiBox d p n (M + 1) u.1 * lbp_taub d p n v.1 x)] at h
  refine h.trans_eq ?_
  congr 2

theorem lbp_abs_Pi_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (N : ℕ) (x : Site d) :
    |lbc_Pi d p N x| ≤ lbp_M d p N + 1 :=
  le_of_tendsto' (lbp_tendsto_Pi hd hp0 hp N x).abs fun n => lbp_PiBox_abs_le hd hp0 hp n N x

theorem lbp_PiMb_abs_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (n M : ℕ)
    (u : Site d) :
    |lbx_delta u + lbp_PiMb d p n M u| ≤ 1 + ∑ N ∈ range (M + 1), (lbp_M d p N + 1) := by
  have hδ : |lbx_delta u| ≤ 1 := by unfold lbx_delta; split_ifs <;> norm_num
  refine (abs_add_le _ _).trans (add_le_add hδ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun N _ => ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact lbp_PiBox_abs_le hd hp0 hp n N u

open Classical in
/-- **`lbx_XSpaceIdentity` holds** (`d ≥ 1`): the `ℤ^d` `M`-step lace identity with its
remainder bound, as the `n → ∞` limit of P37-B's identity on `Λ_n`. -/
theorem lbp_xSpaceIdentity (hd : 0 < d) : lbx_XSpaceIdentity d := by
  intro p hp0 hp _ _ M x
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  set c : ℝ := (-1) ^ (M + 1) with hc_def
  have hc : c * c = 1 := by rw [hc_def, ← mul_pow]; norm_num
  set Rb : ℕ → ℝ := fun n => if hx : x ∈ box d n then
    lei_R (lbc_boxQ d n p) ⟨0, lbc_zero_mem_box d n⟩ ⟨x, hx⟩ M else 0
  set Sb : ℕ → ℝ := fun n => ∑' u, ∑ e : Fin d × Bool,
    (if u ∈ box d n ∧ u + lbx_step e ∈ box d n then
      (lbx_delta u + lbp_PiMb d p n M u) * lbp_taub d p n (u + lbx_step e) x else 0)
  set S : ℝ := ∑' u, ∑ e : Fin d × Bool,
    (lbx_delta u + lbx_PiM d p M u) * tri_conn d p (u + lbx_step e) x
  have hPiM : ∀ u, Tendsto (fun n => lbp_PiMb d p n M u) atTop (𝓝 (lbx_PiM d p M u)) :=
    fun u => tendsto_finsetSum _ fun N _ => (lbp_tendsto_Pi hd hp0 hp N u).const_mul _
  have hSt : Tendsto Sb atTop (𝓝 S) :=
    lbp_tendsto_stepSum hd hp0 hp (fun u => tendsto_const_nhds.add (hPiM u))
      (fun n u => lbp_PiMb_abs_le hd hp0 hp n M u) x
  have hτ : Tendsto (fun n => lbp_taub d p n 0 x) atTop (𝓝 (lbx_tau d p x)) :=
    lbp_taub_tendsto hd hp0 hp 0 x
  set Rlim : ℝ := c * (lbx_tau d p x - lbx_delta x - lbx_PiM d p M x - p * S)
  have hR : Tendsto Rb atTop (𝓝 Rlim) := by
    refine ((((hτ.sub_const _).sub (hPiM x)).sub (hSt.const_mul p)).const_mul c).congr' ?_
    filter_upwards [lbp_eventually_mem x] with n hxn
    have h := lbp_box_identity p M hxn
    simp only [Rb, dite_eq_left hxn]
    rw [h]
    linear_combination (lei_R (lbc_boxQ d n p) ⟨0, lbc_zero_mem_box d n⟩ ⟨x, hxn⟩ M) * hc
  refine ⟨Rlim, ge_of_tendsto' hR fun n => ?_, ?_, ?_⟩
  · simp only [Rb]
    split_ifs with hx
    · exact lei_R_nonneg (lzd_boxQ_mem n hp0 hp1) _ _ _
    · exact le_rfl
  · set C := lbp_M d p (M + 1) + 1
    have hQ := (lbp_tendsto_Pi hd hp0 hp (M + 1) x).add ((lbp_tendsto_stepSum hd hp0 hp
      (a := fun n u => lbc_PiBox d p n (M + 1) u) (fun u => lbp_tendsto_Pi hd hp0 hp (M + 1) u)
      (fun n u => lbp_PiBox_abs_le hd hp0 hp n (M + 1) u) x).const_mul p)
    refine (le_of_tendsto_of_tendsto hR hQ ?_).trans ?_
    · filter_upwards [lbp_eventually_mem x] with n hxn
      simp only [Rb, dite_eq_left hxn]
      exact lbp_box_R_le hp0 hp1 M hxn
    · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp0)
      have hs := lbp_summable_steps hd hp0 hp C x
      have hb : ∀ u, ∑ e : Fin d × Bool, |lbc_Pi d p (M + 1) u| * tri_conn d p (u + lbx_step e) x ≤
          ∑ e : Fin d × Bool, C * tri_conn d p (u + lbx_step e) x := fun u =>
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
          (lbp_abs_Pi_le hd hp0 hp _ u) (tri_conn_nonneg _ _ _ _)
      have hs2 : Summable fun u => ∑ e : Fin d × Bool,
          |lbc_Pi d p (M + 1) u| * tri_conn d p (u + lbx_step e) x :=
        Summable.of_nonneg_of_le (fun u => Finset.sum_nonneg fun e _ =>
          mul_nonneg (abs_nonneg _) (tri_conn_nonneg _ _ _ _)) hb hs
      have hs1 : Summable fun u => ∑ e : Fin d × Bool,
          lbc_Pi d p (M + 1) u * tri_conn d p (u + lbx_step e) x :=
        Summable.of_norm_bounded hs2 fun u => by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (tri_conn_nonneg _ _ _ _)]
      refine (hs1.tsum_le_tsum (fun u => Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_right (le_abs_self _) (tri_conn_nonneg _ _ _ _)) hs2).trans_eq ?_
      refine tsum_congr fun u => Finset.sum_congr rfl fun e _ => ?_
      rw [lbx_tau, tbr_conn_sub]
  · have hS : S = ∑' u, ∑ e : Fin d × Bool,
        (lbx_delta u + lbx_PiM d p M u) * lbx_tau d p (x - (u + lbx_step e)) := by
      refine tsum_congr fun u => Finset.sum_congr rfl fun e _ => ?_
      rw [lbx_tau, tbr_conn_sub]
    rw [← hS]
    simp only [Rlim]
    linear_combination (-(lbx_tau d p x - lbx_delta x - lbx_PiM d p M x - p * S)) * hc

end Identity

/-! ## G. Assembly -/

/-- **`lbc_BoxLimit d` holds for every `d ≥ 1`**: P37-E2's two named `Prop`s are discharged. -/
theorem lbp_boxLimit {d : ℕ} (hd : 0 < d) : lbc_BoxLimit d :=
  lbx_boxLimit hd (lbp_boxConvergence hd) (lbp_xSpaceIdentity hd)

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`, from the
`ℤ^d` diagram sums alone** (P37-G1's capstone with `lbx_BoxConvergence` and
`lbx_XSpaceIdentity` discharged). -/
theorem lbp_highDimPercolation {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lzd_ZdDiagramSums d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lbm_highDimPercolation hK hA (d₀ := max d₀ 1) fun d hd =>
    ⟨lbp_boxConvergence (by have := le_trans (le_max_right d₀ 1) hd; omega),
      lbp_xSpaceIdentity (by have := le_trans (le_max_right d₀ 1) hd; omega),
      h d (le_trans (le_max_left _ _) hd)⟩

end StatMech.Percolation
