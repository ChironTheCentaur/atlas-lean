/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBALemma32
public import MathlibExt.Probability.Percolation.TriangleBASum
public import MathlibExt.Probability.Percolation.TriangleBA91
public import MathlibExt.Probability.Percolation.PcUpperOriented

/-!
# Box quantities for Barsky–Aizenman (1991), Proposition 3.1

The summed Lemmas 3.4 (`tbx_lemma34_sum_nabla`) and 3.2 (`tbl_lemma32_sum`) are stated in a finite
box `S` with the joint magnetization `m_S`, the green-free pair function `τ₂` and the two-green
probability. This file identifies these with the box magnetization `M_N`, its field derivative
`H_N` (`TriangleMagnetizationBox`) and the infinite-volume `M`, as BA91 (3.4) and (3.17)–(3.19)
need, when `S = Λ_N` and the green density is `γ = 1 - e^{-h}`.

## i. Key results

- `tbz_twoGreen_avg_eq` : `⟪ℙ(two green in C(0))⟫_{Λ_N} = M_N - (e^h - 1) H_N`
- `tbz_sum_tau2_eq` : `∑_{v ∈ Λ_N} τ₂(v, v) = H_N`
- `tbz_tendsto_magBoxH` : `H_N → H`; `tbz_sum_tau2_box_ge` : the boundary layer of `Λ_L` is small
- `tbz_openTriangle_eventually_lt` : `∇(c) → 0` as `c → ∞` (open triangle condition)
- `tbz_box_ineq`, `tbz_limit_ineq` : BA91 (3.20) in `Λ_N`, then in infinite volume
- `tbz_BA91Prop31` : **BA91 Proposition 3.1** at `p_c` on `ℤ^d`, `d ≥ 2`, discharging
  `tba_BA91Prop31` with no named hypothesis
- `tbz_delta_eq_two` : `δ = 2` under the triangle condition alone (`d ≥ 2`)

## ii. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, (3.4), (3.17)–(3.20)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The two-green term and the green-free sum in a box -/

/-- On `{C_S(0) = K}`, the cluster of `0` holds two distinct green sites iff `|G ∩ K| ≥ 2`. -/
theorem tbz_twoGreen_eq_sum (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (G : Finset (Site d)) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (tbb_twoGreen S G) =
      ∑ K ∈ S.powerset,
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) *
        (if 2 ≤ (G ∩ K).card then 1 else 0) := by
  classical
  rw [tbs_prob_eq_sum_cluster p hp hoS _ (fun K => 2 ≤ (G ∩ K).card) fun K _ ω hω => ?_,
    Finset.sum_filter]
  · refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs <;> simp
  simp only [tbb_twoGreen, Set.mem_iUnion, Set.mem_inter_iff, anT_within_iff_of_cluster hω]
  constructor
  · rintro ⟨g₁, hg₁, g₂, hg₂, hne, h₁, h₂⟩
    exact Finset.one_lt_card.mpr ⟨g₁, Finset.mem_inter.mpr ⟨hg₁, h₁⟩, g₂,
      Finset.mem_inter.mpr ⟨hg₂, h₂⟩, hne⟩
  · intro h
    obtain ⟨g₁, h₁, g₂, h₂, hne⟩ := Finset.one_lt_card.mp h
    exact ⟨g₁, (Finset.mem_inter.mp h₁).1, g₂, (Finset.mem_inter.mp h₂).1, hne,
      (Finset.mem_inter.mp h₁).2, (Finset.mem_inter.mp h₂).2⟩

/-- **The two-green identity for the averaged event** (BA91 (3.4) in a box):
`⟪ℙ(|C_{Λ_N}(0) ∩ G| ≥ 2)⟫_{Λ_N} = M_N(t, h) - (e^h - 1) H_N(t, h)` with `γ = 1 - e^{-h}`. -/
theorem tbz_twoGreen_avg_eq {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (N : ℕ) (h : ℝ) :
    tbg_gAvg (boxFinset d N) (1 - Real.exp (-h)) (fun G =>
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (tbb_twoGreen (boxFinset d N) G)) =
      tmb_magBox d N t h - (Real.exp h - 1) * tmb_magBoxH d N t h := by
  rw [tbg_magBox_sub_eq ht0 ht' N h]
  simp only [tbz_twoGreen_eq_sum _ ht' (tmb_origin_mem_boxFinset N)]
  rw [tbs_gAvg_sum]
  exact Finset.sum_congr rfl fun K _ => tbs_gAvg_const_mul _ _ _ _

/-- **The green-free sum is the field derivative** (BA91 (3.19)):
`∑_{v ∈ Λ_N} τ₂(v, v) = H_N(t, h)` with `γ = 1 - e^{-h}`. -/
theorem tbz_sum_tau2_eq {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (N : ℕ) (h : ℝ) :
    ∑ v ∈ boxFinset d N, tbs_tau2 t.toNNReal ht' (boxFinset d N) (1 - Real.exp (-h)) v v =
      tmb_magBoxH d N t h := by
  classical
  rw [tmb_magBoxH_eq ht0 ht' N h]
  simp only [tbl_tau2_eq _ ht' (tmb_origin_mem_boxFinset N), sub_sub_cancel, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKS : K ⊆ boxFinset d N := Finset.mem_powerset.mp hK
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hKS,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## B. Translating box clusters -/

/-- Translation maps open connections inside `T` to open connections inside `g • T`. -/
theorem tbz_connectedWithin_shift (g : Multiplicative (Site d)) (ω : ConfigSpace (Sym2 (Site d)))
    (T : Set (Site d)) {x y : Site d} (h : ω ∈ withinConnEvent d T x y) :
    ConfigSpace.shift g ω ∈ withinConnEvent d ((fun v => g • v) '' T) (g • x) (g • y) := by
  obtain ⟨hx, hy, hr⟩ := h
  let φ : openSubgraphInduce d ω T →g openSubgraphInduce d (ConfigSpace.shift g ω)
      ((fun v => g • v) '' T) :=
    { toFun := fun v => ⟨g • (v : Site d), Set.mem_image_of_mem _ v.2⟩
      map_rel' := fun {a b} hab => by
        simp only [openSubgraphInduce, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
          at hab ⊢
        exact (openSubgraph_adj_shift g ω a b).mpr hab }
  exact ⟨Set.mem_image_of_mem _ hx, Set.mem_image_of_mem _ hy, hr.map φ⟩

/-- `C_{g • T}(g • u)` of the shifted configuration is the translate of `C_T(u)`. -/
theorem tbz_clusterWithin_shift (g : Multiplicative (Site d)) (ω : ConfigSpace (Sym2 (Site d)))
    (T : Set (Site d)) (u : Site d) :
    clusterWithin d (ConfigSpace.shift g ω) ((fun v => g • v) '' T) (g • u) =
      (fun v => g • v) '' clusterWithin d ω T u := by
  ext z
  constructor
  · intro hz
    have hz' : ConfigSpace.shift g ω ∈ withinConnEvent d ((fun v => g • v) '' T) (g • u) z :=
      anT_mem_within_iff_cluster.mpr hz
    have h2 := tbz_connectedWithin_shift g⁻¹ (ConfigSpace.shift g ω) _ hz'
    have e1 : ConfigSpace.shift g⁻¹ (ConfigSpace.shift g ω) = ω := by
      have := congrFun (ConfigSpace.shift_inv_comp (E := Sym2 (Site d)) g) ω
      simpa using this
    have e2 : (fun v => g⁻¹ • v) '' ((fun v => g • v) '' T) = T := by
      rw [Set.image_image]; simp
    rw [e1, e2, inv_smul_smul] at h2
    exact ⟨g⁻¹ • z, anT_mem_within_iff_cluster.mp h2, smul_inv_smul g z⟩
  · rintro ⟨y, hy, rfl⟩
    exact anT_mem_within_iff_cluster.mp
      (tbz_connectedWithin_shift g ω T (anT_mem_within_iff_cluster.mpr hy))

/-- **Translation invariance of box-cluster tails.**
`ℙ(|C_{u + T}(u)| ≥ j) = ℙ(|C_T(0)| ≥ j)`. -/
theorem tbz_tailWithin_translate (p : ℝ≥0) (hp : p ≤ 1) (T : Set (Site d)) (u : Site d)
    (j : ℕ) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | j ≤ (clusterWithin d ω ((fun v => u + v) '' T) u).ncard} =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | j ≤ (clusterWithin d ω T (origin d)).ncard} := by
  set g : Multiplicative (Site d) := Multiplicative.ofAdd (-u)
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hpres : MeasurePreserving (ConfigSpace.shift g) μ μ :=
    bernoulli_translationInvariant (G := Multiplicative (Site d)) p hp g
  set eqv := MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Site d) => Bool)
    (MulAction.toPerm (β := Sym2 (Site d)) g)
  have hcoe : (eqv : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) =
      ConfigSpace.shift g := by
    rw [shift_eq_piCongrLeft]; rfl
  have hgu : g • u = origin d := by funext i; change -u i + u i = (0 : ℤ); ring
  have hgT : (fun v => g • v) '' ((fun v => u + v) '' T) = T := by
    have hgv : ∀ v : Site d, g • (u + v) = v := fun v => by
      funext i; change -u i + (u i + v i) = v i; ring
    rw [Set.image_image]
    simp only [hgv, Set.image_id']
  have hset : {ω : ConfigSpace (Sym2 (Site d)) |
      j ≤ (clusterWithin d ω ((fun v => u + v) '' T) u).ncard} =
      ConfigSpace.shift g ⁻¹' {ω | j ≤ (clusterWithin d ω T (origin d)).ncard} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hc := tbz_clusterWithin_shift g ω ((fun v => u + v) '' T) u
    rw [hgT, hgu] at hc
    rw [hc, Set.ncard_image_of_injective _ (MulAction.injective g)]
  have hpres' : MeasurePreserving eqv μ μ := hcoe ▸ hpres
  rw [hset, ← hcoe]
  simp only [Measure.real]
  rw [hpres'.measure_preimage_equiv]

/-! ## C. The joint magnetization against `M_k` and `M` -/

/-- **Tail form of the joint magnetization.** For `u ∈ S` and `γ = 1 - e^{-h}`,
`m_S(u) = ∑_{k < |S|} (1 - e^{-h}) e^{-hk} ℙ(|C_S(u)| ≥ k + 1)`. -/
theorem tbz_mJ_eq_tail (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)} {u : Site d} (hu : u ∈ S)
    (h : ℝ) :
    tbs_mJ p hp S (1 - Real.exp (-h)) u = ∑ k ∈ Finset.range S.card,
      (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          {ω | k + 1 ≤ (clusterWithin d ω (S : Set (Site d)) u).ncard} := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have huS : u ∈ (S : Set (Site d)) := Finset.mem_coe.mpr hu
  have e1 : tbs_mJ p hp S (1 - Real.exp (-h)) u = tbg_gAvg S (1 - Real.exp (-h)) (fun G =>
      μ.real (withinConnEvent d (S : Set (Site d)) u u ∩ tbs_toG (S : Set (Site d)) u G)) := by
    unfold tbs_mJ
    congr 1
    funext G
    congr 1
    ext ω
    exact ⟨fun h => ⟨⟨huS, huS, connectedWithin_refl ω _ ⟨u, huS⟩⟩, h⟩, fun h => h.2⟩
  have hmemB : ∀ B ∈ S.powerset, ∀ ω ∈ clusterEvent d (S : Set (Site d)) u (B : Set (Site d)),
      u ∈ B := by
    intro B _ ω hω
    rw [← Finset.mem_coe, ← (hω : clusterWithin d ω _ u = _)]
    exact ⟨huS, huS, connectedWithin_refl ω _ ⟨u, huS⟩⟩
  have htail : ∀ k : ℕ, μ.real {ω | k + 1 ≤ (clusterWithin d ω (S : Set (Site d)) u).ncard} =
      ∑ B ∈ (S.powerset.filter (fun B => u ∈ B ∧ u ∈ B)).filter (fun B => k + 1 ≤ B.card),
        μ.real (clusterEvent d (S : Set (Site d)) u (B : Set (Site d))) := by
    intro k
    rw [Finset.filter_filter]
    refine tbs_prob_eq_sum_cluster p hp huS _ _ fun B hB ω hω => ?_
    have hc : clusterWithin d ω (S : Set (Site d)) u = B := hω
    simp only [Set.mem_ofPred_eq, hc, Set.ncard_coe_finset]
    exact ⟨fun h => ⟨⟨hmemB B hB ω hω, hmemB B hB ω hω⟩, h⟩, fun h => h.2⟩
  rw [e1, tbs_gAvg_conn_toG_eq p hp huS, sub_sub_cancel]
  simp only [htail, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hcard : B.card ≤ S.card :=
    Finset.card_le_card (Finset.mem_powerset.mp hB)
  split_ifs with hB'
  · rw [← tmb_weight_sum h hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  · refine (Finset.sum_eq_zero fun k _ => ?_).symm
    simp_all

/-- **The joint magnetization is at most `M`.** For `t ∈ [0, 1]`, `h > 0` and any `S`, `u`,
`m_S(u) ≤ M(t, h)` (green density `1 - e^{-h}`). -/
theorem tbz_mJ_le_mag {t : ℝ} (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h)
    (S : Finset (Site d)) (u : Site d) :
    tbs_mJ t.toNNReal (by rwa [Real.toNNReal_le_one]) S (1 - Real.exp (-h)) u ≤
      tmg_mag d t h := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  by_cases hu : u ∈ S
  · rw [tbz_mJ_eq_tail _ ht' hu h]
    calc _ ≤ ∑ k ∈ Finset.range S.card,
          (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_tail d t (k + 1) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (tmb_offTail_le ht' S u _)
            (tmg_weight_nonneg hh k)
      _ ≤ tmg_mag d t h := (tmg_summable d t hh).sum_le_tsum _
          (fun k _ => mul_nonneg (tmg_weight_nonneg hh k) (tbd_tail_nonneg d t _))
  · have h0 : tbs_mJ t.toNNReal ht' S (1 - Real.exp (-h)) u = 0 := by
      unfold tbs_mJ
      have he : ∀ G, tbs_toG (S : Set (Site d)) u G = ∅ := fun G => by
        ext ω
        simp only [tbs_toG, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun g _ hc => hu (Finset.mem_coe.mp hc.1)
      simp only [he, measureReal_empty]
      exact tbg_gAvg_const _ _ 0
    rw [h0]
    exact tmg_mag_nonneg d t hh

/-- **The joint magnetization deep inside the box is at least `M_k`.** If `u + Λ_k ⊆ S`, then
`M_k(t, h) ≤ m_S(u)` (green density `1 - e^{-h}`). -/
theorem tbz_magBox_le_mJ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h)
    {S : Finset (Site d)} {u : Site d} {k : ℕ}
    (hsub : (boxFinset d k).image (fun v => u + v) ⊆ S) :
    tmb_magBox d k t h ≤
      tbs_mJ t.toNNReal (by rwa [Real.toNNReal_le_one]) S (1 - Real.exp (-h)) u := by
  classical
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  have hu : u ∈ S := hsub (Finset.mem_image.mpr ⟨origin d, by
    simpa using tmb_origin_mem_boxFinset (d := d) k, by funext i; simp [origin]⟩)
  have hcardk : (boxFinset d k).card ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (add_right_injective u)] at this
  rw [tmb_magBox_eq ht0 ht' k h, tbz_mJ_eq_tail _ ht' hu h]
  have hw : ∀ j : ℕ, 0 ≤ (1 - Real.exp (-h)) * Real.exp (-h) ^ j := tmg_weight_nonneg hh
  calc ∑ j ∈ Finset.range (boxFinset d k).card, (1 - Real.exp (-h)) * Real.exp (-h) ^ j *
        μ.real (tmb_tailEvent d (boxFinset d k : Set (Site d)) (j + 1))
      ≤ ∑ j ∈ Finset.range (boxFinset d k).card, (1 - Real.exp (-h)) * Real.exp (-h) ^ j *
        μ.real {ω | j + 1 ≤ (clusterWithin d ω (S : Set (Site d)) u).ncard} := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
        have htr := tbz_tailWithin_translate t.toNNReal ht' (boxFinset d k : Set (Site d)) u
          (j + 1)
        rw [tmb_tailEvent, ← htr]
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        refine hω.trans (Set.ncard_le_ncard (tbb_cluster_mono ?_ u)
          (tmb_clusterWithin_finite ω S u))
        rw [← Finset.coe_image]
        exact Finset.coe_subset.mpr hsub
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcardk)
        fun j _ _ => mul_nonneg (hw j) measureReal_nonneg

/-! ## D. The box limit `H_N → H` -/

/-- The box point mass `a_N(m) = ℙ_t(|C_{Λ_N}(0)| ≥ m) - ℙ_t(|C_{Λ_N}(0)| ≥ m + 1)`. -/
noncomputable def tbz_pmBox (d N : ℕ) {t : ℝ} (ht' : t.toNNReal ≤ 1) (m : ℕ) : ℝ :=
  (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
      (tmb_tailEvent d (boxFinset d N : Set (Site d)) m) -
    (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
      (tmb_tailEvent d (boxFinset d N : Set (Site d)) (m + 1))

theorem tbz_pmBox_eq {t : ℝ} (ht' : t.toNNReal ≤ 1) (N m : ℕ) :
    tbz_pmBox d N ht' m = ∑ K ∈ (boxFinset d N).powerset,
      if K.card = m then (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (clusterEvent d (boxFinset d N : Set (Site d)) (origin d) (K : Set (Site d))) else 0 := by
  classical
  unfold tbz_pmBox
  rw [tmb_tailEvent_eq_sum ht' _ (tmb_origin_mem_boxFinset N),
    tmb_tailEvent_eq_sum ht' _ (tmb_origin_mem_boxFinset N), Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases h1 : K.card = m
  · simp [h1]
  · by_cases h2 : m ≤ K.card
    · have h3 : m + 1 ≤ K.card := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ m + 1 ≤ K.card := by omega
      simp [h1, h2, h3]

theorem tbz_abs_pmBox_le {t : ℝ} (ht' : t.toNNReal ≤ 1) (N m : ℕ) :
    |tbz_pmBox d N ht' m| ≤ 1 := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  unfold tbz_pmBox
  have hmono : tmb_tailEvent d (boxFinset d N : Set (Site d)) (m + 1) ⊆
      tmb_tailEvent d (boxFinset d N : Set (Site d)) m := fun ω hω => by
    simp only [tmb_tailEvent, Set.mem_ofPred_eq] at hω ⊢; omega
  have h1 := measureReal_mono (μ := μ) hmono (measure_ne_top _ _)
  have h2 := measureReal_nonneg (μ := μ)
    (s := tmb_tailEvent d (boxFinset d N : Set (Site d)) (m + 1))
  have h3 := measureReal_le_one (μ := μ) (s := tmb_tailEvent d (boxFinset d N : Set (Site d)) m)
  rw [abs_le]; constructor <;> linarith

/-- `H_N(t, h) = ∑_m m e^{-hm} a_N(m)`. -/
theorem tbz_magBoxH_eq_fsum {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (N : ℕ) (h : ℝ) :
    tmb_magBoxH d N t h = tbu_fsum 1 (tbz_pmBox d N ht') h := by
  classical
  unfold tbu_fsum
  rw [tsum_eq_sum (s := Finset.range ((boxFinset d N).card + 1)) fun m hm => ?_]
  · rw [tmb_magBoxH_eq ht0 ht' N h]
    simp only [tbz_pmBox_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hKc : K.card ∈ Finset.range ((boxFinset d N).card + 1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hK)))
    rw [Finset.sum_eq_single_of_mem K.card hKc fun m _ hm => by simp [Ne.symm hm]]
    simp only [ite_true, pow_one]
    rw [← Real.exp_nat_mul]
    ring_nf
  · have hm' : (boxFinset d N).card < m := by
      rw [Finset.mem_range, not_lt] at hm; omega
    have h1 : (boxFinset d N).card < m + 1 := by omega
    simp [tbz_pmBox, tmb_tailEvent_eq_empty _ hm', tmb_tailEvent_eq_empty _ h1]

/-- **The box limit of the field derivative.** For `t ∈ [0, 1]` and `h > 0`,
`H_N(t, h) → H(t, h)`. -/
theorem tbz_tendsto_magBoxH {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun N => tmb_magBoxH d N t h) atTop (𝓝 (tbu_H d t h)) := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  simp only [tbz_magBoxH_eq_fsum ht0 ht' _ h]
  unfold tbu_fsum tbu_H tbu_fsum
  refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_mul_exp_neg_nat_mul 1 hh)
    (fun m => ?_) (Eventually.of_forall fun N m => ?_)
  · refine Tendsto.const_mul _ ?_
    exact (tmb_tendsto_tailEvent ht' m).sub (tmb_tendsto_tailEvent ht' (m + 1))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (tbz_abs_pmBox_le ht' N m)

/-! ## E. The boundary layer -/

/-- The sup-norm `max_i |x_i|` of a site. -/
def tbz_norm (x : Site d) : ℕ := Finset.univ.sup fun i => (x i).natAbs

theorem tbz_mem_box_iff {x : Site d} {n : ℕ} : x ∈ box d n ↔ tbz_norm x ≤ n := by
  simp only [mem_box, tbz_norm, Finset.sup_le_iff, Finset.mem_univ, true_implies]

theorem tbz_norm_origin : tbz_norm (origin d) = 0 := by
  simp [tbz_norm, origin]

/-- A lattice step changes the sup-norm by at most one. -/
theorem tbz_norm_adj {u v : Site d} (h : (hypercubicLattice d).Adj u v) :
    tbz_norm v ≤ tbz_norm u + 1 := by
  rw [hypercubicLattice_adj] at h
  refine Finset.sup_le fun i _ => ?_
  have hi : (u i - v i).natAbs ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => (u j - v j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hu : (u i).natAbs ≤ tbz_norm u :=
    Finset.le_sup (f := fun i => (u i).natAbs) (Finset.mem_univ i)
  have e : v i = u i - (u i - v i) := by ring
  rw [e]
  exact (Int.natAbs_sub_le _ _).trans (by omega)

/-- **A cluster that leaves `Λ_L` has at least `L + 1` sites.** -/
theorem tbz_card_cluster_ge (ω : ConfigSpace (Sym2 (Site d))) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) {L : ℕ} {y : Site d}
    (hy : y ∈ clusterWithin d ω (S : Set (Site d)) (origin d)) (hyL : y ∉ box d L) :
    L + 1 ≤ (clusterWithin d ω (S : Set (Site d)) (origin d)).ncard := by
  classical
  set A := clusterWithin d ω (S : Set (Site d)) (origin d)
  have hA : A.Finite := tmb_clusterWithin_finite ω S (origin d)
  have h0A : origin d ∈ A := ⟨hoS, hoS, connectedWithin_refl ω _ ⟨origin d, hoS⟩⟩
  have hyn : L < tbz_norm y := by
    by_contra hc; exact hyL (tbz_mem_box_iff.mpr (by omega))
  have key : ∀ r ≤ L, ∃ x ∈ A, tbz_norm x = r := by
    intro r hr
    by_contra hno
    push Not at hno
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · exact hno _ h0A (by rw [tbz_norm_origin, hr0])
    set T : Set (Site d) := {x | x ∈ A ∧ tbz_norm x < r}
    have h0T : origin d ∈ T := ⟨h0A, by rw [tbz_norm_origin]; exact hrpos⟩
    have hcl : ∀ u ∈ T, ∀ v ∈ (S : Set (Site d)), IsOpenEdge d ω u v → v ∈ T := by
      intro u hu v hv huv
      have hvA : v ∈ A := clusterWithin_closed hu.1 hv huv
      have hle := tbz_norm_adj huv.1
      have hne := hno v hvA
      exact ⟨hvA, by have := hu.2; omega⟩
    have hsub := tmb_clusterWithin_subset_of_closed (S := (S : Set (Site d))) h0T hcl
    have := (hsub hy).2
    omega
  have hrange : Finset.range (L + 1) ⊆ hA.toFinset.image tbz_norm := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := key r (by have := Finset.mem_range.mp hr; omega)
    exact Finset.mem_image.mpr ⟨x, hA.mem_toFinset.mpr hx, rfl⟩
  calc L + 1 = (Finset.range (L + 1)).card := (Finset.card_range _).symm
    _ ≤ (hA.toFinset.image tbz_norm).card := Finset.card_le_card hrange
    _ ≤ hA.toFinset.card := Finset.card_image_le
    _ = A.ncard := (Set.ncard_eq_toFinset_card A hA).symm

/-- `k e^{-hk} ≤ 1 / h` for `h > 0`. -/
theorem tbz_mul_exp_le {h : ℝ} (hh : 0 < h) (k : ℕ) :
    (k : ℝ) * Real.exp (-h) ^ k ≤ 1 / h := by
  rw [← Real.exp_nat_mul, le_div_iff₀ hh]
  have h1 := Real.add_one_le_exp (h * k)
  have h2 : Real.exp (↑k * -h) * Real.exp (h * k) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h3 : 0 < Real.exp (↑k * -h) := Real.exp_pos _
  nlinarith

/-- **The boundary layer is small** (BA91 (3.19)): for `L ≤ N`, `h > 0`,
`∑_{x ∈ Λ_L} τ₂(x, x) ≥ H_N - h⁻¹ ℙ(|C_{Λ_N}(0)| ≥ L + 1)` (green density `1 - e^{-h}`). -/
theorem tbz_sum_tau2_box_ge {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) {N L : ℕ}
    {h : ℝ} (hh : 0 < h) :
    tmb_magBoxH d N t h - 1 / h * (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (tmb_tailEvent d (boxFinset d N : Set (Site d)) (L + 1)) ≤
      ∑ x ∈ boxFinset d L, tbs_tau2 t.toNNReal ht' (boxFinset d N) (1 - Real.exp (-h)) x x := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set P : Finset (Site d) → ℝ := fun A =>
    μ.real (clusterEvent d (boxFinset d N : Set (Site d)) (origin d) (A : Set (Site d)))
  set q := Real.exp (-h)
  have hoS := tmb_origin_mem_boxFinset (d := d) N
  have hX : ∑ x ∈ boxFinset d L, tbs_tau2 t.toNNReal ht' (boxFinset d N) (1 - q) x x =
      ∑ A ∈ (boxFinset d N).powerset,
        ((boxFinset d L).filter (· ∈ A)).card * (P A * q ^ A.card) := by
    simp only [tbl_tau2_eq _ ht' hoS, sub_sub_cancel, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hX, tmb_magBoxH_eq ht0 ht' N h, tmb_tailEvent_eq_sum ht' _ hoS, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun A _ => ?_
  have hP0 : 0 ≤ P A := measureReal_nonneg
  have hq0 : 0 ≤ q ^ A.card := pow_nonneg (Real.exp_pos _).le _
  have hc0 : (0 : ℝ) ≤ ((boxFinset d L).filter (· ∈ A)).card := Nat.cast_nonneg _
  split_ifs with hA
  · have := tbz_mul_exp_le hh A.card
    have hPq : (A.card : ℝ) * q ^ A.card * P A ≤ 1 / h * P A := by
      rw [show (A.card : ℝ) * q ^ A.card * P A = ((A.card : ℝ) * q ^ A.card) * P A by ring]
      exact mul_le_mul_of_nonneg_right this hP0
    nlinarith [mul_nonneg hc0 (mul_nonneg hP0 hq0)]
  · rw [mul_zero, sub_zero]
    by_cases hE : (clusterEvent d (boxFinset d N : Set (Site d)) (origin d)
        (A : Set (Site d))).Nonempty
    · obtain ⟨ω, hω⟩ := hE
      have hc : clusterWithin d ω (boxFinset d N : Set (Site d)) (origin d) = A := hω
      have hAL : A ⊆ boxFinset d L := by
        intro y hy
        by_contra hyL
        have := tbz_card_cluster_ge ω (boxFinset d N) hoS (L := L) (y := y)
          (by rw [hc]; exact hy) (fun hb => hyL (mem_boxFinset.mpr hb))
        rw [hc, Set.ncard_coe_finset] at this
        exact hA this
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAL]
      exact le_of_eq (by ring)
    · rw [Set.not_nonempty_iff_eq_empty] at hE
      simp only [hE, measureReal_empty, mul_zero]
      exact mul_nonneg hc0 (mul_nonneg hP0 hq0)

/-! ## F. The open triangle far away -/

/-- **The open triangle tends to `0`** (the open triangle condition): if `∇_p(0) < ∞`, `p ≤ 1`,
then `∇_p(c) < ε` for all but finitely many `c`. -/
theorem tbz_openTriangle_eventually_lt {p : ℝ} (hp1 : p ≤ 1) (hT : tri_triangle d p < ⊤)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∀ᶠ c in cofinite, anT_openTriangle d p c < ε := by
  classical
  have hε3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε (by simp)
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
    (ENNReal.pow_pos hε3 2))).exists
  have hP1 : ∀ c, (∑' a, ∑' b, (hS S a * τ' (origin d) a) * τ' a b * (one (b - c) * τ' b c))
      < ε / 3 := by
    intro c
    refine anT_ennreal_lt_of_sq_lt (lt_of_le_of_lt ?_ hSsmall)
    refine (anT_tsum_cauchySchwarz p _ _ (fun a => ENNReal.mul_ne_top (hStop S a) (hτtop _ _))
      (fun b => ENNReal.mul_ne_top ENNReal.one_ne_top (hτtop _ _))).trans (le_of_eq ?_)
    rw [anT_weightTriangle_shift p one c]
    rfl
  have hP2 : ∀ c, (∑' a, ∑' b, (one a * τ' (origin d) a) * τ' a b * (hS S (b - c) * τ' b c))
      < ε / 3 := by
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
  have hlim : Tendsto (fun c : Site d => ∑ a ∈ S, ∑ v ∈ S, τ' a (v + c)) cofinite (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ a ∈ S, ∑ v ∈ S, 0 by simp]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun v _ => ?_
    have hsh : Tendsto (fun x : Site d => v - a + x) cofinite cofinite :=
      (add_right_injective (v - a)).tendsto_cofinite
    refine (hdecay.comp hsh).congr fun c => ?_
    simp only [Function.comp_apply, hτ']
    rw [tbr_conn_sub p (v + _) a]
    congr 2
    abel
  filter_upwards [hlim.eventually (gt_mem_nhds hε3)] with c hcsmall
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
    _ < ε / 3 + ε / 3 + ε / 3 :=
        ENNReal.add_lt_add (ENNReal.add_lt_add (hP1 c) (hP2 c)) (by rw [hP3 c]; exact hcsmall)
    _ = ε := ENNReal.add_thirds ε

/-! ## G. Paths in boxes -/

theorem tbz_add_mem_box {x v : Site d} {m n : ℕ} (hx : x ∈ box d m) (hv : v ∈ box d n) :
    x + v ∈ box d (m + n) := by
  rw [mem_box] at hx hv ⊢
  intro l
  simp only [Pi.add_apply]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hx l) (hv l))

theorem tbz_box_mono {x : Site d} {m n : ℕ} (hx : x ∈ box d m) (hmn : m ≤ n) : x ∈ box d n := by
  rw [mem_box] at hx ⊢
  exact fun l => (hx l).trans hmn

/-- The L-shaped path from `R e_i` through `0` to `R e_j` stays in `Λ_R`. -/
theorem tbz_path0_mem_box {i j : Fin d} (hij : i ≠ j) (R : ℕ) {k : ℕ} (hk : k ≤ 2 * R) :
    tbl_path 0 i j R k ∈ box d R := by
  rw [mem_box]
  intro l
  by_cases hli : l = i
  · subst hli
    rw [tbl_path_apply_i hij]
    simp only [Pi.zero_apply, zero_add]
    have : min k R ≤ R := min_le_right _ _
    omega
  by_cases hlj : l = j
  · subst hlj
    rw [tbl_path_apply_j hij]
    simp only [Pi.zero_apply, zero_add]
    have : max k R ≤ 2 * R := max_le hk (by omega)
    have : R ≤ max k R := le_max_right _ _
    omega
  · simp [tbl_path, hli, hlj]

/-- The L-shaped path from `x ∈ Λ_L` stays in `Λ_{L+R}`. -/
theorem tbz_path_mem_box {i j : Fin d} (hij : i ≠ j) {x : Site d} {L : ℕ} (hx : x ∈ box d L)
    (R : ℕ) {k : ℕ} (hk : k ≤ 2 * R) : tbl_path x i j R k ∈ box d (L + R) := by
  rw [tbl_path_add]
  exact tbz_add_mem_box hx (tbz_path0_mem_box hij R hk)

theorem tbz_magBox_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    0 ≤ tmb_magBox d k t h := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  rw [tmb_magBox_eq ht0 ht' k h]
  have hγ : 0 ≤ 1 - Real.exp (-h) := by
    have := Real.exp_le_one_iff.mpr (by linarith : -h ≤ 0); linarith
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg hγ (pow_nonneg (Real.exp_pos _).le _)) measureReal_nonneg

/-! ## H. The box inequality and its limit -/

/-- **BA91 (3.20) in a box.** Lemma 3.4 (summed, `X = Λ_L`) and Lemma 3.2 (summed) in
`S = Λ_N`, `L + R + k ≤ N`, with `a = R e_i`, `b = R e_j`, `n = 2R + 1`, `γ = 1 - e^{-h}`:
`C (M_k² (H_N - h⁻¹ ℙ(|C_N(0)| ≥ L + 1)) - M² Δ H_N)
  ≤ 2^{2dn} n (M_N - (e^h - 1) H_N) + 2nγ M H_N + (nγ)² H_N`,
`C = min(t, 1 - t)^{2dn} (1 - γ)^n`, `Δ = ∇(a) + ∇(b) + ∇(b - a)`. -/
theorem tbz_box_ineq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hT : tri_triangle d t < ⊤) {h : ℝ}
    (hh : 0 < h) {i j : Fin d} (hij : i ≠ j) (R k L N : ℕ) (hN : L + R + k ≤ N) :
    min (t.toNNReal : ℝ) (1 - t.toNNReal) ^ ((2 * R + 1) * (2 * d)) *
        (1 - (1 - Real.exp (-h))) ^ (2 * R + 1) *
        (tmb_magBox d k t h ^ 2 * (tmb_magBoxH d N t h - 1 / h *
            (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal
              (Real.toNNReal_le_one.mpr ht1)).real
              (tmb_tailEvent d (boxFinset d N : Set (Site d)) (L + 1))) -
          tmg_mag d t h ^ 2 * ((anT_openTriangle d t (Pi.single i (R : ℤ))).toReal +
            (anT_openTriangle d t (Pi.single j (R : ℤ))).toReal +
            (anT_openTriangle d t (Pi.single j (R : ℤ) - Pi.single i (R : ℤ))).toReal) *
            tmb_magBoxH d N t h) ≤
      2 ^ ((2 * R + 1) * (2 * d)) * (2 * (R : ℝ) + 1) *
          (tmb_magBox d N t h - (Real.exp h - 1) * tmb_magBoxH d N t h) +
        2 * (2 * (R : ℝ) + 1) * (1 - Real.exp (-h)) * tmg_mag d t h * tmb_magBoxH d N t h +
        ((2 * (R : ℝ) + 1) * (1 - Real.exp (-h))) ^ 2 * tmb_magBoxH d N t h := by
  classical
  have ht' : t.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr ht1
  have hpt : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  set γ := 1 - Real.exp (-h) with hγ
  have hγ0 : 0 ≤ γ := by
    have := Real.exp_le_one_iff.mpr (by linarith : -h ≤ 0); linarith
  have hγ1 : γ ≤ 1 := by have := Real.exp_pos (-h); linarith
  set S := boxFinset d N with hS
  set X := boxFinset d L with hX
  set a : Site d := Pi.single i (R : ℤ) with ha
  set b : Site d := Pi.single j (R : ℤ) with hb
  set m := tbs_mJ t.toNNReal ht' S γ with hm
  set T : Site d → ℝ := fun x => tbs_tau2 t.toNNReal ht' S γ x x with hTdef
  set M := tmg_mag d t h with hM
  set Mk := tmb_magBox d k t h with hMk
  set HN := tmb_magBoxH d N t h with hHN
  set tl := (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
    (tmb_tailEvent d (boxFinset d N : Set (Site d)) (L + 1)) with htl
  set n : ℝ := 2 * (R : ℝ) + 1 with hn
  have hn0 : 0 ≤ n := by positivity
  -- membership
  have hpathS : ∀ x ∈ X, tsg_sites (tbl_path x i j R) (2 * R) ⊆ S := by
    intro x hx c hc
    obtain ⟨k', hk', rfl⟩ := tsg_mem_sites.mp hc
    rw [hS, mem_boxFinset]
    exact tbz_box_mono (tbz_path_mem_box hij (mem_boxFinset.mp hx) R hk') (by omega)
  have hxaB : ∀ x ∈ X, x + a ∈ box d (L + R) := fun x hx => by
    rw [ha, ← tbl_path_zero x i j R]
    exact tbz_path_mem_box hij (mem_boxFinset.mp hx) R (Nat.zero_le _)
  have hxbB : ∀ x ∈ X, x + b ∈ box d (L + R) := fun x hx => by
    rw [hb, ← tbl_path_two x i j R]
    exact tbz_path_mem_box hij (mem_boxFinset.mp hx) R le_rfl
  have hxa : ∀ x ∈ X, x + a ∈ S := fun x hx => by
    rw [hS, mem_boxFinset]; exact tbz_box_mono (hxaB x hx) (by omega)
  have himg : ∀ u ∈ box d (L + R), (boxFinset d k).image (fun v => u + v) ⊆ S := by
    intro u hu c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    rw [hS, mem_boxFinset]
    exact tbz_box_mono (tbz_add_mem_box hu (mem_boxFinset.mp hv)) (by omega)
  have hmM : ∀ u, m u ≤ M := fun u => tbz_mJ_le_mag ht1 hh S u
  have hMk0 : 0 ≤ Mk := tbz_magBox_nonneg ht0 ht1 hh k
  have hM0 : 0 ≤ M := tmg_mag_nonneg d t hh
  have hm0 : ∀ u, 0 ≤ m u := tbx_mJ_nonneg t.toNNReal ht' S hγ0 hγ1
  have hT0 : ∀ x, 0 ≤ T x := fun x => tbx_tau2_nonneg t.toNNReal ht' S hγ0 hγ1 x x
  have hHN0 : 0 ≤ HN := tdm_magBoxH_nonneg ht0 ht1 N h
  have hXS : X ⊆ S := fun x hx => by
    rw [hS, mem_boxFinset]; exact tbz_box_mono (mem_boxFinset.mp hx) (by omega)
  have hTX : ∑ x ∈ X, T x ≤ HN := by
    rw [hHN, ← tbz_sum_tau2_eq ht0 ht' N h]
    exact Finset.sum_le_sum_of_subset_of_nonneg hXS fun x _ _ => hT0 x
  have hTXge : HN - 1 / h * tl ≤ ∑ x ∈ X, T x := tbz_sum_tau2_box_ge ht0 ht' hh
  have hT' : tri_triangle d ((t.toNNReal : ℝ≥0) : ℝ) < ⊤ := by rw [hpt]; exact hT
  have h34 := tbx_lemma34_sum_nabla t.toNNReal ht' (S := S) (tmb_origin_mem_boxFinset N) X a b
    hxa hγ0 hγ1 hmM hT'
  rw [hS, tbz_sum_tau2_eq ht0 ht' N h, ← hS] at h34
  simp only [hpt] at h34
  have h32 := tbl_lemma32_sum t.toNNReal ht' (S := S) (tmb_origin_mem_boxFinset N) hij R X
    hpathS hγ0 hγ1
  rw [hS, tbz_twoGreen_avg_eq ht0 ht' N h, ← hS] at h32
  -- abbreviations for the triangles
  set Δab := (anT_openTriangle d t a).toReal + (anT_openTriangle d t b).toReal with hΔab
  set Δc := (anT_openTriangle d t (b - a)).toReal with hΔc
  have hΔab0 : 0 ≤ Δab := by positivity
  have hΔc0 : 0 ≤ Δc := ENNReal.toReal_nonneg
  set P := ∑ x ∈ X, tbs_PEs t.toNNReal ht' S γ x (x + a) (x + b) with hP
  -- Lemma 3.4 gives `A ≤ P`
  have hmm : Mk ^ 2 * ∑ x ∈ X, T x ≤ ∑ x ∈ X, m (x + a) * m (x + b) * T x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hT0 x)
    rw [sq]
    exact mul_le_mul (tbz_magBox_le_mJ ht0 ht1 hh (himg _ (hxaB x hx)))
      (tbz_magBox_le_mJ ht0 ht1 hh (himg _ (hxbB x hx))) hMk0 (hm0 _)
  have hA : Mk ^ 2 * (HN - 1 / h * tl) - M ^ 2 * (Δab + Δc) * HN ≤ P := by
    have h1 : Mk ^ 2 * (HN - 1 / h * tl) ≤ Mk ^ 2 * ∑ x ∈ X, T x :=
      mul_le_mul_of_nonneg_left hTXge (sq_nonneg _)
    have h2 : M ^ 2 * Δc * ∑ x ∈ X, T x ≤ M ^ 2 * Δc * HN :=
      mul_le_mul_of_nonneg_left hTX (mul_nonneg (sq_nonneg _) hΔc0)
    have h34' : ∑ x ∈ X, m (x + a) * m (x + b) * T x - M ^ 2 * Δab * HN -
        M ^ 2 * Δc * ∑ x ∈ X, T x ≤ P := h34
    nlinarith
  -- Lemma 3.2 bounds `C P`
  set C := min (t.toNNReal : ℝ) (1 - t.toNNReal) ^ ((2 * R + 1) * (2 * d)) * (1 - γ) ^ (2 * R + 1)
    with hC
  have hC0 : 0 ≤ C := by
    refine mul_nonneg (pow_nonneg (le_min (NNReal.coe_nonneg _) ?_) _) (pow_nonneg (by linarith) _)
    have : ((t.toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast ht'
    linarith
  have hsum2 : ∑ x ∈ X, (m (x + a) + m (x + b)) * T x ≤ 2 * M * HN := by
    calc ∑ x ∈ X, (m (x + a) + m (x + b)) * T x ≤ ∑ x ∈ X, 2 * M * T x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
            (by linarith [hmM (x + a), hmM (x + b)]) (hT0 x)
      _ = 2 * M * ∑ x ∈ X, T x := by rw [Finset.mul_sum]
      _ ≤ 2 * M * HN := mul_le_mul_of_nonneg_left hTX (by positivity)
  have h32' : C * P ≤ 2 ^ ((2 * R + 1) * (2 * d)) * n * (tmb_magBox d N t h -
        (Real.exp h - 1) * HN) + n * γ * ∑ x ∈ X, (m (x + a) + m (x + b)) * T x +
        (n * γ) ^ 2 * ∑ x ∈ X, T x := h32
  have hnγ : 0 ≤ n * γ := mul_nonneg hn0 hγ0
  calc C * (Mk ^ 2 * (HN - 1 / h * tl) - M ^ 2 * (Δab + Δc) * HN)
      ≤ C * P := mul_le_mul_of_nonneg_left (by simpa [add_assoc] using hA) hC0
    _ ≤ _ := h32'
    _ ≤ _ := by
      have e1 := mul_le_mul_of_nonneg_left hsum2 hnγ
      have e2 := mul_le_mul_of_nonneg_left hTX (sq_nonneg (n * γ))
      nlinarith

/-- **BA91 (3.20) in infinite volume.** Letting `N → ∞`, then `L → ∞` (using `θ(t) = 0`), then
`k → ∞` in `tbz_box_ineq`:
`C (M² H - M² Δ H) ≤ 2^{2dn} n (M - (e^h - 1) H) + 2nγ M H + (nγ)² H`. -/
theorem tbz_limit_ineq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hT : tri_triangle d t < ⊤)
    (htheta : tbd_theta d t = 0) {h : ℝ} (hh : 0 < h) {i j : Fin d} (hij : i ≠ j) (R : ℕ) :
    min (t.toNNReal : ℝ) (1 - t.toNNReal) ^ ((2 * R + 1) * (2 * d)) *
        (1 - (1 - Real.exp (-h))) ^ (2 * R + 1) *
        (tmg_mag d t h ^ 2 * tbu_H d t h -
          tmg_mag d t h ^ 2 * ((anT_openTriangle d t (Pi.single i (R : ℤ))).toReal +
            (anT_openTriangle d t (Pi.single j (R : ℤ))).toReal +
            (anT_openTriangle d t (Pi.single j (R : ℤ) - Pi.single i (R : ℤ))).toReal) *
            tbu_H d t h) ≤
      2 ^ ((2 * R + 1) * (2 * d)) * (2 * (R : ℝ) + 1) *
          (tmg_mag d t h - (Real.exp h - 1) * tbu_H d t h) +
        2 * (2 * (R : ℝ) + 1) * (1 - Real.exp (-h)) * tmg_mag d t h * tbu_H d t h +
        ((2 * (R : ℝ) + 1) * (1 - Real.exp (-h))) ^ 2 * tbu_H d t h := by
  have ht' : t.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr ht1
  set C := min (t.toNNReal : ℝ) (1 - t.toNNReal) ^ ((2 * R + 1) * (2 * d)) *
    (1 - (1 - Real.exp (-h))) ^ (2 * R + 1) with hC
  set Δ := (anT_openTriangle d t (Pi.single i (R : ℤ))).toReal +
    (anT_openTriangle d t (Pi.single j (R : ℤ))).toReal +
    (anT_openTriangle d t (Pi.single j (R : ℤ) - Pi.single i (R : ℤ))).toReal with hΔ
  set M := tmg_mag d t h with hM
  set H := tbu_H d t h with hH
  set K := 2 ^ ((2 * R + 1) * (2 * d)) * (2 * (R : ℝ) + 1) with hK
  set c₁ := 2 * (2 * (R : ℝ) + 1) * (1 - Real.exp (-h)) with hc₁
  set c₂ := ((2 * (R : ℝ) + 1) * (1 - Real.exp (-h))) ^ 2 with hc₂
  set RHS := K * (M - (Real.exp h - 1) * H) + c₁ * M * H + c₂ * H with hRHS
  -- `N → ∞`
  have hN : ∀ k L : ℕ, C * (tmb_magBox d k t h ^ 2 * (H - 1 / h * tbd_tail d t (L + 1)) -
      M ^ 2 * Δ * H) ≤ RHS := by
    intro k L
    have hHN := tbz_tendsto_magBoxH (d := d) ht0 ht1 hh
    have hMN := tmb_tendsto_magBox (d := d) ht0 ht1 hh
    have htl := tmb_tendsto_tailEvent (d := d) ht' (L + 1)
    refine le_of_tendsto_of_tendsto (b := atTop) (f := fun N => C * (tmb_magBox d k t h ^ 2 *
        (tmb_magBoxH d N t h - 1 / h * (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal
          ht').real (tmb_tailEvent d (boxFinset d N : Set (Site d)) (L + 1))) -
        M ^ 2 * Δ * tmb_magBoxH d N t h))
      (g := fun N => K * (tmb_magBox d N t h - (Real.exp h - 1) * tmb_magBoxH d N t h) +
        c₁ * M * tmb_magBoxH d N t h + c₂ * tmb_magBoxH d N t h) ?_ ?_ ?_
    · exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hHN.sub
        (tendsto_const_nhds.mul htl))).sub (tendsto_const_nhds.mul hHN))
    · exact ((tendsto_const_nhds.mul (hMN.sub (tendsto_const_nhds.mul hHN))).add
        (tendsto_const_nhds.mul hHN)).add (tendsto_const_nhds.mul hHN)
    · exact eventually_atTop.2 ⟨L + R + k, fun N hN' =>
        tbz_box_ineq ht0 ht1 hT hh hij R k L N hN'⟩
  -- `L → ∞`
  have hL : ∀ k : ℕ, C * (tmb_magBox d k t h ^ 2 * H - M ^ 2 * Δ * H) ≤ RHS := by
    intro k
    have htail : Tendsto (fun L : ℕ => tbd_tail d t (L + 1)) atTop (𝓝 0) := by
      rw [← htheta]
      exact (tbu_tendsto_tail ht1).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun L : ℕ => C * (tmb_magBox d k t h ^ 2 *
        (H - 1 / h * tbd_tail d t (L + 1)) - M ^ 2 * Δ * H)) atTop
        (𝓝 (C * (tmb_magBox d k t h ^ 2 * (H - 1 / h * 0) - M ^ 2 * Δ * H))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (tendsto_const_nhds.mul htail))).sub tendsto_const_nhds)
    have := le_of_tendsto' hlim (fun L => hN k L)
    simpa using this
  -- `k → ∞`
  have hlim : Tendsto (fun k : ℕ => C * (tmb_magBox d k t h ^ 2 * H - M ^ 2 * Δ * H)) atTop
      (𝓝 (C * (M ^ 2 * H - M ^ 2 * Δ * H))) :=
    tendsto_const_nhds.mul ((((tmb_tendsto_magBox ht0 ht1 hh).pow 2).mul
      tendsto_const_nhds).sub tendsto_const_nhds)
  exact le_of_tendsto' hlim hL

/-! ## I. Barsky–Aizenman (1991), Proposition 3.1 -/

/-- `R ↦ ∇(R e_i)`, `R ↦ ∇(R e_j)`, `R ↦ ∇(R e_j - R e_i)` are all `< ε` for some `R`. -/
theorem tbz_exists_R {p : ℝ} (hp1 : p ≤ 1) (hT : tri_triangle d p < ⊤) {i j : Fin d}
    (hij : i ≠ j) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ R : ℕ, anT_openTriangle d p (Pi.single i (R : ℤ)) < ε ∧
      anT_openTriangle d p (Pi.single j (R : ℤ)) < ε ∧
      anT_openTriangle d p (Pi.single j (R : ℤ) - Pi.single i (R : ℤ)) < ε := by
  have hev := tbz_openTriangle_eventually_lt (d := d) hp1 hT hε
  have hinj : ∀ l : Fin d, Function.Injective fun R : ℕ => (Pi.single l (R : ℤ) : Site d) :=
    fun l R R' hRR' => by
      have := congrFun hRR' l
      simpa using this
  have hinj' : Function.Injective fun R : ℕ =>
      (Pi.single j (R : ℤ) - Pi.single i (R : ℤ) : Site d) := fun R R' hRR' => by
    have := congrFun hRR' j
    simpa [Pi.single_apply, hij.symm] using this
  have h1 := (hinj i).tendsto_cofinite.eventually hev
  have h2 := (hinj j).tendsto_cofinite.eventually hev
  have h3 := hinj'.tendsto_cofinite.eventually hev
  obtain ⟨R, hR⟩ := ((h1.and h2).and h3).exists
  exact ⟨R, hR.1.1, hR.1.2, hR.2⟩

/-- **Barsky–Aizenman (1991), Proposition 3.1 at `p_c` on `ℤ^d`, `d ≥ 2`** (inequality (3.20)):
under the triangle condition there are `ε > 0`, `c₁, c₂ ≥ 0`, `h₀ > 0` with
`ε M² H - c₁ h M H - c₂ h² H ≤ M - (e^h - 1) H` for `0 < h ≤ h₀`. This discharges the named
Prop `tba_BA91Prop31`. -/
theorem tbz_BA91Prop31 (hd : 2 ≤ d) : tba_BA91Prop31 d := by
  intro hT
  set t : ℝ := (pc d : ℝ) with ht
  have ht0 : 0 ≤ t := NNReal.coe_nonneg _
  have ht1 : t ≤ 1 := by rw [ht]; exact_mod_cast (pc_le_one (d := d))
  obtain ⟨hpc0, hpc1⟩ := pc_nontrivial_elementary hd
  have hpt : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  have htpos : 0 < t := by rw [ht]; exact_mod_cast hpc0
  have htlt : t < 1 := by rw [ht]; exact_mod_cast hpc1
  set q : ℝ := min t (1 - t) with hq
  have hq0 : 0 < q := lt_min htpos (by linarith)
  have htheta : tbd_theta d t = 0 := ttp_theta_pc_eq_zero (by omega) hT
  have hT' : tri_triangle d t < ⊤ := hT
  set i : Fin d := ⟨0, by omega⟩
  set j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  obtain ⟨R, hRa, hRb, hRc⟩ := tbz_exists_R ht1 hT' hij
    (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 6)).ne'
  have hΔ : (anT_openTriangle d t (Pi.single i (R : ℤ))).toReal +
      (anT_openTriangle d t (Pi.single j (R : ℤ))).toReal +
      (anT_openTriangle d t (Pi.single j (R : ℤ) - Pi.single i (R : ℤ))).toReal ≤ 1 / 2 := by
    have := ENNReal.toReal_lt_of_lt_ofReal hRa
    have := ENNReal.toReal_lt_of_lt_ofReal hRb
    have := ENNReal.toReal_lt_of_lt_ofReal hRc
    linarith
  set n : ℝ := 2 * (R : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by have : (0 : ℝ) ≤ R := Nat.cast_nonneg R; linarith
  set K := (2 * R + 1) * (2 * d) with hK
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  set C0 : ℝ := q ^ K * Real.exp (-1) ^ (2 * R + 1) with hC0
  have hC0pos : 0 < C0 := by positivity
  refine ⟨C0 / (2 * (2 ^ K * n)), by positivity, 2 / 2 ^ K, by positivity, n / 2 ^ K,
    by positivity, 1, one_pos, fun h hh hh1 => ?_⟩
  have hlim := tbz_limit_ineq ht0 ht1 hT' htheta hh hij R
  simp only [hpt] at hlim
  set M := tmg_mag d t h with hM
  set H := tbu_H d t h with hH
  have hM0 : 0 ≤ M := tmg_mag_nonneg d t hh
  have hH0 : 0 ≤ H := tbu_H_nonneg t h
  set γ := 1 - Real.exp (-h) with hγ
  have hγ0 : 0 ≤ γ := by
    have := Real.exp_le_one_iff.mpr (by linarith : -h ≤ 0); linarith
  have hγh : γ ≤ h := by have := Real.add_one_le_exp (-h); linarith
  -- the constant
  have hCge : C0 ≤ q ^ K * (1 - γ) ^ (2 * R + 1) := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _)
      (pow_nonneg hq0.le _)
    rw [hγ, sub_sub_cancel]
    exact Real.exp_le_exp.mpr (by linarith)
  set Δ := (anT_openTriangle d t (Pi.single i (R : ℤ))).toReal +
      (anT_openTriangle d t (Pi.single j (R : ℤ))).toReal +
      (anT_openTriangle d t (Pi.single j (R : ℤ) - Pi.single i (R : ℤ))).toReal with hΔdef
  set C := q ^ K * (1 - γ) ^ (2 * R + 1) with hC
  have hMH : 0 ≤ M ^ 2 * H := mul_nonneg (sq_nonneg _) hH0
  have hlow : C0 / 2 * (M ^ 2 * H) ≤ C * (M ^ 2 * H - M ^ 2 * Δ * H) := by
    have e : M ^ 2 * H - M ^ 2 * Δ * H = (1 - Δ) * (M ^ 2 * H) := by ring
    rw [e, show C * ((1 - Δ) * (M ^ 2 * H)) = (C * (1 - Δ)) * (M ^ 2 * H) by ring]
    refine mul_le_mul_of_nonneg_right ?_ hMH
    have : (1 : ℝ) / 2 ≤ 1 - Δ := by linarith
    nlinarith
  have hmain : C0 / 2 * (M ^ 2 * H) ≤ 2 ^ K * n * (M - (Real.exp h - 1) * H) +
      2 * n * γ * M * H + (n * γ) ^ 2 * H := hlow.trans hlim
  have hD : 0 < 2 ^ K * n := by positivity
  have hc1 : 2 * n * γ * M * H ≤ 2 ^ K * n * (2 / 2 ^ K * h * M * H) := by
    have e : 2 ^ K * n * (2 / 2 ^ K * h * M * H) = 2 * n * h * M * H := by
      field_simp
    rw [e]
    have hMH' : 0 ≤ M * H := mul_nonneg hM0 hH0
    calc 2 * n * γ * M * H = (2 * n) * (M * H) * γ := by ring
      _ ≤ (2 * n) * (M * H) * h :=
          mul_le_mul_of_nonneg_left hγh (mul_nonneg (by positivity) hMH')
      _ = 2 * n * h * M * H := by ring
  have hc2 : (n * γ) ^ 2 * H ≤ 2 ^ K * n * (n / 2 ^ K * h ^ 2 * H) := by
    have e : 2 ^ K * n * (n / 2 ^ K * h ^ 2 * H) = n ^ 2 * h ^ 2 * H := by
      field_simp
    rw [e, mul_pow]
    have : γ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hγ0 hγh 2
    have : n ^ 2 * γ ^ 2 ≤ n ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right this hH0
  have he : 2 ^ K * n * (C0 / (2 * (2 ^ K * n)) * M ^ 2 * H) = C0 / 2 * (M ^ 2 * H) := by
    field_simp
  have key : 2 ^ K * n * (C0 / (2 * (2 ^ K * n)) * M ^ 2 * H - 2 / 2 ^ K * h * M * H -
      n / 2 ^ K * h ^ 2 * H) ≤ 2 ^ K * n * (M - (Real.exp h - 1) * H) := by
    rw [mul_sub, mul_sub, he]
    linarith
  exact le_of_mul_le_mul_left key hD

/-- **`δ = 2` under the triangle condition, with no named hypothesis** (`d ≥ 2`). -/
theorem tbz_delta_eq_two (hd : 2 ≤ d) (hT : tri_TriangleCondition d) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tba_delta_eq_two hd (tbz_BA91Prop31 hd) hT

end Percolation

end StatMech
