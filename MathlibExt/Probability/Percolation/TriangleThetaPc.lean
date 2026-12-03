/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleMagnetizationBox
public import MathlibExt.Probability.Percolation.VanDenBergKeane
public import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris

/-!
# The triangle condition forces `θ(p_c) = 0`

For Bernoulli bond percolation on `ℤ^d`, `d ≥ 1`, this file proves that the triangle condition
`∇(p_c) < ∞` implies `θ(p_c) = 0`, with no other hypothesis.

## i. Overview

If `θ = θ(p) > 0`, the infinite cluster is almost surely unique
(`numInfiniteClusters_eq_one_ae_of_theta_pos`, Burton–Keane), so two sites with infinite clusters
are connected. The events `{|C(y)| ≥ n}` are increasing; approximating them by box events, which
depend on finitely many edges, the Harris inequality gives
`ℙ(|C(y)| ≥ n) ℙ(|C(z)| ≥ n) ≤ ℙ(|C(y)| ≥ n, |C(z)| ≥ n)`, and letting `n → ∞`,
`θ² ≤ ℙ(|C(y)| = |C(z)| = ∞) ≤ ℙ_p(y ↔ z)` for all `y, z` (translation invariance gives
`ℙ(|C(y)| = ∞) = θ`). Every term of the triangle diagram is then at least `θ⁶`, and there are
infinitely many terms, so `∇(p) = ∞`.

## ii. Key results

- `ttp_harris_tail` : `ℙ(|C(y)| ≥ n) ℙ(|C(z)| ≥ n) ≤ ℙ(|C(y)| ≥ n, |C(z)| ≥ n)`
- `ttp_harris_infinite` : the same for `{|C(y)| = ∞}` and `{|C(z)| = ∞}`
- `ttp_theta_sq_le_conn` : `θ(p)² ≤ ℙ_p(y ↔ z)`
- `ttp_triangle_eq_top` : `θ(p) > 0 → ∇(p) = ∞`
- `ttp_theta_pc_eq_zero` : **`∇(p_c) < ∞ → θ(p_c) = 0`**, `d ≥ 1`

## iii. Table of contents

- A. Box approximations of cluster-size events at any site
- B. Harris inequality for cluster-size events
- C. Two infinite clusters are connected
- D. The triangle diagram

## iv. References

- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation
  models*, J. Stat. Phys. 36 (1984) 107–143
- R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989)
  501–505
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Box approximations of cluster-size events at any site -/

/-- The event `{|C_{Λ_N}(y)| ≥ n}` that the cluster of `y` inside the box `Λ_N` has at least
`n` sites. -/
def ttp_ev (d N n : ℕ) (y : Site d) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | n ≤ (clusterWithin d ω (boxFinset d N : Set (Site d)) y).ncard}

theorem ttp_ev_isIncreasing (N n : ℕ) (y : Site d) : IsIncreasing (ttp_ev d N n y) := by
  intro ω ω' hle hω
  exact le_trans hω (Set.ncard_le_ncard (tmb_clusterWithin_mono hle _ _)
    (tmb_clusterWithin_finite ω' _ _))

theorem ttp_ev_dependsOn (N n : ℕ) (y : Site d) :
    _root_.DependsOn ((ttp_ev d N n y).indicator (fun _ => (1 : ℝ)))
      (edgesWithinFinset (boxFinset d N) : Set (Sym2 (Site d))) :=
  tmb_offTail_dependsOn (boxFinset d N) y n

theorem ttp_ev_mono_box (n : ℕ) (y : Site d) {M N : ℕ} (hMN : M ≤ N) :
    ttp_ev d M n y ⊆ ttp_ev d N n y := by
  intro ω hω
  simp only [ttp_ev, Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans (Set.ncard_le_ncard ?_ (tmb_clusterWithin_finite ω _ _))
  rintro z ⟨hz, hy, hc⟩
  obtain ⟨hy', hz', hc'⟩ := tbr_withinConnEvent_mono (S := (boxFinset d M : Set (Site d)))
    (S' := (boxFinset d N : Set (Site d)))
    (by simp only [tbr_coe_boxFinset]; exact fun w hw i => (hw i).trans hMN)
    y z ⟨hy, hz, hc⟩
  exact ⟨hz', hy', hc'⟩

/-- The box event lies in the lattice event. -/
theorem ttp_ev_subset (N n : ℕ) (y : Site d) :
    ttp_ev d N n y ⊆ {ω | (n : ℕ∞) ≤ (cluster d ω y).encard} := by
  intro ω hω
  simp only [ttp_ev, Set.mem_ofPred_eq] at hω ⊢
  have hsub : clusterWithin d ω (boxFinset d N : Set (Site d)) y ⊆ cluster d ω y :=
    fun z ⟨_, _, hc⟩ => hc.connected
  calc (n : ℕ∞) ≤ ((clusterWithin d ω (boxFinset d N : Set (Site d)) y).ncard : ℕ∞) := by
        exact_mod_cast hω
    _ = (clusterWithin d ω (boxFinset d N : Set (Site d)) y).encard :=
        (tmb_clusterWithin_finite ω _ _).cast_ncard_eq
    _ ≤ _ := Set.encard_le_encard hsub

/-- **Box events exhaust the lattice event.** `⋃_N {|C_{Λ_N}(y)| ≥ n} = {|C(y)| ≥ n}`. -/
theorem ttp_iUnion_ev (n : ℕ) (y : Site d) :
    (⋃ N, ttp_ev d N n y) = {ω | (n : ℕ∞) ≤ (cluster d ω y).encard} := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset fun N => ttp_ev_subset N n y) ?_
  intro ω hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_iUnion]
  obtain ⟨A, hA, hAn⟩ := Set.exists_subset_encard_eq hn
  have hAfin : A.Finite := Set.finite_of_encard_eq_coe hAn
  have hbox : ∀ a ∈ A, ∃ N, ω ∈ withinConnEvent d (box d N) y a :=
    fun a ha => tbr_exists_box (hA ha)
  choose! K hK using hbox
  refine ⟨hAfin.toFinset.sup K, ?_⟩
  have hsub : A ⊆ clusterWithin d ω (boxFinset d (hAfin.toFinset.sup K) : Set (Site d)) y := by
    intro a ha
    have hle : K a ≤ hAfin.toFinset.sup K := Finset.le_sup (hAfin.mem_toFinset.mpr ha)
    obtain ⟨hy, ha', hc⟩ := tbr_withinConnEvent_mono
      (S' := (boxFinset d (hAfin.toFinset.sup K) : Set (Site d)))
      (by rw [tbr_coe_boxFinset]; exact fun z hz i => (hz i).trans hle) y a (hK a ha)
    exact ⟨ha', hy, hc⟩
  have hcard := Set.ncard_le_ncard hsub (tmb_clusterWithin_finite ω _ _)
  rw [Set.ncard_def, hAn] at hcard
  simpa [ttp_ev] using hcard

theorem ttp_measurableSet_tail (n : ℕ) (y : Site d) :
    MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | (n : ℕ∞) ≤ (cluster d ω y).encard} := by
  rw [← ttp_iUnion_ev]
  exact MeasurableSet.iUnion fun N => measurableSet_of_dependsOn (ttp_ev_dependsOn N n y)

/-- **Box tails converge** at any site. -/
theorem ttp_tendsto_ev {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) (y : Site d) :
    Tendsto (fun N => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (ttp_ev d N n y))
      atTop (𝓝 ((bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | (n : ℕ∞) ≤ (cluster d ω y).encard})) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hmono : Monotone fun N => ttp_ev d N n y := fun M N hMN => ttp_ev_mono_box n y hMN
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [ttp_iUnion_ev n y] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

/-! ## B. Harris inequality for cluster-size events -/

/-- **Harris for cluster sizes.** `ℙ(|C(y)| ≥ n) ℙ(|C(z)| ≥ n) ≤ ℙ(|C(y)| ≥ n, |C(z)| ≥ n)`. -/
theorem ttp_harris_tail {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) (y z : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | (n : ℕ∞) ≤ (cluster d ω y).encard} *
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | (n : ℕ∞) ≤ (cluster d ω z).encard} ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        ({ω | (n : ℕ∞) ≤ (cluster d ω y).encard} ∩
          {ω | (n : ℕ∞) ≤ (cluster d ω z).encard}) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  refine le_of_tendsto' ((ttp_tendsto_ev hp n y).mul (ttp_tendsto_ev hp n z)) fun N => ?_
  have hH := ih_harris_of_finite_dependsOn hp (edgesWithinFinset (boxFinset d N))
    (ih_event_dependsOn_of_indicator (ttp_ev_dependsOn N n y))
    (ih_event_dependsOn_of_indicator (ttp_ev_dependsOn N n z))
    (ttp_ev_isIncreasing N n y) (ttp_ev_isIncreasing N n z)
  exact hH.trans (measureReal_mono (Set.inter_subset_inter (ttp_ev_subset N n y)
    (ttp_ev_subset N n z)))

/-- `⋂_n {|C(y)| ≥ n} = {C(y) infinite}`. -/
theorem ttp_iInter_tail (y : Site d) :
    (⋂ n : ℕ, {ω : ConfigSpace (Sym2 (Site d)) | (n : ℕ∞) ≤ (cluster d ω y).encard}) =
      {ω | (cluster d ω y).Infinite} := by
  ext ω
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have := h (hfin.toFinset.card + 1)
    rw [hfin.encard_eq_coe_toFinset_card] at this
    norm_cast at this
    omega
  · intro hinf n
    rw [Set.Infinite.encard_eq hinf]
    exact le_top

/-- **Harris for infinite clusters.**
`ℙ(|C(y)| = ∞) ℙ(|C(z)| = ∞) ≤ ℙ(|C(y)| = |C(z)| = ∞)`. -/
theorem ttp_harris_infinite {p : ℝ≥0} (hp : p ≤ 1) (y z : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real {ω | (cluster d ω y).Infinite} *
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real {ω | (cluster d ω z).Infinite} ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        ({ω | (cluster d ω y).Infinite} ∩ {ω | (cluster d ω z).Infinite}) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set A : ℕ → Set (ConfigSpace (Sym2 (Site d))) :=
    fun n => {ω | (n : ℕ∞) ≤ (cluster d ω y).encard}
  set B : ℕ → Set (ConfigSpace (Sym2 (Site d))) :=
    fun n => {ω | (n : ℕ∞) ≤ (cluster d ω z).encard}
  have hanti : ∀ w : Site d, Antitone fun n : ℕ =>
      {ω : ConfigSpace (Sym2 (Site d)) | (n : ℕ∞) ≤ (cluster d ω w).encard} :=
    fun w m n hmn ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact le_trans (by exact_mod_cast hmn) hω
  have h := ih_harris_iInter_of_antitone μ A B (hanti y) (hanti z)
    (fun n => ttp_measurableSet_tail n y) (fun n => ttp_measurableSet_tail n z)
    (fun n => ttp_harris_tail hp n y z)
  simp only [A, B, ttp_iInter_tail] at h
  exact h

/-- `ℙ(|C(y)| = ∞) = θ(p)`. -/
theorem ttp_infinite_eq_theta {p : ℝ≥0} (hp : p ≤ 1) (y : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real {ω | (cluster d ω y).Infinite} =
      theta d p hp := by
  have hset : ∀ w : Site d, {ω : ConfigSpace (Sym2 (Site d)) | (cluster d ω w).Infinite} =
      {ω | (⊤ : ℕ∞) ≤ (cluster d ω w).encard} := fun w => by
    ext ω
    simp only [Set.mem_ofPred_eq, top_le_iff, Set.encard_eq_top_iff]
  rw [hset y, tmb_tail_translate p hp y ⊤, ← hset (origin d)]
  rfl

/-! ## C. Two infinite clusters are connected -/

/-- **`θ² ≤ τ`.** For `d ≥ 1` and every `y, z`, `θ(p)² ≤ ℙ_p(y ↔ z)`. -/
theorem ttp_theta_sq_le_conn (hd : 1 ≤ d) {p : ℝ≥0} (hp : p ≤ 1) (y z : Site d) :
    theta d p hp ^ 2 ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real {ω | Connected d ω y z} := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  rcases (theta_nonneg d p hp).eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact measureReal_nonneg
  have huniq := numInfiniteClusters_eq_one_ae_of_theta_pos hd hp hpos
  have hsub : ({ω | (cluster d ω y).Infinite} ∩ {ω | (cluster d ω z).Infinite} :
      Set (ConfigSpace (Sym2 (Site d)))) ≤ᵐ[μ] {ω | Connected d ω y z} := by
    filter_upwards [huniq] with ω hω hyz
    obtain ⟨hy, hz⟩ := hyz
    obtain ⟨C, hC⟩ := Set.encard_eq_one.mp hω
    have hyC : cluster d ω y ∈ infiniteClusters d ω := ⟨hy, y, rfl⟩
    have hzC : cluster d ω z ∈ infiniteClusters d ω := ⟨hz, z, rfl⟩
    rw [hC, Set.mem_singleton_iff] at hyC hzC
    have hzz : z ∈ cluster d ω z := self_mem_cluster ω z
    rw [hzC, ← hyC] at hzz
    exact hzz
  have hle : μ.real ({ω | (cluster d ω y).Infinite} ∩ {ω | (cluster d ω z).Infinite}) ≤
      μ.real {ω | Connected d ω y z} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have hH := ttp_harris_infinite hp y z
  rw [ttp_infinite_eq_theta, ttp_infinite_eq_theta] at hH
  rw [sq]
  exact hH.trans hle

/-! ## D. The triangle diagram -/

/-- **A positive `θ` makes the triangle diagram infinite.** For `d ≥ 1`, `p ∈ [0, 1]` and
`θ(p) > 0`, `∇(p) = ∞`. -/
theorem ttp_triangle_eq_top (hd : 1 ≤ d) {p : ℝ} (hp1 : p ≤ 1)
    (hpos : 0 < tbd_theta d p) : tri_triangle d p = ⊤ := by
  have hp' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set θ := tbd_theta d p
  have hθ : θ = theta d p.toNNReal hp' := tbd_theta_of_le_one hp1
  have hconn : ∀ y z : Site d, ENNReal.ofReal (θ ^ 2) ≤ ENNReal.ofReal (tri_conn d p y z) := by
    intro y z
    refine ENNReal.ofReal_le_ofReal ?_
    have := ttp_theta_sq_le_conn hd hp' y z
    unfold tri_conn
    simp only [hp', ↓reduceDIte]
    rw [hθ]
    exact this
  have hc : ENNReal.ofReal (θ ^ 2) * ENNReal.ofReal (θ ^ 2) * ENNReal.ofReal (θ ^ 2) ≠ 0 := by
    have : ENNReal.ofReal (θ ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    exact mul_ne_zero (mul_ne_zero this this) this
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hinner : ∀ x : Site d, ∑' _ : Site d,
      ENNReal.ofReal (θ ^ 2) * ENNReal.ofReal (θ ^ 2) * ENNReal.ofReal (θ ^ 2) ≤
      ∑' y : Site d, ENNReal.ofReal (tri_conn d p (origin d) x) *
        ENNReal.ofReal (tri_conn d p x y) * ENNReal.ofReal (tri_conn d p y (origin d)) :=
    fun x => Summable.tsum_le_tsum (fun y =>
      mul_le_mul' (mul_le_mul' (hconn _ _) (hconn _ _)) (hconn _ _)) CompleteLattice.summable
      CompleteLattice.summable
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hc] at hinner
  unfold tri_triangle
  rw [eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ∑' _ : Site d, (⊤ : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero ENNReal.top_ne_zero).symm
    _ ≤ _ := Summable.tsum_le_tsum hinner CompleteLattice.summable CompleteLattice.summable

/-- **The triangle condition forces `θ(p_c) = 0`** (`d ≥ 1`, no other hypothesis). -/
theorem ttp_theta_pc_eq_zero (hd : 1 ≤ d) (hT : tri_TriangleCondition d) :
    tbd_theta d (pc d) = 0 := by
  refine le_antisymm ?_ (tbd_theta_nonneg d _)
  by_contra hpos
  push Not at hpos
  have := ttp_triangle_eq_top hd (tri_pc_le_one d) hpos
  exact (ne_of_lt hT) this

end Percolation

end StatMech
