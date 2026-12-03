/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceZdDiagramSumsProof
public import MathlibExt.Probability.Configuration.BernoulliErgodicity
public import MathlibExt.Probability.Percolation.InfiniteClusterCount
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarTopology

/-!
# Lace expansion, part G3b rung 2: the first-bond inequality on `ℤ^d`

Packet P37-G3b, rung 2. Rung 1 (`LaceZdDiagramSumsProof.lean`) reduced the open bubble of
`lzd_ZdDiagramSums_abs` to the named `Prop` `lzs_FirstBond d`. This file proves it for every `d`.

## What is proved

* `lz2_first_step`: if `x ≠ o` and `o ↔ x` in `ω`, some neighbour `v` of `o` has the bond
  `{o, v}` open and `v ↔ x` in `ω` with that bond closed (take a self-avoiding open path; its
  tail after the first step avoids `o`, hence avoids the bond `{o, v}`).
* `lz2_measure_open_inter`: under the Bernoulli product measure, the event "bond `b` open" is
  independent of every event read off the configuration with `b` closed, so
  `ℙ(ω_b = 1, ω^{b-closed} ∈ C) = p ℙ(ω^{b-closed} ∈ C)`.
* `lz2_firstBond : lzs_FirstBond d`: `τ_p(0, x) ≤ p ∑_{|e|=1} τ_p(e, x)` for `x ≠ 0`
  (union bound over the first step, the independence above, and monotonicity
  `ℙ(e ↔ x with b closed) ≤ τ_p(e, x)`).
* `lz2_zdDiagramSums_abs`, `lz2_highDimPercolation`: rung 1's reduction and capstone with the
  `lzs_FirstBond` hypothesis removed.
* **Re-spec of the weighted halves** (Sky, 2026-12-03): new named `Prop`s
  `lz2_WeightedBubbleMu` and `lz2_DiagramSumsNMu` carry `1 - μ_p D̂(k)`, the prefactor of `f₃`'s
  weight `U_{μ_p}`, in place of `1 - D̂(k)`. They are weaker (`lz2_weightedBubbleMu_of`,
  `lz2_diagramSumsNMu_of`, via `1 - D̂ ≤ 2(1 - μ D̂)`). Proving them, and adapting the `f₂`/`f₃`
  improvements downstream to consume them, is the next rung.

## Why the re-spec

`f₃` bounds `|Δ_k τ̂_p(l)|` by `f₃ U_{μ_p}(k, l)` with `U_μ ∝ 1 - μ D̂(k)`, and
`1 - μ_p D̂(k) → 1/χ(p)`
as `k → 0`. No bootstrap function controls a `(1 - cos k·x)`-weighted sum by `1 - D̂(k)`
uniformly at small `k`, while every route through `f₃` yields `1 - μ_p D̂(k)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Neighbours of the origin and the first step of an open path -/

/-- Every lattice neighbour of the origin is one of the `2d` unit vectors `lzs_nb j`. -/
theorem lz2_nb_of_adj {v : Site d} (h : (hypercubicLattice d).Adj (origin d) v) :
    ∃ j : Fin d × Bool, v = lzs_nb j := by
  obtain ⟨i, s, hs, rfl⟩ := (nearestNeighbour_iff_shift d (origin d) v).1 h
  have hsh : shift d (origin d) i s = Pi.single i s := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [shift, origin]
    · simp [shift, origin, hk]
  rw [hsh]
  rcases hs with rfl | rfl
  · exact ⟨(i, true), by simp [lzs_nb]⟩
  · exact ⟨(i, false), by simp [lzs_nb, Pi.single_neg]⟩

/-- The configuration `ω` with the bond `b` closed. -/
def lz2_close (ω : ConfigSpace (Sym2 (Site d))) (b : Sym2 (Site d)) :
    ConfigSpace (Sym2 (Site d)) :=
  Function.update ω b false

theorem lz2_close_le (ω : ConfigSpace (Sym2 (Site d))) (b : Sym2 (Site d)) :
    lz2_close ω b ≤ ω := by
  intro e
  by_cases he : e = b
  · subst he; simp [lz2_close]
  · simp [lz2_close, Function.update_of_ne he]

/-- Closing a bond can only destroy connections. -/
theorem lz2_connected_close {ω : ConfigSpace (Sym2 (Site d))} {b : Sym2 (Site d)} {u v : Site d}
    (h : Connected d (lz2_close ω b) u v) : Connected d ω u v := by
  refine h.mono ?_
  intro x y hxy
  rw [openSubgraph_adj] at hxy ⊢
  refine ⟨hxy.1, ?_⟩
  have := lz2_close_le ω b s(x, y)
  rw [hxy.2] at this
  exact le_antisymm (by simp) this

/-- A self-avoiding open path from `u` to `x ≠ u` leaves `u` through an open bond `{u, v}`, and its
tail joins `v` to `x` without using that bond. -/
theorem lz2_path_first {ω : ConfigSpace (Sym2 (Site d))} {u x : Site d}
    (q : (openSubgraph d ω).Walk u x) (hq : q.IsPath) (hux : u ≠ x) :
    ∃ v, (openSubgraph d ω).Adj u v ∧ Connected d (lz2_close ω s(u, v)) v x := by
  cases q with
  | nil => exact absurd rfl hux
  | @cons _ v _ hadj q' =>
    refine ⟨v, hadj, ⟨q'.transfer _ fun e he => ?_⟩⟩
    have hu : u ∉ q'.support := ((SimpleGraph.Walk.cons_isPath_iff hadj q').1 hq).2
    have hG := q'.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | h a b =>
      have hne : s(a, b) ≠ s(u, v) := by
        intro hab
        rw [hab] at he
        exact hu (q'.fst_mem_support_of_mem_edges he)
      rw [SimpleGraph.mem_edgeSet, openSubgraph_adj] at hG ⊢
      exact ⟨hG.1, by rw [lz2_close, Function.update_of_ne hne]; exact hG.2⟩

/-- **First step.** If `x ≠ 0` and `0 ↔ x` in `ω`, then for some unit vector `e = lzs_nb j` the bond
`{0, e}` is open and `e ↔ x` in `ω` with `{0, e}` closed. -/
theorem lz2_first_step {ω : ConfigSpace (Sym2 (Site d))} {x : Site d} (hx : x ≠ origin d)
    (h : Connected d ω (origin d) x) :
    ∃ j : Fin d × Bool, ω s(origin d, lzs_nb j) = true ∧
      Connected d (lz2_close ω s(origin d, lzs_nb j)) (lzs_nb j) x := by
  classical
  obtain ⟨w⟩ := h
  obtain ⟨v, hadj, hc⟩ := lz2_path_first w.toPath.1 w.toPath.2 (Ne.symm hx)
  rw [openSubgraph_adj] at hadj
  obtain ⟨j, rfl⟩ := lz2_nb_of_adj hadj.1
  exact ⟨j, hadj.2, hc⟩

/-! ## B. Independence of one bond from the configuration with that bond closed -/

section Indep

variable {E : Type*}

/-- The σ-algebra generated by the coordinates `ω_i`, `i ∈ S`. -/
abbrev lz2_sig (S : Set E) : MeasurableSpace (ConfigSpace E) :=
  ⨆ i ∈ S,
    MeasurableSpace.comap (fun ω : ConfigSpace E => ω i) (inferInstance : MeasurableSpace Bool)

theorem lz2_comap_le_sig {S : Set E} {i : E} (hi : i ∈ S) :
    MeasurableSpace.comap (fun ω : ConfigSpace E => ω i) (inferInstance : MeasurableSpace Bool) ≤
      lz2_sig S :=
  le_iSup₂ (f := fun i (_ : i ∈ S) =>
    MeasurableSpace.comap (fun ω : ConfigSpace E => ω i) (inferInstance : MeasurableSpace Bool))
    i hi

variable [DecidableEq E]

/-- `ω ↦ ω^{b-closed}` is measurable for the σ-algebra of the coordinates other than `b`. -/
theorem lz2_measurable_close (b : E) :
    Measurable[lz2_sig ({b}ᶜ : Set E)] (fun ω : ConfigSpace E => Function.update ω b false) := by
  rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro e
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  by_cases he : e = b
  · subst he
    simp only [Function.comp_def, Function.update_self]
    exact measurable_const
  · simp only [Function.comp_def, Function.update_of_ne he]
    rw [measurable_iff_comap_le]
    exact lz2_comap_le_sig (S := ({b}ᶜ : Set E)) he

/-- **Independence of one bond.** `ℙ(ω_b = 1, ω^{b-closed} ∈ C) = p ℙ(ω^{b-closed} ∈ C)`. -/
theorem lz2_measure_open_inter (p : NNReal) (hp : p ≤ 1) (b : E) {C : Set (ConfigSpace E)}
    (hC : MeasurableSet C) :
    (bernoulliProductMeasure (E := E) p hp).real
        ({ω | ω b = true} ∩ (fun ω => Function.update ω b false) ⁻¹' C) =
      p * (bernoulliProductMeasure (E := E) p hp).real
        ((fun ω => Function.update ω b false) ⁻¹' C) := by
  set μ := bernoulliProductMeasure (E := E) p hp
  have hii := (iIndepFun_iff_iIndep _ _ μ).1 (StatMech.FK.bernoulli_iIndepFun (E := E) p hp)
  have hle : ∀ i : E,
      MeasurableSpace.comap (fun ω : ConfigSpace E => ω i) (inferInstance : MeasurableSpace Bool) ≤
        (inferInstance : MeasurableSpace (ConfigSpace E)) := fun i =>
    (measurable_pi_apply i).comap_le
  have hind : Indep (lz2_sig ({b} : Set E)) (lz2_sig ({b}ᶜ : Set E)) μ :=
    indep_iSup_of_disjoint hle hii disjoint_compl_right
  have h1 : MeasurableSet[lz2_sig ({b} : Set E)] {ω : ConfigSpace E | ω b = true} :=
    lz2_comap_le_sig (Set.mem_singleton b) _ ⟨({true} : Set Bool), measurableSet_singleton _, rfl⟩
  have h2 := (lz2_measurable_close (E := E) b) hC
  have hmul := (Indep_iff _ _ μ).1 hind _ _ h1 h2
  have hb : μ {ω : ConfigSpace E | ω b = true} = (p : ENNReal) := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : E => bernoulliMeasure p hp) b
    have : {ω : ConfigSpace E | ω b = true} =
        Function.eval b ⁻¹' ({true} : Set Bool) := rfl
    rw [this, show μ = Measure.infinitePi (fun _ : E => bernoulliMeasure p hp) from rfl,
      hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      bernoulliMeasure_apply_true]
  simp only [Measure.real, hmul, hb, ENNReal.toReal_mul, ENNReal.coe_toReal]

end Indep

/-! ## C. The first-bond inequality -/

/-- **`lzs_FirstBond` holds for every `d`:** `τ_p(0, x) ≤ p ∑_{|e|=1} τ_p(e, x)` for `x ≠ 0`. -/
theorem lz2_firstBond : lzs_FirstBond d := by
  intro p hp0 hp1 x hx
  have hpn : p.toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]; exact hp1
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hpn
  have hconn : ∀ y z : Site d, tri_conn d p y z = μ.real {ω | Connected d ω y z} := by
    intro y z; simp only [tri_conn, hpn, ↓reduceDIte, μ]
  set b : Fin d × Bool → Sym2 (Site d) := fun j => s(origin d, lzs_nb j)
  set A : Fin d × Bool → Set (ConfigSpace (Sym2 (Site d))) := fun j =>
    {ω | ω (b j) = true} ∩ (fun ω => Function.update ω (b j) false) ⁻¹'
      {ω | Connected d ω (lzs_nb j) x}
  have hsub : {ω : ConfigSpace (Sym2 (Site d)) | Connected d ω (origin d) x} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin d × Bool)), A j := by
    intro ω hω
    obtain ⟨j, hj1, hj2⟩ := lz2_first_step hx hω
    simp only [Set.mem_iUnion]
    exact ⟨j, Finset.mem_univ _, hj1, hj2⟩
  have hA : ∀ j, μ.real (A j) ≤ p * tri_conn d p (lzs_nb j) x := by
    intro j
    rw [lz2_measure_open_inter p.toNNReal hpn (b j) (measurableSet_connected _ _),
      Real.coe_toNNReal _ hp0, hconn]
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hp0
    intro ω hω
    exact lz2_connected_close (b := b j) hω
  rw [hconn, Finset.mul_sum]
  calc μ.real {ω | Connected d ω (origin d) x}
      ≤ μ.real (⋃ j ∈ (Finset.univ : Finset (Fin d × Bool)), A j) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j, μ.real (A j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j, p * tri_conn d p (lzs_nb j) x := Finset.sum_le_sum fun j _ => hA j

/-! ## D. Rung 1's reduction and capstone without the first-bond hypothesis -/

/-- `lzd_ZdDiagramSums_abs d K A` for `A ≥ 256`, `d ≥ 16`, from `lzs_WeightedBubble` and
`lzs_DiagramSumsN` alone. -/
theorem lz2_zdDiagramSums_abs (hd : 16 ≤ d) {K A : ℝ} (hA : 256 ≤ A)
    (hWB : lzs_WeightedBubble d K A) (hDN : lzs_DiagramSumsN d K A) :
    lzd_ZdDiagramSums_abs d K A :=
  lzs_zdDiagramSums_abs hd hA lz2_firstBond hWB hDN

/-- The lace `Prop`s after G3b rung 2: `lzs_LaceProps` without `lzs_FirstBond`. -/
def lz2_LaceProps (d : ℕ) (K A : ℝ) : Prop :=
  lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lzd_BoxTauLe d ∧
    lzs_WeightedBubble d K A ∧ lzs_DiagramSumsN d K A

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`**, from
`lz2_LaceProps` (`K ≥ 1000`, `A ≥ 256`). -/
theorem lz2_highDimPercolation {K A : ℝ} (hK : 1000 ≤ K) (hA : 256 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lz2_LaceProps d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lzs_highDimPercolation hK hA (d₀ := d₀) fun d hd => by
    obtain ⟨hC, hX, hT, hW, hN⟩ := h d hd
    exact ⟨hC, hX, hT, lz2_firstBond, hW, hN⟩

/-! ## E. Re-spec of the weighted halves: the prefactor `1 - μ_p D̂(k)`

`f₃` controls `Δ_k τ̂_p(l)` only up to `U_{μ_p}(k, l)`, whose prefactor `1 - μ_p D̂(k)` tends to
`1/χ(p) > 0` as `k → 0`. A weighted diagram bounded through `f₃` therefore carries
`1 - μ_p D̂(k)`, not `1 - D̂(k)`. The re-spec (Sky, 2026-12-03) replaces `1 - D̂(k)` by
`1 - μ_p D̂(k)` in the weighted halves. Since `1 - D̂ ≤ 2 (1 - μ D̂)` for `0 ≤ μ ≤ 1`, the new
`Prop`s are implied by the old ones (with `A` doubled), so nothing provable is lost. -/

/-- `1 - D ≤ 2 (1 - μ D)` for `0 ≤ μ ≤ 1`, `-1 ≤ D ≤ 1`. -/
theorem lz2_one_sub_le_two_mul {μ D : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hD1 : D ≤ 1)
    (hD2 : -1 ≤ D) : 1 - D ≤ 2 * (1 - μ * D) := by
  rcases le_total 0 D with hD | hD
  · nlinarith [mul_le_mul_of_nonneg_right hμ1 hD]
  · nlinarith [mul_nonneg hμ0 (neg_nonneg.mpr hD)]

/-- **Re-spec'd named `Prop`: the `μ`-weighted open bubble.** As `lzs_WeightedBubble`, with
`1 - D̂(k)` replaced by `1 - μ_p D̂(k)`. -/
def lz2_WeightedBubbleMu (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ (n : ℕ) (k : Fin d → ℝ), ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
        ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2) ≤
      A * lbc_beta d * (1 - lsb_mu d p * htc_Dhat k)

/-- **Re-spec'd named `Prop`: the `N`-th diagrams**, weighted half with `1 - μ_p D̂(k)`. -/
def lz2_DiagramSumsNMu (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ n N : ℕ,
      (∑ x : lbc_Box d n,
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ (N + 1)) ∧
      ∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ max N 1 * (1 - lsb_mu d p * htc_Dhat k)

/-- The old weighted bubble implies the re-spec'd one, with `A` doubled. -/
theorem lz2_weightedBubbleMu_of (hd : 0 < d) {K A : ℝ} (hA : 0 ≤ A)
    (h : lzs_WeightedBubble d K A) : lz2_WeightedBubbleMu d K (2 * A) := by
  intro p hp0 hp h1 h2 h3 n k
  obtain ⟨hμ0, hμ⟩ := lsb_mu_facts hd hp0 hp
  have hμ1 : lsb_mu d p ≤ 1 := by
    have : 0 ≤ 1 / tri_chi d p := by
      have := tri_one_le_chi hd hp0 hp; positivity
    linarith
  have hkey := lz2_one_sub_le_two_mul hμ0 hμ1 (htc_Dhat_le_one hd k) (htc_neg_one_le_Dhat hd k)
  have hAb : 0 ≤ A * lbc_beta d := mul_nonneg hA (lbc_beta_nonneg hd)
  refine (h p hp0 hp h1 h2 h3 n k).trans ?_
  calc A * lbc_beta d * (1 - htc_Dhat k) ≤ A * lbc_beta d * (2 * (1 - lsb_mu d p * htc_Dhat k)) :=
        mul_le_mul_of_nonneg_left hkey hAb
    _ = 2 * A * lbc_beta d * (1 - lsb_mu d p * htc_Dhat k) := by ring

/-- The old `N`-th diagram `Prop` implies the re-spec'd one, with `A` doubled. -/
theorem lz2_diagramSumsNMu_of (hd : 0 < d) {K A : ℝ} (hA : 0 ≤ A)
    (h : lzs_DiagramSumsN d K A) : lz2_DiagramSumsNMu d K (2 * A) := by
  intro p hp0 hp h1 h2 h3 n N
  obtain ⟨hμ0, hμ⟩ := lsb_mu_facts hd hp0 hp
  have hμ1 : lsb_mu d p ≤ 1 := by
    have : 0 ≤ 1 / tri_chi d p := by
      have := tri_one_le_chi hd hp0 hp; positivity
    linarith
  have hb := lbc_beta_nonneg hd
  have hAb : 0 ≤ A * lbc_beta d := mul_nonneg hA hb
  have hpow : ∀ m : ℕ, (A * lbc_beta d) ^ m ≤ (2 * A * lbc_beta d) ^ m := fun m =>
    pow_le_pow_left₀ hAb (by nlinarith) m
  obtain ⟨hU, hW⟩ := h p hp0 hp h1 h2 h3 n N
  refine ⟨hU.trans (hpow _), fun k => (hW k).trans ?_⟩
  have hkey := lz2_one_sub_le_two_mul hμ0 hμ1 (htc_Dhat_le_one hd k) (htc_neg_one_le_Dhat hd k)
  have hm : 1 ≤ max N 1 := le_max_right _ _
  have h2m : (2 * A * lbc_beta d) ^ max N 1 = 2 ^ max N 1 * (A * lbc_beta d) ^ max N 1 := by
    rw [← mul_pow]; ring
  have h22 : (2 : ℝ) ≤ 2 ^ max N 1 := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ max N 1 := pow_le_pow_right₀ (by norm_num) hm
  have hP : 0 ≤ (A * lbc_beta d) ^ max N 1 := pow_nonneg hAb _
  have hq : 0 ≤ 1 - lsb_mu d p * htc_Dhat k := by
    nlinarith [htc_Dhat_le_one hd k, htc_neg_one_le_Dhat hd k]
  rw [h2m]
  calc (A * lbc_beta d) ^ max N 1 * (1 - htc_Dhat k)
      ≤ (A * lbc_beta d) ^ max N 1 * (2 * (1 - lsb_mu d p * htc_Dhat k)) :=
        mul_le_mul_of_nonneg_left hkey hP
    _ = 2 * ((A * lbc_beta d) ^ max N 1 * (1 - lsb_mu d p * htc_Dhat k)) := by ring
    _ ≤ 2 ^ max N 1 * ((A * lbc_beta d) ^ max N 1 * (1 - lsb_mu d p * htc_Dhat k)) :=
        mul_le_mul_of_nonneg_right h22 (mul_nonneg hP hq)
    _ = _ := by ring

end StatMech.Percolation
