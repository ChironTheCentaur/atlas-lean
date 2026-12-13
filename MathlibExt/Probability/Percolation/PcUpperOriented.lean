/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.OrientedFiniteRange
public import MathlibExt.Probability.Percolation.PcLowerSAW3D
public import MathlibExt.Probability.Percolation.HalfSpaceSlab

/-!
# Zero-topology pure-percolation upper bound `p_c(d) < 1` (`d ≥ 2`)

This module proves unconditionally, inside pure `MathlibExt` (with **zero** planar Jordan
topology, **zero** FK/random-cluster machinery, and **zero** Ising Peierls contours), that
Bernoulli bond percolation on `ℤ^d` has a nontrivial critical probability `0 < p_c(d) < 1` for
every dimension `d ≥ 2`, with an explicit certified rational upper bound:

* `pc 2 ≤ 8191 / 8192` (and hence `pc d ≤ 8191 / 8192 < 1` for all `d ≥ 2`),
* `3 / 4 ≤ theta 2 p hp` whenever `1 - p^2 ≤ (1 / 8)^4`,
* certified two-sided rational bracket for 3D bond percolation:
  `20218 / 100000 ≤ pc 3 ∧ pc 3 ≤ 8191 / 8192`.

The proof embeds the even-parity tilted lattice `{(m, n) ∈ ℤ² : 2 ∣ m + n}` bijectively into `ℤ²`
via `(m, n) ↦ ((m + n) / 2, (m - n) / 2)`, assigning to each even site its two outgoing positive-
axis bonds `s(x, x + e₀)` and `s(x, x + e₁)`. Distinct even sites have pairwise disjoint edge
supports (`Δ = 1`), so `orientedPercolation_prob_ge_three_fourths` immediately implies `θ₂(p) ≥ 3/4`
whenever `1 - p^2 ≤ (1 / 8)^4`, and dimension monotonicity (`pc_succ_le_pc`) lifts this to all
`d ≥ 2`.

## Main results

* `StatMech.Percolation.theta_two_ge_three_fourths_of_one_sub_sq_le`:
  `1 - p^2 ≤ (1 / 8)^4 → 3 / 4 ≤ θ₂(p)`.
* `StatMech.Percolation.pc_two_le_8191_div_8192`: certified upper bound `pc 2 ≤ 8191 / 8192`.
* `StatMech.Percolation.pc_le_8191_div_8192_of_two_le`: `∀ d ≥ 2, pc d ≤ 8191 / 8192`.
* `StatMech.Percolation.pc_nontrivial_elementary`: zero-topology proof of `0 < pc d ∧ pc d < 1`
  for all `d ≥ 2`.
* `StatMech.Percolation.pc_three_certified_bracket`: `20218 / 100000 ≤ pc 3 ∧ pc 3 ≤ 8191 / 8192`.

## References

* R. Durrett, *Oriented percolation in two dimensions*, Ann. Probab. 12 (1984), 999–1040.
* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Chapter 1.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped NNReal ENNReal

namespace StatMech
namespace Percolation

open StatMech.Lattice StatMech.ConfigSpace

/-! ## A. Even-parity tilted-lattice embedding into `ℤ²` -/

/-- Bijection from even-parity tilted-lattice coordinates `(m, n)` (`2 ∣ m + n`) into `ℤ²`,
sending `(m, n) ↦ ((m + n) / 2, (m - n) / 2)`. -/
def tiltedToSquare (v : ℤ × ℤ) : Site 2 :=
  fun i => if i.1 = 0 then (v.1 + v.2) / 2 else (v.1 - v.2) / 2

lemma tiltedToSquare_zero : tiltedToSquare (0, 0) = origin 2 := by
  funext i
  fin_cases i <;> simp [tiltedToSquare, origin]

lemma tiltedToSquare_inj_even {v w : ℤ × ℤ} (hv : (v.1 + v.2) % 2 = 0)
    (hw : (w.1 + w.2) % 2 = 0) (heq : tiltedToSquare v = tiltedToSquare w) : v = w := by
  have h0 : (v.1 + v.2) / 2 = (w.1 + w.2) / 2 := by
    simpa [tiltedToSquare] using congrFun heq ⟨0, by omega⟩
  have h1 : (v.1 - v.2) / 2 = (w.1 - w.2) / 2 := by
    simpa [tiltedToSquare] using congrFun heq ⟨1, by omega⟩
  exact Prod.ext (by omega) (by omega)

lemma tiltedToSquare_step_up {v : ℤ × ℤ} (hv : (v.1 + v.2) % 2 = 0) :
    tiltedToSquare (v.1 + 1, v.2 + 1) =
      coordShift (tiltedToSquare v) ⟨0, by omega⟩ (stepSign true) := by
  funext i
  fin_cases i
  · simp [tiltedToSquare, coordShift, stepSign]; omega
  · simp [tiltedToSquare, coordShift, stepSign]

lemma tiltedToSquare_step_down {v : ℤ × ℤ} (hv : (v.1 + v.2) % 2 = 0) :
    tiltedToSquare (v.1 + 1, v.2 - 1) =
      coordShift (tiltedToSquare v) ⟨1, by omega⟩ (stepSign true) := by
  funext i
  fin_cases i
  · simp [tiltedToSquare, coordShift, stepSign]
  · simp [tiltedToSquare, coordShift, stepSign]; omega

/-- The positive `0`-axis (east) bond out of `x ∈ ℤ²`. -/
def eastBond (x : Site 2) : Sym2 (Site 2) :=
  s(x, coordShift x ⟨0, by omega⟩ (stepSign true))

/-- The positive `1`-axis (north) bond out of `x ∈ ℤ²`. -/
def northBond (x : Site 2) : Sym2 (Site 2) :=
  s(x, coordShift x ⟨1, by omega⟩ (stepSign true))

lemma eastBond_ne_northBond (x y : Site 2) : eastBond x ≠ northBond y := by
  intro h
  rw [eastBond, northBond, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := congrFun h2 ⟨0, by omega⟩
    have := congrFun h1 ⟨0, by omega⟩
    simp [coordShift, stepSign] at *
    omega
  · have := congrFun h2 ⟨0, by omega⟩
    have := congrFun h1 ⟨0, by omega⟩
    simp [coordShift, stepSign] at *
    omega

lemma eastBond_injective : Function.Injective eastBond := by
  intro x y h
  rw [eastBond, eastBond, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have a := congrFun h1 ⟨0, by omega⟩
    have b := congrFun h2 ⟨0, by omega⟩
    simp [coordShift, stepSign] at a b
    omega

lemma northBond_injective : Function.Injective northBond := by
  intro x y h
  rw [northBond, northBond, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have a := congrFun h1 ⟨1, by omega⟩
    have b := congrFun h2 ⟨1, by omega⟩
    simp [coordShift, stepSign] at a b
    omega

/-- Edge support assigned to each tilted-lattice site `v`: `{eastBond (φ v), northBond (φ v)}`
when `v.1 + v.2` is even, and `∅` otherwise. -/
noncomputable def orientedBondSupport (v : ℤ × ℤ) : Finset (Sym2 (Site 2)) :=
  if (v.1 + v.2) % 2 = 0 then
    {eastBond (tiltedToSquare v), northBond (tiltedToSquare v)}
  else ∅

/-- Site-good event: both outgoing positive-axis bonds are open for even-parity `v`, and `Set.univ`
for odd-parity `v`. -/
def orientedBondGood (v : ℤ × ℤ) : Set (ConfigSpace (Sym2 (Site 2))) :=
  if (v.1 + v.2) % 2 = 0 then
    {ω | ω (eastBond (tiltedToSquare v)) = true ∧ ω (northBond (tiltedToSquare v)) = true}
  else Set.univ

lemma orientedBondSupport_disjoint {v w : ℤ × ℤ} (hvw : v ≠ w) :
    Disjoint (orientedBondSupport v) (orientedBondSupport w) := by
  classical
  unfold orientedBondSupport
  split_ifs with hv hw
  · rw [Finset.disjoint_left]
    intro e hev hew
    simp only [Finset.mem_insert, Finset.mem_singleton] at hev hew
    rcases hev with rfl | rfl <;> rcases hew with h | h
    · exact hvw (tiltedToSquare_inj_even hv hw (eastBond_injective h))
    · exact eastBond_ne_northBond _ _ h
    · exact eastBond_ne_northBond _ _ h.symm
    · exact hvw (tiltedToSquare_inj_even hv hw (northBond_injective h))
  · exact Finset.disjoint_empty_right _
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _

lemma orientedBondGood_dependsOn (v : ℤ × ℤ) :
    _root_.DependsOn ((orientedBondGood v).indicator (fun _ => (1 : ℝ)))
      (orientedBondSupport v : Set (Sym2 (Site 2))) := by
  intro ω₁ ω₂ hagree
  unfold orientedBondGood orientedBondSupport at *
  split_ifs with hv
  · have hE : ω₁ (eastBond (tiltedToSquare v)) = ω₂ (eastBond (tiltedToSquare v)) :=
      hagree _ (by rw [ite_eq_left hv]; simp)
    have hN : ω₁ (northBond (tiltedToSquare v)) = ω₂ (northBond (tiltedToSquare v)) :=
      hagree _ (by rw [ite_eq_left hv]; simp)
    by_cases h1 : ω₁ (eastBond (tiltedToSquare v)) = true ∧
        ω₁ (northBond (tiltedToSquare v)) = true
    · have h2 : ω₂ (eastBond (tiltedToSquare v)) = true ∧
          ω₂ (northBond (tiltedToSquare v)) = true := by rwa [← hE, ← hN]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h2 : ¬ (ω₂ (eastBond (tiltedToSquare v)) = true ∧
          ω₂ (northBond (tiltedToSquare v)) = true) := by rwa [← hE, ← hN]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  · simp

lemma orientedBondGood_compl_prob (p : ℝ≥0) (hp : p ≤ 1) (v : ℤ × ℤ) :
    (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real (orientedBondGood v)ᶜ ≤
      1 - (p : ℝ) ^ 2 := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 (Site 2)) p hp
  unfold orientedBondGood
  split_ifs with hv
  · let e₁ := eastBond (tiltedToSquare v)
    let e₂ := northBond (tiltedToSquare v)
    have hne : e₁ ≠ e₂ := eastBond_ne_northBond _ _
    have hA : {ω : ConfigSpace (Sym2 (Site 2)) | ω e₁ = true ∧ ω e₂ = true} =
        {ω | ω e₁ = true} ∩ {ω | ω e₂ = true} := rfl
    have hdep1 : _root_.DependsOn (({ω : ConfigSpace (Sym2 (Site 2)) | ω e₁ = true}).indicator
        (fun _ => (1 : ℝ))) ({e₁} : Finset _) := by
      intro ω₁ ω₂ h
      have he : ω₁ e₁ = ω₂ e₁ := h e₁ (Finset.mem_singleton_self e₁)
      by_cases h1 : ω₁ e₁ = true
      · have h2 : ω₂ e₁ = true := by rwa [← he]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h2 : ¬ ω₂ e₁ = true := by rwa [← he]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hdep2 : _root_.DependsOn (({ω : ConfigSpace (Sym2 (Site 2)) | ω e₂ = true}).indicator
        (fun _ => (1 : ℝ))) ({e₂} : Finset _) := by
      intro ω₁ ω₂ h
      have he : ω₁ e₂ = ω₂ e₂ := h e₂ (Finset.mem_singleton_self e₂)
      by_cases h1 : ω₁ e₂ = true
      · have h2 : ω₂ e₂ = true := by rwa [← he]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h2 : ¬ ω₂ e₂ = true := by rwa [← he]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hdisj : Disjoint ({e₁} : Finset _) ({e₂} : Finset _) :=
      Finset.disjoint_singleton.mpr hne
    have hsingle : ∀ e : Sym2 (Site 2), μ.real {ω | ω e = true} = (p : ℝ) := by
      intro e
      have hev : μ.map (fun ω => ω e) = bernoulliMeasure p hp := by
        simpa [μ, bernoulliProductMeasure] using
          Measure.infinitePi_map_eval (μ := fun _ : Sym2 (Site 2) => bernoulliMeasure p hp) (i := e)
      have hpre : {ω : ConfigSpace (Sym2 (Site 2)) | ω e = true} = (fun ω => ω e) ⁻¹' {true} := by
        ext ω; simp
      rw [Measure.real, hpre,
        ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton _),
        hev, bernoulliMeasure_apply_true, ENNReal.coe_toReal]
    have hprob : μ.real {ω | ω e₁ = true ∧ ω e₂ = true} = (p : ℝ) ^ 2 := by
      rw [hA, realProb_inter_disjoint p hp hdisj hdep1 hdep2, hsingle e₁, hsingle e₂, sq]
    have hmeas : MeasurableSet {ω : ConfigSpace (Sym2 (Site 2)) | ω e₁ = true ∧ ω e₂ = true} := by
      have hm1 : MeasurableSet {ω : ConfigSpace (Sym2 (Site 2)) | ω e₁ = true} := by
        have hpre : {ω : ConfigSpace (Sym2 (Site 2)) | ω e₁ = true} =
            (fun ω => ω e₁) ⁻¹' {true} := by ext ω; simp
        rw [hpre]
        exact measurable_pi_apply e₁ (measurableSet_singleton true)
      have hm2 : MeasurableSet {ω : ConfigSpace (Sym2 (Site 2)) | ω e₂ = true} := by
        have hpre : {ω : ConfigSpace (Sym2 (Site 2)) | ω e₂ = true} =
            (fun ω => ω e₂) ⁻¹' {true} := by ext ω; simp
        rw [hpre]
        exact measurable_pi_apply e₂ (measurableSet_singleton true)
      exact hm1.inter hm2
    have hcompl : μ.real {ω | ω e₁ = true ∧ ω e₂ = true}ᶜ = 1 - (p : ℝ) ^ 2 := by
      rw [Measure.real, prob_compl_eq_one_sub hmeas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      change 1 - μ.real {ω | ω e₁ = true ∧ ω e₂ = true} = 1 - (p : ℝ) ^ 2
      rw [hprob]
    exact hcompl.le
  · simp only [Set.compl_univ, measureReal_empty]
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    nlinarith [p.coe_nonneg]

/-! ## B. Deterministic embedding of infinite oriented cluster into `cluster 2 ω (origin 2)` -/

lemma orientedReachable_good {OpenSite : ℤ × ℤ → Prop} {v : ℤ × ℤ}
    (h : OrientedReachable OpenSite v) : OpenSite v := by
  cases h with
  | base h0 => exact h0
  | stepUp _ h1 => exact h1
  | stepDown _ h1 => exact h1

lemma orientedReach_even_and_connected {ω : ConfigSpace (Sym2 (Site 2))} {v : ℤ × ℤ}
    (hv : OrientedReachable (fun u => ω ∈ orientedBondGood u) v) :
    (v.1 + v.2) % 2 = 0 ∧ Connected 2 ω (origin 2) (tiltedToSquare v) := by
  induction hv with
  | base _ =>
    refine ⟨by omega, ?_⟩
    rw [tiltedToSquare_zero]
  | @stepUp m n hreach _ ih =>
    rcases ih with ⟨hu_even, hu_conn⟩
    have hu_good : ω ∈ orientedBondGood (m, n) := orientedReachable_good hreach
    unfold orientedBondGood at hu_good
    rw [ite_eq_left hu_even] at hu_good
    refine ⟨by omega, ?_⟩
    rw [tiltedToSquare_step_up hu_even]
    have hadj : (openSubgraph 2 ω).Adj (tiltedToSquare (m, n))
        (coordShift (tiltedToSquare (m, n)) ⟨0, by omega⟩ (stepSign true)) := by
      rw [openSubgraph_adj]
      exact ⟨adj_coordShift _ _ _, hu_good.1⟩
    exact hu_conn.trans (SimpleGraph.Adj.reachable hadj)
  | @stepDown m n hreach _ ih =>
    rcases ih with ⟨hu_even, hu_conn⟩
    have hu_good : ω ∈ orientedBondGood (m, n) := orientedReachable_good hreach
    unfold orientedBondGood at hu_good
    rw [ite_eq_left hu_even] at hu_good
    refine ⟨by omega, ?_⟩
    rw [tiltedToSquare_step_down hu_even]
    have hadj : (openSubgraph 2 ω).Adj (tiltedToSquare (m, n))
        (coordShift (tiltedToSquare (m, n)) ⟨1, by omega⟩ (stepSign true)) := by
      rw [openSubgraph_adj]
      exact ⟨adj_coordShift _ _ _, hu_good.2⟩
    exact hu_conn.trans (SimpleGraph.Adj.reachable hadj)

lemma infinite_cluster_of_infinite_orientedBond {ω : ConfigSpace (Sym2 (Site 2))}
    (hinf : (orientedCluster (fun v => ω ∈ orientedBondGood v)).Infinite) :
    ω ∈ percolationEvent 2 := by
  have hinj : Set.InjOn tiltedToSquare (orientedCluster (fun v => ω ∈ orientedBondGood v)) := by
    intro v hv w hw heq
    exact tiltedToSquare_inj_even (orientedReach_even_and_connected hv).1
      (orientedReach_even_and_connected hw).1 heq
  have hsub : tiltedToSquare '' orientedCluster (fun v => ω ∈ orientedBondGood v) ⊆
      cluster 2 ω (origin 2) := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_cluster.mpr (orientedReach_even_and_connected hv).2
  exact (hinf.image hinj).mono hsub

/-! ## C. Certified pure-percolation upper bounds for `d ≥ 2` -/

/-- **Zero-topology survival bound on `ℤ²`:** whenever `1 - p^2 ≤ (1 / 8)^4`, we have
`3 / 4 ≤ θ₂(p)`. -/
theorem theta_two_ge_three_fourths_of_one_sub_sq_le {p : ℝ≥0} (hp : p ≤ 1)
    (hsmall : 1 - (p : ℝ) ^ 2 ≤ ((1 : ℝ) / 8) ^ 4) :
    (3 : ℝ) / 4 ≤ theta 2 p hp := by
  classical
  have hdeg : ∀ (S : Finset (ℤ × ℤ)), ∀ v ∈ S,
      (S.filter fun w => ¬ Disjoint (orientedBondSupport v) (orientedBondSupport w) ∨ w = v).card ≤
        1 := by
    intro S v _
    have hsub : (S.filter fun w =>
        ¬ Disjoint (orientedBondSupport v) (orientedBondSupport w) ∨ w = v) ⊆ {v} := by
      intro w hw
      rw [Finset.mem_singleton]
      rcases (Finset.mem_filter.mp hw).2 with hnd | rfl
      · by_contra hne
        exact hnd (orientedBondSupport_disjoint (Ne.symm hne))
      · rfl
    exact (Finset.card_le_card hsub).trans (by simp)
  have hfail : ∀ v, (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
      (orientedBondGood v)ᶜ ≤ ((1 : ℝ) / 8) ^ (4 * 1) := by
    intro v
    simpa only [mul_one] using (orientedBondGood_compl_prob p hp v).trans hsmall
  have h34 := orientedPercolation_prob_ge_three_fourths p hp orientedBondSupport orientedBondGood
    1 le_rfl orientedBondGood_dependsOn hdeg hfail
  have hsub : {ω | (orientedCluster (fun v => ω ∈ orientedBondGood v)).Infinite} ⊆
      percolationEvent 2 := fun _ hω => infinite_cluster_of_infinite_orientedBond hω
  exact h34.trans (measureReal_mono hsub)

/-- Certified pure-percolation upper bound `p_c(2) ≤ 8191 / 8192`. -/
theorem pc_two_le_8191_div_8192 : pc 2 ≤ ((8191 : ℝ≥0) / 8192) := by
  let p : ℝ≥0 := (8191 : ℝ≥0) / 8192
  have hp1 : p ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    norm_num [p]
  have hsmall : 1 - (p : ℝ) ^ 2 ≤ ((1 : ℝ) / 8) ^ 4 := by
    norm_num [p]
  have hpos : 0 < theta 2 p hp1 :=
    lt_of_lt_of_le (by norm_num) (theta_two_ge_three_fourths_of_one_sub_sq_le hp1 hsmall)
  rw [← pcInSet_univ]
  apply pcInSet_le_of_thetaInSet_pos hp1
  rwa [thetaInSet_univ]

/-- Certified pure-percolation upper bound `p_c(d) ≤ 8191 / 8192` in every dimension `d ≥ 2`. -/
theorem pc_le_8191_div_8192_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    pc d ≤ ((8191 : ℝ≥0) / 8192) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 + k := ⟨d - 2, by omega⟩
  induction k with
  | zero => exact pc_two_le_8191_div_8192
  | succ k ih => exact (pc_succ_le_pc (2 + k)).trans (ih (by omega))

/-- **Elementary zero-topology nontriviality of `p_c(d)` (`d ≥ 2`):**
`0 < p_c(d) < 1` proved purely inside `MathlibExt` without planar Jordan topology or Ising/FK
representations. -/
theorem pc_nontrivial_elementary {d : ℕ} (hd : 2 ≤ d) : 0 < pc d ∧ pc d < 1 := by
  refine ⟨pc_pos (by omega), lt_of_le_of_lt (pc_le_8191_div_8192_of_two_le hd) ?_⟩
  apply NNReal.coe_lt_coe.mp
  norm_num

/-- **Certified two-sided rational bracket for 3D Bernoulli bond percolation:**
`0.20218 ≤ p_c(ℤ³) ≤ 8191 / 8192`. -/
theorem pc_three_certified_bracket :
    ((20218 : ℝ≥0) / 100000) ≤ pc 3 ∧ pc 3 ≤ ((8191 : ℝ≥0) / 8192) :=
  ⟨pc_three_ge_20218_div_100000, pc_le_8191_div_8192_of_two_le (by omega)⟩

end Percolation
end StatMech
