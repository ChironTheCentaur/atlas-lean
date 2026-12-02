/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.CriticalPercolationZero

/-!
# Continuity of the percolation probability in every dimension `d : ℕ`

This module combines the unconditional global continuity of `p ↦ θ_d(p)` on `[0, 1]` for all
`d ≥ 2` (`StatMech.Percolation.continuous_thetaOnUnit`) with the elementary low-dimensional
cases `d = 0` (`θ_0 ≡ 0`) and `d = 1` (`θ_1(p) = 0` for `p < 1`, `p_c(1) = 1`), establishing
unconditional continuity of `thetaOnUnit d` on `[0, 1] \ {p_c(d)}` for every `d : ℕ` and
unconditional continuity at `p_c(d)` for every `d ≥ 2`.

## Main results

* `StatMech.Percolation.theta_zero_eq_zero`: `θ_0(p) = 0` for all `p ≤ 1`.
* `StatMech.Percolation.theta_one_eq_zero_of_lt_one`: `θ_1(p) = 0` for all `p < 1`.
* `StatMech.Percolation.theta_continuousOn_ne_pc_all_dim`: for every `d : ℕ`,
  `ContinuousOn (thetaOnUnit d) {p | p.1 ≠ pc d}`.
* `StatMech.Percolation.theta_continuousAt_pc_of_two_le`: for every `d ≥ 2`,
  `ContinuousAt (thetaOnUnit d) ⟨pc d, pc_le_one⟩`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology SimpleGraph
open scoped NNReal ENNReal BigOperators

namespace StatMech
namespace Percolation

open StatMech.Lattice
open MathlibExt.Probability.Percolation.ThetaContinuityWanted

/-! ## A. Dimension `d = 0` -/

/-- In dimension `d = 0`, `ℤ⁰` has a single site, so `θ_0(p) = 0` for every `p ≤ 1`. -/
theorem theta_zero_eq_zero (p : ℝ≥0) (hp : p ≤ 1) : theta 0 p hp = 0 := by
  have hempty : percolationEvent 0 = ∅ := by
    ext ω
    simp only [mem_percolationEvent, Set.mem_empty_iff_false, iff_false, Set.not_infinite]
    exact Set.toFinite _
  unfold theta
  rw [hempty, measureReal_empty]

/-- In dimension `d = 0`, `thetaOnUnit 0` is identically zero and hence globally continuous. -/
theorem continuous_thetaOnUnit_zero : Continuous (thetaOnUnit 0) := by
  have hfun : thetaOnUnit 0 = fun _ => (0 : ℝ) := funext fun p => theta_zero_eq_zero p.1 p.2
  rw [hfun]
  exact continuous_const

/-! ## B. Dimension `d = 1` -/

private lemma oneDim_adj_coord_diff {u v : Site 1} (h : (hypercubicLattice 1).Adj u v) :
    u 0 = v 0 + 1 ∨ v 0 = u 0 + 1 := by
  rw [hypercubicLattice_adj, Fin.sum_univ_one] at h
  omega

private lemma oneDim_walk_crosses_right {u v : Site 1} {ω : ConfigSpace (Sym2 (Site 1))}
    (w : (openSubgraph 1 ω).Walk u v) (k : ℤ) (hu : u 0 ≤ k) (hv : k + 1 ≤ v 0) :
    ω s(![k], ![k + 1]) = true := by
  induction w with
  | nil => omega
  | @cons a b c hab p ih =>
    have hdiff := oneDim_adj_coord_diff hab.1
    by_cases hb : b 0 ≤ k
    · exact ih hb hv
    · have ha_eq : a 0 = k := by omega
      have hb_eq : b 0 = k + 1 := by omega
      have ha_vec : a = ![k] := by
        funext i; fin_cases i; exact ha_eq
      have hb_vec : b = ![k + 1] := by
        funext i; fin_cases i; exact hb_eq
      have hopen : ω s(a, b) = true := hab.2
      rwa [ha_vec, hb_vec] at hopen

private lemma oneDim_walk_crosses_left {u v : Site 1} {ω : ConfigSpace (Sym2 (Site 1))}
    (w : (openSubgraph 1 ω).Walk u v) (k : ℤ) (hu : k + 1 ≤ u 0) (hv : v 0 ≤ k) :
    ω s(![k], ![k + 1]) = true := by
  induction w with
  | nil => omega
  | @cons a b c hab p ih =>
    have hdiff := oneDim_adj_coord_diff hab.1
    by_cases hb : k + 1 ≤ b 0
    · exact ih hb hv
    · have ha_eq : a 0 = k + 1 := by omega
      have hb_eq : b 0 = k := by omega
      have ha_vec : a = ![k + 1] := by
        funext i; fin_cases i; exact ha_eq
      have hb_vec : b = ![k] := by
        funext i; fin_cases i; exact hb_eq
      have hopen : ω s(a, b) = true := hab.2
      rw [ha_vec, hb_vec, Sym2.eq_swap] at hopen
      exact hopen

private def oneDimEdge (k : ℤ) : Sym2 (Site 1) := s(![k], ![k + 1])

private lemma oneDimEdge_injective : Function.Injective oneDimEdge := by
  intro a b h
  unfold oneDimEdge at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := congrFun h1 0; simpa using this
  · have h1' := congrFun h1 0
    have h2' := congrFun h2 0
    simp only [Matrix.cons_val_zero] at h1' h2'
    omega

private lemma oneDim_percolation_subset_rays (n : ℕ) :
    percolationEvent 1 ⊆
      Set.pi ((Finset.range n).image (fun i : ℕ => oneDimEdge (i : ℤ)) : Set (Sym2 (Site 1)))
        (fun _ => ({true} : Set Bool)) ∪
      Set.pi
        ((Finset.range n).image (fun i : ℕ => oneDimEdge (-((i : ℤ) + 1))) : Set (Sym2 (Site 1)))
        (fun _ => ({true} : Set Bool)) := by
  intro ω hω
  rw [mem_percolationEvent] at hω
  have hnot_sub : ¬ (cluster 1 ω (origin 1) ⊆ box 1 (n - 1)) := fun hsub =>
    hω ((box_finite 1 (n - 1)).subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨v, hv, hvnot⟩ := hnot_sub
  obtain ⟨w⟩ := hv
  have hv_far : (n : ℤ) ≤ v 0 ∨ v 0 ≤ -(n : ℤ) := by
    by_contra h
    push Not at h
    apply hvnot
    intro i
    fin_cases i
    change (v 0).natAbs ≤ n - 1
    omega
  rcases hv_far with hR | hL
  · left
    intro e he
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at he
    rcases he with ⟨i, hi, rfl⟩
    have h0 : (origin 1) 0 ≤ (i : ℤ) := by simp [origin]
    have h1 : (i : ℤ) + 1 ≤ v 0 := by omega
    exact oneDim_walk_crosses_right w (i : ℤ) h0 h1
  · right
    intro e he
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at he
    rcases he with ⟨i, hi, rfl⟩
    have h0 : (-((i : ℤ) + 1)) + 1 ≤ (origin 1) 0 := by simp [origin]
    have h1 : v 0 ≤ -((i : ℤ) + 1) := by omega
    exact oneDim_walk_crosses_left w (-((i : ℤ) + 1)) h0 h1

/-- In dimension `d = 1`, `θ_1(p) = 0` for every `p < 1`. -/
theorem theta_one_eq_zero_of_lt_one {p : ℝ≥0} (hp : p ≤ 1) (hlt : p < 1) :
    theta 1 p hp = 0 := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site 1)) p hp
  have hle_pow : ∀ n : ℕ, theta 1 p hp ≤ 2 * (p : ℝ) ^ n := by
    intro n
    let SR : Finset (Sym2 (Site 1)) := (Finset.range n).image (fun i : ℕ => oneDimEdge (i : ℤ))
    let SL : Finset (Sym2 (Site 1)) :=
      (Finset.range n).image (fun i : ℕ => oneDimEdge (-((i : ℤ) + 1)))
    have hcardR : SR.card = n := by
      dsimp only [SR]
      rw [Finset.card_image_of_injective, Finset.card_range]
      exact oneDimEdge_injective.comp Nat.cast_injective
    have hcardL : SL.card = n := by
      dsimp only [SL]
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro a b hab
      have h1 := oneDimEdge_injective hab
      omega
    have hmeasR : μ (Set.pi (SR : Set (Sym2 (Site 1))) (fun _ => ({true} : Set Bool))) =
        (p : ℝ≥0∞) ^ n := by
      change Measure.infinitePi (fun _ : Sym2 (Site 1) => bernoulliMeasure p hp)
          (Set.pi (SR : Set (Sym2 (Site 1))) (fun _ => {true})) = (p : ℝ≥0∞) ^ n
      rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
      simp [bernoulliMeasure_apply_true, hcardR]
    have hmeasL : μ (Set.pi (SL : Set (Sym2 (Site 1))) (fun _ => ({true} : Set Bool))) =
        (p : ℝ≥0∞) ^ n := by
      change Measure.infinitePi (fun _ : Sym2 (Site 1) => bernoulliMeasure p hp)
          (Set.pi (SL : Set (Sym2 (Site 1))) (fun _ => {true})) = (p : ℝ≥0∞) ^ n
      rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
      simp [bernoulliMeasure_apply_true, hcardL]
    have hsub := oneDim_percolation_subset_rays n
    calc theta 1 p hp
        = μ.real (percolationEvent 1) := rfl
      _ ≤ μ.real (Set.pi (SR : Set (Sym2 (Site 1))) (fun _ => {true}) ∪
            Set.pi (SL : Set (Sym2 (Site 1))) (fun _ => {true})) :=
          measureReal_mono hsub
      _ ≤ μ.real (Set.pi (SR : Set (Sym2 (Site 1))) (fun _ => {true})) +
            μ.real (Set.pi (SL : Set (Sym2 (Site 1))) (fun _ => {true})) :=
          measureReal_union_le _ _
      _ = (p : ℝ) ^ n + (p : ℝ) ^ n := by
          simp only [Measure.real, hmeasR, hmeasL, ENNReal.toReal_pow, ENNReal.coe_toReal]
      _ = 2 * (p : ℝ) ^ n := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * (p : ℝ) ^ n) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one p.coe_nonneg (by exact_mod_cast hlt)
    simpa using hpow.const_mul (2 : ℝ)
  have hle0 : theta 1 p hp ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle_pow)
  exact le_antisymm hle0 measureReal_nonneg

/-- In dimension `d = 1`, `thetaOnUnit 1` is continuous on `[0, 1] \ {p_c(1)} = [0, 1)`. -/
theorem continuousOn_thetaOnUnit_one_ne_pc :
    ContinuousOn (thetaOnUnit 1) {p | p.1 ≠ pc 1} := by
  have hconst : ContinuousOn (fun _ : {p : ℝ≥0 // p ≤ 1} => (0 : ℝ)) {p | p.1 ≠ pc 1} :=
    continuousOn_const
  refine hconst.congr fun p hp => ?_
  have hlt : p.1 < 1 := lt_of_le_of_ne p.2 (by simpa [pc_one_eq_one] using hp)
  exact theta_one_eq_zero_of_lt_one p.2 hlt

/-! ## C. All-dimension continuity capstones -/

/-- **Unconditional continuity of `θ_d` away from `p_c(d)` in every dimension `d : ℕ`:**
for every `d : ℕ`, the percolation probability `p ↦ θ_d(p)` is continuous on `[0, 1] \ {p_c(d)}`.
For `d ≥ 2`, `continuous_thetaOnUnit` strengthens this to global continuity on all of `[0, 1]`. -/
theorem theta_continuousOn_ne_pc_all_dim (d : ℕ) :
    ContinuousOn (thetaOnUnit d) {p | p.1 ≠ pc d} := by
  match d with
  | 0 => exact continuous_thetaOnUnit_zero.continuousOn
  | 1 => exact continuousOn_thetaOnUnit_one_ne_pc
  | k + 2 => exact (continuous_thetaOnUnit (by omega : 2 ≤ k + 2)).continuousOn

/-- **Unconditional continuity of `θ_d` at `p_c(d)` for every `d ≥ 2`:**
`p ↦ θ_d(p)` is continuous at the critical point `⟨p_c(d), pc_le_one⟩` in every dimension `d ≥ 2`
(in particular in `d = 3`). -/
theorem theta_continuousAt_pc_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ContinuousAt (thetaOnUnit d) ⟨pc d, pc_le_one⟩ :=
  (continuous_thetaOnUnit hd).continuousAt

end Percolation
end StatMech
