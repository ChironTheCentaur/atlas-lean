/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeBoxCLT

/-!
# Scale amplification: one regular annulus gives `M_R → ∞` (P35-B1)

`ADCInfiniteVolumeBoxCLT` reduces the 4D block Wick deviation in the critical infinite-volume
free state to the named Prop `InfVol4ImprovedTreeDiagram L M` with `L_R = o(R)` and `M_R → ∞`.
This file reduces `M_R → ∞` to a **single-annulus** input with a uniform constant: summed over
the regular scales between `1` and `L_R`, a uniform lower bound `c > 0` per annulus becomes a
multiplicity `M_R ≥ c · #{regular scales below log₄ L_R}`, and the pigeonhole of
`ADCRegularScaleExtraction` makes at least half of those scales regular.

## Proved without hypotheses

* **Box to infinite volume (A).** If eventually in the box size `n` the finite-volume bound
  `-U₄ ≤ (2/M) T` holds at a quadruple, then `-U₄ ≤ (2/M) T` holds there in the infinite-volume
  state (`neg_ivUrsell4_le_of_box`). The box tree diagram is at most the infinite-volume one
  (`box_treeDiagram_le_ivTree`).
* **Regular scales in infinite volume (B).** With `χ(R) = Σ_{z ∈ B_R} G(z)`, at most
  `(N + N₀) / 2` of the scales `k < N` are irregular (`χ(4^{k+1}) > 256 χ(4ᵏ)`), so
  `N ≤ 2 #{regular k < N} + N₀` (`ivChi_regular_scales_ge`). Inputs: `χ(1) ≥ 1`, the
  unconditional ball bound `Gc_ball_le`, and `regular_scale_pigeonhole`.
* **Annuli (C).** The sup-distance annuli `A_k(x) = {4ᵏ ≤ |u - x|_∞ < 4^{k+1}}` are pairwise
  disjoint (`ivAnnulus_disjoint`).

## Named Prop (the P35-B2 target)

`InfVol4SingleAnnulusIntersection c`: at every regular scale `k`, for every quadruple whose six
pairwise sup-distances are at least `4^{k+2}`, eventually in the box size `n`,
`c · Z[C₁(x₁) ∩ C₂(x₃) ≠ ∅] ≤ Z[#(C₁(x₁) ∩ C₂(x₃) ∩ A_k(x₁))]` for the four-current sums of
`B_n` at `β_c(4)`. This is the uniform single-annulus intersection bound of
Aizenman–Duminil-Copin (2021, §§5–6); it is **not** proved here.

## Headlines

* `infVol4ImprovedTreeDiagram_of_singleAnnulus`: for `c > 0` and every `L`,
  `InfVol4SingleAnnulusIntersection c → InfVol4ImprovedTreeDiagram L (ivAmpMult c L)`, where
  `ivAmpMult c L R = max 1 (c · #{regular k < log₄ L_R - 1})`. The proof feeds the annuli of
  the regular scales into `multiplicity_of_disjoint_annuli` (P20) and then
  `adc_intersection_multiplicity_bound`.
* `tendsto_ivAmpMult`: `L_R → ∞` implies `ivAmpMult c L R → ∞`.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_singleAnnulus`: the P34-B headline at
  `L_R = ⌊√R⌋` with `InfVol4ImprovedTreeDiagram` replaced by
  `InfVol4SingleAnnulusIntersection c` (`c > 0`). The other named input,
  `InfVol4BallSusceptibilityLowerBound`, is unchanged.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-! ## A. From finite boxes to the infinite-volume state -/

section Transfer

/-- The box tree diagram at `β_c(4)` is at most the infinite-volume tree diagram. -/
lemma box_treeDiagram_le_ivTree {n : ℕ} {x₁ x₂ x₃ x₄ : Site 4} (h₁ : x₁ ∈ boxFinset 4 n)
    (h₂ : x₂ ∈ boxFinset 4 n) (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n) :
    treeDiagram (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ ≤
      ivTree x₁ x₂ x₃ x₄ := by
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have htp : ∀ (a : Site 4) (ha : a ∈ boxFinset 4 n) (u : {v // v ∈ boxFinset 4 n}),
      0 ≤ twoPt G (Ising.betaC 4) J ⟨a, ha⟩ u ∧
        twoPt G (Ising.betaC 4) J ⟨a, ha⟩ u ≤ Gc (u.1 - a) := by
    intro a ha u
    refine ⟨twoPt_nonneg_of_ferro G betaC_four_pos.le hJ _ _, ?_⟩
    simp only [G, J]
    rw [twoPt_graphS_unitEdge_eq_freeCorr]
    exact freeCorr_le_freePhysTwoPoint_sub betaC_four_pos.le _ _ _
  unfold treeDiagram
  calc ∑ u : {v // v ∈ boxFinset 4 n}, twoPt G (Ising.betaC 4) J ⟨x₁, h₁⟩ u *
        twoPt G (Ising.betaC 4) J ⟨x₂, h₂⟩ u * twoPt G (Ising.betaC 4) J ⟨x₃, h₃⟩ u *
        twoPt G (Ising.betaC 4) J ⟨x₄, h₄⟩ u
      ≤ ∑ u : {v // v ∈ boxFinset 4 n},
          Gc (u.1 - x₁) * Gc (u.1 - x₂) * Gc (u.1 - x₃) * Gc (u.1 - x₄) :=
        Finset.sum_le_sum fun u _ => prod4_le_prod4 (htp x₁ h₁ u).1 (htp x₂ h₂ u).1
          (htp x₃ h₃ u).1 (htp x₄ h₄ u).1 (htp x₁ h₁ u).2 (htp x₂ h₂ u).2 (htp x₃ h₃ u).2
          (htp x₄ h₄ u).2
    _ = ∑ u ∈ boxFinset 4 n, Gc (u - x₁) * Gc (u - x₂) * Gc (u - x₃) * Gc (u - x₄) :=
        Finset.sum_coe_sort (boxFinset 4 n)
          (fun u => Gc (u - x₁) * Gc (u - x₂) * Gc (u - x₃) * Gc (u - x₄))
    _ ≤ ivTree x₁ x₂ x₃ x₄ :=
        (ivTree_summable x₁ x₂ x₃ x₄).sum_le_tsum _ fun u _ => by
          have := Gc_nonneg (u - x₁); have := Gc_nonneg (u - x₂)
          have := Gc_nonneg (u - x₃); have := Gc_nonneg (u - x₄); positivity

/-- **Box-to-infinite-volume transfer of the improved tree bound.** If, eventually in `n`, the
free box `B_n` at `β_c(4)` satisfies `-U₄ ≤ (2/M) T` at the quadruple, then so does the
infinite-volume free state. -/
theorem neg_ivUrsell4_le_of_box {x₁ x₂ x₃ x₄ : Site 4} {M : ℝ} (hM : 0 < M)
    (h : ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁ ∈ boxFinset 4 n) (h₂ : x₂ ∈ boxFinset 4 n)
      (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n),
      -ursell4 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ ≤
        (2 / M) * treeDiagram (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) :
    -ivUrsell4 x₁ x₂ x₃ x₄ ≤ (2 / M) * ivTree x₁ x₂ x₃ x₄ := by
  set ν : ℕ → MeasureTheory.Measure (ConfigSpace (Site 4)) := fun n =>
    (freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))
  set t2 : Site 4 → Site 4 → ℕ → ℝ := fun a b n => ∫ ω, spinProd (pairSrc a b) ω ∂ν n
  set b : ℕ → ℝ := fun n => -(∫ ω, spinProd (quadSrc x₁ x₂ x₃ x₄) ω ∂ν n -
    t2 x₁ x₂ n * t2 x₃ x₄ n - t2 x₁ x₃ n * t2 x₂ x₄ n - t2 x₁ x₄ n * t2 x₂ x₃ n)
  have hb : Tendsto b atTop (nhds (-ivUrsell4 x₁ x₂ x₃ x₄)) := by
    unfold ivUrsell4
    exact (((((tendsto_box_fourPt x₁ x₂ x₃ x₄).sub ((tendsto_box_twoPt x₁ x₂).mul
      (tendsto_box_twoPt x₃ x₄))).sub ((tendsto_box_twoPt x₁ x₃).mul
      (tendsto_box_twoPt x₂ x₄))).sub ((tendsto_box_twoPt x₁ x₄).mul
      (tendsto_box_twoPt x₂ x₃)))).neg
  have hev : ∀ᶠ n in atTop, b n ≤ (2 / M) * ivTree x₁ x₂ x₃ x₄ := by
    filter_upwards [h, eventually_mem_boxFinset x₁, eventually_mem_boxFinset x₂,
      eventually_mem_boxFinset x₃, eventually_mem_boxFinset x₄] with n hn h₁ h₂ h₃ h₄
    have hbn : b n = -ursell4 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ := by
      simp only [b, t2, ν]
      rw [integral_freeMeasure_spinProd_quadSrc h₁ h₂ h₃ h₄,
        integral_freeMeasure_spinProd_pairSrc h₁ h₂, integral_freeMeasure_spinProd_pairSrc h₃ h₄,
        integral_freeMeasure_spinProd_pairSrc h₁ h₃, integral_freeMeasure_spinProd_pairSrc h₂ h₄,
        integral_freeMeasure_spinProd_pairSrc h₁ h₄, integral_freeMeasure_spinProd_pairSrc h₂ h₃]
      rfl
    rw [hbn]
    exact (hn h₁ h₂ h₃ h₄).trans (mul_le_mul_of_nonneg_left
      (box_treeDiagram_le_ivTree h₁ h₂ h₃ h₄) (div_nonneg (by norm_num) hM.le))
  exact le_of_tendsto hb hev

end Transfer

/-! ## B. Regular scales of the infinite-volume ball susceptibility -/

section RegularScales

/-- Infinite-volume critical ball susceptibility `χ(R) = Σ_{z ∈ B_R} G(z)`. -/
noncomputable def ivChi (R : ℕ) : ℝ := ∑ z ∈ boxFinset 4 R, Gc z

lemma ivChi_mono : Monotone ivChi := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (boxFinset_mono h) fun z _ _ => Gc_nonneg z

lemma one_le_ivChi (R : ℕ) : 1 ≤ ivChi R := by
  have h := Finset.single_le_sum (f := fun z => Gc z) (fun z _ => Gc_nonneg z)
    (origin_mem_boxFinset 4 R)
  simpa [ivChi, Gc_origin] using h

lemma supDist_origin_le_of_mem {R : ℕ} {w : Site 4} (hw : w ∈ boxFinset 4 R) :
    supDist (Percolation.origin 4) w ≤ R := by
  rw [mem_boxFinset] at hw
  unfold supDist
  refine Finset.sup_le fun i _ => ?_
  simpa [Percolation.origin] using hw i

/-- Unconditional infrared upper bound `χ(R) ≤ K (2R+1)²`. -/
lemma ivChi_le : ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ivChi R ≤ K * (2 * R + 1 : ℝ) ^ 2 := by
  obtain ⟨Kb, hKb, hball⟩ := Gc_ball_le
  exact ⟨Kb, hKb, fun R => hball R (boxFinset 4 R) (Percolation.origin 4)
    fun w hw => supDist_origin_le_of_mem hw⟩

/-- **Irregular scales are at most half (plus a constant).** With `u_k = χ(4ᵏ)`, the scales
`k < N` with `256 u_k < u_{k+1}` number at most `(N + N₀) / 2`. -/
theorem ivChi_irregular_scales :
    ∃ N₀ : ℕ, ∀ N : ℕ,
      2 * ((Finset.range N).filter (fun k => 256 * ivChi (4 ^ k) < ivChi (4 ^ (k + 1)))).card ≤
        N + N₀ := by
  classical
  set u : ℕ → ℝ := fun k => ivChi (4 ^ k) with hu
  have hmono : ∀ k, u k ≤ u (k + 1) := fun k =>
    ivChi_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  have hu0 : (1 : ℝ) ≤ u 0 := one_le_ivChi _
  obtain ⟨K0, hK0, hle⟩ := ivChi_le
  set K : ℝ := 9 * K0 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have huN : ∀ N : ℕ, u N ≤ K * 16 ^ N := by
    intro N
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have h3 : (2 * ((4 ^ N : ℕ) : ℝ) + 1) ^ 2 ≤ 9 * 16 ^ N := by
      push_cast
      have : (16 : ℝ) ^ N = ((4 : ℝ) ^ N) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; nlinarith
    calc u N ≤ K0 * (2 * ((4 ^ N : ℕ) : ℝ) + 1) ^ 2 := hle _
      _ ≤ K0 * (9 * 16 ^ N) := mul_le_mul_of_nonneg_left h3 hK0.le
      _ = K * 16 ^ N := by rw [hK]; ring
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 16)
  refine ⟨N₀, fun N => ?_⟩
  set j := ((Finset.range N).filter (fun k => 256 * u k < u (k + 1))).card with hj
  have hpig := regular_scale_pigeonhole u hmono (by norm_num : (0 : ℝ) ≤ 256) N
  rw [← hj] at hpig
  have hA : (256 : ℝ) ^ j ≤ K * 16 ^ N := by
    have := mul_le_mul_of_nonneg_left hu0 (by positivity : (0 : ℝ) ≤ 256 ^ j)
    rw [mul_one] at this
    exact this.trans (hpig.trans (huN N))
  have hlt : (16 : ℝ) ^ (2 * j) < (16 : ℝ) ^ (N + N₀) := by
    have e1 : (16 : ℝ) ^ (2 * j) = (256 : ℝ) ^ j := by rw [pow_mul]; norm_num
    rw [e1, pow_add]
    calc (256 : ℝ) ^ j ≤ K * 16 ^ N := hA
      _ < 16 ^ N₀ * 16 ^ N := mul_lt_mul_of_pos_right hN₀ (by positivity)
      _ = 16 ^ N * 16 ^ N₀ := by ring
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 16)).mp hlt
  simpa [hj, hu] using this.le

/-- A scale `k` is **regular** if `χ(4^{k+1}) ≤ 256 χ(4ᵏ)`. -/
def IvRegularScale (k : ℕ) : Prop := ivChi (4 ^ (k + 1)) ≤ 256 * ivChi (4 ^ k)

noncomputable instance (k : ℕ) : Decidable (IvRegularScale k) := by
  unfold IvRegularScale; infer_instance

/-- **At least half of the scales are regular:** `N ≤ 2 #{regular k < N} + N₀`. -/
theorem ivChi_regular_scales_ge :
    ∃ N₀ : ℕ, ∀ N : ℕ, N ≤ 2 * ((Finset.range N).filter IvRegularScale).card + N₀ := by
  obtain ⟨N₀, hN₀⟩ := ivChi_irregular_scales
  refine ⟨N₀, fun N => ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range N) (p := IvRegularScale)
  have hirr : (Finset.range N).filter (fun k => ¬ IvRegularScale k) =
      (Finset.range N).filter (fun k => 256 * ivChi (4 ^ k) < ivChi (4 ^ (k + 1))) := by
    refine Finset.filter_congr fun k _ => ?_
    unfold IvRegularScale
    exact not_le
  rw [hirr, Finset.card_range] at hsplit
  have := hN₀ N
  omega

end RegularScales

/-! ## C. Annuli and the single-annulus named Prop -/

section Annuli

/-- The sup-distance annulus `A_k(x) = {u ∈ B_n : 4ᵏ ≤ |u - x|_∞ < 4^{k+1}}`, as a set of
vertices of the box graph. -/
noncomputable def ivAnnulus (n : ℕ) (x : Site 4) (k : ℕ) : Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun u => 4 ^ k ≤ supDist x u.1 ∧ supDist x u.1 < 4 ^ (k + 1)

lemma ivAnnulus_disjoint (n : ℕ) (x : Site 4) {k k' : ℕ} (h : k ≠ k') :
    Disjoint (ivAnnulus n x k) (ivAnnulus n x k') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [ivAnnulus, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : 4 ^ (k + 1) ≤ 4 ^ k' := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · have : 4 ^ (k' + 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
    omega

/-- Six-pair sup-distance separation of a quadruple of sites. -/
def IvSeparated4 (L : ℕ) (x₁ x₂ x₃ x₄ : Site 4) : Prop :=
  L ≤ supDist x₁ x₂ ∧ L ≤ supDist x₁ x₃ ∧ L ≤ supDist x₁ x₄ ∧ L ≤ supDist x₂ x₃ ∧
    L ≤ supDist x₂ x₄ ∧ L ≤ supDist x₃ x₄

lemma IvSeparated4.mono {L L' : ℕ} (hL : L' ≤ L) {x₁ x₂ x₃ x₄ : Site 4}
    (h : IvSeparated4 L x₁ x₂ x₃ x₄) : IvSeparated4 L' x₁ x₂ x₃ x₄ := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨hL.trans a, hL.trans b, hL.trans c, hL.trans d, hL.trans e, hL.trans f⟩

lemma ivSeparated4_of_separated4 {R L : ℕ} {x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)}}
    (h : Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) L
      x₁ x₂ x₃ x₄) : IvSeparated4 L x₁.1 x₂.1 x₃.1 x₄.1 := h

/-- **Named Prop (P35-B2 target): uniform single-regular-annulus intersection bound.**
At every regular scale `k`, for every quadruple with six pairwise sup-distances `≥ 4^{k+2}`,
eventually in the box size `n`, the four-current sums of `B_n` at `β_c(4)` satisfy
`c · Z[C₁(x₁) ∩ C₂(x₃) ≠ ∅] ≤ Z[#(C₁(x₁) ∩ C₂(x₃) ∩ A_k(x₁))]`
(Aizenman–Duminil-Copin 2021, §§5–6). -/
def InfVol4SingleAnnulusIntersection (c : ℝ) : Prop :=
  ∀ k : ℕ, IvRegularScale k → ∀ x₁ x₂ x₃ x₄ : Site 4, IvSeparated4 (4 ^ (k + 2)) x₁ x₂ x₃ x₄ →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁ ∈ boxFinset 4 n) (h₂ : x₂ ∈ boxFinset 4 n)
      (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n),
      c * fourCurrentClusterIntersectSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ ≤
        fourCurrentAnnulusIntersectCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
          ⟨x₁, h₁⟩ ⟨x₃, h₃⟩

/-- The single-annulus Prop is antitone in `c`. -/
theorem InfVol4SingleAnnulusIntersection.mono {c c' : ℝ} (hle : c' ≤ c)
    (h : InfVol4SingleAnnulusIntersection c) : InfVol4SingleAnnulusIntersection c' := by
  intro k hk x₁ x₂ x₃ x₄ hsep
  filter_upwards [h k hk x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄
  refine le_trans (mul_le_mul_of_nonneg_right hle ?_) (hn h₁ h₂ h₃ h₄)
  unfold fourCurrentClusterIntersectSum
  refine tsum_nonneg fun q => mul_nonneg ?_ (by split_ifs <;> norm_num)
  unfold fourCurrentWeight
  refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;>
    (split_ifs <;> first
      | exact weight_nonneg_of_ferro _ betaC_four_pos.le
          (fun e _ => unitEdgeCoupling_nonneg _ e) _
      | exact le_rfl)

/-- The trivial case `c = 0` holds. -/
theorem infVol4SingleAnnulusIntersection_zero : InfVol4SingleAnnulusIntersection 0 := by
  intro k _ x₁ _ x₃ _ _
  refine Eventually.of_forall fun n h₁ h₂ h₃ h₄ => ?_
  rw [zero_mul]
  unfold fourCurrentAnnulusIntersectCardSum
  refine tsum_nonneg fun q => mul_nonneg ?_ (Nat.cast_nonneg _)
  unfold fourCurrentWeight
  refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;>
    (split_ifs <;> first
      | exact weight_nonneg_of_ferro _ betaC_four_pos.le
          (fun e _ => unitEdgeCoupling_nonneg _ e) _
      | exact le_rfl)

end Annuli

/-! ## D. Amplification over the regular scales -/

section Amplification

/-- Number of regular scales `k` with `4^{k+2} ≤ L`, i.e. `k < log₄ L - 1`. -/
noncomputable def ivScaleCount (L : ℕ) : ℕ :=
  ((Finset.range (Nat.log 4 L - 1)).filter IvRegularScale).card

/-- The amplified multiplicity `M_R = max 1 (c · #{regular k < log₄ L_R - 1})`. -/
noncomputable def ivAmpMult (c : ℝ) (L : ℕ → ℕ) (R : ℕ) : ℝ :=
  max 1 (c * ivScaleCount (L R))

lemma pow_add_two_le_of_lt_log {L k : ℕ} (hk : k < Nat.log 4 L - 1) : 4 ^ (k + 2) ≤ L := by
  have hlog : k + 2 ≤ Nat.log 4 L := by omega
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hlog
  exact (Nat.pow_le_pow_right (by norm_num) hlog).trans (Nat.pow_log_le_self 4 hL)

/-- **Multiplicity from the regular annuli, at one quadruple in infinite volume.** -/
theorem neg_ivUrsell4_le_of_singleAnnulus {c : ℝ} (hc : 0 < c)
    (h : InfVol4SingleAnnulusIntersection c) {L : ℕ} {x₁ x₂ x₃ x₄ : Site 4}
    (hsep : IvSeparated4 L x₁ x₂ x₃ x₄) (hpos : 0 < ivScaleCount L) :
    -ivUrsell4 x₁ x₂ x₃ x₄ ≤ (2 / (c * ivScaleCount L)) * ivTree x₁ x₂ x₃ x₄ := by
  classical
  set S := (Finset.range (Nat.log 4 L - 1)).filter IvRegularScale with hS
  have hSc : S.card = ivScaleCount L := rfl
  have hM : 0 < c * (ivScaleCount L : ℝ) := mul_pos hc (by exact_mod_cast hpos)
  refine neg_ivUrsell4_le_of_box hM ?_
  have hall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ S, ∀ (h₁ : x₁ ∈ boxFinset 4 n)
      (h₂ : x₂ ∈ boxFinset 4 n) (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n),
      c * fourCurrentClusterIntersectSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ ≤
        fourCurrentAnnulusIntersectCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
          ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ := by
    refine (Filter.eventually_all_finset S).mpr fun k hk => ?_
    rw [hS, Finset.mem_filter, Finset.mem_range] at hk
    exact h k hk.2 x₁ x₂ x₃ x₄ (hsep.mono (pow_add_two_le_of_lt_log hk.1))
  filter_upwards [hall] with n hn h₁ h₂ h₃ h₄
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hdisj : (Set.univ : Set (Fin S.card)).PairwiseDisjoint
      (fun j => ivAnnulus n x₁ (e j).1) := by
    intro i _ j _ hij
    refine ivAnnulus_disjoint n x₁ fun hk => hij ?_
    exact e.injective (Subtype.ext hk)
  have hmult := multiplicity_of_disjoint_annuli G betaC_four_pos.le hJ
    ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ (M := c * ivScaleCount L)
    (fun j => ivAnnulus n x₁ (e j).1) (fun _ => c) hdisj
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSc, mul_comm])
    (fun j => hn (e j).1 (e j).2 h₁ h₂ h₃ h₄)
  exact (adc_intersection_multiplicity_bound G betaC_four_pos.le hJ
    ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ hM hmult).2

/-- **Headline (amplification):** a uniform single-regular-annulus intersection bound with
`c > 0` gives the infinite-volume improved tree bound with multiplicity `ivAmpMult c L`, for
every separation scale `L`. -/
theorem infVol4ImprovedTreeDiagram_of_singleAnnulus {c : ℝ} (hc : 0 < c)
    (h : InfVol4SingleAnnulusIntersection c) (L : ℕ → ℕ) :
    InfVol4ImprovedTreeDiagram L (ivAmpMult c L) := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ hsep => ?_
  have hsep' := ivSeparated4_of_separated4 hsep
  unfold ivAmpMult
  by_cases hle : c * (ivScaleCount (L R) : ℝ) ≤ 1
  · rw [max_eq_left hle]
    simpa using (neg_ivUrsell4_bounds x₁.1 x₂.1 x₃.1 x₄.1).2
  · rw [not_le] at hle
    rw [max_eq_right hle.le]
    have hpos : 0 < ivScaleCount (L R) := by
      rcases Nat.eq_zero_or_pos (ivScaleCount (L R)) with h0 | h0
      · rw [h0] at hle; simp at hle; linarith
      · exact h0
    exact neg_ivUrsell4_le_of_singleAnnulus hc h hsep' hpos

/-- The number of regular scales below `log₄ L` tends to infinity with `L`. -/
theorem tendsto_ivScaleCount : Tendsto ivScaleCount atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := ivChi_regular_scales_ge
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (4 ^ (2 * b + N₀ + 1))] with L hL
  have hlog : 2 * b + N₀ + 1 ≤ Nat.log 4 L := Nat.le_log_of_pow_le (by norm_num) hL
  have := hN₀ (Nat.log 4 L - 1)
  unfold ivScaleCount
  omega

/-- `L_R → ∞` implies `ivAmpMult c L R → ∞` for `c > 0`. -/
theorem tendsto_ivAmpMult {c : ℝ} (hc : 0 < c) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (ivAmpMult c L) atTop atTop := by
  have h1 : Tendsto (fun R => (ivScaleCount (L R) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_ivScaleCount.comp hL)
  exact tendsto_atTop_mono (fun R => le_max_right _ _) (h1.const_mul_atTop hc)

lemma tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b * b)] with R hR
  exact Nat.le_sqrt.2 hR

/-- **Headline (P34-B with the single-annulus input):** for `c > 0`, under
`InfVol4SingleAnnulusIntersection c` and `InfVol4BallSusceptibilityLowerBound`, the normalised
Wick deviation of the block spin `T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free
state tends to `0`, and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_singleAnnulus {c : ℝ} (hc : 0 < c)
    (h : InfVol4SingleAnnulusIntersection c) (hχ : InfVol4BallSusceptibilityLowerBound) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero Nat.sqrt (ivAmpMult c Nat.sqrt)
    (infVol4ImprovedTreeDiagram_of_singleAnnulus hc h _) hχ sqrt_scale_full_rate
    (tendsto_ivAmpMult hc tendsto_nat_sqrt_atTop)

end Amplification

end Triviality
end Ising
end StatMech
