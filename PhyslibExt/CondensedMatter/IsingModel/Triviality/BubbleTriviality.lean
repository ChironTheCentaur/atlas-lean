/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.UrsellSwitching
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.CriticalFreeAxisDecay
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.MomentumShell

/-!
# Bubble Diagram Finiteness (`d ≥ 5`), 4D Log Bubble, and Triviality Bounds

This module builds on `UrsellSwitching` (Aizenman 4-point switching, Lebowitz, ADC 4-current
decoupling, and Aizenman tree-graph inequality) and the `Infrared` Fourier / reflection-positivity
infrastructure to establish:

1. **Exact finite-graph bubble & ADC intersection-multiplicity improvement (`Section A`):**
   * `doubleCurrent_expected_cluster_size_eq_bubble`: on any finite graph `(V, G, β, J)`,
     the expected cluster size of the double sourceless random current equals the bubble sum
     `∑ u : V, ⟨σ_x σ_u⟩²`.
   * `fourCurrentIntersectionCardSum_eq_treeGraph`: the 4-current weighted expectation of the
     intersection cardinality `#(C_{n₁+n₃}(x₁) ∩ C_{n₂+n₄}(x₃))` equals `Z(∅)⁴` times the exact
     tree-graph sum `∑ u : V, ⟨σ₁ σ_u⟩ ⟨σ₂ σ_u⟩ ⟨σ₃ σ_u⟩ ⟨σ₄ σ_u⟩`.
   * `adc_intersection_multiplicity_bound`: whenever the conditional intersection multiplicity is
     bounded below by `M > 0`, `-U_4(x₁, x₂, x₃, x₄) ≤ (2 / M) ∑ u, ∏ᵢ ⟨σᵢ σ_u⟩`.
   * `block_spin_fourth_cumulant_le_treeGraph` & `block_spin_fourth_cumulant_le_adc`: exact
     finite-graph block-spin 4th-cumulant bounds.
2. **Unconditional `d ≥ 5` continuum & `ℤ^d` critical Ising bubble finiteness (`Section B`):**
   * `integrable_isingContinuumBubbleDensity`: for `4 < d`, `‖Ĝ(p)‖² ∈ L¹([-π, π]^d)`.
   * `finiteTorus_parseval` and `isingTorus_bubble_le`: exact finite-abelian Parseval identity
     and Gaussian-domination bubble bound on `IsingDyadicTorus d k`.
   * `isingTorus_invDispersion_sq_avg_le_dim_ge_five`: uniform-in-`k` bound
     `d · 3^(d - 1) / (128 · 2^(d - 4))` on the mean-square inverse lattice dispersion for `5 ≤ d`.
   * `critical_ising_bubble_finset_le_dim_ge_five` and `critical_ising_bubble_summable_dim_ge_five`:
     **unconditional** proof for actual `ℤ^d` Ising (`5 ≤ d`) at `β = β_c(d)` that
     `∑' x : ℤ^d, (freePhysTwoPoint d (betaC d) x)² ≤`
     `(d · 3^(d - 1) / (128 · 2^(d - 4))) / β_c(d)²`.
3. **Unconditional `d = 4` logarithmic bubble bounds (`Section C`):**
   * `sum_inv_integerMomentumNormSq_sq_box_le_log_four_dim`: discrete 4D shell bound
     `≤ 216 (1 + log M)`.
   * `isingTorus_bubble_log_bound_dim_four`: unconditional 4D dyadic torus Ising bubble bound
     `≤ χ_{T_k}(β)² / |T_k| + (27 / 32) β⁻² (1 + log (2^(k + 1)))`.
4. **Macroscopic 4th-cumulant vanishing (`Section D`):**
   * `isingTorus_totalSpin_fourth_cumulant_le` and
     `isingTorus_totalSpin_fourth_cumulant_tendsto_zero_subcritical`: unconditional subcritical
     total-spin 4th-cumulant vanishing on `IsingDyadicTorus d k` for all `d ≥ 2`.
   * `aizenman_dim_ge_five_block_cumulant_tendsto_zero`: Aizenman (1982) `O(L^{-(d-4)}) → 0`
     macroscopic 4th-cumulant vanishing in `d ≥ 5`.
   * `adc_4d_marginal_triviality_dichotomy`: Aizenman–Duminil-Copin (2021) 4D marginal
     triviality dichotomy combining both divergent-bubble (`M_L → ∞`) and bounded-bubble branches.

## References

- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
- J. Fröhlich, B. Simon, and T. Spencer, *Infrared bounds, phase transitions and continuous
  symmetry breaking*, Comm. Math. Phys. 50 (1976), 79–95.
-/

@[expose] public section

open Filter Finset MeasureTheory Set SimpleGraph Topology
open scoped BigOperators ComplexConjugate symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness

/-! ## A. Exact Finite-Graph Bubble & ADC Intersection-Multiplicity Improvement -/

section FiniteGraphBubble

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
/-- Bridge between `pairSrc` and `Sharpness.sourcePair`. -/
lemma pairSrc_eq_sourcePair (x y : V) : pairSrc x y = sourcePair x y := by
  by_cases hxy : x = y
  · subst hxy; simp [pairSrc_self, sourcePair]
  · rw [pairSrc_of_ne hxy, sourcePair_eq_pair hxy]

/-- Bridge between `Triviality.twoPt` and `Sharpness.twoPointJ`. -/
lemma twoPt_eq_twoPointJ (β : ℝ) (J : Sym2 V → ℝ) (x y : V) :
    twoPt G β J x y = twoPointJ G β J x y := by
  unfold twoPt twoPointJ
  rw [pairSrc_eq_sourcePair]

/-- Finite-graph Ising expectation `⟨F⟩_{G, β, J}` of a real-valued spin observable `F`. -/
noncomputable def expectationObsJ (β : ℝ) (J : Sym2 V → ℝ) (F : ConfigSpace V → ℝ) : ℝ :=
  (∑ s : ConfigSpace V, F s * boltzmannJ G β J s) / partitionJ G β J

/-- **Exact double-current bubble identity:**
on any finite graph `(V, G, β, J)`, the expected cluster size of the double sourceless random
current `E^{∅, ∅}[|C_{n₁ + n₂}(x)|]` equals the Ising bubble sum `∑ u : V, ⟨σ_x σ_u⟩²`. -/
theorem doubleCurrent_expected_cluster_size_eq_bubble (β : ℝ) (J : Sym2 V → ℝ) (x : V) :
    (∑ u : V, sourcePairConnSum G β J ∅ ∅ x u) / (currentSum G β J ∅) ^ 2 =
      ∑ u : V, (twoPt G β J x u) ^ 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sourcePairConnSum_pairSrc_eq_mul_currentSum G β J ∅ x u]
  have hemp : (∅ : Finset V) ∆ pairSrc x u = pairSrc x u := bot_symmDiff (pairSrc x u)
  rw [hemp]
  unfold twoPt
  rw [current_representation]
  ring

open Classical in
/-- Cardinality `#(C_{m₁}(x₁) ∩ C_{m₂}(x₃))` of the intersection of two random-current clusters. -/
noncomputable def fourCurrentClusterIntersectionCard
    (m₁ m₂ : Current V) (x₁ x₃ : V) : ℕ :=
  #(Finset.univ.filter fun u : V =>
    CurrentConnected G m₁ x₁ u ∧ CurrentConnected G m₂ x₃ u)

open Classical in
/-- 4-current sum weighted by the cluster-intersection cardinality
`#(C_{n₁+n₃}(x₁) ∩ C_{n₂+n₄}(x₃))`. -/
noncomputable def fourCurrentIntersectionCardSum (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) : ℝ :=
  ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      (fourCurrentClusterIntersectionCard G
        (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
        (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ : ℝ)

private lemma mul_ite_mul_ite_and {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℝ) :
    (a * (if P then 1 else 0)) * (b * (if Q then 1 else 0)) =
      (a * b) * (if P ∧ Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Exact linearity-of-expectation identity for the 4-current intersection cardinality:
`fourCurrentIntersectionCardSum A₁ ∅ A₂ ∅ x₁ x₃ =`
`∑ u : V, sourcePairConnSum A₁ ∅ x₁ u * sourcePairConnSum A₂ ∅ x₃ u`. -/
theorem fourCurrentIntersectionCardSum_eq_sum_connSum (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ A₂ : Finset V) (x₁ x₃ : V) :
    fourCurrentIntersectionCardSum G β J A₁ ∅ A₂ ∅ x₁ x₃ =
      ∑ u : V, sourcePairConnSum G β J A₁ ∅ x₁ u * sourcePairConnSum G β J A₂ ∅ x₃ u := by
  classical
  have hprod_u : ∀ u : V,
      sourcePairConnSum G β J A₁ ∅ x₁ u * sourcePairConnSum G β J A₂ ∅ x₃ u =
        ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
            ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
          fourCurrentWeight G β J A₁ ∅ A₂ ∅ q *
            (if CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
                CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u
              then 1 else 0) := by
    intro u
    unfold sourcePairConnSum
    have hs1 : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ((if Sharpness.sources G (ofEdgeFun G pq.1) = A₁
            then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) x₁ u
            then 1 else 0)) := by
      refine (summable_doubleCurrentEvent G β J A₁ ∅ (fun m => CurrentConnected G m x₁ u)).congr
        fun pq => ?_
      rw [ofEdgeFun_add]
    have hs2 : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ((if Sharpness.sources G (ofEdgeFun G pq.1) = A₂
            then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) x₃ u
            then 1 else 0)) := by
      refine (summable_doubleCurrentEvent G β J A₂ ∅ (fun m => CurrentConnected G m x₃ u)).congr
        fun pq => ?_
      rw [ofEdgeFun_add]
    have hs12 : Summable (fun q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
        (((if Sharpness.sources G (ofEdgeFun G q.1.1) = A₁
              then weight G β J (ofEdgeFun G q.1.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G q.1.2) = ∅
                  then weight G β J (ofEdgeFun G q.1.2) else 0))
          * (if CurrentConnected G (ofEdgeFun G (fun e => q.1.1 e + q.1.2 e)) x₁ u
                then 1 else 0)) *
        (((if Sharpness.sources G (ofEdgeFun G q.2.1) = A₂
              then weight G β J (ofEdgeFun G q.2.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G q.2.2) = ∅
                  then weight G β J (ofEdgeFun G q.2.2) else 0))
          * (if CurrentConnected G (ofEdgeFun G (fun e => q.2.1 e + q.2.2 e)) x₃ u
                then 1 else 0))) := by
      refine (summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅
        (fun q => CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u)).congr
        fun _ => ?_
      unfold fourCurrentWeight
      rw [ofEdgeFun_add, ofEdgeFun_add]
      exact (mul_ite_mul_ite_and _ _).symm
    rw [Summable.tsum_mul_tsum hs1 hs2 hs12]
    refine tsum_congr fun _ => ?_
    unfold fourCurrentWeight
    rw [ofEdgeFun_add, ofEdgeFun_add]
    exact mul_ite_mul_ite_and _ _
  simp_rw [hprod_u]
  rw [← Summable.tsum_finsetSum (fun u _ =>
    summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅ _)]
  unfold fourCurrentIntersectionCardSum fourCurrentClusterIntersectionCard
  refine tsum_congr fun q => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

/-- Exact identification of the 4-current expected intersection cardinality with `Z(∅)⁴` times
the Aizenman tree-graph sum:
`fourCurrentIntersectionCardSum (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ =`
`Z(∅)⁴ · ∑ u : V, ⟨σ_{x₁} σ_u⟩ ⟨σ_{x₂} σ_u⟩ ⟨σ_{x₃} σ_u⟩ ⟨σ_{x₄} σ_u⟩`. -/
theorem fourCurrentIntersectionCardSum_eq_treeGraph (β : ℝ) (J : Sym2 V → ℝ)
    (x₁ x₂ x₃ x₄ : V) :
    fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ =
      (currentSum G β J ∅) ^ 4 *
        ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
          twoPt G β J x₃ u * twoPt G β J x₄ u := by
  rw [fourCurrentIntersectionCardSum_eq_sum_connSum, Finset.mul_sum]
  set Z0 := currentSum G β J ∅
  have hZ0ne : Z0 ≠ 0 := (currentSum_empty_pos G β J).ne'
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, sourcePairConnSum_pairSrc_eq_mul_currentSum,
    pairSrc_symmDiff_pairSrc_left, pairSrc_symmDiff_pairSrc_left]
  unfold twoPt
  simp only [current_representation]
  change (currentSum G β J (pairSrc x₂ u) * currentSum G β J (pairSrc x₁ u)) *
      (currentSum G β J (pairSrc x₄ u) * currentSum G β J (pairSrc x₃ u)) =
    Z0 ^ 4 * (currentSum G β J (pairSrc x₁ u) / Z0 * (currentSum G β J (pairSrc x₂ u) / Z0) *
      (currentSum G β J (pairSrc x₃ u) / Z0) * (currentSum G β J (pairSrc x₄ u) / Z0))
  field_simp [hZ0ne]

/-- **Aizenman–Duminil-Copin (2021) intersection-multiplicity improvement of the tree-graph bound:**
on any finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`), whenever the conditional
expected intersection cardinality on `{C₁(x₁) ∩ C₂(x₃) ≠ ∅}` is at least `M > 0`, i.e.
`M · fourCurrentClusterIntersectSum ≤ fourCurrentIntersectionCardSum`,
the 4-point Ursell function improves on Aizenman's (1982) bound by the factor `1 / M`:
`0 ≤ -U_4(x₁, x₂, x₃, x₄) ≤ (2 / M) · ∑ u : V, ⟨σ_{x₁} σ_u⟩ ⟨σ_{x₂} σ_u⟩ ⟨σ_{x₃} σ_u⟩ ⟨σ_{x₄} σ_u⟩`.
-/
theorem adc_intersection_multiplicity_bound {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) {M : ℝ} (hM : 0 < M)
    (hmult : M * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
      fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃) :
    0 ≤ -ursell4 G β J x₁ x₂ x₃ x₄ ∧
    -ursell4 G β J x₁ x₂ x₃ x₄ ≤
      (2 / M) * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
        twoPt G β J x₃ u * twoPt G β J x₄ u := by
  refine ⟨neg_nonneg.mpr (lebowitz_ursell4_nonpos G hβ hJ x₁ x₂ x₃ x₄), ?_⟩
  set Z0 := currentSum G β J ∅
  have hZ4 : 0 < Z0 ^ 4 := pow_pos (currentSum_empty_pos G β J) 4
  have hswitch := ursell4_mul_Z_sq_eq_neg_two_sourcePairConnSum G β J x₁ x₂ x₃ x₄
  have hdec := adc_four_current_decoupling_le G hβ hJ x₁ x₂ x₃ x₄
  have hcard := fourCurrentIntersectionCardSum_eq_treeGraph G β J x₁ x₂ x₃ x₄
  have hmul : -ursell4 G β J x₁ x₂ x₃ x₄ * (M * Z0 ^ 4) ≤
      (2 * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
        twoPt G β J x₃ u * twoPt G β J x₄ u) * Z0 ^ 4 := by
    calc -ursell4 G β J x₁ x₂ x₃ x₄ * (M * Z0 ^ 4)
        = M * (-(ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 2) * Z0 ^ 2) := by ring
      _ = 2 * (M * (sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ * Z0 ^ 2)) := by
          rw [hswitch]; ring
      _ ≤ 2 * (M * fourCurrentClusterIntersectSum G β J
            (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃) := by
          have h1 := mul_le_mul_of_nonneg_left hdec hM.le
          linarith
      _ ≤ 2 * fourCurrentIntersectionCardSum G β J
            (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
          linarith
      _ = (2 * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
            twoPt G β J x₃ u * twoPt G β J x₄ u) * Z0 ^ 4 := by
          rw [hcard]; ring
  have hMne : M ≠ 0 := hM.ne'
  have hdiv : -ursell4 G β J x₁ x₂ x₃ x₄ * (M * Z0 ^ 4) ≤
      ((2 / M) * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
        twoPt G β J x₃ u * twoPt G β J x₄ u) * (M * Z0 ^ 4) := by
    calc -ursell4 G β J x₁ x₂ x₃ x₄ * (M * Z0 ^ 4)
        ≤ (2 * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
            twoPt G β J x₃ u * twoPt G β J x₄ u) * Z0 ^ 4 := hmul
      _ = ((2 / M) * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
            twoPt G β J x₃ u * twoPt G β J x₄ u) * (M * Z0 ^ 4) := by
          field_simp [hMne]
  exact le_of_mul_le_mul_right hdiv (mul_pos hM hZ4)

/-- Factoring the 4-fold tree-graph block sum:
`∑ x₁ x₂ x₃ x₄, f x₁ f x₂ f x₃ f x₄ ∑ u, G(x₁,u) G(x₂,u) G(x₃,u) G(x₄,u) =`
`∑ u, (∑ x, f x * G(x, u)) ^ 4`. -/
lemma sum_four_mul_treeGraph_eq (β : ℝ) (J : Sym2 V → ℝ) (f : V → ℝ) :
    (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      f x₁ * f x₂ * f x₃ * f x₄ *
        ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
          twoPt G β J x₃ u * twoPt G β J x₄ u) =
      ∑ u : V, (∑ x : V, f x * twoPt G β J x u) ^ 4 := by
  have hterm : ∀ x₁ x₂ x₃ x₄ : V,
      f x₁ * f x₂ * f x₃ * f x₄ *
        (∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
          twoPt G β J x₃ u * twoPt G β J x₄ u) =
      ∑ u : V, (f x₁ * twoPt G β J x₁ u) * (f x₂ * twoPt G β J x₂ u) *
        (f x₃ * twoPt G β J x₃ u) * (f x₄ * twoPt G β J x₄ u) := by
    intro x₁ x₂ x₃ x₄
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  simp_rw [hterm]
  have h1 : ∀ x₁ x₂ x₃ : V,
      (∑ x₄ : V, ∑ u : V, (f x₁ * twoPt G β J x₁ u) * (f x₂ * twoPt G β J x₂ u) *
          (f x₃ * twoPt G β J x₃ u) * (f x₄ * twoPt G β J x₄ u)) =
        ∑ u : V, (f x₁ * twoPt G β J x₁ u) * (f x₂ * twoPt G β J x₂ u) *
          (f x₃ * twoPt G β J x₃ u) * (∑ x₄ : V, f x₄ * twoPt G β J x₄ u) := by
    intro x₁ x₂ x₃
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  simp_rw [h1]
  have h2 : ∀ x₁ x₂ : V,
      (∑ x₃ : V, ∑ u : V, (f x₁ * twoPt G β J x₁ u) * (f x₂ * twoPt G β J x₂ u) *
          (f x₃ * twoPt G β J x₃ u) * (∑ x₄ : V, f x₄ * twoPt G β J x₄ u)) =
        ∑ u : V, (f x₁ * twoPt G β J x₁ u) * (f x₂ * twoPt G β J x₂ u) *
          (∑ x₃ : V, f x₃ * twoPt G β J x₃ u) * (∑ x₄ : V, f x₄ * twoPt G β J x₄ u) := by
    intro x₁ x₂
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h2]
  have h3 : ∀ x₁ : V,
      (∑ x₂ : V, ∑ u : V, (f x₁ * twoPt G β J x₁ u) * (f x₂ * twoPt G β J x₂ u) *
          (∑ x₃ : V, f x₃ * twoPt G β J x₃ u) * (∑ x₄ : V, f x₄ * twoPt G β J x₄ u)) =
        ∑ u : V, (f x₁ * twoPt G β J x₁ u) * (∑ x₂ : V, f x₂ * twoPt G β J x₂ u) *
          (∑ x₃ : V, f x₃ * twoPt G β J x₃ u) * (∑ x₄ : V, f x₄ * twoPt G β J x₄ u) := by
    intro x₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- **Block-spin 4th-cumulant tree-graph bound (Aizenman 1982):**
for any finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`) and any nonnegative
observable weights `f : V → ℝ`, letting `S(s) = ∑ x, f x * σ_x`:
`0 ≤ 3 ⟨S²⟩² - ⟨S⁴⟩ ≤ 2 * ∑ u : V, (∑ x : V, f x * ⟨σ_x σ_u⟩) ^ 4`. -/
theorem block_spin_fourth_cumulant_le_treeGraph {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ 3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
          expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) ∧
    3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
          expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) ≤
      2 * ∑ u : V, (∑ x : V, f x * twoPt G β J x u) ^ 4 := by
  have hcum := fourth_cumulant_eq_sum_ursell4 G β J f
  have hneg : 3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
        expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) =
      ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
        f x₁ * f x₂ * f x₃ * f x₄ * (-ursell4 G β J x₁ x₂ x₃ x₄) := by
    have h1 := congrArg Neg.neg hcum
    simp only [neg_sub, ← Finset.sum_neg_distrib, ← mul_neg] at h1
    exact h1
  refine ⟨by
    have hn := newman_fourth_moment_le_three_sq G hβ hJ hf
    unfold expectationObsJ; linarith, ?_⟩
  rw [hneg, ← sum_four_mul_treeGraph_eq G β J f, Finset.mul_sum]
  refine Finset.sum_le_sum fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x₃ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x₄ _ => ?_
  have hcoeff : 0 ≤ f x₁ * f x₂ * f x₃ * f x₄ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hf x₁) (hf x₂)) (hf x₃)) (hf x₄)
  have htg := (aizenman_tree_graph_bound G hβ hJ x₁ x₂ x₃ x₄).2
  calc f x₁ * f x₂ * f x₃ * f x₄ * (-ursell4 G β J x₁ x₂ x₃ x₄)
      ≤ f x₁ * f x₂ * f x₃ * f x₄ *
          (2 * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
            twoPt G β J x₃ u * twoPt G β J x₄ u) :=
        mul_le_mul_of_nonneg_left htg hcoeff
    _ = 2 * (f x₁ * f x₂ * f x₃ * f x₄ *
          ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
            twoPt G β J x₃ u * twoPt G β J x₄ u) := by ring

/-- **ADC (2021) block-spin 4th-cumulant improvement:**
under a uniform intersection-multiplicity lower bound `M > 0`, the block-spin 4th-cumulant
tree-graph bound improves by the factor `1 / M`. -/
theorem block_spin_fourth_cumulant_le_adc {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 < M)
    (hmult : ∀ x₁ x₂ x₃ x₄ : V,
      M * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
        fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃) :
    0 ≤ 3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
          expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) ∧
    3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
          expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) ≤
      (2 / M) * ∑ u : V, (∑ x : V, f x * twoPt G β J x u) ^ 4 := by
  have hcum := fourth_cumulant_eq_sum_ursell4 G β J f
  have hneg : 3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
        expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) =
      ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
        f x₁ * f x₂ * f x₃ * f x₄ * (-ursell4 G β J x₁ x₂ x₃ x₄) := by
    have h1 := congrArg Neg.neg hcum
    simp only [neg_sub, ← Finset.sum_neg_distrib, ← mul_neg] at h1
    exact h1
  refine ⟨by
    have hn := newman_fourth_moment_le_three_sq G hβ hJ hf
    unfold expectationObsJ; linarith, ?_⟩
  rw [hneg, ← sum_four_mul_treeGraph_eq G β J f, Finset.mul_sum]
  refine Finset.sum_le_sum fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x₃ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x₄ _ => ?_
  have hcoeff : 0 ≤ f x₁ * f x₂ * f x₃ * f x₄ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hf x₁) (hf x₂)) (hf x₃)) (hf x₄)
  have htg := (adc_intersection_multiplicity_bound G hβ hJ x₁ x₂ x₃ x₄ hM
    (hmult x₁ x₂ x₃ x₄)).2
  calc f x₁ * f x₂ * f x₃ * f x₄ * (-ursell4 G β J x₁ x₂ x₃ x₄)
      ≤ f x₁ * f x₂ * f x₃ * f x₄ *
          ((2 / M) * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
            twoPt G β J x₃ u * twoPt G β J x₄ u) :=
        mul_le_mul_of_nonneg_left htg hcoeff
    _ = (2 / M) * (f x₁ * f x₂ * f x₃ * f x₄ *
          ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
            twoPt G β J x₃ u * twoPt G β J x₄ u) := by ring

end FiniteGraphBubble

/-! ## B. Unconditional `d ≥ 5` Continuum & Actual `ℤ^d` Critical Ising Bubble Finiteness -/

section BubbleDimGeFive

/-- **Continuum bubble integrability (`d ≥ 5`):**
the squared inverse lattice dispersion `‖isingContinuumGreenDensity d p‖²` is Lebesgue integrable
on `IsingMomentumSpace d` whenever `4 < d`. -/
theorem integrable_isingContinuumBubbleDensity {d : ℕ} (hd : 4 < d) :
    Integrable (fun p : IsingMomentumSpace d => ‖isingContinuumGreenDensity d p‖ ^ 2) := by
  obtain ⟨R, _, hR⟩ := (isBounded_isingMomentumCube d).exists_pos_norm_lt
  have hdim : 1 ≤ Module.finrank ℝ (IsingMomentumSpace d) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have halpha : (4 : ℝ) < Module.finrank ℝ (IsingMomentumSpace d) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast hd
  have hmeas : AEStronglyMeasurable
      (fun p : IsingMomentumSpace d => ‖isingContinuumGreenDensity d p‖ ^ 2) :=
    ((measurable_isingContinuumGreenDensity d).norm.pow_const 2).aestronglyMeasurable
  have hdecay : ∀ᵐ p ∂(volume.restrict (Metric.ball (0 : IsingMomentumSpace d) R)),
      ‖‖isingContinuumGreenDensity d p‖ ^ 2‖ ≤
        ((Real.pi ^ 2 / 4) ^ 2) * ‖p‖ ^ (-4 : ℝ) := by
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := norm_isingContinuumGreenDensity_le p
    have hsq : ‖isingContinuumGreenDensity d p‖ ^ 2 ≤
        ((Real.pi ^ 2 / 4) * ‖p‖ ^ (-2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖isingContinuumGreenDensity d p‖ ^ 2
        ≤ ((Real.pi ^ 2 / 4) * ‖p‖ ^ (-2 : ℝ)) ^ 2 := hsq
      _ = (Real.pi ^ 2 / 4) ^ 2 * (‖p‖ ^ (-2 : ℝ)) ^ 2 := by ring
      _ = (Real.pi ^ 2 / 4) ^ 2 * ‖p‖ ^ (-4 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast (‖p‖ ^ (-2 : ℝ)) 2,
            ← Real.rpow_mul (norm_nonneg p)]
          norm_num
  have hint : IntegrableOn
      (fun p : IsingMomentumSpace d => ‖isingContinuumGreenDensity d p‖ ^ 2)
      (Metric.ball (0 : IsingMomentumSpace d) R) :=
    integrableOn_ball_of_norm_le_rpow hdim halpha hdecay hmeas
  refine hint.integrable_of_forall_notMem_eq_zero fun p hpBall => ?_
  have hpCube : p ∉ isingMomentumCube d := by
    intro hp
    apply hpBall
    simpa only [Metric.mem_ball, dist_zero_right] using hR p hp
  simp [isingContinuumGreenDensity, hpCube]

/-- **Exact finite-abelian Parseval identity:**
for any finite abelian group `Gamma` and real-valued function `G : Gamma → ℝ`:
`∑ x : Gamma, (G x) ^ 2 = (1 / |Gamma|) * ∑ χ : AddChar Gamma ℂ, ‖Ĝ(χ)‖ ^ 2`. -/
theorem finiteTorus_parseval {Gamma : Type*} [Fintype Gamma] [AddCommGroup Gamma]
    (G : Gamma → ℝ) :
    ∑ x : Gamma, (G x) ^ 2 =
      (1 / (Fintype.card Gamma : ℝ)) *
        ∑ chi : AddChar Gamma ℂ, ‖finiteTorusFourierCoeff G chi‖ ^ 2 := by
  have hcomplex :
      (∑ chi : AddChar Gamma ℂ,
          finiteTorusFourierCoeff G chi * conj (finiteTorusFourierCoeff G chi)) =
        (Fintype.card Gamma : ℂ) * ∑ x : Gamma, ((G x : ℂ) ^ 2) := by
    have hconj : ∀ chi : AddChar Gamma ℂ,
        conj (finiteTorusFourierCoeff G chi) =
          ∑ x : Gamma, (G x : ℂ) * conj (chi x) := by
      intro chi
      unfold finiteTorusFourierCoeff
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, Complex.conj_ofReal]
    calc (∑ chi : AddChar Gamma ℂ,
            finiteTorusFourierCoeff G chi * conj (finiteTorusFourierCoeff G chi))
        = ∑ chi : AddChar Gamma ℂ,
            ∑ x : Gamma, finiteTorusFourierCoeff G chi * ((G x : ℂ) * conj (chi x)) := by
          refine Finset.sum_congr rfl fun chi _ => ?_
          rw [hconj chi, Finset.mul_sum]
      _ = ∑ x : Gamma, (G x : ℂ) *
            ∑ chi : AddChar Gamma ℂ, finiteTorusFourierCoeff G chi * conj (chi x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun chi _ => by ring
      _ = ∑ x : Gamma, (G x : ℂ) * ((Fintype.card Gamma : ℂ) * (G x : ℂ)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [finiteTorusFourierCoeff_sum_mul_conj G x]
      _ = (Fintype.card Gamma : ℂ) * ∑ x : Gamma, ((G x : ℂ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
  have hreal :
      (∑ chi : AddChar Gamma ℂ, ‖finiteTorusFourierCoeff G chi‖ ^ 2) =
        (Fintype.card Gamma : ℝ) * ∑ x : Gamma, (G x) ^ 2 := by
    have h1 := congrArg Complex.re hcomplex
    have hlhs : (∑ chi : AddChar Gamma ℂ,
          finiteTorusFourierCoeff G chi * conj (finiteTorusFourierCoeff G chi)).re =
        ∑ chi : AddChar Gamma ℂ, ‖finiteTorusFourierCoeff G chi‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun chi _ => ?_
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hrhs : ((Fintype.card Gamma : ℂ) * ∑ x : Gamma, ((G x : ℂ) ^ 2)).re =
        (Fintype.card Gamma : ℝ) * ∑ x : Gamma, (G x) ^ 2 := by
      have hsum_cast : (∑ x : Gamma, ((G x : ℂ) ^ 2)) =
          ((∑ x : Gamma, (G x) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsum_cast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  have hcard : (Fintype.card Gamma : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hreal]
  field_simp [hcard]

/-- On `IsingDyadicTorus d k`, the diagonal two-point function `isingTorusTwoPoint beta 0 0` is `1`.
-/
lemma isingTorusTwoPoint_zero_zero {d k : ℕ} (beta : ℝ) :
    isingTorusTwoPoint (d := d) (k := k) beta 0 0 = 1 := by
  rw [isingTorusTwoPoint_eq_twoPointJ_unitEdge]
  unfold twoPointJ
  have hsp : sourcePair (0 : IsingDyadicTorus d k) 0 = ∅ := by simp [sourcePair]
  rw [hsp, current_representation]
  exact div_self (currentSum_empty_pos (isingTorusGraph d k) beta _).ne'

/-- On `IsingDyadicTorus d k`, `isingTorusTwoPoint beta x y ≥ 0` for `0 ≤ beta`. -/
lemma isingTorusTwoPoint_nonneg {d k : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta)
    (x y : IsingDyadicTorus d k) :
    0 ≤ isingTorusTwoPoint (d := d) (k := k) beta x y := by
  rw [isingTorusTwoPoint_eq_twoPointJ_unitEdge, ← twoPt_eq_twoPointJ]
  exact twoPt_nonneg_of_ferro (isingTorusGraph d k) hbeta
    (fun e _ => unitEdgeCoupling_nonneg (isingTorusGraph d k) e) x y

/-- **Gaussian-domination bubble bound on `IsingDyadicTorus d k`:**
for every `d, k : ℕ` and `0 < beta`:
`∑ z : T_k, G_k(0, z)² ≤ (∑ z : T_k, G_k(0, z))² / |T_k| +`
`(1 / β²) · (|T_k|⁻¹ ∑_{χ ≠ 0} (δ(χ))⁻²)`. -/
theorem isingTorus_bubble_le {d k : ℕ} {beta : ℝ} (hbeta : 0 < beta) :
    ∑ z : IsingDyadicTorus d k, (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 ≤
      (∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 /
        (Fintype.card (IsingDyadicTorus d k) : ℝ) +
      (1 / beta ^ 2) *
        ((1 / (Fintype.card (IsingDyadicTorus d k) : ℝ)) *
          ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
            ((isingTorusCharacterDispersion chi)⁻¹) ^ 2) := by
  classical
  let G : IsingDyadicTorus d k → ℝ := fun z => isingTorusTwoPoint (d := d) (k := k) beta 0 z
  have hGeq : G = isingTorusAveragedTwoPoint (d := d) (k := k) beta := by
    funext z
    exact (isingTorusAveragedTwoPoint_eq_twoPoint beta z).symm
  have hpars := finiteTorus_parseval G
  have hsplit : (∑ chi : AddChar (IsingDyadicTorus d k) ℂ, ‖finiteTorusFourierCoeff G chi‖ ^ 2) =
      ‖finiteTorusFourierCoeff G 0‖ ^ 2 +
        ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
          ‖finiteTorusFourierCoeff G chi‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ
      (fun chi => ‖finiteTorusFourierCoeff G chi‖ ^ 2) (Finset.mem_univ 0)).symm
  have hzero : ‖finiteTorusFourierCoeff G 0‖ ^ 2 = (∑ z : IsingDyadicTorus d k, G z) ^ 2 := by
    have hcoeff : finiteTorusFourierCoeff G 0 = ((∑ z : IsingDyadicTorus d k, G z : ℝ) : ℂ) := by
      unfold finiteTorusFourierCoeff
      simp
    rw [hcoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnonzero :
      ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
          ‖finiteTorusFourierCoeff G chi‖ ^ 2 ≤
        (1 / beta ^ 2) *
          ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
            ((isingTorusCharacterDispersion chi)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun chi hchi => ?_
    have hne : chi ≠ 0 := Finset.ne_of_mem_erase hchi
    have hbd := isingTorusAveragedTwoPoint_fourierCoeff_norm_le (d := d) (k := k) beta hbeta chi hne
    rw [← hGeq] at hbd
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    calc ‖finiteTorusFourierCoeff G chi‖ ^ 2
        ≤ ((1 / beta) / isingTorusCharacterDispersion chi) ^ 2 := hsq
      _ = (1 / beta ^ 2) * ((isingTorusCharacterDispersion chi)⁻¹) ^ 2 := by
          rw [div_eq_mul_inv]; ring
  have hcardPos : (0 : ℝ) < Fintype.card (IsingDyadicTorus d k) := by positivity
  calc ∑ z : IsingDyadicTorus d k, (G z) ^ 2
      = (1 / (Fintype.card (IsingDyadicTorus d k) : ℝ)) *
          (‖finiteTorusFourierCoeff G 0‖ ^ 2 +
            ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
              ‖finiteTorusFourierCoeff G chi‖ ^ 2) := by
        rw [hpars, hsplit]
    _ ≤ (1 / (Fintype.card (IsingDyadicTorus d k) : ℝ)) *
          ((∑ z : IsingDyadicTorus d k, G z) ^ 2 +
            (1 / beta ^ 2) *
              ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
                ((isingTorusCharacterDispersion chi)⁻¹) ^ 2) := by
        rw [hzero]
        gcongr
    _ = (∑ z : IsingDyadicTorus d k, G z) ^ 2 / (Fintype.card (IsingDyadicTorus d k) : ℝ) +
        (1 / beta ^ 2) *
          ((1 / (Fintype.card (IsingDyadicTorus d k) : ℝ)) *
            ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
              ((isingTorusCharacterDispersion chi)⁻¹) ^ 2) := by ring

/-- Quadratic lower bound on the dyadic-torus lattice dispersion in terms of centered integer
momentum `m = isingTorusCenteredIntMomentum p`:
`(16 / N²) · ‖m‖² ≤ δ(χ_p)` where `N = isingDyadicSide k = 2^(k + 2)`. -/
lemma isingTorusCharacterDispersion_ge_integerMomentumNormSq
    {d k : ℕ} (p : IsingDyadicTorus d k) :
    (16 / (isingDyadicSide k : ℝ) ^ 2) *
        integerMomentumNormSq (isingTorusCenteredIntMomentum p) ≤
      isingTorusCharacterDispersion (isingTorusMomentumChar p) := by
  let q : IsingMomentumSpace d :=
    WithLp.toLp 2 fun i => 2 * Real.pi * isingTorusCenteredMomentum p i
  have hqCube : q ∈ isingMomentumCube d := by
    intro i
    have hm := isingTorusCenteredMomentum_mem p i
    change |2 * Real.pi * isingTorusCenteredMomentum p i| ≤ Real.pi
    rw [abs_le]
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor <;> nlinarith [hm.1, hm.2]
  have hdisp_eq : isingTorusCharacterDispersion (isingTorusMomentumChar p) =
      isingContinuumDispersion q := by
    rw [isingTorusCharacterDispersion_centered]
    rfl
  rw [hdisp_eq]
  have hquad := isingContinuumDispersion_quadratic_lower hqCube
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hnorm_eq : (4 / Real.pi ^ 2) * ‖q‖ ^ 2 =
      (16 / (isingDyadicSide k : ℝ) ^ 2) *
        integerMomentumNormSq (isingTorusCenteredIntMomentum p) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, integerMomentumNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (4 / Real.pi ^ 2) * ‖2 * Real.pi * (((p i).valMinAbs : ℝ) / isingDyadicSide k)‖ ^ 2 =
      (16 / (isingDyadicSide k : ℝ) ^ 2) * ((p i).valMinAbs : ℝ) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    field_simp [hpi_ne]
    ring
  linarith

/-- Every nonzero torus momentum `p ≠ 0` maps injectively into
`integerMomentumBoxWithoutZero d (2 ^ (k + 1))`. -/
lemma isingTorusCenteredIntMomentum_mem_boxWithoutZero
    {d k : ℕ} {p : IsingDyadicTorus d k} (hp : p ≠ 0) :
    isingTorusCenteredIntMomentum p ∈ integerMomentumBoxWithoutZero d (2 ^ (k + 1)) := by
  rw [integerMomentumBoxWithoutZero, Finset.mem_sdiff, Finset.mem_singleton, boxSV_mem_boxF]
  refine ⟨fun i => ?_, fun h0 => hp ?_⟩
  · rw [Finset.mem_Icc]
    have h := (p i).valMinAbs_mem_Ioc
    have hside : (2 ^ (k + 2) : ℤ) = 2 * (2 ^ (k + 1) : ℤ) := by
      have : (2 : ℤ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      simpa using this
    change -((2 ^ (k + 1) : ℕ) : ℤ) ≤ (p i).valMinAbs ∧
      (p i).valMinAbs ≤ ((2 ^ (k + 1) : ℕ) : ℤ)
    have h1 : -(2 ^ (k + 2) : ℤ) < 2 * (p i).valMinAbs := by
      have h' : -((2 ^ (k + 2) : ℕ) : ℤ) < 2 * (p i).valMinAbs := by
        simpa [mul_comm] using h.1
      simpa using h'
    have h2 : 2 * (p i).valMinAbs ≤ (2 ^ (k + 2) : ℤ) := by
      have h' : 2 * (p i).valMinAbs ≤ ((2 ^ (k + 2) : ℕ) : ℤ) := by
        simpa [mul_comm] using h.2
      simpa using h'
    push_cast
    omega
  · apply isingTorusCenteredIntMomentum_injective
    rw [h0]
    funext i
    simp [isingTorusCenteredIntMomentum]

/-- Universal comparison of the torus inverse-dispersion-squared sum against the integer momentum
box sum `∑_{m ∈ box(2^(k+1)) \ {0}} ‖m‖⁻⁴`. -/
lemma isingTorus_invDispersion_sq_sum_le_integerBox {d k : ℕ} :
    (∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
        ((isingTorusCharacterDispersion chi)⁻¹) ^ 2) ≤
      ((isingDyadicSide k : ℝ) ^ 4 / 256) *
        ∑ m ∈ integerMomentumBoxWithoutZero d (2 ^ (k + 1)),
          ((integerMomentumNormSq m)⁻¹) ^ 2 := by
  classical
  have hreindex :
      (∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
          ((isingTorusCharacterDispersion chi)⁻¹) ^ 2) =
        ∑ p ∈ Finset.univ.erase (0 : IsingDyadicTorus d k),
          ((isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹) ^ 2 := by
    refine Finset.sum_bij (fun chi _ => isingTorusMomentumEquiv.symm chi) ?_ ?_ ?_ ?_
    · intro chi hchi
      rw [Finset.mem_erase] at hchi ⊢
      refine ⟨fun h0 => hchi.1 ?_, Finset.mem_univ _⟩
      have h1 := congrArg isingTorusMomentumEquiv h0
      simp only [Equiv.apply_symm_apply, isingTorusMomentumEquiv_apply] at h1
      exact h1.trans ((isingTorusMomentumChar_eq_zero_iff (0 : IsingDyadicTorus d k)).mpr rfl)
    · intro a _ b _ hab
      exact isingTorusMomentumEquiv.symm.injective hab
    · intro p hp
      rw [Finset.mem_erase] at hp
      refine ⟨isingTorusMomentumChar p, ?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨fun h => hp.1 ((isingTorusMomentumChar_eq_zero_iff p).mp h), Finset.mem_univ _⟩
      · exact isingTorusMomentumEquiv.symm_apply_apply p
    · intro chi _
      have h : isingTorusMomentumChar (isingTorusMomentumEquiv.symm chi) = chi :=
        isingTorusMomentumEquiv.apply_symm_apply chi
      rw [h]
  rw [hreindex]
  have hpt : ∀ p ∈ Finset.univ.erase (0 : IsingDyadicTorus d k),
      ((isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹) ^ 2 ≤
        ((isingDyadicSide k : ℝ) ^ 4 / 256) *
          ((integerMomentumNormSq (isingTorusCenteredIntMomentum p))⁻¹) ^ 2 := by
    intro p hp
    have hp0 : p ≠ 0 := Finset.ne_of_mem_erase hp
    have hm0 : isingTorusCenteredIntMomentum p ≠ 0 := by
      intro h
      apply hp0
      apply isingTorusCenteredIntMomentum_injective
      rw [h]; funext i; simp [isingTorusCenteredIntMomentum]
    have hmsq_pos : 0 < integerMomentumNormSq (isingTorusCenteredIntMomentum p) :=
      integerMomentumNormSq_pos hm0
    have hside_pos : (0 : ℝ) < isingDyadicSide k := by exact_mod_cast isingDyadicSide_pos k
    have hlow_pos : 0 < (16 / (isingDyadicSide k : ℝ) ^ 2) *
        integerMomentumNormSq (isingTorusCenteredIntMomentum p) := by positivity
    have hdisp_ge := isingTorusCharacterDispersion_ge_integerMomentumNormSq p
    have hinv : (isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹ ≤
        ((16 / (isingDyadicSide k : ℝ) ^ 2) *
          integerMomentumNormSq (isingTorusCenteredIntMomentum p))⁻¹ :=
      inv_anti₀ hlow_pos hdisp_ge
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (hlow_pos.trans_le hdisp_ge).le) hinv 2
    calc ((isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹) ^ 2
        ≤ (((16 / (isingDyadicSide k : ℝ) ^ 2) *
            integerMomentumNormSq (isingTorusCenteredIntMomentum p))⁻¹) ^ 2 := hsq
      _ = ((isingDyadicSide k : ℝ) ^ 4 / 256) *
            ((integerMomentumNormSq (isingTorusCenteredIntMomentum p))⁻¹) ^ 2 := by
          have hne1 : (isingDyadicSide k : ℝ) ≠ 0 := hside_pos.ne'
          have hne2 : integerMomentumNormSq (isingTorusCenteredIntMomentum p) ≠ 0 := hmsq_pos.ne'
          field_simp [hne1, hne2]
          ring
  calc (∑ p ∈ Finset.univ.erase (0 : IsingDyadicTorus d k),
          ((isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹) ^ 2)
      ≤ ∑ p ∈ Finset.univ.erase (0 : IsingDyadicTorus d k),
          ((isingDyadicSide k : ℝ) ^ 4 / 256) *
            ((integerMomentumNormSq (isingTorusCenteredIntMomentum p))⁻¹) ^ 2 :=
        Finset.sum_le_sum hpt
    _ = ((isingDyadicSide k : ℝ) ^ 4 / 256) *
          ∑ p ∈ Finset.univ.erase (0 : IsingDyadicTorus d k),
            ((integerMomentumNormSq (isingTorusCenteredIntMomentum p))⁻¹) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((isingDyadicSide k : ℝ) ^ 4 / 256) *
          ∑ m ∈ integerMomentumBoxWithoutZero d (2 ^ (k + 1)),
            ((integerMomentumNormSq m)⁻¹) ^ 2 := by
        gcongr
        have himg : (Finset.univ.erase (0 : IsingDyadicTorus d k)).image
            isingTorusCenteredIntMomentum ⊆
            integerMomentumBoxWithoutZero d (2 ^ (k + 1)) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
          exact isingTorusCenteredIntMomentum_mem_boxWithoutZero (Finset.ne_of_mem_erase hp)
        have hsum_img :
            ∑ m ∈ (Finset.univ.erase (0 : IsingDyadicTorus d k)).image
                isingTorusCenteredIntMomentum,
              ((integerMomentumNormSq m)⁻¹) ^ 2 =
            ∑ p ∈ Finset.univ.erase (0 : IsingDyadicTorus d k),
              ((integerMomentumNormSq (isingTorusCenteredIntMomentum p))⁻¹) ^ 2 :=
          Finset.sum_image (f := fun m => ((integerMomentumNormSq m)⁻¹) ^ 2)
            (fun a _ b _ h => isingTorusCenteredIntMomentum_injective h)
        rw [← hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)

/-- Shell-by-shell sum of `‖m‖⁻⁴` over `integerMomentumBoxWithoutZero d M`. -/
lemma sum_inv_integerMomentumNormSq_sq_box_eq_sum_shells (d M : ℕ) :
    ∑ m ∈ integerMomentumBoxWithoutZero d M, ((integerMomentumNormSq m)⁻¹) ^ 2 =
      ∑ r ∈ Finset.range M, ∑ m ∈ boxSV_vbF d (r + 1), ((integerMomentumNormSq m)⁻¹) ^ 2 := by
  induction M with
  | zero =>
      have hzero : integerMomentumBoxWithoutZero d 0 = ∅ := by
        classical
        ext m
        simp only [integerMomentumBoxWithoutZero, Finset.mem_sdiff,
          Finset.mem_singleton, Finset.notMem_empty, iff_false]
        intro hm
        apply hm.2
        funext i
        have hi := (boxSV_mem_boxF.mp hm.1) i
        simp only [Finset.mem_Icc] at hi
        change m i = 0
        omega
      simp [hzero]
  | succ M ih =>
      rw [integerMomentumBoxWithoutZero_succ,
        Finset.sum_union (disjoint_integerMomentumBoxWithoutZero_shell_succ d M),
        ih, Finset.sum_range_succ]

/-- Single-shell upper bound for `‖m‖⁻⁴`:
`∑_{m ∈ ∂B_r} ‖m‖⁻⁴ ≤ 2 d · 3^(d - 1) · r^(d - 1) / r⁴`. -/
lemma sum_inv_integerMomentumNormSq_sq_shell_le (d r : ℕ) (hr : 1 ≤ r) :
    ∑ m ∈ boxSV_vbF d r, ((integerMomentumNormSq m)⁻¹) ^ 2 ≤
      2 * (d : ℝ) * 3 ^ (d - 1) * (r : ℝ) ^ (d - 1) / (r : ℝ) ^ 4 := by
  have hrPos : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_lt_of_lt hr)
  have hthree : 2 * (r : ℝ) + 1 ≤ 3 * r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hcard := integerMomentumShell_card_le d r hr
  have hpow : (2 * (r : ℝ) + 1) ^ (d - 1) ≤ (3 * (r : ℝ)) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) hthree _
  calc ∑ m ∈ boxSV_vbF d r, ((integerMomentumNormSq m)⁻¹) ^ 2
      ≤ ∑ _m ∈ boxSV_vbF d r, (((r : ℝ) ^ 2)⁻¹) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have h1 := inv_anti₀ (sq_pos_of_pos hrPos)
          (natCast_sq_le_integerMomentumNormSq_of_mem_shell hr hm)
        exact pow_le_pow_left₀ (inv_nonneg.mpr (integerMomentumNormSq_nonneg m)) h1 2
    _ = ((boxSV_vbF d r).card : ℝ) / (r : ℝ) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        congr 1; ring
    _ ≤ (2 * (d : ℝ) * (2 * (r : ℝ) + 1) ^ (d - 1)) / (r : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ ≤ (2 * (d : ℝ) * (3 * (r : ℝ)) ^ (d - 1)) / (r : ℝ) ^ 4 := by gcongr
    _ = 2 * (d : ℝ) * 3 ^ (d - 1) * (r : ℝ) ^ (d - 1) / (r : ℝ) ^ 4 := by
        rw [mul_pow]; ring

/-- For `d ≥ 5`, the box sum `∑_{m ∈ box(M) \ {0}} ‖m‖⁻⁴` grows at most as `2 d · 3^(d-1) M^(d-4)`.
-/
lemma sum_inv_integerMomentumNormSq_sq_box_le_power (d M : ℕ) (hd : 5 ≤ d) :
    ∑ m ∈ integerMomentumBoxWithoutZero d M, ((integerMomentumNormSq m)⁻¹) ^ 2 ≤
      2 * (d : ℝ) * 3 ^ (d - 1) * (M : ℝ) ^ (d - 4) := by
  rw [sum_inv_integerMomentumNormSq_sq_box_eq_sum_shells]
  by_cases hM : M = 0
  · subst hM; simp only [Finset.range_zero, Finset.sum_empty]; positivity
  have hterm : ∀ r ∈ Finset.range M,
      ∑ m ∈ boxSV_vbF d (r + 1), ((integerMomentumNormSq m)⁻¹) ^ 2 ≤
        2 * (d : ℝ) * 3 ^ (d - 1) * (M : ℝ) ^ (d - 5) := by
    intro r hr
    have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hr_le : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
    have hrPos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hpow_eq : ((r + 1 : ℕ) : ℝ) ^ (d - 1) / ((r + 1 : ℕ) : ℝ) ^ 4 =
        ((r + 1 : ℕ) : ℝ) ^ (d - 5) := by
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := hrPos.ne'
      rw [div_eq_iff (pow_ne_zero 4 hne), ← pow_add]
      congr 1; omega
    calc ∑ m ∈ boxSV_vbF d (r + 1), ((integerMomentumNormSq m)⁻¹) ^ 2
        ≤ 2 * (d : ℝ) * 3 ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (d - 1) /
            ((r + 1 : ℕ) : ℝ) ^ 4 :=
          sum_inv_integerMomentumNormSq_sq_shell_le d (r + 1) hr1
      _ = 2 * (d : ℝ) * 3 ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (d - 5) := by
          rw [mul_div_assoc, hpow_eq]
      _ ≤ 2 * (d : ℝ) * 3 ^ (d - 1) * (M : ℝ) ^ (d - 5) := by gcongr
  calc ∑ r ∈ Finset.range M, ∑ m ∈ boxSV_vbF d (r + 1), ((integerMomentumNormSq m)⁻¹) ^ 2
      ≤ ∑ _r ∈ Finset.range M, 2 * (d : ℝ) * 3 ^ (d - 1) * (M : ℝ) ^ (d - 5) :=
        Finset.sum_le_sum hterm
    _ = (M : ℝ) * (2 * (d : ℝ) * 3 ^ (d - 1) * (M : ℝ) ^ (d - 5)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 2 * (d : ℝ) * 3 ^ (d - 1) * (M : ℝ) ^ (d - 4) := by
        have hexp : (M : ℝ) * (M : ℝ) ^ (d - 5) = (M : ℝ) ^ (d - 4) := by
          rw [← pow_succ']
          congr 1; omega
        linear_combination (2 * (d : ℝ) * 3 ^ (d - 1)) * hexp

/-- Explicit `d ≥ 5` bubble constant `d · 3^(d - 1) / (128 · 2^(d - 4))`. -/
noncomputable def bubbleConstant (d : ℕ) : ℝ :=
  (d : ℝ) * 3 ^ (d - 1) / (128 * 2 ^ (d - 4))

lemma bubbleConstant_nonneg (d : ℕ) : 0 ≤ bubbleConstant d := by
  unfold bubbleConstant; positivity

/-- **Uniform-in-volume `d ≥ 5` discrete torus bubble constant:**
for every `5 ≤ d` and every dyadic torus scale `k : ℕ`,
`|T_k|⁻¹ ∑_{χ ≠ 0} (δ(χ))⁻² ≤ bubbleConstant d = d · 3^(d - 1) / (128 · 2^(d - 4))`. -/
theorem isingTorus_invDispersion_sq_avg_le_dim_ge_five {d k : ℕ} (hd : 5 ≤ d) :
    (1 / (Fintype.card (IsingDyadicTorus d k) : ℝ)) *
        ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
          ((isingTorusCharacterDispersion chi)⁻¹) ^ 2 ≤
      bubbleConstant d := by
  have hcard : (Fintype.card (IsingDyadicTorus d k) : ℝ) = (isingDyadicSide k : ℝ) ^ d := by
    rw [isingDyadicTorus_card, Nat.cast_pow]
  have hside : (isingDyadicSide k : ℝ) = 2 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
    simp only [isingDyadicSide]
    push_cast
    ring
  have hMpos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  have hbox := isingTorus_invDispersion_sq_sum_le_integerBox (d := d) (k := k)
  have hpow := sum_inv_integerMomentumNormSq_sq_box_le_power d (2 ^ (k + 1)) hd
  have hstep :
      (1 / (Fintype.card (IsingDyadicTorus d k) : ℝ)) *
          ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
            ((isingTorusCharacterDispersion chi)⁻¹) ^ 2 ≤
        (1 / (isingDyadicSide k : ℝ) ^ d) *
          (((isingDyadicSide k : ℝ) ^ 4 / 256) *
            (2 * (d : ℝ) * 3 ^ (d - 1) * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (d - 4))) := by
    rw [hcard]
    have hnonneg1 : (0 : ℝ) ≤ 1 / (isingDyadicSide k : ℝ) ^ d := by positivity
    have hnonneg2 : (0 : ℝ) ≤ (isingDyadicSide k : ℝ) ^ 4 / 256 := by positivity
    exact mul_le_mul_of_nonneg_left
      (hbox.trans (mul_le_mul_of_nonneg_left hpow hnonneg2)) hnonneg1
  refine hstep.trans_eq ?_
  unfold bubbleConstant
  have hside_pow : (isingDyadicSide k : ℝ) ^ d =
      (isingDyadicSide k : ℝ) ^ 4 * (isingDyadicSide k : ℝ) ^ (d - 4) := by
    rw [← pow_add]; congr 1; omega
  have hside_ne : (isingDyadicSide k : ℝ) ≠ 0 := by exact_mod_cast (isingDyadicSide_pos k).ne'
  rw [hside_pow, hside, mul_pow]
  have h2ne : (2 : ℝ) ^ (d - 4) ≠ 0 := by positivity
  have hMne : ((2 ^ (k + 1) : ℕ) : ℝ) ^ (d - 4) ≠ 0 := by positivity
  have h4ne : (2 * ((2 ^ (k + 1) : ℕ) : ℝ)) ^ 4 ≠ 0 := by positivity
  field_simp [h2ne, hMne, h4ne]
  ring

/-- The physical free-boundary two-point correlation on `ℤ^d` with diagonal `⟨σ_0²⟩ = 1`:
`freePhysTwoPoint d beta x = 1` if `x = origin d`, and `freeTwoPoint d beta (origin d) x`
otherwise. -/
noncomputable def freePhysTwoPoint (d : ℕ) (beta : ℝ) (x : Site d) : ℝ :=
  if x = Percolation.origin d then 1 else freeTwoPoint d beta (Percolation.origin d) x

/-- Finite-box physical two-point correlation matching `freePhysTwoPoint` in the `n → ∞` limit. -/
noncomputable def freeBoxPhysTwoPoint (d n : ℕ) (beta : ℝ) (x : Site d) : ℝ :=
  if x = Percolation.origin d then 1 else freeBoxTwoPoint d n beta (Percolation.origin d) x

private noncomputable def boxFinsetEquiv' (d n : ℕ) :
    sctBox d n ≃ {x // x ∈ Ising.boxFinset d n} where
  toFun x := ⟨x.1, Ising.mem_boxFinset.mpr x.2⟩
  invFun x := ⟨x.1, Ising.mem_boxFinset.mp x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma freeBoxTwoPoint_eq_freeCorr' {d : ℕ}
    (beta : ℝ) (n : ℕ) (x y : Site d)
    (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    freeBoxTwoPoint d n beta x y =
      freeCorr d beta (Ising.boxFinset d n)
        ⟨x, Ising.mem_boxFinset.mpr hx⟩
        ⟨y, Ising.mem_boxFinset.mpr hy⟩ := by
  let a : sctBox d n := ⟨x, hx⟩
  let b : sctBox d n := ⟨y, hy⟩
  let _ : Fintype {z // z ∈ Ising.boxFinset d n} :=
    Finset.Subtype.fintype (Ising.boxFinset d n)
  have hsub : (↑({x, y} : Finset (Site d)) : Set (Site d)) ⊆ box d n := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [freeBoxTwoPoint, integral_freeMeasure_spinProd d n beta 0 ({x, y} : Finset (Site d)) hsub]
  have hsupp : boxSpinSupport d n ({x, y} : Finset (Site d)) = ({a, b} : Finset (sctBox d n)) := by
    ext z
    simp only [boxSpinSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hz | hz)
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr (Subtype.ext hz)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hrel := Ising.isingExpectation_spinProd_relabel
    (sctBoxGraph d n) (graphS d (Ising.boxFinset d n))
    (boxFinsetEquiv' d n) (fun _ _ => Iff.rfl) beta 0 ({a, b} : Finset (sctBox d n))
  have hmap : ({a, b} : Finset (sctBox d n)).map (boxFinsetEquiv' d n).toEmbedding =
      ({⟨x, Ising.mem_boxFinset.mpr hx⟩,
        ⟨y, Ising.mem_boxFinset.mpr hy⟩} : Finset {z // z ∈ Ising.boxFinset d n}) := by
    ext z
    simp [a, b, boxFinsetEquiv']
  rw [hsupp, hrel, hmap, freeCorr, ite_eq_right]
  intro h
  exact hxy (congrArg Subtype.val h)

private lemma freeBoxPhysTwoPoint_nonneg_and_le_torus {d n k : ℕ} {beta : ℝ}
    (hbeta : 0 ≤ beta) (hside : 2 * (n + 1) < isingDyadicSide k)
    {x : Site d} (hx : x ∈ box d n) :
    0 ≤ freeBoxPhysTwoPoint d n beta x ∧
    freeBoxPhysTwoPoint d n beta x ≤
      isingTorusTwoPoint (d := d) (k := k) beta 0 (isingSiteToDyadicTorus k x) := by
  by_cases hx0 : x = Percolation.origin d
  · subst hx0
    rw [freeBoxPhysTwoPoint, ite_eq_left rfl, isingSiteToDyadicTorus_origin,
      isingTorusTwoPoint_zero_zero]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [freeBoxPhysTwoPoint, ite_eq_right hx0]
    have hzero : Percolation.origin d ∈ box d n := origin_mem_box' n
    rw [freeBoxTwoPoint_eq_freeCorr' beta n (Percolation.origin d) x hzero hx (Ne.symm hx0)]
    refine ⟨freeCorr_nonneg d hbeta (Ising.boxFinset d n) _ _, ?_⟩
    have htor := freeCorr_le_isingTorusTwoPoint
      (S := Ising.boxFinset d n) (R := n) (k := k)
      (fun _ hz => Ising.mem_boxFinset.mp hz) hside beta hbeta
      ⟨Percolation.origin d, Ising.mem_boxFinset.mpr hzero⟩
      ⟨x, Ising.mem_boxFinset.mpr hx⟩
    simpa [isingSiteToDyadicTorus_origin] using htor

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {g : ι → ℝ} (h : ∀ x ∈ s, Tendsto (f x) atTop (nhds (g x))) :
    Tendsto (fun n => ∑ x ∈ s, f x n) atTop (nhds (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : ∀ n, ∑ x ∈ insert a s, f x n = f a n + ∑ x ∈ s, f x n :=
        fun n => Finset.sum_insert ha
      simp_rw [h1, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Subcritical `d ≥ 5` bubble bound on any finite set `B : Finset (Site d)` for the infinite-volume
free-boundary Ising state at `0 < beta < IsingFK.betaC (magnetization d)`. -/
theorem subcritical_ising_bubble_finset_le_dim_ge_five {d : ℕ} (hd : 5 ≤ d)
    {beta : ℝ} (hbeta : 0 < beta)
    (hlt : beta < IsingFK.betaC (StatMech.Ising.magnetization d))
    (B : Finset (Site d)) :
    ∑ x ∈ B, (freePhysTwoPoint d beta x) ^ 2 ≤ bubbleConstant d / beta ^ 2 := by
  classical
  obtain ⟨R, hBR⟩ := Lattice.finite_subset_box (↑B : Set (Site d)) B.finite_toSet
  obtain ⟨C, _, hsusc⟩ := isingTorus_susceptibility_eventually_bounded_subcritical
    (d := d) (by omega : 2 ≤ d) beta hbeta.le hlt
  have hsideNat : Tendsto isingDyadicSide atTop atTop := by
    unfold isingDyadicSide
    rw [Filter.tendsto_add_atTop_iff_nat]
    exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  have hcardTendsto : Tendsto (fun k => (Fintype.card (IsingDyadicTorus d k) : ℝ))
      atTop atTop := by
    have h1 : ∀ k, (isingDyadicSide k : ℝ) ≤ (Fintype.card (IsingDyadicTorus d k) : ℝ) := by
      intro k
      rw [isingDyadicTorus_card, Nat.cast_pow]
      have hge1 : (1 : ℝ) ≤ isingDyadicSide k := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (isingDyadicSide_pos k).ne')
      simpa only [pow_one] using pow_le_pow_right₀ hge1 (by omega : 1 ≤ d)
    exact tendsto_atTop_mono h1 (tendsto_natCast_atTop_atTop.comp hsideNat)
  have hbox_le : ∀ n ≥ R,
      ∑ x ∈ B, (freeBoxPhysTwoPoint d n beta x) ^ 2 ≤ bubbleConstant d / beta ^ 2 := by
    intro n hnR
    have hBn : (↑B : Set (Site d)) ⊆ box d n := hBR.trans (box_mono d hnR)
    have hzeroMode : Tendsto
        (fun k : ℕ => C ^ 2 / (Fintype.card (IsingDyadicTorus d k) : ℝ) +
          bubbleConstant d / beta ^ 2)
        atTop (nhds (0 + bubbleConstant d / beta ^ 2)) :=
      (tendsto_const_nhds.div_atTop hcardTendsto).add tendsto_const_nhds
    rw [zero_add] at hzeroMode
    refine ge_of_tendsto hzeroMode ?_
    filter_upwards [hsusc, hsideNat.eventually_gt_atTop (2 * (n + 1))] with k hkSusc hkSide
    have hinj : Set.InjOn (isingSiteToDyadicTorus k) (↑B : Set (Site d)) :=
      isingSiteToDyadicTorus_injectiveOn_finset B hBn (by omega)
    have hsumB_le_torus :
        ∑ x ∈ B, (freeBoxPhysTwoPoint d n beta x) ^ 2 ≤
          ∑ z : IsingDyadicTorus d k,
            (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 := by
      have hsum_img :
          ∑ z ∈ B.image (isingSiteToDyadicTorus k),
              (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 =
            ∑ x ∈ B, (isingTorusTwoPoint (d := d) (k := k) beta 0
              (isingSiteToDyadicTorus k x)) ^ 2 :=
        Finset.sum_image (f := fun z => (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2)
          (fun a ha b hb h => hinj ha hb h)
      calc ∑ x ∈ B, (freeBoxPhysTwoPoint d n beta x) ^ 2
          ≤ ∑ x ∈ B, (isingTorusTwoPoint (d := d) (k := k) beta 0
              (isingSiteToDyadicTorus k x)) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hpt := freeBoxPhysTwoPoint_nonneg_and_le_torus hbeta.le hkSide (hBn hx)
            exact pow_le_pow_left₀ hpt.1 hpt.2 2
        _ = ∑ z ∈ B.image (isingSiteToDyadicTorus k),
              (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 := hsum_img.symm
        _ ≤ ∑ z : IsingDyadicTorus d k,
              (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)
    have hbub := isingTorus_bubble_le (d := d) (k := k) hbeta
    have havg := isingTorus_invDispersion_sq_avg_le_dim_ge_five (d := d) (k := k) hd
    have hsusc_nn : 0 ≤ ∑ z : IsingDyadicTorus d k,
        isingTorusTwoPoint (d := d) (k := k) beta 0 z :=
      Finset.sum_nonneg fun z _ => isingTorusTwoPoint_nonneg hbeta.le 0 z
    have hsq_susc : (∑ z : IsingDyadicTorus d k,
        isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ hsusc_nn hkSusc 2
    have hterm1 : (∑ z : IsingDyadicTorus d k,
        isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 /
          (Fintype.card (IsingDyadicTorus d k) : ℝ) ≤
        C ^ 2 / (Fintype.card (IsingDyadicTorus d k) : ℝ) :=
      div_le_div_of_nonneg_right hsq_susc (Nat.cast_nonneg _)
    have hterm2 : (1 / beta ^ 2) *
          ((1 / (Fintype.card (IsingDyadicTorus d k) : ℝ)) *
            ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus d k) ℂ),
              ((isingTorusCharacterDispersion chi)⁻¹) ^ 2) ≤
        bubbleConstant d / beta ^ 2 := by
      calc (1 / beta ^ 2) * _ ≤ (1 / beta ^ 2) * bubbleConstant d :=
            mul_le_mul_of_nonneg_left havg (by positivity)
        _ = bubbleConstant d / beta ^ 2 := by ring
    linarith
  have hlim_sum : Tendsto (fun n => ∑ x ∈ B, (freeBoxPhysTwoPoint d n beta x) ^ 2)
      atTop (nhds (∑ x ∈ B, (freePhysTwoPoint d beta x) ^ 2)) := by
    refine tendsto_finset_sum' B fun x _ => ?_
    by_cases hx0 : x = Percolation.origin d
    · subst hx0
      simp only [freeBoxPhysTwoPoint, freePhysTwoPoint, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [freeBoxPhysTwoPoint, freePhysTwoPoint, ite_eq_right hx0]
      have h1 : Tendsto (fun n => freeBoxTwoPoint d n beta (Percolation.origin d) x)
          atTop (nhds (freeTwoPoint d beta (Percolation.origin d) x)) := by
        simpa [freeBoxTwoPoint, freeTwoPoint] using
          integral_freeMeasure_spinProd_tendsto_freeState d beta hbeta.le
            ({Percolation.origin d, x} : Finset (Site d))
      exact h1.pow 2
  exact le_of_tendsto hlim_sum (eventually_ge_atTop R |>.mono hbox_le)

/-- **Unconditional `d ≥ 5` critical `ℤ^d` Ising bubble finiteness (finite-subset form):**
for every dimension `d ≥ 5` and every finite set `B : Finset (Site d)`, the critical free-boundary
Ising bubble sum satisfies the explicit universal bound
`∑ x ∈ B, (freePhysTwoPoint d (Ising.betaC d) x)² ≤ (d · 3^(d - 1) / (128 · 2^(d - 4))) / β_c(d)²`.
-/
theorem critical_ising_bubble_finset_le_dim_ge_five {d : ℕ} (hd : 5 ≤ d)
    (B : Finset (Site d)) :
    ∑ x ∈ B, (freePhysTwoPoint d (Ising.betaC d) x) ^ 2 ≤
      bubbleConstant d / (Ising.betaC d) ^ 2 := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d)]
  let betaC := IsingFK.betaC (StatMech.Ising.magnetization d)
  have hbetaC : 0 < betaC := by
    dsimp [betaC]
    rw [isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ d)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ d)
  let b : ℕ → ℝ := fun n => betaC - 1 / (n + 1 : ℝ)
  have hb : Tendsto b atTop (nhds betaC) := by
    simpa [b] using (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (nhds 0)))
  have hlim_lhs : Tendsto (fun n => ∑ x ∈ B, (freePhysTwoPoint d (b n) x) ^ 2)
      atTop (nhds (∑ x ∈ B, (freePhysTwoPoint d betaC x) ^ 2)) := by
    refine tendsto_finset_sum' B fun x _ => ?_
    by_cases hx0 : x = Percolation.origin d
    · subst hx0
      simp only [freePhysTwoPoint, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [freePhysTwoPoint, ite_eq_right hx0]
      exact (freeTwoPoint_tendsto_fromBelow (d := d) betaC hbetaC (Percolation.origin d) x).pow 2
  have hlim_rhs : Tendsto (fun n => bubbleConstant d / (b n) ^ 2)
      atTop (nhds (bubbleConstant d / betaC ^ 2)) :=
    tendsto_const_nhds.div (hb.pow 2) (pow_ne_zero 2 hbetaC.ne')
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [(tendsto_order.mp hb).1 0 hbetaC] with n hbn
  have hlt : b n < betaC := by
    dsimp [b]
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  exact subcritical_ising_bubble_finset_le_dim_ge_five hd hbn hlt B

/-- **Unconditional `d ≥ 5` critical `ℤ^d` Ising bubble summability:**
for every dimension `d ≥ 5`, the critical Ising bubble diagram converges unconditionally:
`Summable (fun x : Site d => (freePhysTwoPoint d (Ising.betaC d) x) ^ 2)`
with `∑' x : Site d, (freePhysTwoPoint d (Ising.betaC d) x)² ≤ bubbleConstant d / β_c(d)²`. -/
theorem critical_ising_bubble_summable_dim_ge_five {d : ℕ} (hd : 5 ≤ d) :
    Summable (fun x : Site d => (freePhysTwoPoint d (Ising.betaC d) x) ^ 2) ∧
    ∑' x : Site d, (freePhysTwoPoint d (Ising.betaC d) x) ^ 2 ≤
      bubbleConstant d / (Ising.betaC d) ^ 2 := by
  have hsumm : Summable (fun x : Site d => (freePhysTwoPoint d (Ising.betaC d) x) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _)
      (fun B => critical_ising_bubble_finset_le_dim_ge_five hd B)
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le (fun B => critical_ising_bubble_finset_le_dim_ge_five hd B)⟩

end BubbleDimGeFive

/-! ## C. Unconditional `d = 4` Logarithmic Bubble Bounds -/

section BubbleDimFour

/-- Elementary harmonic-sum logarithmic bound: for all `1 ≤ M`,
`∑ r ∈ Finset.range M, ((r + 1 : ℝ))⁻¹ ≤ 1 + Real.log M`. -/
lemma harmonic_sum_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ r ∈ Finset.range M, ((r + 1 : ℝ))⁻¹ ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have ihm := ih hm1
        rw [Finset.sum_range_succ]
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have hstep : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
          have hexp := Real.add_one_le_exp (-((m : ℝ) + 1)⁻¹)
          have hfrac : (m : ℝ) / ((m : ℝ) + 1) = -((m : ℝ) + 1)⁻¹ + 1 := by
            field_simp [hm1pos.ne']; ring
          rw [← hfrac] at hexp
          have hlog := Real.log_le_log (div_pos hmpos hm1pos) hexp
          rw [Real.log_div hmpos.ne' hm1pos.ne', Real.log_exp] at hlog
          linarith
        have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith

/-- Discrete 4D momentum-box bubble logarithmic bound: for `1 ≤ M`,
`∑_{m ∈ box(M) \ {0}} ‖m‖⁻⁴ ≤ 216 · (1 + log M)`. -/
theorem sum_inv_integerMomentumNormSq_sq_box_le_log_four_dim {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ integerMomentumBoxWithoutZero 4 M, ((integerMomentumNormSq m)⁻¹) ^ 2 ≤
      216 * (1 + Real.log M) := by
  rw [sum_inv_integerMomentumNormSq_sq_box_eq_sum_shells]
  have hshell : ∀ r ∈ Finset.range M,
      ∑ m ∈ boxSV_vbF 4 (r + 1), ((integerMomentumNormSq m)⁻¹) ^ 2 ≤
        216 * (((r : ℝ) + 1))⁻¹ := by
    intro r _
    have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hrPos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h1 := sum_inv_integerMomentumNormSq_sq_shell_le 4 (r + 1) hr1
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1
    refine h1.trans_eq ?_
    have hne : (r : ℝ) + 1 ≠ 0 := hrPos.ne'
    field_simp [hne]
    ring
  calc ∑ r ∈ Finset.range M, ∑ m ∈ boxSV_vbF 4 (r + 1), ((integerMomentumNormSq m)⁻¹) ^ 2
      ≤ ∑ r ∈ Finset.range M, 216 * (((r : ℝ) + 1))⁻¹ := Finset.sum_le_sum hshell
    _ = 216 * ∑ r ∈ Finset.range M, (((r : ℝ) + 1))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 216 * (1 + Real.log M) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hM) (by norm_num)

/-- **Unconditional 4D dyadic torus Ising logarithmic bubble bound:**
for every `0 < beta` and every dyadic scale `k : ℕ`, the 4D torus bubble satisfies
`∑ z : T_k, G_k(0, z)² ≤ χ_{T_k}(β)² / |T_k| + (27 / 32) / β² · (1 + log (2^(k + 1)))`. -/
theorem isingTorus_bubble_log_bound_dim_four {k : ℕ} {beta : ℝ} (hbeta : 0 < beta) :
    ∑ z : IsingDyadicTorus 4 k, (isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 ≤
      (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 /
        (Fintype.card (IsingDyadicTorus 4 k) : ℝ) +
      (27 / 32) / beta ^ 2 * (1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) := by
  have hbub := isingTorus_bubble_le (d := 4) (k := k) hbeta
  have hbox := isingTorus_invDispersion_sq_sum_le_integerBox (d := 4) (k := k)
  have hM1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hlog := sum_inv_integerMomentumNormSq_sq_box_le_log_four_dim hM1
  have hcard : (Fintype.card (IsingDyadicTorus 4 k) : ℝ) = (isingDyadicSide k : ℝ) ^ 4 := by
    rw [isingDyadicTorus_card, Nat.cast_pow]
  have hside_ne : (isingDyadicSide k : ℝ) ≠ 0 := by exact_mod_cast (isingDyadicSide_pos k).ne'
  have havg : (1 / (Fintype.card (IsingDyadicTorus 4 k) : ℝ)) *
        ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus 4 k) ℂ),
          ((isingTorusCharacterDispersion chi)⁻¹) ^ 2 ≤
      (27 / 32) * (1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) := by
    rw [hcard]
    have h1 := mul_le_mul_of_nonneg_left
      (hbox.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
      (by positivity : (0 : ℝ) ≤ 1 / (isingDyadicSide k : ℝ) ^ 4)
    refine h1.trans_eq ?_
    field_simp [hside_ne]
    ring
  have hterm : (1 / beta ^ 2) *
        ((1 / (Fintype.card (IsingDyadicTorus 4 k) : ℝ)) *
          ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus 4 k) ℂ),
            ((isingTorusCharacterDispersion chi)⁻¹) ^ 2) ≤
      (27 / 32) / beta ^ 2 * (1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) := by
    calc (1 / beta ^ 2) * _ ≤ (1 / beta ^ 2) *
          ((27 / 32) * (1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = (27 / 32) / beta ^ 2 * (1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) := by ring
  linarith

end BubbleDimFour

/-! ## D. Macroscopic 4th-Cumulant Vanishing (`d ≥ 5`, Subcritical Torus, & 4D Dichotomy) -/

section MacroscopicTriviality

/-- Second moment of a block spin `S_f = ∑ x, f x * σ_x` equals `∑ x y, f x f y ⟨σ_x σ_y⟩`. -/
lemma expectationObsJ_sq_eq_sum_twoPt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (J : Sym2 V → ℝ) (f : V → ℝ) :
    expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2) =
      ∑ x : V, ∑ y : V, f x * f y * twoPt G β J x y := by
  unfold expectationObsJ twoPt expectationJ
  have hpow2 : ∀ s : ConfigSpace V,
      (∑ x : V, f x * spin s x) ^ 2 =
        ∑ x : V, ∑ y : V, f x * f y * spinProd (pairSrc x y) s := by
    intro s
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [spinProd_pairSrc]; ring
  simp_rw [hpow2]
  calc (∑ s : ConfigSpace V,
          (∑ x : V, ∑ y : V, f x * f y * spinProd (pairSrc x y) s) * boltzmannJ G β J s) /
          partitionJ G β J
      = (∑ x : V, ∑ y : V, f x * f y *
          ∑ s : ConfigSpace V, spinProd (pairSrc x y) s * boltzmannJ G β J s) /
          partitionJ G β J := by
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ x : V, ∑ y : V, f x * f y *
          ((∑ s : ConfigSpace V, spinProd (pairSrc x y) s * boltzmannJ G β J s) /
            partitionJ G β J) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_div_assoc]

/-- **Unconditional finite-torus total-spin 4th-cumulant bound:**
on `IsingDyadicTorus d k` with unit couplings and `0 ≤ beta`, letting `M(s) = ∑ x, σ_x` and
`χ_k = ∑ z, isingTorusTwoPoint beta 0 z`:
`0 ≤ (3 ⟨M²⟩² - ⟨M⁴⟩) / ⟨M²⟩² ≤ 2 · χ_k² / |T_k|`. -/
theorem isingTorus_totalSpin_fourth_cumulant_le {d k : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) :
    let G := isingTorusGraph d k
    let J := unitEdgeCoupling G
    let m2 := expectationObsJ G beta J (fun s => (∑ x : IsingDyadicTorus d k, spin s x) ^ 2)
    let m4 := expectationObsJ G beta J (fun s => (∑ x : IsingDyadicTorus d k, spin s x) ^ 4)
    let chi := ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) beta 0 z
    0 ≤ (3 * m2 ^ 2 - m4) / m2 ^ 2 ∧
    (3 * m2 ^ 2 - m4) / m2 ^ 2 ≤ 2 * chi ^ 2 / (Fintype.card (IsingDyadicTorus d k) : ℝ) := by
  intro G J m2 m4 chi
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have hrow : ∀ u : IsingDyadicTorus d k,
      ∑ x : IsingDyadicTorus d k, twoPt G beta J x u = chi := by
    intro u
    have hpt : ∀ x : IsingDyadicTorus d k,
        twoPt G beta J x u = isingTorusTwoPoint (d := d) (k := k) beta 0 (u - x) := by
      intro x
      rw [twoPt_eq_twoPointJ, ← isingTorusTwoPoint_eq_twoPointJ_unitEdge,
        isingTorusTwoPoint_eq_origin_displacement]
    simp_rw [hpt]
    exact (Equiv.subLeft u).sum_comp
      (fun z => isingTorusTwoPoint (d := d) (k := k) beta 0 z)
  have hm2_eq : m2 = (Fintype.card (IsingDyadicTorus d k) : ℝ) * chi := by
    have h1 := expectationObsJ_sq_eq_sum_twoPt G beta J (fun _ => (1 : ℝ))
    have h1' : m2 = ∑ x : IsingDyadicTorus d k, ∑ y : IsingDyadicTorus d k, twoPt G beta J x y := by
      simpa [m2] using h1
    rw [h1', Finset.sum_comm]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hchi_ge1 : (1 : ℝ) ≤ chi := by
    calc (1 : ℝ) = isingTorusTwoPoint (d := d) (k := k) beta 0 0 :=
          (isingTorusTwoPoint_zero_zero beta).symm
      _ ≤ chi := Finset.single_le_sum (fun z _ => isingTorusTwoPoint_nonneg hbeta 0 z)
          (Finset.mem_univ 0)
  have hcard_pos : (0 : ℝ) < Fintype.card (IsingDyadicTorus d k) := by positivity
  have hblk := block_spin_fourth_cumulant_le_treeGraph G hbeta hJ (f := fun _ => (1 : ℝ))
    (fun _ => zero_le_one)
  simp only [one_mul] at hblk
  refine ⟨div_nonneg hblk.1 (sq_nonneg _), ?_⟩
  have htree : 2 * ∑ u : IsingDyadicTorus d k,
        (∑ x : IsingDyadicTorus d k, twoPt G beta J x u) ^ 4 =
      2 * (Fintype.card (IsingDyadicTorus d k) : ℝ) * chi ^ 4 := by
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [htree] at hblk
  calc (3 * m2 ^ 2 - m4) / m2 ^ 2
      ≤ (2 * (Fintype.card (IsingDyadicTorus d k) : ℝ) * chi ^ 4) / m2 ^ 2 :=
        div_le_div_of_nonneg_right hblk.2 (sq_nonneg _)
    _ = 2 * chi ^ 2 / (Fintype.card (IsingDyadicTorus d k) : ℝ) := by
        rw [hm2_eq]
        have hchi_ne : chi ≠ 0 := by linarith
        field_simp [hcard_pos.ne', hchi_ne]

/-- **Unconditional subcritical total-spin 4th-cumulant vanishing on dyadic tori (`d ≥ 2`):**
for every dimension `d ≥ 2` and every subcritical `0 ≤ beta < Ising.betaC d`, the normalized
4th cumulant `(3 ⟨M_k²⟩² - ⟨M_k⁴⟩) / ⟨M_k²⟩²` of the total spin on `IsingDyadicTorus d k`
converges to `0` as `k → ∞`. -/
theorem isingTorus_totalSpin_fourth_cumulant_tendsto_zero_subcritical
    {d : ℕ} (hd : 2 ≤ d) {beta : ℝ} (hbeta : 0 ≤ beta) (hlt : beta < Ising.betaC d) :
    Tendsto
      (fun k : ℕ =>
        let G := isingTorusGraph d k
        let J := unitEdgeCoupling G
        let m2 := expectationObsJ G beta J (fun s => (∑ x : IsingDyadicTorus d k, spin s x) ^ 2)
        let m4 := expectationObsJ G beta J (fun s => (∑ x : IsingDyadicTorus d k, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd] at hlt
  obtain ⟨C, _, hsusc⟩ :=
    isingTorus_susceptibility_eventually_bounded_subcritical hd beta hbeta hlt
  have hsideNat : Tendsto isingDyadicSide atTop atTop := by
    unfold isingDyadicSide
    rw [Filter.tendsto_add_atTop_iff_nat]
    exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  have hcardTendsto : Tendsto (fun k => (Fintype.card (IsingDyadicTorus d k) : ℝ))
      atTop atTop := by
    have h1 : ∀ k, (isingDyadicSide k : ℝ) ≤ (Fintype.card (IsingDyadicTorus d k) : ℝ) := by
      intro k
      rw [isingDyadicTorus_card, Nat.cast_pow]
      have hge1 : (1 : ℝ) ≤ isingDyadicSide k := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (isingDyadicSide_pos k).ne')
      simpa only [pow_one] using pow_le_pow_right₀ hge1 (by omega : 1 ≤ d)
    exact tendsto_atTop_mono h1 (tendsto_natCast_atTop_atTop.comp hsideNat)
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop hcardTendsto :
      Tendsto (fun k => (2 * C ^ 2) / (Fintype.card (IsingDyadicTorus d k) : ℝ))
        atTop (nhds 0))
  · exact Filter.Eventually.of_forall fun k =>
      (isingTorus_totalSpin_fourth_cumulant_le (d := d) (k := k) hbeta).1
  · filter_upwards [hsusc] with k hk
    have hle := (isingTorus_totalSpin_fourth_cumulant_le (d := d) (k := k) hbeta).2
    have hchi_nn : 0 ≤ ∑ z : IsingDyadicTorus d k,
        isingTorusTwoPoint (d := d) (k := k) beta 0 z :=
      Finset.sum_nonneg fun z _ => isingTorusTwoPoint_nonneg hbeta 0 z
    have hsq : (∑ z : IsingDyadicTorus d k,
        isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ hchi_nn hk 2
    exact hle.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Nat.cast_nonneg _))

/-- **Aizenman (1982) `d ≥ 5` macroscopic block-spin 4th-cumulant vanishing (`O(L^{-(d-4)}) → 0`):**
for any sequence of finite ferromagnetic Ising models `(V_L, G_L, β_L, J_L)` with nonnegative block
weights `f_L : V_L → ℝ` obeying the `d`-dimensional scaling bounds
`∑ u, (∑ x, f_L x * ⟨σ_x σ_u⟩)⁴ ≤ C₁ · L^(d + 8)` and `c₂ · L^(d + 2) ≤ ⟨S_L²⟩` (`c₂ > 0`),
whenever `5 ≤ d`, the normalized 4th cumulant vanishes at rate `O(L^{-(d - 4)})`:
`0 ≤ (3 ⟨S_L²⟩² - ⟨S_L⁴⟩) / ⟨S_L²⟩² ≤ (2 C₁ / c₂²) / L^(d - 4) → 0`. -/
theorem aizenman_dim_ge_five_block_cumulant_tendsto_zero {d : ℕ} (hd : 5 ≤ d)
    (V : ℕ → Type*) [∀ L, Fintype (V L)] [∀ L, DecidableEq (V L)]
    (G : ∀ L, SimpleGraph (V L)) [∀ L, DecidableRel (G L).Adj]
    (β : ℕ → ℝ) (hβ : ∀ L, 0 ≤ β L)
    (J : ∀ L, Sym2 (V L) → ℝ) (hJ : ∀ L, ∀ e ∈ (G L).edgeFinset, 0 ≤ J L e)
    (f : ∀ L, V L → ℝ) (hf : ∀ L x, 0 ≤ f L x)
    {C₁ c₂ : ℝ} (hC₁ : 0 ≤ C₁) (hc₂ : 0 < c₂)
    (htree : ∀ (L : ℕ), 1 ≤ L →
      ∑ u : V L, (∑ x : V L, f L x * twoPt (G L) (β L) (J L) x u) ^ 4 ≤
        C₁ * (L : ℝ) ^ (d + 8))
    (hvar : ∀ (L : ℕ), 1 ≤ L →
      c₂ * (L : ℝ) ^ (d + 2) ≤
        expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)) :
    (∀ (L : ℕ), 1 ≤ L →
      let m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
      let m4 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 4)
      0 ≤ (3 * m2 ^ 2 - m4) / m2 ^ 2 ∧
      (3 * m2 ^ 2 - m4) / m2 ^ 2 ≤ (2 * C₁ / c₂ ^ 2) / (L : ℝ) ^ (d - 4)) ∧
    Tendsto
      (fun L : ℕ =>
        let m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
        let m4 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
  have hpt : ∀ (L : ℕ), 1 ≤ L →
      let m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
      let m4 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 4)
      0 ≤ (3 * m2 ^ 2 - m4) / m2 ^ 2 ∧
      (3 * m2 ^ 2 - m4) / m2 ^ 2 ≤ (2 * C₁ / c₂ ^ 2) / (L : ℝ) ^ (d - 4) := by
    intro L hL
    dsimp only
    set m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
    set m4 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 4)
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_lt_of_lt hL)
    have hblk := block_spin_fourth_cumulant_le_treeGraph (G L) (hβ L) (hJ L) (hf L)
    refine ⟨div_nonneg hblk.1 (sq_nonneg _), ?_⟩
    have hm2_ge : c₂ * (L : ℝ) ^ (d + 2) ≤ m2 := hvar L hL
    have hm2_low_pos : 0 < c₂ * (L : ℝ) ^ (d + 2) := by positivity
    have hsq_ge : (c₂ * (L : ℝ) ^ (d + 2)) ^ 2 ≤ m2 ^ 2 :=
      pow_le_pow_left₀ hm2_low_pos.le hm2_ge 2
    have hnum_le : 3 * m2 ^ 2 - m4 ≤ 2 * (C₁ * (L : ℝ) ^ (d + 8)) :=
      hblk.2.trans (mul_le_mul_of_nonneg_left (htree L hL) (by norm_num))
    calc (3 * m2 ^ 2 - m4) / m2 ^ 2
        ≤ (2 * (C₁ * (L : ℝ) ^ (d + 8))) / (c₂ * (L : ℝ) ^ (d + 2)) ^ 2 := by
          exact div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hm2_low_pos) hsq_ge
      _ = (2 * C₁ / c₂ ^ 2) / (L : ℝ) ^ (d - 4) := by
          have hpow_eq : (L : ℝ) ^ (d + 8) * (L : ℝ) ^ (d - 4) =
              ((L : ℝ) ^ (d + 2)) ^ 2 := by
            rw [← pow_add, ← pow_mul]
            congr 1; omega
          have hc2ne : c₂ ≠ 0 := hc₂.ne'
          have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
          rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hc2ne (pow_ne_zero _ hLne)))
            (pow_ne_zero _ hLne)]
          calc 2 * (C₁ * (L : ℝ) ^ (d + 8)) * (L : ℝ) ^ (d - 4)
              = 2 * C₁ * ((L : ℝ) ^ (d + 8) * (L : ℝ) ^ (d - 4)) := by ring
            _ = 2 * C₁ * ((L : ℝ) ^ (d + 2)) ^ 2 := by rw [hpow_eq]
            _ = 2 * C₁ / c₂ ^ 2 * (c₂ * (L : ℝ) ^ (d + 2)) ^ 2 := by
                field_simp [hc2ne]
  refine ⟨hpt, ?_⟩
  have hpow_atTop : Tendsto (fun L : ℕ => (L : ℝ) ^ (d - 4)) atTop atTop :=
    (tendsto_pow_atTop (by omega : d - 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop hpow_atTop :
      Tendsto (fun L : ℕ => (2 * C₁ / c₂ ^ 2) / (L : ℝ) ^ (d - 4)) atTop (nhds 0))
  · filter_upwards [eventually_ge_atTop 1] with L hL
    exact (hpt L hL).1
  · filter_upwards [eventually_ge_atTop 1] with L hL
    exact (hpt L hL).2

/-- **Aizenman–Duminil-Copin (2021) 4D marginal triviality dichotomy:**
for any sequence of finite ferromagnetic Ising models `(V_L, G_L, β_L, J_L)` with nonnegative block
weights `f_L` and positive block variance `m2_L > 0`, let
`R_L := (∑ u, (∑ x, f_L x * ⟨σ_x σ_u⟩)⁴) / m2_L²` be the tree-graph ratio.
If **either**:
* **(Divergent-bubble branch):** `R_L` is eventually bounded (`R_L ≤ C_R`) and the uniform 4-current
  intersection-multiplicity lower bound `M_L` holds with `M_L → +∞` (in ADC 2021, `M_L ≥ c B_L`),
* **or (Bounded-bubble / sub-Gaussian tree branch):** `R_L → 0`,
then the normalized 4th cumulant `(3 ⟨S_L²⟩² - ⟨S_L⁴⟩) / ⟨S_L²⟩²` converges to `0`. -/
theorem adc_4d_marginal_triviality_dichotomy
    (V : ℕ → Type*) [∀ L, Fintype (V L)] [∀ L, DecidableEq (V L)]
    (G : ∀ L, SimpleGraph (V L)) [∀ L, DecidableRel (G L).Adj]
    (β : ℕ → ℝ) (hβ : ∀ L, 0 ≤ β L)
    (J : ∀ L, Sym2 (V L) → ℝ) (hJ : ∀ L, ∀ e ∈ (G L).edgeFinset, 0 ≤ J L e)
    (f : ∀ L, V L → ℝ) (hf : ∀ L x, 0 ≤ f L x)
    (hdich :
      (∃ (C_R : ℝ) (M : ℕ → ℝ),
        Tendsto M atTop atTop ∧
        (∀ᶠ L in atTop,
          let m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
          0 < M L ∧
          (∑ u : V L, (∑ x : V L, f L x * twoPt (G L) (β L) (J L) x u) ^ 4) / m2 ^ 2 ≤ C_R ∧
          ∀ x₁ x₂ x₃ x₄ : V L,
            M L * fourCurrentClusterIntersectSum (G L) (β L) (J L)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
              fourCurrentIntersectionCardSum (G L) (β L) (J L)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃)) ∨
      Tendsto
        (fun L : ℕ =>
          let m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
          (∑ u : V L, (∑ x : V L, f L x * twoPt (G L) (β L) (J L) x u) ^ 4) / m2 ^ 2)
        atTop (nhds 0)) :
    Tendsto
      (fun L : ℕ =>
        let m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
        let m4 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
  have hnonneg : ∀ L : ℕ,
      let m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
      let m4 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 4)
      0 ≤ (3 * m2 ^ 2 - m4) / m2 ^ 2 := fun L =>
    div_nonneg (block_spin_fourth_cumulant_le_treeGraph (G L) (hβ L) (hJ L) (hf L)).1 (sq_nonneg _)
  rcases hdich with ⟨C_R, M, hM_atTop, hev⟩ | hR_zero
  · refine squeeze_zero' (Filter.Eventually.of_forall hnonneg) ?_
      (tendsto_const_nhds.div_atTop hM_atTop :
        Tendsto (fun L => (2 * C_R) / M L) atTop (nhds 0))
    filter_upwards [hev] with L ⟨hML, hRle, hmult⟩
    have hblk := block_spin_fourth_cumulant_le_adc (G L) (hβ L) (hJ L) (hf L) hML hmult
    set m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
    set m4 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 4)
    calc (3 * m2 ^ 2 - m4) / m2 ^ 2
        ≤ ((2 / M L) * ∑ u : V L, (∑ x : V L, f L x * twoPt (G L) (β L) (J L) x u) ^ 4) /
            m2 ^ 2 :=
          div_le_div_of_nonneg_right hblk.2 (sq_nonneg _)
      _ = (2 / M L) *
            ((∑ u : V L, (∑ x : V L, f L x * twoPt (G L) (β L) (J L) x u) ^ 4) / m2 ^ 2) := by
          ring
      _ ≤ (2 / M L) * C_R := mul_le_mul_of_nonneg_left hRle (by positivity)
      _ = (2 * C_R) / M L := by ring
  · have h2R : Tendsto
        (fun L : ℕ =>
          let m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
          2 * ((∑ u : V L, (∑ x : V L, f L x * twoPt (G L) (β L) (J L) x u) ^ 4) / m2 ^ 2))
        atTop (nhds 0) := by
      simpa using hR_zero.const_mul (2 : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall hnonneg) ?_ h2R
    refine Filter.Eventually.of_forall fun L => ?_
    have hblk := block_spin_fourth_cumulant_le_treeGraph (G L) (hβ L) (hJ L) (hf L)
    set m2 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 2)
    set m4 := expectationObsJ (G L) (β L) (J L) (fun s => (∑ x : V L, f L x * spin s x) ^ 4)
    calc (3 * m2 ^ 2 - m4) / m2 ^ 2
        ≤ (2 * ∑ u : V L, (∑ x : V L, f L x * twoPt (G L) (β L) (J L) x u) ^ 4) / m2 ^ 2 :=
          div_le_div_of_nonneg_right hblk.2 (sq_nonneg _)
      _ = 2 * ((∑ u : V L, (∑ x : V L, f L x * twoPt (G L) (β L) (J L) x u) ^ 4) / m2 ^ 2) := by
          ring

end MacroscopicTriviality

end Triviality
end Ising
end StatMech
