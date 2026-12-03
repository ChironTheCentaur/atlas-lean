/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRegularScaleExtraction

/-!
# Separated-Quadruple Multiplicity and the Improved Tree-Diagram Bound

`ADCSeparatedQuadrupleFullRate` proves the 4D critical-box Gaussian CLT under three assumptions:
box doubling `hdbl` (reduced in `ADCRegularScaleExtraction` to the named Prop
`Box4FreeBCComparison`), a separation scale `L_R = o(R)`, and the **cluster-form multiplicity**
hypothesis `hmult`: on every quadruple with six pairwise sup-distances `≥ L_R`,
`M_R · Z[C₁(x₁) ∩ C₂(x₃) ≠ ∅] ≤ Z[#(C₁(x₁) ∩ C₂(x₃))]`, with `M_R → ∞`.

This module pins down exactly what that hypothesis is used for, and replaces it by the weakest
statement the CLT needs.

1. **Exact equivalence on every finite ferromagnetic graph**
   (`neg_ursell4_le_tree_iff_connMult`). By the switching identity
   `U₄ = -2 Z^{12,34}[x₁ ↔ x₃] / Z²` and `Z[#(C₁ ∩ C₂)] = Z⁴ T`, the improved tree-diagram bound
   `-U₄ ≤ (2 / M) T` is *equivalent* to the **connection-form** multiplicity
   `M · Z^{12,34}[x₁ ↔ x₃] · Z² ≤ Z[#(C₁(x₁) ∩ C₂(x₃))]`.
2. **The cluster form is stronger** (`connMult_of_clusterMult`): by the ADC decoupling inequality
   `Z^{12,34}[x₁ ↔ x₃] Z² ≤ Z[C₁ ∩ C₂ ≠ ∅]`, cluster-form multiplicity implies connection-form
   multiplicity, hence the improved tree-diagram bound.
3. **Named Prop** `Box4ImprovedTreeDiagram L M`: eventually in `R`, on `B_{2R}` at `β_c(4)`,
   `-U₄(x₁,x₂,x₃,x₄) ≤ (2 / M_R) T(x₁,x₂,x₃,x₄)` for every `L_R`-separated quadruple. This is the
   box form of Aizenman–Duminil-Copin (2021) Theorem 1.3 (improved tree-diagram bound).
   * `box4ImprovedTreeDiagram_of_hmult`: P28's `hmult` implies it.
   * `box4ImprovedTreeDiagram_iff_connMult`: it is exactly connection-form multiplicity.
   * `box4ImprovedTreeDiagram_one`: it holds unconditionally with `M ≡ 1` (Aizenman 1982), so the
     open content is precisely the growth `M_R → ∞`.
   * `box4ImprovedTreeDiagram_anti`: smaller `M` is weaker.
4. **CLT** (`adc_4d_critical_box_gaussian_clt_of_improved_tree_full_rate`): P28's full-rate CLT
   with `hmult` replaced by `Box4ImprovedTreeDiagram L M`, and the headline
   `adc_4d_critical_box_gaussian_clt_of_freeBC_improved_tree`: two named Props
   (`Box4FreeBCComparison`, and `Box4ImprovedTreeDiagram` for some `L = o(R)`, `M → ∞`) and no
   other hypothesis.

## Scope note

`M_R → ∞` itself is **not** proved here. It is the main estimate of Aizenman–Duminil-Copin (2021)
(the intersection-clustering bound, §5–§6, which needs the mixing property of random currents and
regular scales). It stays the named Prop `Box4ImprovedTreeDiagram`, now in its weakest form: the
connection event `x₁ ↔ x₃` in `n₁ + n₂` (sources `{x₁,x₂} Δ {x₃,x₄}`) replaces the cluster
intersection event.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
-/

@[expose] public section

open Finset Filter

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Criticality StatMech.Sharpness

/-! ## A. Finite graphs: the improved tree-diagram bound is connection-form multiplicity -/

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Exact equivalence (every finite graph, every `β`, `J`):** for `M > 0`,
`-U₄ ≤ (2 / M) T` iff `M · Z^{12,34}[x₁ ↔ x₃] · Z(∅)² ≤ Z[#(C₁(x₁) ∩ C₂(x₃))]`. -/
theorem neg_ursell4_le_tree_iff_connMult (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ x₃ x₄ : V)
    {M : ℝ} (hM : 0 < M) :
    -ursell4 G β J x₁ x₂ x₃ x₄ ≤ (2 / M) * treeDiagram G β J x₁ x₂ x₃ x₄ ↔
      M * (sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ *
          (currentSum G β J ∅) ^ 2) ≤
        fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
  rw [ursell4_eq_neg_two_connProb, fourCurrentIntersectionCardSum_eq_treeGraph]
  set c := sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃
  set Z := currentSum G β J ∅
  have hZ : 0 < Z := currentSum_empty_pos G β J
  have hT : treeDiagram G β J x₁ x₂ x₃ x₄ = ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
      twoPt G β J x₃ u * twoPt G β J x₄ u := rfl
  rw [← hT]
  set T := treeDiagram G β J x₁ x₂ x₃ x₄
  have key : 2 / M * T - -(-2 * c / Z ^ 2) = 2 / (M * Z ^ 4) * (Z ^ 4 * T - M * (c * Z ^ 2)) := by
    field_simp
  have hpos : 0 < 2 / (M * Z ^ 4) := by positivity
  constructor
  · intro h
    have h1 : 0 ≤ 2 / M * T - -(-2 * c / Z ^ 2) := sub_nonneg.mpr h
    rw [key] at h1
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) hpos)
  · intro h
    have h1 : 0 ≤ 2 / (M * Z ^ 4) * (Z ^ 4 * T - M * (c * Z ^ 2)) :=
      mul_nonneg hpos.le (sub_nonneg.mpr h)
    rw [← key] at h1
    exact sub_nonneg.mp h1

/-- **Cluster-form multiplicity implies connection-form multiplicity** (ADC decoupling
inequality `Z^{12,34}[x₁ ↔ x₃] Z² ≤ Z[C₁(x₁) ∩ C₂(x₃) ≠ ∅]`). -/
theorem connMult_of_clusterMult {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) {M : ℝ} (hM : 0 ≤ M)
    (hmult : M * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
      fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃) :
    M * (sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ *
        (currentSum G β J ∅) ^ 2) ≤
      fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
  exact (mul_le_mul_of_nonneg_left (adc_four_current_decoupling_le G hβ hJ x₁ x₂ x₃ x₄) hM).trans
    hmult

/-- **Aizenman (1982) as the case `M = 1`:** `-U₄ ≤ (2 / 1) T` on every finite ferromagnetic
graph. -/
theorem neg_ursell4_le_tree_one {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) :
    -ursell4 G β J x₁ x₂ x₃ x₄ ≤ (2 / 1) * treeDiagram G β J x₁ x₂ x₃ x₄ := by
  rw [div_one]
  exact (aizenman_tree_graph_bound G hβ hJ x₁ x₂ x₃ x₄).2

/-- **Split block-cumulant bound, tree-diagram form (every finite ferromagnetic graph):** with
`-U₄ ≤ (2 / M) T` on the quadruples in `P`, the remaining quadruples contribute at most twice
their tree diagrams. -/
theorem block_spin_fourth_cumulant_le_tree_split {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 < M) (P : V → V → V → V → Prop) [∀ a b c d, Decidable (P a b c d)]
    (hU : ∀ x₁ x₂ x₃ x₄ : V, P x₁ x₂ x₃ x₄ →
      -ursell4 G β J x₁ x₂ x₃ x₄ ≤ (2 / M) * treeDiagram G β J x₁ x₂ x₃ x₄) :
    0 ≤ 3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
          expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) ∧
    3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
          expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) ≤
      (2 / M) * ∑ u : V, (∑ x : V, f x * twoPt G β J x u) ^ 4 +
        2 * ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
          (if P x₁ x₂ x₃ x₄ then 0 else
            f x₁ * f x₂ * f x₃ * f x₄ * treeDiagram G β J x₁ x₂ x₃ x₄) := by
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
  rw [hneg, ← sum_four_mul_treeGraph_eq G β J f, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x₂ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x₃ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x₄ _ => ?_
  have hcoeff : 0 ≤ f x₁ * f x₂ * f x₃ * f x₄ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hf x₁) (hf x₂)) (hf x₃)) (hf x₄)
  have hT := treeDiagram_nonneg G hβ hJ x₁ x₂ x₃ x₄
  have hMinv : 0 ≤ 2 / M := div_nonneg (by norm_num) hM.le
  change f x₁ * f x₂ * f x₃ * f x₄ * (-ursell4 G β J x₁ x₂ x₃ x₄) ≤
    2 / M * (f x₁ * f x₂ * f x₃ * f x₄ * treeDiagram G β J x₁ x₂ x₃ x₄) +
      2 * (if P x₁ x₂ x₃ x₄ then 0 else
        f x₁ * f x₂ * f x₃ * f x₄ * treeDiagram G β J x₁ x₂ x₃ x₄)
  set c := f x₁ * f x₂ * f x₃ * f x₄
  set T := treeDiagram G β J x₁ x₂ x₃ x₄
  have hcT : 0 ≤ 2 / M * (c * T) := mul_nonneg hMinv (mul_nonneg hcoeff hT)
  split_ifs with hP
  · have h1 := mul_le_mul_of_nonneg_left (hU x₁ x₂ x₃ x₄ hP) hcoeff
    have e : c * (2 / M * T) = 2 / M * (c * T) := by ring
    rw [e] at h1
    linarith
  · have htg := neg_ursell4_le_tree_one G hβ hJ x₁ x₂ x₃ x₄
    rw [div_one] at htg
    have h1 := mul_le_mul_of_nonneg_left htg hcoeff
    have e : c * (2 * T) = 2 * (c * T) := by ring
    rw [e] at h1
    linarith

end Finite

/-! ## B. The named Prop on the critical 4D box -/

section Box4

open StatMech.Lattice StatMech.Percolation StatMech.Ising.Infrared

/-- **Named Prop (open here): improved tree-diagram bound on separated quadruples** (box form of
Aizenman–Duminil-Copin 2021, Theorem 1.3). Eventually in `R`, on `B_{2R}` at `β_c(4)`, every
quadruple with six pairwise sup-distances `≥ L_R` has `-U₄ ≤ (2 / M_R) T`. -/
def Box4ImprovedTreeDiagram (L : ℕ → ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ᶠ R : ℕ in atTop,
    let G := graphS 4 (boxFinset 4 (2 * R))
    ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
      Separated4 (fun a b => supDist a.1 b.1) (L R) x₁ x₂ x₃ x₄ →
        -ursell4 G (Ising.betaC 4) (unitEdgeCoupling G) x₁ x₂ x₃ x₄ ≤
          (2 / M R) * treeDiagram G (Ising.betaC 4) (unitEdgeCoupling G) x₁ x₂ x₃ x₄

/-- **P28's cluster-form `hmult` implies `Box4ImprovedTreeDiagram`.** -/
theorem box4ImprovedTreeDiagram_of_hmult (L : ℕ → ℕ) (M : ℕ → ℝ)
    (hMpos : ∀ᶠ R : ℕ in atTop, 0 < M R)
    (hmult : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        Separated4 (fun a b => supDist a.1 b.1) (L R) x₁ x₂ x₃ x₄ →
          M R * fourCurrentClusterIntersectSum G (Ising.betaC 4) (unitEdgeCoupling G)
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
            fourCurrentIntersectionCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃) :
    Box4ImprovedTreeDiagram L M := by
  filter_upwards [hMpos, hmult] with R hM hR
  dsimp only at hR ⊢
  intro x₁ x₂ x₃ x₄ hsep
  exact (adc_intersection_multiplicity_bound _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) x₁ x₂ x₃ x₄ hM (hR x₁ x₂ x₃ x₄ hsep)).2

/-- **`Box4ImprovedTreeDiagram` is exactly connection-form multiplicity** on separated
quadruples (for eventually positive `M`). -/
theorem box4ImprovedTreeDiagram_iff_connMult (L : ℕ → ℕ) (M : ℕ → ℝ)
    (hMpos : ∀ᶠ R : ℕ in atTop, 0 < M R) :
    Box4ImprovedTreeDiagram L M ↔ ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        Separated4 (fun a b => supDist a.1 b.1) (L R) x₁ x₂ x₃ x₄ →
          M R * (sourcePairConnSum G (Ising.betaC 4) (unitEdgeCoupling G)
              (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ *
              (currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅) ^ 2) ≤
            fourCurrentIntersectionCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
  constructor
  · intro h
    filter_upwards [h, hMpos] with R hR hM
    dsimp only at hR ⊢
    intro x₁ x₂ x₃ x₄ hsep
    exact (neg_ursell4_le_tree_iff_connMult _ _ _ x₁ x₂ x₃ x₄ hM).mp (hR x₁ x₂ x₃ x₄ hsep)
  · intro h
    filter_upwards [h, hMpos] with R hR hM
    dsimp only at hR ⊢
    intro x₁ x₂ x₃ x₄ hsep
    exact (neg_ursell4_le_tree_iff_connMult _ _ _ x₁ x₂ x₃ x₄ hM).mpr (hR x₁ x₂ x₃ x₄ hsep)

/-- **The case `M ≡ 1` holds unconditionally** (Aizenman 1982), for every separation scale. -/
theorem box4ImprovedTreeDiagram_one (L : ℕ → ℕ) :
    Box4ImprovedTreeDiagram L (fun _ => 1) :=
  Eventually.of_forall fun _ _ _ _ _ _ =>
    neg_ursell4_le_tree_one _ betaC_four_pos.le (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _

/-- **Antitone in `M`:** if `0 < M' R ≤ M R` eventually, the bound with `M` implies the bound
with `M'`. -/
theorem box4ImprovedTreeDiagram_anti {L : ℕ → ℕ} {M M' : ℕ → ℝ}
    (hle : ∀ᶠ R : ℕ in atTop, 0 < M' R ∧ M' R ≤ M R) (h : Box4ImprovedTreeDiagram L M) :
    Box4ImprovedTreeDiagram L M' := by
  filter_upwards [h, hle] with R hR hM
  dsimp only at hR ⊢
  intro x₁ x₂ x₃ x₄ hsep
  refine (hR x₁ x₂ x₃ x₄ hsep).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact div_le_div_of_nonneg_left (by norm_num) hM.1 hM.2
  · exact treeDiagram_nonneg _ betaC_four_pos.le (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _

/-- Box facts at `β_c(4)` (the same estimates as in
`adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity`): `β_R > 0`, the second-moment
lower bound `(2R+1)⁴ β_R ≤ ⟨M²⟩`, the row bound `∑_x ⟨σ_x σ_u⟩ ≤ α`, and the IR bound on `α`. -/
private lemma box4_critical_facts_mi {C0 : ℝ} (hC0pos : 0 < C0)
    (hball : ∀ R : ℕ, ∑ z ∈ boxFinset 4 R, freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      C0 / Ising.betaC 4 * ((2 * R + 1 : ℝ) ^ 2))
    (hβc_pos : 0 < Ising.betaC 4) (R : ℕ) :
    0 < ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z ∧
    ((2 * R + 1 : ℝ) ^ 4) *
        (∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z) ≤
      isingExpectation (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2) ∧
    (∀ u : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 (2 * R)))) x u ≤
        ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z) ∧
    0 ≤ ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ∧
    ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      (16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2) := by
  let G := graphS 4 (boxFinset 4 (2 * R))
  set m2 := isingExpectation G (Ising.betaC 4) 0
    (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
  set α := ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z
  set βR := ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z
  have hβR_pos : 0 < βR := by
    have hge := critical_ising_ball_susceptibility_ge (d := 4) (by omega) R
    have hpos : 0 < ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) := by
      have ht : 0 < Real.tanh (Ising.betaC 4) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
      positivity
    exact lt_of_lt_of_le hpos hge.1
  have hm2_ge : ((2 * R + 1 : ℝ) ^ 4) * βR ≤ m2 := by
    have hm2_eq : m2 = ∑ a : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
          freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
      freeBox_totalSpin_secondMoment_eq_sum_freeCorr 4 (boxFinset 4 (2 * R)) (Ising.betaC 4)
    rw [hm2_eq]
    have hsub : boxFinset 4 R ⊆ boxFinset 4 (2 * R) := boxFinset_mono (by omega)
    have hinner : ∀ a : {v // v ∈ boxFinset 4 (2 * R)}, a.1 ∈ boxFinset 4 R →
        βR ≤ ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
          freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b := by
      intro a ha
      have hbox : (boxFinset 4 R).image (fun z => z + a.1) ⊆ boxFinset 4 (2 * R) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        exact add_mem_boxFinset_two_mul hz ha
      have htrans : ∀ (z : Site 4) (hz : z ∈ boxFinset 4 R),
          corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z ≤
            freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a
              ⟨z + a.1, hbox (Finset.mem_image_of_mem _ hz)⟩ := by
        intro z hz
        unfold corrOriginInner
        rw [dite_eq_left (origin_mem_boxFinset 4 R), dite_eq_left hz,
          ← freeCorr_translate (Ising.betaC 4) (boxFinset 4 R) a.1
            ⟨Percolation.origin 4, origin_mem_boxFinset 4 R⟩ ⟨z, hz⟩]
        have hsub_tr : (boxFinset 4 R).image (fun w => w + a.1) ⊆ boxFinset 4 (2 * R) := hbox
        have h1 := freeCorr_mono_subset hβc_pos.le hsub_tr
          ⟨Percolation.origin 4 + a.1, Finset.mem_image_of_mem _ (origin_mem_boxFinset 4 R)⟩
          ⟨z + a.1, Finset.mem_image_of_mem _ hz⟩
        have h0a : (⟨Percolation.origin 4 + a.1,
            hsub_tr (Finset.mem_image_of_mem _ (origin_mem_boxFinset 4 R))⟩ :
              {v // v ∈ boxFinset 4 (2 * R)}) = a := by
          apply Subtype.ext; ext i; simp [Percolation.origin]
        simpa only [h0a] using h1
      let f : {z // z ∈ boxFinset 4 R} → {v // v ∈ boxFinset 4 (2 * R)} :=
        fun z => ⟨z.1 + a.1, hbox (Finset.mem_image_of_mem _ z.2)⟩
      have hfinj : Function.Injective f := fun z₁ z₂ heq =>
        Subtype.ext (add_right_cancel
          (congrArg (Subtype.val : {v // v ∈ boxFinset 4 (2 * R)} → Site 4) heq))
      calc βR = ∑ z : {z // z ∈ boxFinset 4 R},
              corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z.1 := by
            rw [Finset.sum_coe_sort (boxFinset 4 R)]
        _ ≤ ∑ z : {z // z ∈ boxFinset 4 R},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a (f z) :=
            Finset.sum_le_sum fun z _ => htrans z.1 z.2
        _ = ∑ b ∈ Finset.univ.image f,
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
            (Finset.sum_image (f := fun b =>
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b)
              (fun x _ y _ hxy => hfinj hxy)).symm
        _ ≤ ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
              freeCorr_nonneg 4 hβc_pos.le _ _ _
    let incl : {v // v ∈ boxFinset 4 R} → {v // v ∈ boxFinset 4 (2 * R)} :=
      fun a => ⟨a.1, hsub a.2⟩
    have hinj : Function.Injective incl := fun a₁ a₂ heq =>
      Subtype.ext (congrArg (Subtype.val : {v // v ∈ boxFinset 4 (2 * R)} → Site 4) heq)
    calc ((2 * R + 1 : ℝ) ^ 4) * βR
        = ((boxFinset 4 R).card : ℝ) * βR := by rw [boxFinset_card, Nat.cast_pow]; push_cast; rfl
      _ = ∑ _a : {v // v ∈ boxFinset 4 R}, βR := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ a : {v // v ∈ boxFinset 4 R},
            ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) (incl a) b :=
          Finset.sum_le_sum fun a _ => hinner (incl a) a.2
      _ = ∑ a ∈ Finset.univ.image incl,
            ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
          (Finset.sum_image (f := fun a => ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
            freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b)
            (fun x _ y _ hxy => hinj hxy)).symm
      _ ≤ ∑ a : {v // v ∈ boxFinset 4 (2 * R)},
            ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
            Finset.sum_nonneg fun b _ => freeCorr_nonneg 4 hβc_pos.le _ _ _
  have hrow_le_α : ∀ u : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u ≤ α := by
    intro u
    dsimp only [G]
    simp_rw [twoPt_graphS_unitEdge_eq_freeCorr]
    have hsub : (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).image
        (fun x => u.1 - x.1) ⊆ boxFinset 4 (4 * R) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      simpa [show 2 * (2 * R) = 4 * R by omega] using sub_mem_boxFinset_two_mul x.2 u.2
    have hphys_nn : ∀ z : Site 4, 0 ≤ freePhysTwoPoint 4 (Ising.betaC 4) z := by
      intro z
      let n : ℕ := Finset.univ.sup fun i : Fin 4 => (z i).natAbs
      have hzn : z ∈ boxFinset 4 n := by
        rw [mem_boxFinset]
        intro i
        exact Finset.le_sup (f := fun j : Fin 4 => (z j).natAbs) (Finset.mem_univ i)
      have hle := freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset 4 n)
        ⟨Percolation.origin 4, origin_mem_boxFinset 4 n⟩ ⟨z, hzn⟩
      have hzsub : z - Percolation.origin 4 = z := by
        ext i; simp [Percolation.origin]
      rw [hzsub] at hle
      exact (freeCorr_nonneg 4 hβc_pos.le (boxFinset 4 n) _ _).trans hle
    calc ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
            freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) x u
        ≤ ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
            freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - x.1) :=
          Finset.sum_le_sum fun x _ =>
            freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset 4 (2 * R)) x u
      _ = ∑ z ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).image
            (fun x => u.1 - x.1), freePhysTwoPoint 4 (Ising.betaC 4) z := by
          rw [Finset.sum_image (f := fun z => freePhysTwoPoint 4 (Ising.betaC 4) z)]
          intro x₁ _ x₂ _ heq
          exact Subtype.ext (sub_right_inj.mp heq)
      _ ≤ α := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hphys_nn z
  have hα_nn : 0 ≤ α := by
    have h0 := hrow_le_α ⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩
    have hnn : 0 ≤ ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x
          ⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩ :=
      Finset.sum_nonneg fun x _ => by
        dsimp only [G]; rw [twoPt_graphS_unitEdge_eq_freeCorr]
        exact freeCorr_nonneg 4 hβc_pos.le _ _ _
    exact hnn.trans h0
  have hα_ir : α ≤ (16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2) := by
    have h1 := hball (4 * R)
    push_cast at h1
    have h8R : (2 * (4 * (R : ℝ)) + 1 : ℝ) ^ 2 ≤ 16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2) := by
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      nlinarith
    calc α ≤ C0 / Ising.betaC 4 * ((2 * (4 * (R : ℝ)) + 1 : ℝ) ^ 2) := h1
      _ ≤ C0 / Ising.betaC 4 * (16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h8R (by positivity)
      _ = (16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2) := by ring
  exact ⟨hβR_pos, hm2_ge, hrow_le_α, hα_nn, hα_ir⟩

/-- **4D critical-box Gaussian CLT from the improved tree-diagram bound** (`L_R = o(R)`): the
conclusion of `adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate`, with the
cluster-form multiplicity hypothesis replaced by the weaker `Box4ImprovedTreeDiagram L M`. -/
theorem adc_4d_critical_box_gaussian_clt_of_improved_tree_full_rate
    {C_dbl : ℝ} (hCdbl : 0 < C_dbl)
    (hdbl : ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z)
    (L : ℕ → ℕ) (hL : Tendsto (fun R : ℕ => (L R : ℝ) / R) atTop (nhds 0))
    (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop)
    (hmult : Box4ImprovedTreeDiagram L M) :
    Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) ∧
    ∀ t : ℝ, Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        totalSpinCharFun G (Ising.betaC 4) (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  unfold Box4ImprovedTreeDiagram at hmult
  obtain ⟨C0, hC0pos, hball⟩ :=
    critical_ising_ball_susceptibility_le_dim_ge_three (d := 4) (by omega)
  obtain ⟨Kb, hKb, hballpt⟩ := box4_critical_ball_twoPt_le
  have hβc_pos : 0 < Ising.betaC 4 := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ 4),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ 4)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ 4)
  have hne : ∀ R : ℕ, Nonempty {v // v ∈ boxFinset 4 (2 * R)} := fun R =>
    ⟨⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩⟩
  set K1 : ℝ := 16 * C0 / Ising.betaC 4
  have hK1 : 0 < K1 := by positivity
  set C_tree : ℝ := 16 * C_dbl ^ 2 * K1 ^ 2
  set C_near : ℝ := 192 * C_dbl ^ 2 * K1
  have hm2_atTop : Tendsto
      (fun R : ℕ => isingExpectation (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2))
      atTop atTop := by
    have hden_pos : 0 < (2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4) := by
      have ht : 0 < Real.tanh (Ising.betaC 4) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
      positivity
    have hlin : Tendsto
        (fun R : ℕ => ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)))
        atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hden_pos
    refine tendsto_atTop_mono (fun R => ?_) hlin
    have h1 : (1 : ℝ) ≤ (2 * R + 1 : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have hge : ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) ≤
        ((2 * R + 1 : ℝ) ^ 4 * ((R : ℝ) + 1)) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) :=
      div_le_div_of_nonneg_right
        (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (R : ℝ) + 1))
        hden_pos.le
    exact hge.trans (critical_ising_box_secondMoment_ge (d := 4) (by omega) R)
  have hrate := full_rate_tendsto_zero L hL
  have hMpos : ∀ᶠ R in atTop, 0 < M R :=
    (tendsto_atTop.mp hM_atTop 1).mono fun _ hn => by linarith
  -- the per-`R` cumulant bound
  have hbound : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      let m2 := isingExpectation G (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
      let m4 := isingExpectation G (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
      0 ≤ (3 * m2 ^ 2 - m4) / m2 ^ 2 ∧
      (3 * m2 ^ 2 - m4) / m2 ^ 2 ≤
        2 * C_tree / M R + Kb * C_near * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2) := by
    filter_upwards [hdbl, hmult, hMpos] with R hR hmR hMR
    dsimp only
    let G := graphS 4 (boxFinset 4 (2 * R))
    set m2 := isingExpectation G (Ising.betaC 4) 0
      (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
    set m4 := isingExpectation G (Ising.betaC 4) 0
      (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
    set α := ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z
    set βR := ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z
    obtain ⟨hβR_pos, hm2_ge, hrow, hα_nn, hα_ir⟩ :=
      box4_critical_facts_mi hC0pos hball hβc_pos R
    set χ : {v // v ∈ boxFinset 4 (2 * R)} → ℝ := fun u =>
      ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u
    have hχ0 : ∀ u, 0 ≤ χ u := fun u => Finset.sum_nonneg fun x _ =>
      twoPt_nonneg_of_ferro G hβc_pos.le (fun e _ => unitEdgeCoupling_nonneg G e) x u
    -- split bound
    have hsplit := block_spin_fourth_cumulant_le_tree_split G hβc_pos.le
      (fun e _ => unitEdgeCoupling_nonneg G e) (f := fun _ => (1 : ℝ))
      (fun _ => zero_le_one) hMR (Separated4 (fun a b => supDist a.1 b.1) (L R)) hmR
    simp only [one_mul, ← isingExpectation_eq_expectationObsJ_unitEdge] at hsplit
    have hnear := nearTreeSum_le_of_ball G hβc_pos.le (fun e _ => unitEdgeCoupling_nonneg G e)
      (fun a b => supDist a.1 b.1) (L R) (fun u a => hballpt (boxFinset 4 (2 * R)) (L R) a u)
    -- box-size and α bounds
    set N : ℝ := ((boxFinset 4 (2 * R)).card : ℝ)
    have hN : N ≤ 16 * (2 * R + 1 : ℝ) ^ 4 := by
      simp only [N]
      rw [boxFinset_card, Nat.cast_pow]; push_cast
      calc (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 4
          ≤ (2 * (2 * (R : ℝ) + 1 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = 16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 4) := by ring
    have hα_dbl : α ≤ C_dbl * βR := hR
    have hα2 : α ^ 2 ≤ C_dbl ^ 2 * βR ^ 2 := by
      calc α ^ 2 ≤ (C_dbl * βR) ^ 2 := pow_le_pow_left₀ hα_nn hα_dbl 2
        _ = C_dbl ^ 2 * βR ^ 2 := mul_pow _ _ _
    have hT : ∑ u, χ u ^ 4 ≤ C_tree * (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by
      have hsum : ∑ u, χ u ^ 4 ≤ N * α ^ 4 := by
        calc ∑ u, χ u ^ 4 ≤ ∑ _u : {v // v ∈ boxFinset 4 (2 * R)}, α ^ 4 :=
              Finset.sum_le_sum fun u _ => pow_le_pow_left₀ (hχ0 u) (hrow u) 4
          _ = N * α ^ 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hαK : α ^ 2 ≤ K1 ^ 2 * (2 * R + 1 : ℝ) ^ 4 := by
        calc α ^ 2 ≤ (K1 * (2 * R + 1 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hα_nn hα_ir 2
          _ = K1 ^ 2 * (2 * R + 1 : ℝ) ^ 4 := by ring
      have hα4 : α ^ 4 ≤ (C_dbl ^ 2 * βR ^ 2) * (K1 ^ 2 * (2 * R + 1 : ℝ) ^ 4) := by
        calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
          _ ≤ _ := mul_le_mul hα2 hαK (sq_nonneg α) (by positivity)
      calc ∑ u, χ u ^ 4 ≤ N * α ^ 4 := hsum
        _ ≤ (16 * (2 * R + 1 : ℝ) ^ 4) *
              ((C_dbl ^ 2 * βR ^ 2) * (K1 ^ 2 * (2 * R + 1 : ℝ) ^ 4)) :=
            mul_le_mul hN hα4 (pow_nonneg hα_nn 4) (by positivity)
        _ = C_tree * (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by simp only [C_tree]; ring
    have hNear : ∑ u, χ u ^ 3 ≤
        (C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by
      have hsum : ∑ u, χ u ^ 3 ≤ N * α ^ 3 := by
        calc ∑ u, χ u ^ 3 ≤ ∑ _u : {v // v ∈ boxFinset 4 (2 * R)}, α ^ 3 :=
              Finset.sum_le_sum fun u _ => pow_le_pow_left₀ (hχ0 u) (hrow u) 3
          _ = N * α ^ 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hα3 : α ^ 3 ≤ (C_dbl ^ 2 * βR ^ 2) * (K1 * (2 * R + 1 : ℝ) ^ 2) := by
        calc α ^ 3 = α ^ 2 * α := by ring
          _ ≤ _ := mul_le_mul hα2 hα_ir hα_nn (by positivity)
      have hRne : (2 * R + 1 : ℝ) ≠ 0 := by positivity
      calc ∑ u, χ u ^ 3 ≤ N * α ^ 3 := hsum
        _ ≤ (16 * (2 * R + 1 : ℝ) ^ 4) *
              ((C_dbl ^ 2 * βR ^ 2) * (K1 * (2 * R + 1 : ℝ) ^ 2)) :=
            mul_le_mul hN hα3 (pow_nonneg hα_nn 3) (by positivity)
        _ = (C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by
            simp only [C_near]; field_simp; ring
    have hlow_pos : 0 < ((2 * R + 1 : ℝ) ^ 4) * βR := by positivity
    have hm2pos : 0 < m2 := lt_of_lt_of_le hlow_pos hm2_ge
    have hsq_ge : (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 ≤ m2 ^ 2 :=
      pow_le_pow_left₀ hlow_pos.le hm2_ge 2
    refine ⟨div_nonneg hsplit.1 (sq_nonneg _), ?_⟩
    rw [div_le_iff₀ (pow_pos hm2pos 2)]
    have hsplit2 := hsplit.2
    have hnear' : (∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
          if Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) (L R)
            x₁ x₂ x₃ x₄ then 0 else
          treeDiagram G (Ising.betaC 4) (unitEdgeCoupling G) x₁ x₂ x₃ x₄) ≤
        6 * (Kb * (2 * (L R : ℝ) + 1) ^ 2) *
          ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2) := by
      refine hnear.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact hNear.trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
    have hT' : ∑ u, χ u ^ 4 ≤ C_tree * m2 ^ 2 :=
      hT.trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
    have hMinv : 0 ≤ 2 / M R := div_nonneg (by norm_num) hMR.le
    calc 3 * m2 ^ 2 - m4
        ≤ 2 / M R * ∑ u, χ u ^ 4 + 2 * (6 * (Kb * (2 * (L R : ℝ) + 1) ^ 2) *
            ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2)) := by
          refine hsplit2.trans ?_
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnear' (by norm_num))
      _ ≤ 2 / M R * (C_tree * m2 ^ 2) + 2 * (6 * (Kb * (2 * (L R : ℝ) + 1) ^ 2) *
            ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hT' hMinv) le_rfl
      _ = (2 * C_tree / M R + Kb * C_near * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2)) *
            m2 ^ 2 := by ring
  have hcum_zero : Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
    have hup : Tendsto (fun R : ℕ =>
        2 * C_tree / M R + Kb * C_near * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hM_atTop).add (hrate.const_mul (Kb * C_near))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hbound] with R hR
      exact hR.1
    · filter_upwards [hbound] with R hR
      exact hR.2
  exact ⟨hcum_zero, fun t =>
    newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero
      (fun R => {v // v ∈ boxFinset 4 (2 * R)}) (fun R => graphS 4 (boxFinset 4 (2 * R)))
      (fun _ => Ising.betaC 4) (fun _ => hβc_pos.le) hm2_atTop hcum_zero t⟩

/-- **Headline: two named Props, no other hypothesis.** If `Box4FreeBCComparison` holds and
`Box4ImprovedTreeDiagram L M` holds for some `L_R = o(R)` and `M_R → ∞`, the normalized 4th
cumulant of the total spin on `B_{2R}` at `β_c(4)` tends to `0` and the rescaled total spin is
asymptotically `N(0, 1)`. -/
theorem adc_4d_critical_box_gaussian_clt_of_freeBC_improved_tree
    (hcmp : Box4FreeBCComparison)
    (himp : ∃ (L : ℕ → ℕ) (M : ℕ → ℝ), Tendsto (fun R : ℕ => (L R : ℝ) / R) atTop (nhds 0) ∧
      Tendsto M atTop atTop ∧ Box4ImprovedTreeDiagram L M) :
    Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) ∧
    ∀ t : ℝ, Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        totalSpinCharFun G (Ising.betaC 4) (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  obtain ⟨C_dbl, hC, hdbl⟩ := hdbl_of_box4FreeBCComparison hcmp
  obtain ⟨L, M, hL, hM, h⟩ := himp
  exact adc_4d_critical_box_gaussian_clt_of_improved_tree_full_rate hC hdbl L hL M hM h

end Box4

end Triviality
end Ising
end StatMech
