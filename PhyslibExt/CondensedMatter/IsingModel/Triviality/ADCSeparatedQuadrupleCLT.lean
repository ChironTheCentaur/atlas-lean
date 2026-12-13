/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusMultiplicity

/-!
# 4D Critical-Box Gaussian CLT from Multiplicity on Separated Quadruples

`ADCAnnulusMultiplicity` shows that the multiplicity hypothesis `hmult` of
`adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity` cannot hold, because it quantifies
over every quadruple, including the diagonal `(x, x, x, x)`. This module proves the corrected
theorem, in which the multiplicity hypothesis is only required on **mutually separated**
quadruples, and the near-diagonal part of the 4th-cumulant sum is controlled by Aizenman's plain
tree-graph bound.

1. **Finite-graph split (`Section A`, unconditional):**
   `block_spin_fourth_cumulant_le_adc_split`: for any predicate `P` on quadruples, if every
   quadruple in `P` has conditional intersection multiplicity `≥ M > 0`, then
   `3 ⟨S²⟩² - ⟨S⁴⟩ ≤ (2 / M) ∑_u (∑_x f_x ⟨σ_x σ_u⟩)⁴ + 2 ∑_{x ∉ P} f f f f T(x)`,
   where `T(x) = ∑_u ∏_i ⟨σ_{x_i} σ_u⟩` is the tree diagram.
2. **Near-diagonal tree sum (`Section B`, unconditional finite sums):**
   `nearTreeSum_le`: if `0 ≤ ⟨σ σ⟩ ≤ 1` and every `ρ`-ball of radius `L` has at most `nb` points,
   the tree sum over non-separated quadruples is at most `6 nb ∑_u χ_u³`, `χ_u = ∑_x ⟨σ_x σ_u⟩`.
3. **4D critical boxes (`Section C`):**
   `adc_4d_critical_box_gaussian_clt_of_separated_multiplicity`:
   at `β = β_c(4)` on `B_{2R}`, under box-doubling regularity `hdbl`, a separation scale `L_R`
   with `L_R² / R → 0`, and multiplicity `M_R → ∞` on quadruples whose six pairwise sup-distances
   are all `≥ L_R`, the normalized 4th cumulant tends to `0` and the rescaled total spin converges
   to `N(0, 1)`. The near-diagonal ratio is bounded by `96 C_dbl² (16 C_0 / β_c) (2L+1)⁴/(2R+1)²`
   using only the unconditional IR ball bound. The disjoint-annulus form of the hypothesis is
   `adc_4d_critical_box_gaussian_clt_of_separated_annulus_multiplicity`.

## Scope note

The separated-quadruple multiplicity hypothesis is the Aizenman–Duminil-Copin (2021) input (proved
there by the random-current mixing argument); it is **not** proved here. Unlike the all-quadruple
form, it is not refuted by the diagonal obstruction of `ADCAnnulusMultiplicity` once `L_R ≥ 1`.
Box-doubling regularity `hdbl` is the same hypothesis as in
`adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity`.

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

open StatMech.Ising StatMech.Sharpness

/-! ## A. Finite-Graph Split of the Block 4th Cumulant -/

section Split

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The tree diagram `T(x₁, x₂, x₃, x₄) = ∑_u ⟨σ₁ σ_u⟩ ⟨σ₂ σ_u⟩ ⟨σ₃ σ_u⟩ ⟨σ₄ σ_u⟩`. -/
noncomputable def treeDiagram (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ x₃ x₄ : V) : ℝ :=
  ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u * twoPt G β J x₃ u * twoPt G β J x₄ u

lemma treeDiagram_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) :
    0 ≤ treeDiagram G β J x₁ x₂ x₃ x₄ :=
  Finset.sum_nonneg fun u _ => by
    have := twoPt_nonneg_of_ferro G hβ hJ
    have h1 := this x₁ u; have h2 := this x₂ u; have h3 := this x₃ u; have h4 := this x₄ u
    positivity

/-- **Split block-cumulant bound (unconditional, every finite ferromagnetic graph):** with
multiplicity `≥ M` on the quadruples in `P`, the tree-graph bound improves by `1 / M` there and
the remaining quadruples contribute at most twice their tree diagrams. -/
theorem block_spin_fourth_cumulant_le_adc_split {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 < M) (P : V → V → V → V → Prop) [∀ a b c d, Decidable (P a b c d)]
    (hmult : ∀ x₁ x₂ x₃ x₄ : V, P x₁ x₂ x₃ x₄ →
      M * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
        fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃) :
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
  have hcT : 0 ≤ f x₁ * f x₂ * f x₃ * f x₄ * treeDiagram G β J x₁ x₂ x₃ x₄ :=
    mul_nonneg hcoeff hT
  have hMinv : 0 ≤ 2 / M := div_nonneg (by norm_num) hM.le
  change f x₁ * f x₂ * f x₃ * f x₄ * (-ursell4 G β J x₁ x₂ x₃ x₄) ≤
    2 / M * (f x₁ * f x₂ * f x₃ * f x₄ * treeDiagram G β J x₁ x₂ x₃ x₄) +
      2 * (if P x₁ x₂ x₃ x₄ then 0 else
        f x₁ * f x₂ * f x₃ * f x₄ * treeDiagram G β J x₁ x₂ x₃ x₄)
  split_ifs with hP
  · have htg := (adc_intersection_multiplicity_bound G hβ hJ x₁ x₂ x₃ x₄ hM
      (hmult x₁ x₂ x₃ x₄ hP)).2
    have := mul_le_mul_of_nonneg_left htg hcoeff
    unfold treeDiagram
    nlinarith
  · have htg := (aizenman_tree_graph_bound G hβ hJ x₁ x₂ x₃ x₄).2
    have := mul_le_mul_of_nonneg_left htg hcoeff
    have h0 : 0 ≤ 2 / M * (f x₁ * f x₂ * f x₃ * f x₄ * treeDiagram G β J x₁ x₂ x₃ x₄) :=
      mul_nonneg hMinv hcT
    unfold treeDiagram at h0 ⊢
    nlinarith

/-- The multiplicity hypothesis in disjoint-annulus form implies the direct form. -/
theorem multiplicity_of_disjoint_annuli {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) {M : ℝ} {K : ℕ}
    (A : Fin K → Finset V) (δ : Fin K → ℝ) (hdisj : (Set.univ : Set (Fin K)).PairwiseDisjoint A)
    (hMle : M ≤ ∑ j : Fin K, δ j)
    (hscale : ∀ j : Fin K,
      δ j * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
        fourCurrentAnnulusIntersectCardSum G β J
          (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃) :
    M * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
      fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
  have hnn : 0 ≤ fourCurrentClusterIntersectSum G β J
      (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
    unfold fourCurrentClusterIntersectSum
    refine tsum_nonneg fun q => mul_nonneg ?_ (by split_ifs <;> norm_num)
    unfold fourCurrentWeight
    refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;>
      (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)
  calc M * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃
      ≤ (∑ j : Fin K, δ j) *
          fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ :=
        mul_le_mul_of_nonneg_right hMle hnn
    _ = ∑ j : Fin K, δ j *
          fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin K, fourCurrentAnnulusIntersectCardSum G β J
          (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃ :=
        Finset.sum_le_sum fun j _ => hscale j
    _ ≤ fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ :=
        (fourCurrentIntersectionCardSum_ge_sum_disjoint G hβ hJ
          (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ Finset.univ A
          (by simpa using hdisj)).2

end Split

/-! ## B. Near-Diagonal Tree Sums -/

section Near

variable {V : Type*} [Fintype V]

/-- Six-pair separation: all pairwise `ρ`-distances of the quadruple are at least `L`. -/
def Separated4 (ρ : V → V → ℕ) (L : ℕ) (x₁ x₂ x₃ x₄ : V) : Prop :=
  L ≤ ρ x₁ x₂ ∧ L ≤ ρ x₁ x₃ ∧ L ≤ ρ x₁ x₄ ∧ L ≤ ρ x₂ x₃ ∧ L ≤ ρ x₂ x₄ ∧ L ≤ ρ x₃ x₄

instance (ρ : V → V → ℕ) (L : ℕ) (x₁ x₂ x₃ x₄ : V) :
    Decidable (Separated4 ρ L x₁ x₂ x₃ x₄) := by
  unfold Separated4; infer_instance

private lemma swap12 (F : V → V → V → V → ℝ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d) =
      ∑ b : V, ∑ a : V, ∑ c : V, ∑ d : V, F a b c d := Finset.sum_comm

private lemma swap23 (F : V → V → V → V → ℝ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d) =
      ∑ a : V, ∑ c : V, ∑ b : V, ∑ d : V, F a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma swap34 (F : V → V → V → V → ℝ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d) =
      ∑ a : V, ∑ b : V, ∑ d : V, ∑ c : V, F a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Canonical factorization of a 4-fold sum with a pair kernel on the first two slots. -/
private lemma sum4_pair12 (h : V → V → ℝ) (g : V → ℝ) :
    (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₁ x₂ * g x₃ * g x₄) =
      (∑ a : V, ∑ b : V, h a b) * (∑ x : V, g x) ^ 2 := by
  have hin : ∀ a b : V, (∑ x₃ : V, ∑ x₄ : V, h a b * g x₃ * g x₄) =
      h a b * (∑ x : V, g x) ^ 2 := by
    intro a b
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    ring
  simp_rw [hin, ← Finset.sum_mul]

/-- The pair-kernel bound `∑_a ∑_b 1_{ρ(a,b) < L} g a g b ≤ nb ∑ g`. -/
private lemma pair_close_sum_le (ρ : V → V → ℕ) (L : ℕ) {nb : ℝ} {g : V → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hnb : ∀ a, ((Finset.univ.filter fun b => ρ a b < L).card : ℝ) ≤ nb) :
    (∑ a : V, ∑ b : V, if ρ a b < L then g a * g b else 0) ≤ nb * ∑ x : V, g x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_filter]
  calc ∑ b ∈ Finset.univ.filter (fun b => ρ a b < L), g a * g b
      ≤ ∑ _b ∈ Finset.univ.filter (fun b => ρ a b < L), g a :=
        Finset.sum_le_sum fun b _ => by
          have := hg0 a; have := hg1 b; nlinarith
    _ = ((Finset.univ.filter fun b => ρ a b < L).card : ℝ) * g a := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ nb * g a := mul_le_mul_of_nonneg_right (hnb a) (hg0 a)

/-- **Near-diagonal quadruple sum for one vertex `u`:**
`∑_{x not separated} ∏_i g(x_i) ≤ 6 nb (∑ g)³` when `0 ≤ g ≤ 1`. -/
theorem near_quadruple_sum_le (ρ : V → V → ℕ) (L : ℕ) {nb : ℝ} {g : V → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hnb : ∀ a, ((Finset.univ.filter fun b => ρ a b < L).card : ℝ) ≤ nb) :
    (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else g x₁ * g x₂ * g x₃ * g x₄) ≤
      6 * nb * (∑ x : V, g x) ^ 3 := by
  set h : V → V → ℝ := fun a b => if ρ a b < L then g a * g b else 0
  set s := ∑ x : V, g x
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => hg0 x
  have hH : (∑ a : V, ∑ b : V, h a b) ≤ nb * s := pair_close_sum_le ρ L hg0 hg1 hnb
  -- pointwise: the non-separated indicator is at most the sum of the six pair indicators
  have hpt : ∀ x₁ x₂ x₃ x₄ : V,
      (if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else g x₁ * g x₂ * g x₃ * g x₄) ≤
        h x₁ x₂ * g x₃ * g x₄ + h x₁ x₃ * g x₂ * g x₄ + h x₁ x₄ * g x₂ * g x₃ +
        h x₂ x₃ * g x₁ * g x₄ + h x₂ x₄ * g x₁ * g x₃ + h x₃ x₄ * g x₁ * g x₂ := by
    intro x₁ x₂ x₃ x₄
    have h1 := hg0 x₁; have h2 := hg0 x₂; have h3 := hg0 x₃; have h4 := hg0 x₄
    have hP : ∀ a b c d : V, 0 ≤ h a b * g c * g d := fun a b c d => by
      simp only [h]; split_ifs
      · have := hg0 a; have := hg0 b; have := hg0 c; have := hg0 d; positivity
      · simp
    have hall := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (hP x₁ x₂ x₃ x₄) (hP x₁ x₃ x₂ x₄)) (hP x₁ x₄ x₂ x₃)) (hP x₂ x₃ x₁ x₄))
      (hP x₂ x₄ x₁ x₃)) (hP x₃ x₄ x₁ x₂)
    by_cases hS : Separated4 ρ L x₁ x₂ x₃ x₄
    · simp only [hS, ↓reduceIte]; exact hall
    · simp only [hS, ↓reduceIte]
      unfold Separated4 at hS
      have hcases : ρ x₁ x₂ < L ∨ ρ x₁ x₃ < L ∨ ρ x₁ x₄ < L ∨ ρ x₂ x₃ < L ∨
          ρ x₂ x₄ < L ∨ ρ x₃ x₄ < L := by omega
      rcases hcases with hc | hc | hc | hc | hc | hc
      · have : h x₁ x₂ * g x₃ * g x₄ = g x₁ * g x₂ * g x₃ * g x₄ := by simp only [h, hc, ↓reduceIte]
        linarith [hP x₁ x₃ x₂ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₃ x₁ x₄, hP x₂ x₄ x₁ x₃,
          hP x₃ x₄ x₁ x₂]
      · have : h x₁ x₃ * g x₂ * g x₄ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₃ x₁ x₄, hP x₂ x₄ x₁ x₃,
          hP x₃ x₄ x₁ x₂]
      · have : h x₁ x₄ * g x₂ * g x₃ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₃ x₂ x₄, hP x₂ x₃ x₁ x₄, hP x₂ x₄ x₁ x₃,
          hP x₃ x₄ x₁ x₂]
      · have : h x₂ x₃ * g x₁ * g x₄ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₃ x₂ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₄ x₁ x₃,
          hP x₃ x₄ x₁ x₂]
      · have : h x₂ x₄ * g x₁ * g x₃ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₃ x₂ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₃ x₁ x₄,
          hP x₃ x₄ x₁ x₂]
      · have : h x₃ x₄ * g x₁ * g x₂ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₃ x₂ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₃ x₁ x₄,
          hP x₂ x₄ x₁ x₃]
  -- each of the six pair sums factorizes to the canonical form
  have e12 := sum4_pair12 h g
  have e13 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₁ x₃ * g x₂ * g x₄) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    (swap23 fun a b c d => h a c * g b * g d).trans e12
  have e14 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₁ x₄ * g x₂ * g x₃) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    ((swap34 fun a b c d => h a d * g b * g c).trans
      (swap23 fun a b d c => h a d * g b * g c)).trans e12
  have e23 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₂ x₃ * g x₁ * g x₄) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    ((swap12 fun a b c d => h b c * g a * g d).trans
      (swap23 fun b a c d => h b c * g a * g d)).trans e12
  have e24 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₂ x₄ * g x₁ * g x₃) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    (((swap12 fun a b c d => h b d * g a * g c).trans
      (swap34 fun b a c d => h b d * g a * g c)).trans
      (swap23 fun b a d c => h b d * g a * g c)).trans e12
  have e34 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₃ x₄ * g x₁ * g x₂) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    ((((swap23 fun a b c d => h c d * g a * g b).trans
      (swap12 fun a c b d => h c d * g a * g b)).trans
      (swap34 fun c a b d => h c d * g a * g b)).trans
      (swap23 fun c a d b => h c d * g a * g b)).trans e12
  calc (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
        if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else g x₁ * g x₂ * g x₃ * g x₄)
      ≤ ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
          (h x₁ x₂ * g x₃ * g x₄ + h x₁ x₃ * g x₂ * g x₄ + h x₁ x₄ * g x₂ * g x₃ +
            h x₂ x₃ * g x₁ * g x₄ + h x₂ x₄ * g x₁ * g x₃ + h x₃ x₄ * g x₁ * g x₂) :=
        Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
          Finset.sum_le_sum fun x₃ _ => Finset.sum_le_sum fun x₄ _ => hpt x₁ x₂ x₃ x₄
    _ = 6 * ((∑ a : V, ∑ b : V, h a b) * s ^ 2) := by
        simp only [Finset.sum_add_distrib]
        rw [e12, e13, e14, e23, e24, e34]
        ring
    _ ≤ 6 * ((nb * s) * s ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH (sq_nonneg s)) (by norm_num)
    _ = 6 * nb * s ^ 3 := by ring

private lemma sum4_sum_comm (F : V → V → V → V → V → ℝ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ u : V, F a b c d u) =
      ∑ u : V, ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d u := by
  calc (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ u : V, F a b c d u)
      = ∑ a : V, ∑ b : V, ∑ c : V, ∑ u : V, ∑ d : V, F a b c d u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : V, ∑ b : V, ∑ u : V, ∑ c : V, ∑ d : V, F a b c d u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : V, ∑ u : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end Near

section NearTree

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Near-diagonal tree sum (unconditional):** with `0 ≤ ⟨σ σ⟩ ≤ 1` and `ρ`-balls of radius `L`
of size at most `nb`, the tree diagrams of the non-separated quadruples sum to at most
`6 nb ∑_u χ_u³`, `χ_u = ∑_x ⟨σ_x σ_u⟩`. -/
theorem nearTreeSum_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (ρ : V → V → ℕ) (L : ℕ) {nb : ℝ}
    (hG1 : ∀ x u : V, twoPt G β J x u ≤ 1)
    (hnb : ∀ a, ((Finset.univ.filter fun b => ρ a b < L).card : ℝ) ≤ nb) :
    (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else treeDiagram G β J x₁ x₂ x₃ x₄) ≤
      6 * nb * ∑ u : V, (∑ x : V, twoPt G β J x u) ^ 3 := by
  have hite : ∀ x₁ x₂ x₃ x₄ : V,
      (if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else treeDiagram G β J x₁ x₂ x₃ x₄) =
        ∑ u : V, (if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else
          twoPt G β J x₁ u * twoPt G β J x₂ u * twoPt G β J x₃ u * twoPt G β J x₄ u) := by
    intro x₁ x₂ x₃ x₄
    unfold treeDiagram
    split_ifs <;> simp
  simp_rw [hite]
  rw [sum4_sum_comm (fun x₁ x₂ x₃ x₄ u => if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else
    twoPt G β J x₁ u * twoPt G β J x₂ u * twoPt G β J x₃ u * twoPt G β J x₄ u), Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  exact near_quadruple_sum_le ρ L (g := fun x => twoPt G β J x u)
    (fun x => twoPt_nonneg_of_ferro G hβ hJ x u) (fun x => hG1 x u) hnb

end NearTree

/-! ## C. 4D Critical Boxes -/

section Box4

open StatMech.Lattice StatMech.Percolation StatMech.Ising.Infrared

/-- Box facts at `β_c(4)` (the same estimates as in
`adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity`): `β_R > 0`, the second-moment
lower bound `(2R+1)⁴ β_R ≤ ⟨M²⟩`, the row bound `∑_x ⟨σ_x σ_u⟩ ≤ α`, and the IR bound on `α`. -/
private lemma box4_critical_facts {C0 : ℝ} (hC0pos : 0 < C0)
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

/-- Ball count on box sites: `#{b : supDist a b < L} ≤ (2L+1)⁴`. -/
lemma box_supDist_ball_card_le (S : Finset (Site 4)) (L : ℕ) (a : {v // v ∈ S}) :
    ((Finset.univ.filter fun b : {v // v ∈ S} => supDist a.1 b.1 < L).card : ℝ) ≤
      (2 * L + 1 : ℝ) ^ 4 := by
  classical
  have hmap : (Finset.univ.filter fun b : {v // v ∈ S} => supDist a.1 b.1 < L).map
      (Function.Embedding.subtype _) ⊆ S.filter fun v => supDist a.1 v ≤ L := by
    intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨b.2, hb.2.le⟩
  have h1 := (Finset.card_le_card hmap).trans (card_filter_supDist_le_le S a.1 L)
  rw [Finset.card_map] at h1
  have h2 : ((Finset.univ.filter fun b : {v // v ∈ S} => supDist a.1 b.1 < L).card : ℝ) ≤
      ((2 * L + 1) ^ 4 : ℕ) := by exact_mod_cast h1
  simpa using h2

/-- The near-diagonal rate: `L_R² / R → 0` implies `(2 L_R + 1)⁴ / (2R+1)² → 0`. -/
lemma separation_rate_tendsto_zero (L : ℕ → ℕ)
    (hL : Tendsto (fun R : ℕ => (L R : ℝ) ^ 2 / R) atTop (nhds 0)) :
    Tendsto (fun R : ℕ => (2 * (L R : ℝ) + 1) ^ 4 / (2 * R + 1) ^ 2) atTop (nhds 0) := by
  set q : ℕ → ℝ := fun R => 4 * ((L R : ℝ) ^ 2 / R) + 2 / (2 * R + 1)
  have hq : Tendsto q atTop (nhds 0) := by
    have h2 : Tendsto (fun R : ℕ => (2 : ℝ) / (2 * R + 1)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa using (hL.const_mul 4).add h2
  have hq2 : Tendsto (fun R => q R ^ 2) atTop (nhds 0) := by simpa using hq.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq2 ?_ ?_
  · exact Eventually.of_forall fun R => by positivity
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    set l : ℝ := (L R : ℝ)
    have hl : 0 ≤ l := Nat.cast_nonneg _
    have hden : (0 : ℝ) < 2 * R + 1 := by positivity
    have hsq : (2 * l + 1) ^ 2 ≤ 8 * l ^ 2 + 2 := by nlinarith [sq_nonneg (2 * l - 1)]
    have hqle : (8 * l ^ 2 + 2) / (2 * R + 1) ≤ q R := by
      simp only [q]
      rw [div_le_iff₀ hden]
      have hRpos : (0 : ℝ) < R := by linarith
      have e1 : 4 * (l ^ 2 / R) * (2 * R + 1) = 8 * l ^ 2 + 4 * l ^ 2 / R := by
        field_simp
        ring
      have e2 : 2 / (2 * (R : ℝ) + 1) * (2 * R + 1) = 2 := by field_simp
      rw [add_mul, e1, e2]
      have : 0 ≤ 4 * l ^ 2 / R := by positivity
      linarith
    have hnn : 0 ≤ (8 * l ^ 2 + 2) / (2 * R + 1) := by positivity
    calc (2 * l + 1) ^ 4 / (2 * (R : ℝ) + 1) ^ 2
        = ((2 * l + 1) ^ 2 / (2 * R + 1)) ^ 2 := by rw [div_pow, ← pow_mul]
      _ ≤ ((8 * l ^ 2 + 2) / (2 * R + 1)) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact div_le_div_of_nonneg_right hsq hden.le
      _ ≤ q R ^ 2 := pow_le_pow_left₀ hnn hqle 2

/-- **Corrected 4D critical-box Gaussian CLT (multiplicity on separated quadruples only):**
at `β = β_c(4)` on `B_{2R}`, under box-doubling regularity, a separation scale `L_R` with
`L_R² / R → 0`, and conditional intersection multiplicity `M_R → ∞` on every quadruple whose six
pairwise sup-distances are `≥ L_R`, the normalized 4th cumulant of the total spin tends to `0` and
the rescaled total spin converges in characteristic function to `N(0, 1)`. -/
theorem adc_4d_critical_box_gaussian_clt_of_separated_multiplicity
    {C_dbl : ℝ} (hCdbl : 0 < C_dbl)
    (hdbl : ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z)
    (L : ℕ → ℕ) (hL : Tendsto (fun R : ℕ => (L R : ℝ) ^ 2 / R) atTop (nhds 0))
    (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop)
    (hmult : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        Separated4 (fun a b => supDist a.1 b.1) (L R) x₁ x₂ x₃ x₄ →
          M R * fourCurrentClusterIntersectSum G (Ising.betaC 4) (unitEdgeCoupling G)
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
            fourCurrentIntersectionCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃) :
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
  obtain ⟨C0, hC0pos, hball⟩ :=
    critical_ising_ball_susceptibility_le_dim_ge_three (d := 4) (by omega)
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
  have hrate := separation_rate_tendsto_zero L hL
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
        2 * C_tree / M R + C_near * ((2 * (L R : ℝ) + 1) ^ 4 / (2 * R + 1) ^ 2) := by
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
      box4_critical_facts hC0pos hball hβc_pos R
    set χ : {v // v ∈ boxFinset 4 (2 * R)} → ℝ := fun u =>
      ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u
    have hχ0 : ∀ u, 0 ≤ χ u := fun u => Finset.sum_nonneg fun x _ =>
      twoPt_nonneg_of_ferro G hβc_pos.le (fun e _ => unitEdgeCoupling_nonneg G e) x u
    have hG1 : ∀ x u : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u ≤ 1 := fun x u => by
      dsimp only [G]
      rw [twoPt_graphS_unitEdge_eq_freeCorr]
      exact (le_abs_self _).trans (abs_freeCorr_le_one 4 _ _ _ _)
    -- split bound
    have hsplit := block_spin_fourth_cumulant_le_adc_split G hβc_pos.le
      (fun e _ => unitEdgeCoupling_nonneg G e) (f := fun _ => (1 : ℝ))
      (fun _ => zero_le_one) hMR (Separated4 (fun a b => supDist a.1 b.1) (L R)) hmR
    simp only [one_mul, ← isingExpectation_eq_expectationObsJ_unitEdge] at hsplit
    have hnear := nearTreeSum_le G hβc_pos.le (fun e _ => unitEdgeCoupling_nonneg G e)
      (fun a b => supDist a.1 b.1) (L R) hG1
      (box_supDist_ball_card_le (boxFinset 4 (2 * R)) (L R))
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
    have hnb_le : (2 * (L R : ℝ) + 1) ^ 4 * (C_near / 12) / (2 * R + 1 : ℝ) ^ 2 ≥ 0 := by
      positivity
    have hsplit2 := hsplit.2
    have hnear' : (∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
          if Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) (L R)
            x₁ x₂ x₃ x₄ then 0 else
          treeDiagram G (Ising.betaC 4) (unitEdgeCoupling G) x₁ x₂ x₃ x₄) ≤
        6 * (2 * (L R : ℝ) + 1) ^ 4 *
          ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2) := by
      refine hnear.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact hNear.trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
    have hT' : ∑ u, χ u ^ 4 ≤ C_tree * m2 ^ 2 :=
      hT.trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
    have hMinv : 0 ≤ 2 / M R := div_nonneg (by norm_num) hMR.le
    calc 3 * m2 ^ 2 - m4
        ≤ 2 / M R * ∑ u, χ u ^ 4 + 2 * (6 * (2 * (L R : ℝ) + 1) ^ 4 *
            ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2)) := by
          refine hsplit2.trans ?_
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnear' (by norm_num))
      _ ≤ 2 / M R * (C_tree * m2 ^ 2) + 2 * (6 * (2 * (L R : ℝ) + 1) ^ 4 *
            ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hT' hMinv) le_rfl
      _ = (2 * C_tree / M R + C_near * ((2 * (L R : ℝ) + 1) ^ 4 / (2 * R + 1) ^ 2)) *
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
        2 * C_tree / M R + C_near * ((2 * (L R : ℝ) + 1) ^ 4 / (2 * R + 1) ^ 2))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hM_atTop).add (hrate.const_mul C_near)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hbound] with R hR
      exact hR.1
    · filter_upwards [hbound] with R hR
      exact hR.2
  exact ⟨hcum_zero, fun t =>
    newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero
      (fun R => {v // v ∈ boxFinset 4 (2 * R)}) (fun R => graphS 4 (boxFinset 4 (2 * R)))
      (fun _ => Ising.betaC 4) (fun _ => hβc_pos.le) hm2_atTop hcum_zero t⟩

/-- **Disjoint-annulus form** of `adc_4d_critical_box_gaussian_clt_of_separated_multiplicity`:
the hypothesis of `adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity`, restricted to
quadruples whose six pairwise sup-distances are `≥ L_R`. -/
theorem adc_4d_critical_box_gaussian_clt_of_separated_annulus_multiplicity
    {C_dbl : ℝ} (hCdbl : 0 < C_dbl)
    (hdbl : ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z)
    (L : ℕ → ℕ) (hL : Tendsto (fun R : ℕ => (L R : ℝ) ^ 2 / R) atTop (nhds 0))
    (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop)
    (hmult : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        Separated4 (fun a b => supDist a.1 b.1) (L R) x₁ x₂ x₃ x₄ →
        ∃ (K : ℕ) (A : Fin K → Finset {v // v ∈ boxFinset 4 (2 * R)}) (δ : Fin K → ℝ),
          (Set.univ : Set (Fin K)).PairwiseDisjoint A ∧
          M R ≤ ∑ j : Fin K, δ j ∧
          ∀ j : Fin K,
            δ j * fourCurrentClusterIntersectSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
              fourCurrentAnnulusIntersectCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃) :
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
  have hβc_pos : 0 < Ising.betaC 4 := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ 4),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ 4)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ 4)
  refine adc_4d_critical_box_gaussian_clt_of_separated_multiplicity hCdbl hdbl L hL M hM_atTop ?_
  filter_upwards [hmult] with R hR
  dsimp only at hR ⊢
  intro x₁ x₂ x₃ x₄ hsep
  obtain ⟨K, A, δ, hdisj, hMle, hscale⟩ := hR x₁ x₂ x₃ x₄ hsep
  exact multiplicity_of_disjoint_annuli (graphS 4 (boxFinset 4 (2 * R))) hβc_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) x₁ x₂ x₃ x₄ A δ hdisj hMle hscale

/-- The diagonal quadruple is never separated once `L ≥ 1`, so the diagonal obstruction of
`adc_4d_hmult_not_of_pointwise_ir` does not apply to the separated hypothesis. -/
lemma not_separated4_diag {S : Finset (Site 4)} {L : ℕ} (hL : 1 ≤ L) (x : {v // v ∈ S}) :
    ¬ Separated4 (fun a b : {v // v ∈ S} => supDist a.1 b.1) L x x x x := by
  intro h
  have h0 : supDist x.1 x.1 = 0 := supDist_eq_zero_iff.mpr rfl
  have := h.1
  simp only [h0] at this
  omega

end Box4

end Triviality
end Ising
end StatMech
