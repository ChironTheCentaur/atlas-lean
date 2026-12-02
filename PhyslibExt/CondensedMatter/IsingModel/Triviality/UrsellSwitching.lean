/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.MixedCurrentSwitching
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.ClusterFactorization
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.Simon

/-!
# Exact 4-Point Random-Current Switching, Lebowitz, ADC Decoupling, and Aizenman Tree-Graph Bounds

This module proves the core unconditional finite-graph random-current inequalities underlying
Aizenman's (1982) triviality theorem in `d ≥ 5` and the Aizenman–Duminil-Copin (2021) marginal
triviality theorem in `d = 4` on **any** finite ferromagnetic Ising graph `(V, G, β, J)` with
`β ≥ 0` and `J ≥ 0`, uniformly across **all** vertex quadruples `(x₁, x₂, x₃, x₄) : V⁴` (including
all 15 coincidence partitions):

1. **Exact Aizenman 4-point switching identity (`Section B`):**
   `U_4(x₁, x₂, x₃, x₄) = (-2 / Z(∅)²) * sourcePairConnSum (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃`,
   proved via a `ZMod 2` component-parity reduction (`1 - 1_{x₁↔x₂} - 1_{x₁↔x₃} - 1_{x₁↔x₄} =
   -2 · 1_{x₁↔x₂ ∧ x₁↔x₃ ∧ x₁↔x₄}`) and multigraph switching (`RandomCurrent.switching_card`).
2. **Lebowitz's inequality & Newman's 4th-moment Gaussian domination (`Section B`):**
   * `lebowitz_ursell4_nonpos`: `U_4(x₁, x₂, x₃, x₄) ≤ 0`.
   * `fourth_cumulant_eq_sum_ursell4` and `newman_fourth_moment_le_three_sq`: for every
     nonnegative weight `f : V → ℝ` and `S = ∑ x, f x * σ_x`,
     `⟨S⁴⟩ - 3 ⟨S²⟩² = ∑ f(x₁) f(x₂) f(x₃) f(x₄) U_4(x₁, x₂, x₃, x₄) ≤ 0`.
3. **Generalized cluster-complement factorization & GKS-II coupling monotonicity (`Section C`):**
   generalizes `ClusterFactorization.claim2_pairSum_factor` to an arbitrary right-current source
   set `B : Finset V` and proves `expectationJ G β (couplingIn J S) A ≤ expectationJ G β
   (couplingIn J T) A` for `S ⊆ T` via `griffiths_mono`.
4. **Aizenman–Duminil-Copin (2021, Appendix A.1) 4-current decoupling inequality (`Section D`):**
   using cluster-complement factorization on `K = C_{n₁ + n₂}(x₃)` and on the complement of `K`
   inside `(n₁, n₃)` combined with GKS-II monotonicity (with zero backbone machinery), proves:
   `sourcePairConnSum (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ · Z(∅)² ≤
     fourCurrentClusterIntersectSum (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃`.
5. **Aizenman (1982) tree-graph inequality (`Section E`):**
   by a union bound over intersection vertices `u ∈ V` and single-graph switching, deduces:
   `0 ≤ -U_4(x₁, x₂, x₃, x₄) ≤ 2 * ∑ u : V, ⟨σ_{x₁} σ_u⟩ ⟨σ_{x₂} σ_u⟩ ⟨σ_{x₃} σ_u⟩ ⟨σ_{x₄} σ_u⟩`.

## References

- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
- J. L. Lebowitz, *GHS and other inequalities*, Comm. Math. Phys. 35 (1974), 87–92.
- C. M. Newman, *Inequalities for Ising models and field theories which obey the Lee–Yang
  theorem*, Comm. Math. Phys. 41 (1975), 1–9.
-/

@[expose] public section

open Finset SimpleGraph BigOperators
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Criticality
open StatMech.Sharpness StatMech.Sharpness.FluxEdgeCopy StatMech.Sharpness.RandomCurrent

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. Pair/Quad Source Sets, Spin Products, and Basic Switching Lemmas -/

section BasicDefs

/-- Symmetric-difference pair source set `pairSrc x y = {x} ∆ {y}` (`∅` if `x = y`, `{x, y}`
if `x ≠ y`). -/
def pairSrc (x y : V) : Finset V := ({x} : Finset V) ∆ {y}

/-- Symmetric-difference quadruple source set `quadSrc x₁ x₂ x₃ x₄ =
pairSrc x₁ x₂ ∆ pairSrc x₃ x₄`. -/
def quadSrc (x₁ x₂ x₃ x₄ : V) : Finset V := pairSrc x₁ x₂ ∆ pairSrc x₃ x₄

omit [Fintype V] in
@[simp] lemma pairSrc_self (x : V) : pairSrc x x = ∅ := by
  simp [pairSrc]

omit [Fintype V] in
lemma pairSrc_comm (x y : V) : pairSrc x y = pairSrc y x :=
  symmDiff_comm ({x} : Finset V) {y}

omit [Fintype V] in
lemma pairSrc_of_ne {x y : V} (h : x ≠ y) : pairSrc x y = {x, y} := by
  ext v
  simp only [pairSrc, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h.symm⟩

omit [Fintype V] in
lemma pairSrc_symmDiff_pairSrc_left (x y z : V) :
    pairSrc x y ∆ pairSrc x z = pairSrc y z := by
  unfold pairSrc
  rw [symmDiff_comm ({x} : Finset V) {y}, symmDiff_assoc,
    ← symmDiff_assoc ({x} : Finset V) {x} {z}, symmDiff_self, bot_symmDiff]

omit [Fintype V] in
lemma quadSrc_symmDiff_pairSrc_12 (x₁ x₂ x₃ x₄ : V) :
    quadSrc x₁ x₂ x₃ x₄ ∆ pairSrc x₁ x₂ = pairSrc x₃ x₄ := by
  unfold quadSrc
  rw [symmDiff_comm (pairSrc x₁ x₂), symmDiff_symmDiff_cancel_right]

omit [Fintype V] in
lemma quadSrc_symmDiff_pairSrc_34 (x₁ x₂ x₃ x₄ : V) :
    quadSrc x₁ x₂ x₃ x₄ ∆ pairSrc x₃ x₄ = pairSrc x₁ x₂ := by
  unfold quadSrc
  exact symmDiff_symmDiff_cancel_right (pairSrc x₃ x₄) (pairSrc x₁ x₂)

omit [Fintype V] in
lemma quadSrc_symmDiff_pairSrc_13 (x₁ x₂ x₃ x₄ : V) :
    quadSrc x₁ x₂ x₃ x₄ ∆ pairSrc x₁ x₃ = pairSrc x₂ x₄ := by
  unfold quadSrc pairSrc
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

omit [Fintype V] in
lemma quadSrc_symmDiff_pairSrc_14 (x₁ x₂ x₃ x₄ : V) :
    quadSrc x₁ x₂ x₃ x₄ ∆ pairSrc x₁ x₄ = pairSrc x₂ x₃ := by
  unfold quadSrc pairSrc
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

omit [Fintype V] [DecidableEq V] in
lemma spin_sq_eq_one (s : ConfigSpace V) (x : V) : spin s x * spin s x = 1 := by
  unfold spin
  cases s x <;> norm_num

omit [Fintype V] in
lemma spinProd_symmDiff (A B : Finset V) (s : ConfigSpace V) :
    spinProd (A ∆ B) s = spinProd A s * spinProd B s := by
  have hdisj : Disjoint (A \ B) (B \ A) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hA : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hB : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hdisjA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hdisjB : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hAB : A ∆ B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hsq : spinProd (A ∩ B) s * spinProd (A ∩ B) s = 1 := by
    unfold spinProd
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ => spin_sq_eq_one s x
  unfold spinProd at hsq ⊢
  rw [hAB, Finset.prod_union hdisj]
  conv_rhs => arg 1; rw [hA, Finset.prod_union hdisjA]
  conv_rhs => arg 2; rw [hB, Finset.prod_union hdisjB]
  calc (∏ x ∈ A \ B, spin s x) * (∏ x ∈ B \ A, spin s x)
      = ((∏ x ∈ A \ B, spin s x) * (∏ x ∈ B \ A, spin s x)) *
          ((∏ x ∈ A ∩ B, spin s x) * (∏ x ∈ A ∩ B, spin s x)) := by rw [hsq, mul_one]
    _ = _ := by ring

omit [Fintype V] in
lemma spinProd_pairSrc (x y : V) (s : ConfigSpace V) :
    spinProd (pairSrc x y) s = spin s x * spin s y := by
  unfold pairSrc
  rw [spinProd_symmDiff]
  simp [spinProd]

omit [Fintype V] in
lemma spinProd_quadSrc (x₁ x₂ x₃ x₄ : V) (s : ConfigSpace V) :
    spinProd (quadSrc x₁ x₂ x₃ x₄) s =
      spin s x₁ * spin s x₂ * spin s x₃ * spin s x₄ := by
  unfold quadSrc
  rw [spinProd_symmDiff, spinProd_pairSrc, spinProd_pairSrc]
  ring

/-- Ferromagnetic Ising two-point correlation `⟨σ_x σ_y⟩_{G, β, J}`. -/
noncomputable def twoPt (β : ℝ) (J : Sym2 V → ℝ) (x y : V) : ℝ :=
  expectationJ G β J (pairSrc x y)

/-- Ferromagnetic Ising four-point correlation `⟨σ_{x₁} σ_{x₂} σ_{x₃} σ_{x₄}⟩_{G, β, J}`. -/
noncomputable def fourPt (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ x₃ x₄ : V) : ℝ :=
  expectationJ G β J (quadSrc x₁ x₂ x₃ x₄)

/-- The 4-point Ursell function (truncated 4-point correlation / 4th joint cumulant):
`U_4(x₁, x₂, x₃, x₄) = ⟨σ₁ σ₂ σ₃ σ₄⟩ - ⟨σ₁ σ₂⟩⟨σ₃ σ₄⟩ - ⟨σ₁ σ₃⟩⟨σ₂ σ₄⟩ - ⟨σ₁ σ₄⟩⟨σ₂ σ₃⟩`. -/
noncomputable def ursell4 (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ x₃ x₄ : V) : ℝ :=
  fourPt G β J x₁ x₂ x₃ x₄ -
    twoPt G β J x₁ x₂ * twoPt G β J x₃ x₄ -
    twoPt G β J x₁ x₃ * twoPt G β J x₂ x₄ -
    twoPt G β J x₁ x₄ * twoPt G β J x₂ x₃

lemma currentSum_empty_pos (β : ℝ) (J : Sym2 V → ℝ) :
    0 < currentSum G β J ∅ := by
  have hpart := partitionJ_eq_currentSum G β J
  have hpos := partitionJ_pos G β J
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card V) := by positivity
  nlinarith

omit [DecidableEq V] in
lemma weight_nonneg_of_ferro {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (m : Current V) :
    0 ≤ weight G β J m := by
  unfold weight
  exact Finset.prod_nonneg fun e he =>
    div_nonneg (pow_nonneg (mul_nonneg hβ (hJ e he)) _) (Nat.cast_nonneg _)

lemma currentSum_nonneg_of_ferro {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) :
    0 ≤ currentSum G β J A := by
  unfold currentSum
  refine tsum_nonneg fun m => ?_
  by_cases h : Sharpness.sources G (ofEdgeFun G m) = A
  · rw [ite_eq_left h]; exact weight_nonneg_of_ferro G hβ hJ _
  · rw [ite_eq_right h]

lemma twoPt_nonneg_of_ferro {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y : V) :
    0 ≤ twoPt G β J x y := by
  unfold twoPt
  rw [current_representation]
  exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ _)
    (currentSum_empty_pos G β J).le

/-- Uniform single-graph switching identity valid for **all** `u, v : V` (including `u = v`):
`sourcePairConnSum G β J B ∅ u v = Z(B ∆ pairSrc u v) · Z(pairSrc u v)`. -/
lemma sourcePairConnSum_pairSrc_eq_mul_currentSum (β : ℝ) (J : Sym2 V → ℝ)
    (B : Finset V) (u v : V) :
    sourcePairConnSum G β J B ∅ u v =
      currentSum G β J (B ∆ pairSrc u v) * currentSum G β J (pairSrc u v) := by
  by_cases huv : u = v
  · subst huv
    rw [pairSrc_self, show B ∆ (∅ : Finset V) = B from symmDiff_bot B]
    rw [← sourcePairSum_eq_mul]
    unfold sourcePairConnSum sourcePairSum
    refine tsum_congr fun pq => ?_
    have hrefl : CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u u :=
      SimpleGraph.Reachable.refl u
    simp [hrefl]
  · rw [pairSrc_of_ne huv]
    exact sourcePairConnSum_eq_mul_currentSum G β J B huv

end BasicDefs

/-! ## B. Exact Aizenman 4-Point Switching Identity, Lebowitz, and Newman 4th-Moment Bound -/

section FourPointSwitching

open Classical in
/-- Pointwise `ZMod 2` component-parity identity on a multigraph `m` with
`∂m = quadSrc x₁ x₂ x₃ x₄`:
`1 - 1_{x₁↔x₂} - 1_{x₁↔x₃} - 1_{x₁↔x₄} = -2 · 1_{x₁↔x₂ ∧ x₁↔x₃ ∧ x₁↔x₄}`,
holding uniformly for **all** `x₁, x₂, x₃, x₄ : V` (all 15 coincidence cases!). -/
lemma quadSrc_component_indicator_identity
    (m : ↥G.edgeFinset → ℕ) {x₁ x₂ x₃ x₄ : V}
    (hm : RandomCurrent.sources (endsM G m) univ = quadSrc x₁ x₂ x₃ x₄) :
    (1 : ℝ) -
      (if RandomCurrent.connK (endsM G m) univ x₁ x₂ then 1 else 0) -
      (if RandomCurrent.connK (endsM G m) univ x₁ x₃ then 1 else 0) -
      (if RandomCurrent.connK (endsM G m) univ x₁ x₄ then 1 else 0) =
    -2 * (if RandomCurrent.connK (endsM G m) univ x₁ x₂ ∧
        RandomCurrent.connK (endsM G m) univ x₁ x₃ ∧
        RandomCurrent.connK (endsM G m) univ x₁ x₄ then 1 else 0) := by
  set C := RandomCurrent.compOf (endsM G m) univ x₁
  have hsum_even : Even (∑ x ∈ C, RandomCurrent.degK (endsM G m) univ x) :=
    RandomCurrent.sum_deg_comp_even (endsM G m) univ (fun i _ => endsM_not_isDiag G m i) x₁
  have hsum_z2 : ((∑ x ∈ C, RandomCurrent.degK (endsM G m) univ x : ℕ) : ZMod 2) = 0 := by
    rcases hsum_even with ⟨k, hk⟩
    rw [hk, Nat.cast_add, CharTwo.add_self_eq_zero]
  have hz0 : ((#(C.filter fun x => x ∈ quadSrc x₁ x₂ x₃ x₄) : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_filter, Nat.cast_sum, ← hsum_z2, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hodd : Odd (RandomCurrent.degK (endsM G m) univ x)
    · have hq : x ∈ quadSrc x₁ x₂ x₃ x₄ := by
        rw [← hm]; exact RandomCurrent.mem_sources.mpr hodd
      rw [ite_eq_left hq]
      rcases hodd with ⟨k, hk⟩
      rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
        zero_mul, zero_add, Nat.cast_one]
    · have hq : x ∉ quadSrc x₁ x₂ x₃ x₄ := by
        rw [← hm]; intro h; exact hodd (RandomCurrent.mem_sources.mp h)
      rw [ite_eq_right hq]
      rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩
      rw [hk, Nat.cast_add, CharTwo.add_self_eq_zero, Nat.cast_zero]
  have hmem_zmod : ∀ v : V,
      (if v ∈ quadSrc x₁ x₂ x₃ x₄ then (1 : ZMod 2) else 0) =
      (if v = x₁ then (1 : ZMod 2) else 0) + (if v = x₂ then (1 : ZMod 2) else 0) +
      (if v = x₃ then (1 : ZMod 2) else 0) + (if v = x₄ then (1 : ZMod 2) else 0) := by
    intro v
    unfold quadSrc pairSrc
    simp only [Finset.mem_symmDiff, Finset.mem_singleton]
    have hxor : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if (P ∧ ¬Q) ∨ (Q ∧ ¬P) then (1 : ZMod 2) else 0) =
          (if P then 1 else 0) + (if Q then 1 else 0) := by
      intro P Q _ _
      by_cases hP : P <;> by_cases hQ : Q
      · simp only [hP, hQ, not_true_eq_false, and_false, or_self, ↓reduceIte]
        exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
      · simp only [hP, hQ, not_false_eq_true, and_true, false_and, or_false, ↓reduceIte, add_zero]
      · simp only [hP, hQ, not_false_eq_true, and_true, false_and, false_or, ↓reduceIte, zero_add]
      · simp only [hP, hQ, false_and, or_self, ↓reduceIte, add_zero]
    rw [hxor, hxor, hxor]; ring
  have hsum_zmod : ((#(C.filter fun x => x ∈ quadSrc x₁ x₂ x₃ x₄) : ℕ) : ZMod 2) =
      (if x₁ ∈ C then (1 : ZMod 2) else 0) + (if x₂ ∈ C then (1 : ZMod 2) else 0) +
      (if x₃ ∈ C then (1 : ZMod 2) else 0) + (if x₄ ∈ C then (1 : ZMod 2) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hcast : ∀ v ∈ C, ((if v ∈ quadSrc x₁ x₂ x₃ x₄ then 1 else 0 : ℕ) : ZMod 2) =
        (if v ∈ quadSrc x₁ x₂ x₃ x₄ then (1 : ZMod 2) else 0) := fun v _ => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcast]
    simp_rw [hmem_zmod, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hx1C : x₁ ∈ C := by
    simp only [C, RandomCurrent.mem_compOf]
    exact Relation.ReflTransGen.refl
  have hpar : (if x₂ ∈ C then (1 : ZMod 2) else 0) +
      (if x₃ ∈ C then (1 : ZMod 2) else 0) +
      (if x₄ ∈ C then (1 : ZMod 2) else 0) = 1 := by
    rw [hz0, ite_eq_left hx1C] at hsum_zmod
    have h1 : (1 : ZMod 2) + ((if x₂ ∈ C then (1 : ZMod 2) else 0) +
        (if x₃ ∈ C then (1 : ZMod 2) else 0) +
        (if x₄ ∈ C then (1 : ZMod 2) else 0)) = 0 := by
      linear_combination -hsum_zmod
    have h2 := congrArg ((1 : ZMod 2) + ·) h1
    simp only [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at h2
    exact h2
  have hc2 : RandomCurrent.connK (endsM G m) univ x₁ x₂ ↔ x₂ ∈ C :=
    (RandomCurrent.mem_compOf (ends := endsM G m) (K := univ) (u := x₁) (x := x₂)).symm
  have hc3 : RandomCurrent.connK (endsM G m) univ x₁ x₃ ↔ x₃ ∈ C :=
    (RandomCurrent.mem_compOf (ends := endsM G m) (K := univ) (u := x₁) (x := x₃)).symm
  have hc4 : RandomCurrent.connK (endsM G m) univ x₁ x₄ ↔ x₄ ∈ C :=
    (RandomCurrent.mem_compOf (ends := endsM G m) (K := univ) (u := x₁) (x := x₄)).symm
  simp only [hc2, hc3, hc4]
  by_cases h2 : x₂ ∈ C <;> by_cases h3 : x₃ ∈ C <;> by_cases h4 : x₄ ∈ C <;>
    simp only [h2, h3, h4, and_self, and_false, false_and, ↓reduceIte] at hpar ⊢ <;>
    first | (norm_num; done) | exact absurd hpar (by decide)

omit [DecidableEq V] in
private lemma connK_mono_univ (m : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m)) {a b : V}
    (h : RandomCurrent.connK (endsM G m) S a b) :
    RandomCurrent.connK (endsM G m) univ a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨i, _, ha, hb, hne⟩
      exact Relation.ReflTransGen.tail ih ⟨i, Finset.mem_univ i, ha, hb, hne⟩

/-- If a subset `S ⊆ univ` of edge copies has `sources S = pairSrc u v`, then `u ↔ v` in `univ`. -/
lemma connK_univ_of_sources_pairSrc (m : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m))
    {u v : V} (hS : RandomCurrent.sources (endsM G m) S = pairSrc u v) :
    RandomCurrent.connK (endsM G m) univ u v := by
  by_cases huv : u = v
  · subst huv; exact Relation.ReflTransGen.refl
  · have hSuv : RandomCurrent.sources (endsM G m) S = {u, v} := hS.trans (pairSrc_of_ne huv)
    have hu_odd : Odd (RandomCurrent.degK (endsM G m) S u) := by
      rw [← RandomCurrent.mem_sources, hSuv]; simp
    have hbdry : ∀ x, Odd (RandomCurrent.degK (endsM G m) S x) → x = u ∨ x = v := by
      intro x hx
      have hxmem : x ∈ RandomCurrent.sources (endsM G m) S := RandomCurrent.mem_sources.mpr hx
      rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hxmem
      exact hxmem
    have hconnS := RandomCurrent.path_exists (endsM G m) S
      (fun i _ => endsM_not_isDiag G m i) u v hu_odd hbdry huv
    exact connK_mono_univ G m S hconnS

open Classical in
/-- Uniform copy-switching cardinality identity valid for **all** `u, v : V` (including `u = v`). -/
lemma switching_card_pairSrc (m : ↥G.edgeFinset → ℕ) (B : Finset V)
    (hm : RandomCurrent.sources (endsM G m) univ = B) (u v : V) :
    ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
        RandomCurrent.sources (endsM G m) S = B ∆ pairSrc u v).card : ℝ) =
      ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
          RandomCurrent.sources (endsM G m) S = B).card : ℝ) *
        (if RandomCurrent.connK (endsM G m) univ u v then 1 else 0) := by
  by_cases huv : u = v
  · subst huv
    have hrefl : RandomCurrent.connK (endsM G m) univ u u := Relation.ReflTransGen.refl
    rw [pairSrc_self, show B ∆ (∅ : Finset V) = B from symmDiff_bot B, ite_eq_left hrefl, mul_one]
  · rw [pairSrc_of_ne huv,
      RandomCurrent.switching_card (endsM G m) Finset.univ
        (fun i _ => endsM_not_isDiag G m i) B hm huv]
    by_cases hc : RandomCurrent.connK (endsM G m) univ u v
    · simp only [ite_eq_left hc, mul_one]
    · simp only [ite_eq_right hc, mul_zero, Nat.cast_zero]

private lemma summable_norm_prod_of_bound {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    {h : α × β → ℝ} (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖)
    (hle : ∀ p : α × β, ‖h p‖ ≤ ‖f p.1‖ * ‖g p.2‖) : Summable fun p => ‖h p‖ :=
  (Summable.mul_of_nonneg hf hg (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)).of_nonneg_of_le (fun _ => norm_nonneg _) hle

private lemma summable_prod_of_norm_bound {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    {h : α × β → ℝ} (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖)
    (hle : ∀ p : α × β, ‖h p‖ ≤ ‖f p.1‖ * ‖g p.2‖) : Summable h :=
  Summable.of_norm (summable_norm_prod_of_bound hf hg hle)

private lemma tsum_mul_tsum_prod {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 :=
  Summable.tsum_mul_tsum hf.of_norm hg.of_norm
    (summable_prod_of_norm_bound hf hg fun _ => by rw [norm_mul])

private lemma mul_ite_mul_ite_eq {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℝ) :
    (a * (if P then 1 else 0)) * (b * (if Q then 1 else 0)) =
      (a * b) * (if P ∧ Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma edgecopy_pair_summable (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) :
    Summable (fun m : ↥G.edgeFinset → ℕ =>
      (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = B then 1 else 0))
        * weight G β J (ofEdgeFun G m)) := by
  have h1 : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0)) :=
    summable_mul_of_summable_norm
      (summable_norm_currentSum_summand G β J A)
      (summable_norm_currentSum_summand G β J B)
  have h2 : Summable (fun s : Σ m : (↥G.edgeFinset → ℕ), {p : ↥G.edgeFinset → ℕ // p ≤ m} =>
      (if Sharpness.sources G (ofEdgeFun G s.2.1) = A
          then weight G β J (ofEdgeFun G s.2.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) = B
          then weight G β J (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) else 0)) := by
    rw [← (pairEquivSigma (E := ↥G.edgeFinset)).summable_iff]
    exact h1.congr fun ⟨p, q⟩ => by
      simp only [Function.comp_apply, pairEquivSigma, Equiv.coe_fn_mk]
      have : (fun e => p e + q e - p e) = q := by funext e; omega
      rw [this]
  refine (h2.sigma).congr fun m => ?_
  rw [tsum_fintype, sourcePair_superposition_bridge G β J A B m]

open Classical in
private lemma edgecopy_conn_summable (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (u v : V) :
    Summable (fun m : ↥G.edgeFinset → ℕ =>
      (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = B then 1 else 0)
          * (if RandomCurrent.connK (endsM G m) univ u v then 1 else 0))
        * weight G β J (ofEdgeFun G m)) := by
  have h1 : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ((if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
              then weight G β J (ofEdgeFun G pq.2) else 0))
      * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v then 1 else 0)) :=
    summable_prod_of_norm_bound
      (summable_norm_weight_ofEdgeFun G β J)
      (summable_norm_weight_ofEdgeFun G β J)
      fun _ => norm_triple_le _ _ _ _ _
  have h2 : Summable (fun s : Σ m : (↥G.edgeFinset → ℕ), {p : ↥G.edgeFinset → ℕ // p ≤ m} =>
      ((if Sharpness.sources G (ofEdgeFun G s.2.1) = A
          then weight G β J (ofEdgeFun G s.2.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) = B
            then weight G β J (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) else 0))
      * (if CurrentConnected G (ofEdgeFun G s.1) u v then 1 else 0)) := by
    rw [← (pairEquivSigma (E := ↥G.edgeFinset)).summable_iff]
    exact h1.congr fun ⟨p, q⟩ => by
      simp only [Function.comp_apply, pairEquivSigma, Equiv.coe_fn_mk]
      have : (fun e => p e + q e - p e) = q := by funext e; omega
      rw [this]
  refine (h2.sigma).congr fun m => ?_
  rw [tsum_fintype]
  exact sourcePair_superposition_bridge_connK G β J A B m u v

private lemma copy_compl_sources' (m : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m)) :
    RandomCurrent.sources (endsM G m) (univ \ S) =
      RandomCurrent.sources (endsM G m) univ ∆ RandomCurrent.sources (endsM G m) S := by
  have heq : (univ \ S : Finset (Copy G m)) = univ ∆ S := by
    ext x; simp [Finset.mem_symmDiff]
  rw [heq, RandomCurrent.sources_symmDiff]

/-- **Exact Aizenman 4-point random-current switching identity (cleared-denominator form):**
for **all** `x₁, x₂, x₃, x₄ : V` (including all 15 coincidence cases) on any finite graph `G`:
`U_4(x₁, x₂, x₃, x₄) · Z(∅)² =`
`-2 · sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃`. -/
theorem ursell4_mul_Z_sq_eq_neg_two_sourcePairConnSum (β : ℝ) (J : Sym2 V → ℝ)
    (x₁ x₂ x₃ x₄ : V) :
    ursell4 G β J x₁ x₂ x₃ x₄ * (currentSum G β J ∅) ^ 2 =
      -2 * sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ := by
  classical
  set Z0 := currentSum G β J ∅
  have hZ0 : Z0 ≠ 0 := (currentSum_empty_pos G β J).ne'
  set B := quadSrc x₁ x₂ x₃ x₄
  have hLHS_clear : ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 2 =
      currentSum G β J B * Z0 -
      currentSum G β J (pairSrc x₁ x₂) * currentSum G β J (pairSrc x₃ x₄) -
      currentSum G β J (pairSrc x₁ x₃) * currentSum G β J (pairSrc x₂ x₄) -
      currentSum G β J (pairSrc x₁ x₄) * currentSum G β J (pairSrc x₂ x₃) := by
    unfold ursell4 fourPt twoPt
    simp only [current_representation]
    change (currentSum G β J B / Z0 -
      currentSum G β J (pairSrc x₁ x₂) / Z0 * (currentSum G β J (pairSrc x₃ x₄) / Z0) -
      currentSum G β J (pairSrc x₁ x₃) / Z0 * (currentSum G β J (pairSrc x₂ x₄) / Z0) -
      currentSum G β J (pairSrc x₁ x₄) / Z0 * (currentSum G β J (pairSrc x₂ x₃) / Z0)) * Z0 ^ 2 = _
    field_simp [hZ0]
  rw [hLHS_clear]
  have h12 : currentSum G β J (pairSrc x₁ x₂) * currentSum G β J (pairSrc x₃ x₄) =
      sourcePairConnSum G β J B ∅ x₁ x₂ := by
    rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, quadSrc_symmDiff_pairSrc_12, mul_comm]
  have h13 : currentSum G β J (pairSrc x₁ x₃) * currentSum G β J (pairSrc x₂ x₄) =
      sourcePairConnSum G β J B ∅ x₁ x₃ := by
    rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, quadSrc_symmDiff_pairSrc_13, mul_comm]
  have h14 : currentSum G β J (pairSrc x₁ x₄) * currentSum G β J (pairSrc x₂ x₃) =
      sourcePairConnSum G β J B ∅ x₁ x₄ := by
    rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, quadSrc_symmDiff_pairSrc_14, mul_comm]
  rw [h12, h13, h14, ← sourcePairSum_eq_mul, sourcePairSum_eq_edgecopy,
    sourcePairConnSum_eq_edgecopy, sourcePairConnSum_eq_edgecopy,
    sourcePairConnSum_eq_edgecopy, sourcePairConnSum_eq_edgecopy, ← tsum_mul_left]
  have hs0 := edgecopy_pair_summable G β J B ∅
  have hs2 := edgecopy_conn_summable G β J B ∅ x₁ x₂
  have hs3 := edgecopy_conn_summable G β J B ∅ x₁ x₃
  have hs4 := edgecopy_conn_summable G β J B ∅ x₁ x₄
  rw [← hs0.tsum_sub hs2, ← (hs0.sub hs2).tsum_sub hs3,
    ← ((hs0.sub hs2).sub hs3).tsum_sub hs4]
  refine tsum_congr fun m => ?_
  have hfactor :
      ((∑ S : Finset (Copy G m),
          (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
            * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)) *
          weight G β J (ofEdgeFun G m) -
        (∑ S : Finset (Copy G m),
          (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
            * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)
            * (if RandomCurrent.connK (endsM G m) univ x₁ x₂ then 1 else 0)) *
          weight G β J (ofEdgeFun G m) -
        (∑ S : Finset (Copy G m),
          (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
            * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)
            * (if RandomCurrent.connK (endsM G m) univ x₁ x₃ then 1 else 0)) *
          weight G β J (ofEdgeFun G m) -
        (∑ S : Finset (Copy G m),
          (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
            * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)
            * (if RandomCurrent.connK (endsM G m) univ x₁ x₄ then 1 else 0)) *
          weight G β J (ofEdgeFun G m)) =
      ((∑ S : Finset (Copy G m),
          (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
            * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)) *
        ((1 : ℝ) -
          (if RandomCurrent.connK (endsM G m) univ x₁ x₂ then 1 else 0) -
          (if RandomCurrent.connK (endsM G m) univ x₁ x₃ then 1 else 0) -
          (if RandomCurrent.connK (endsM G m) univ x₁ x₄ then 1 else 0))) *
        weight G β J (ofEdgeFun G m) := by
    simp_rw [← Finset.sum_mul]
    ring
  rw [hfactor, ← mul_assoc]
  congr 1
  by_cases hm : RandomCurrent.sources (endsM G m) univ = B
  · rw [quadSrc_component_indicator_identity G m hm]
    have hLcard : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = B).card : ℝ) := by
      rw [Finset.powerset_univ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [copy_compl_sources', hm]
      by_cases hS : RandomCurrent.sources (endsM G m) S = B
      · simp [hS]
      · simp [hS]
    have hRcard : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = pairSrc x₁ x₂ then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = pairSrc x₃ x₄ then 1 else 0)
          * (if RandomCurrent.connK (endsM G m) univ x₁ x₃ then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = B ∆ pairSrc x₃ x₄).card : ℝ) *
          (if RandomCurrent.connK (endsM G m) univ x₁ x₃ then 1 else 0) := by
      rw [← Finset.sum_mul, Finset.powerset_univ, Finset.card_filter, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [copy_compl_sources', hm, quadSrc_symmDiff_pairSrc_34]
      by_cases hS : RandomCurrent.sources (endsM G m) S = pairSrc x₁ x₂
      · rw [hS, quadSrc_symmDiff_pairSrc_12]; simp
      · simp [hS]
    rw [hLcard, hRcard, switching_card_pairSrc G m B hm x₃ x₄]
    by_cases h12c : RandomCurrent.connK (endsM G m) univ x₁ x₂ <;>
      by_cases h13c : RandomCurrent.connK (endsM G m) univ x₁ x₃ <;>
      by_cases h14c : RandomCurrent.connK (endsM G m) univ x₁ x₄
    · have h34c : RandomCurrent.connK (endsM G m) univ x₃ x₄ :=
        (RandomCurrent.connK_symm _ _ h13c).trans h14c
      simp [h12c, h13c, h14c, h34c]; ring
    · have hn34 : ¬ RandomCurrent.connK (endsM G m) univ x₃ x₄ := fun h34 =>
        h14c (h13c.trans h34)
      simp [h12c, h13c, h14c, hn34]
    · simp [h12c, h13c, h14c]
    · simp [h12c, h13c, h14c]
    · have hpar := quadSrc_component_indicator_identity G m hm
      simp [h12c, h13c, h14c] at hpar
    · have hn34 : ¬ RandomCurrent.connK (endsM G m) univ x₃ x₄ := fun h34 =>
        h14c (h13c.trans h34)
      simp [h12c, h13c, h14c, hn34]
    · simp [h12c, h13c, h14c]
    · simp [h12c, h13c, h14c]
  · have hL0 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : RandomCurrent.sources (endsM G m) S = B
      · have hne : RandomCurrent.sources (endsM G m) (univ \ S) ≠ ∅ := by
          rw [copy_compl_sources', hS]
          intro h0; exact hm (symmDiff_eq_bot.mp h0)
        simp [hne]
      · simp [hS]
    have hR0 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = pairSrc x₁ x₂ then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = pairSrc x₃ x₄ then 1 else 0)
          * (if RandomCurrent.connK (endsM G m) univ x₁ x₃ then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : RandomCurrent.sources (endsM G m) S = pairSrc x₁ x₂
      · have hne : RandomCurrent.sources (endsM G m) (univ \ S) ≠ pairSrc x₃ x₄ := by
          rw [copy_compl_sources', hS]
          intro hEq
          apply hm
          have h1 := congrArg (fun X : Finset V => X ∆ pairSrc x₁ x₂) hEq
          simp only [symmDiff_symmDiff_cancel_right] at h1
          rw [h1, symmDiff_comm (pairSrc x₃ x₄)]
          rfl
        simp [hne]
      · simp [hS]
    rw [hL0, hR0]; ring

/-- **Exact Aizenman 4-point switching identity (normalized form):**
`U_4(x₁, x₂, x₃, x₄) = -2 * sourcePairConnSum (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ / Z(∅)²`. -/
theorem ursell4_eq_neg_two_connProb (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ x₃ x₄ : V) :
    ursell4 G β J x₁ x₂ x₃ x₄ =
      -2 * sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ /
        (currentSum G β J ∅) ^ 2 := by
  have hZ : (currentSum G β J ∅) ^ 2 ≠ 0 := pow_ne_zero 2 (currentSum_empty_pos G β J).ne'
  rw [eq_div_iff hZ]
  exact ursell4_mul_Z_sq_eq_neg_two_sourcePairConnSum G β J x₁ x₂ x₃ x₄

/-- **Lebowitz's inequality (1974):**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`) and all
`x₁, x₂, x₃, x₄ : V`, the 4-point Ursell function is nonpositive: `U_4(x₁, x₂, x₃, x₄) ≤ 0`. -/
theorem lebowitz_ursell4_nonpos {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) :
    ursell4 G β J x₁ x₂ x₃ x₄ ≤ 0 := by
  classical
  rw [ursell4_eq_neg_two_connProb]
  have hconn_nn : 0 ≤ sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ := by
    unfold sourcePairConnSum
    refine tsum_nonneg fun pq => ?_
    have hw1 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x₁ x₂
        then weight G β J (ofEdgeFun G pq.1) else 0) := by
      split_ifs
      · exact weight_nonneg_of_ferro G hβ hJ _
      · exact le_rfl
    have hw2 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.2) = pairSrc x₃ x₄
        then weight G β J (ofEdgeFun G pq.2) else 0) := by
      split_ifs
      · exact weight_nonneg_of_ferro G hβ hJ _
      · exact le_rfl
    have hc : 0 ≤ (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) x₁ x₃
        then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg hw1 hw2) hc
  have hden : 0 < (currentSum G β J ∅) ^ 2 := pow_pos (currentSum_empty_pos G β J) 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

/-- Exact 4th cumulant expansion of a weighted spin observable `S(σ) = ∑ x, f x * σ_x`:
`⟨S⁴⟩ - 3 ⟨S²⟩² = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, f x₁ f x₂ f x₃ f x₄ U_4(x₁, x₂, x₃, x₄)`. -/
theorem fourth_cumulant_eq_sum_ursell4 (β : ℝ) (J : Sym2 V → ℝ) (f : V → ℝ) :
    ((∑ s : ConfigSpace V, (∑ x : V, f x * spin s x) ^ 4 * boltzmannJ G β J s) /
        partitionJ G β J) -
      3 * ((∑ s : ConfigSpace V, (∑ x : V, f x * spin s x) ^ 2 * boltzmannJ G β J s) /
        partitionJ G β J) ^ 2 =
    ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      f x₁ * f x₂ * f x₃ * f x₄ * ursell4 G β J x₁ x₂ x₃ x₄ := by
  have hpow2 : ∀ s : ConfigSpace V,
      (∑ x : V, f x * spin s x) ^ 2 =
        ∑ x₁ : V, ∑ x₂ : V, f x₁ * f x₂ * spinProd (pairSrc x₁ x₂) s := by
    intro s
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [spinProd_pairSrc]; ring
  have hS2 : (∑ s : ConfigSpace V, (∑ x : V, f x * spin s x) ^ 2 * boltzmannJ G β J s) /
      partitionJ G β J =
      ∑ x₁ : V, ∑ x₂ : V, f x₁ * f x₂ * twoPt G β J x₁ x₂ := by
    simp_rw [hpow2, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ConfigSpace V)))]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    unfold twoPt expectationJ
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hS4 : (∑ s : ConfigSpace V, (∑ x : V, f x * spin s x) ^ 4 * boltzmannJ G β J s) /
      partitionJ G β J =
      ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
        f x₁ * f x₂ * f x₃ * f x₄ * fourPt G β J x₁ x₂ x₃ x₄ := by
    have hpow4 : ∀ s : ConfigSpace V,
        (∑ x : V, f x * spin s x) ^ 4 =
          ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
            f x₁ * f x₂ * f x₃ * f x₄ * spinProd (quadSrc x₁ x₂ x₃ x₄) s := by
      intro s
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hpow2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₄ _ => ?_
      rw [spinProd_pairSrc, spinProd_pairSrc, spinProd_quadSrc]; ring
    simp_rw [hpow4, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ConfigSpace V)))]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    unfold fourPt expectationJ
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hS4, hS2]
  have hsq : (∑ x₁ : V, ∑ x₂ : V, f x₁ * f x₂ * twoPt G β J x₁ x₂) ^ 2 =
      ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
        f x₁ * f x₂ * f x₃ * f x₄ * (twoPt G β J x₁ x₂ * twoPt G β J x₃ x₄) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    ring
  have h13 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      f x₁ * f x₂ * f x₃ * f x₄ * (twoPt G β J x₁ x₃ * twoPt G β J x₂ x₄)) =
      ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
        f x₁ * f x₂ * f x₃ * f x₄ * (twoPt G β J x₁ x₂ * twoPt G β J x₃ x₄) := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    ring
  have h14 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      f x₁ * f x₂ * f x₃ * f x₄ * (twoPt G β J x₁ x₄ * twoPt G β J x₂ x₃)) =
      ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
        f x₁ * f x₂ * f x₃ * f x₄ * (twoPt G β J x₁ x₂ * twoPt G β J x₃ x₄) := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    calc (∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
            f x₁ * f x₂ * f x₃ * f x₄ * (twoPt G β J x₁ x₄ * twoPt G β J x₂ x₃))
        = ∑ x₂ : V, ∑ x₄ : V, ∑ x₃ : V,
            f x₁ * f x₂ * f x₃ * f x₄ * (twoPt G β J x₁ x₄ * twoPt G β J x₂ x₃) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x₄ : V, ∑ x₂ : V, ∑ x₃ : V,
            f x₁ * f x₂ * f x₃ * f x₄ * (twoPt G β J x₁ x₄ * twoPt G β J x₂ x₃) :=
          Finset.sum_comm
      _ = ∑ x₄ : V, ∑ x₂ : V, ∑ x₃ : V,
            f x₁ * f x₄ * f x₂ * f x₃ * (twoPt G β J x₁ x₄ * twoPt G β J x₂ x₃) := by
          refine Finset.sum_congr rfl fun x₄ _ => Finset.sum_congr rfl fun x₂ _ =>
            Finset.sum_congr rfl fun x₃ _ => ?_; ring
  unfold ursell4
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h13, h14, hsq]
  ring

/-- **Newman's 4th-moment Gaussian domination inequality (1975):**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`) and nonnegative weight
`f : V → ℝ`, the block spin `S = ∑ x, f x * σ_x` satisfies `⟨S⁴⟩ ≤ 3 ⟨S²⟩²`. -/
theorem newman_fourth_moment_le_three_sq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ s : ConfigSpace V, (∑ x : V, f x * spin s x) ^ 4 * boltzmannJ G β J s) /
        partitionJ G β J ≤
      3 * ((∑ s : ConfigSpace V, (∑ x : V, f x * spin s x) ^ 2 * boltzmannJ G β J s) /
        partitionJ G β J) ^ 2 := by
  have hdiff := fourth_cumulant_eq_sum_ursell4 G β J f
  have hle : ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      f x₁ * f x₂ * f x₃ * f x₄ * ursell4 G β J x₁ x₂ x₃ x₄ ≤ 0 := by
    refine Finset.sum_nonpos fun x₁ _ => Finset.sum_nonpos fun x₂ _ =>
      Finset.sum_nonpos fun x₃ _ => Finset.sum_nonpos fun x₄ _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (mul_nonneg (hf x₁) (hf x₂)) (hf x₃)) (hf x₄))
      (lebowitz_ursell4_nonpos G hβ hJ x₁ x₂ x₃ x₄)
  linarith

end FourPointSwitching

/-! ## C. Generalized Cluster Factorization & GKS-II Subgraph Monotonicity -/

section GeneralizedClusterFactorization

open Classical in
/-- General double-current event sum `∑_{∂n₁ = A, ∂n₂ = B} w(n₁) w(n₂) 1_{P(n₁ + n₂)}`. -/
noncomputable def doubleCurrentEventSum (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] : ℝ :=
  ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
    (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = B then weight G β J (ofEdgeFun G pq.2) else 0)
      * (if P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0)

/-- Summand of the outside double-current sum with an arbitrary right-current source set `B`. -/
noncomputable def contextSummandB (β : ℝ) (J : Sym2 V → ℝ) (S B : Finset V)
    (P : Current V → Prop) [DecidablePred P]
    (bn : ({i : ↥G.edgeFinset // ¬ isIn G S i} → ℕ) × (↥G.edgeFinset → ℕ)) : ℝ :=
  (if Sharpness.sources G (ofEdgeFun G (bFull G S bn.1)) = ∅
      then weight G β J (ofEdgeFun G (bFull G S bn.1)) else 0)
    * (if Sharpness.sources G (ofEdgeFun G bn.2) = B
          then weight G β J (ofEdgeFun G bn.2) else 0)
    * (if P (fun e => ofEdgeFun G (bFull G S bn.1) e + ofEdgeFun G bn.2 e) then 1 else 0)

private lemma summand_factor_rightB (β : ℝ) (J : Sym2 V → ℝ) (S B : Finset V)
    (P : Current V → Prop) [DecidablePred P]
    (H1 : ∀ m, P m → NoCrossing G m S)
    (H2 : ∀ m m' : Current V,
      (∀ i ∈ G.edgeFinset, ¬ edgeInside S i → m i = m' i) → (P m ↔ P m'))
    (A : Finset V) (hAS : A ⊆ S)
    (a : {i : ↥G.edgeFinset // isIn G S i} → ℕ)
    (b : {i : ↥G.edgeFinset // ¬ isIn G S i} → ℕ)
    (n₂ : ↥G.edgeFinset → ℕ) :
    (if Sharpness.sources G (ofEdgeFun G (reEdge G S (a, b))) = A
        then weight G β J (ofEdgeFun G (reEdge G S (a, b))) else 0)
      * (if Sharpness.sources G (ofEdgeFun G n₂) = B
            then weight G β J (ofEdgeFun G n₂) else 0)
      * (if P (fun e => ofEdgeFun G (reEdge G S (a, b)) e + ofEdgeFun G n₂ e) then 1 else 0)
    = factorSummand G β J S A a * contextSummandB G β J S B P (b, n₂) := by
  unfold factorSummand contextSummandB
  have hP : P (fun e => ofEdgeFun G (reEdge G S (a, b)) e + ofEdgeFun G n₂ e)
      ↔ P (fun e => ofEdgeFun G (bFull G S b) e + ofEdgeFun G n₂ e) := by
    apply H2
    intro i _ hi
    have : ofEdgeFun G (reEdge G S (a, b)) i = ofEdgeFun G (bFull G S b) i := by
      unfold ofEdgeFun
      by_cases h : i ∈ G.edgeFinset
      · rw [dite_eq_left h, dite_eq_left h, reEdge_eq_add, aFull,
          dite_eq_right (by unfold isIn; exact hi), zero_add]
      · rw [dite_eq_right h, dite_eq_right h]
    rw [this]
  by_cases hev : P (fun e => ofEdgeFun G (bFull G S b) e + ofEdgeFun G n₂ e)
  · rw [ite_eq_left hev, ite_eq_left (hP.mpr hev), mul_one, mul_one]
    have hncross : NoCrossing G
        (fun e => ofEdgeFun G (reEdge G S (a, b)) e + ofEdgeFun G n₂ e) S :=
      H1 _ (hP.mpr hev)
    have hcross : ∀ i : ↥G.edgeFinset, 1 ≤ bFull G S b i → edgeInside Sᶜ (i : Sym2 V) := by
      intro i hipos
      have hsuper : 1 ≤ (fun e => ofEdgeFun G (reEdge G S (a, b)) e + ofEdgeFun G n₂ e) i.1 := by
        have hge : bFull G S b i ≤ ofEdgeFun G (reEdge G S (a, b)) i.1 := by
          rw [show ofEdgeFun G (reEdge G S (a, b)) i.1 = reEdge G S (a, b) i from by
            unfold ofEdgeFun; rw [dite_eq_left i.2]]
          rw [reEdge_eq_add]; omega
        simp only; omega
      rcases hncross _ i.2 hsuper with hi | hi
      · exfalso
        have hni : ¬ isIn G S i := by
          intro hii; unfold bFull at hipos; rw [dite_eq_left hii] at hipos; omega
        exact hni hi
      · exact hi
    have haS : Sharpness.sources G (ofEdgeFun G (aFull G S a)) ⊆ S := sources_aFull_subset G S a
    have hbSc : Sharpness.sources G (ofEdgeFun G (bFull G S b)) ⊆ Sᶜ :=
      sources_bFull_subset_compl G S b hcross
    have hdisj : Disjoint (Sharpness.sources G (ofEdgeFun G (aFull G S a)))
        (Sharpness.sources G (ofEdgeFun G (bFull G S b))) := by
      refine Finset.disjoint_left.mpr fun v hva hvb => ?_
      exact (Finset.mem_compl.mp (hbSc hvb)) (haS hva)
    rw [sources_reEdge_split]
    by_cases hcon : Sharpness.sources G (ofEdgeFun G (aFull G S a)) ∆
        Sharpness.sources G (ofEdgeFun G (bFull G S b)) = A
    · have hunion : Sharpness.sources G (ofEdgeFun G (aFull G S a)) ∪
          Sharpness.sources G (ofEdgeFun G (bFull G S b)) = A := by
        rw [← hcon, ← (symmDiff_eq_union_iff _ _).mpr hdisj]
      have hbempty : Sharpness.sources G (ofEdgeFun G (bFull G S b)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hvb
        exact (Finset.mem_compl.mp (hbSc hvb)) (hAS (hunion ▸ Finset.mem_union_right _ hvb))
      have haval : Sharpness.sources G (ofEdgeFun G (aFull G S a)) = A := by
        rw [← hunion, hbempty, Finset.union_empty]
      rw [ite_eq_left hcon, ite_eq_left haval, ite_eq_left hbempty, weight_reEdge_split]; ring
    · rw [ite_eq_right hcon]
      by_cases haval : Sharpness.sources G (ofEdgeFun G (aFull G S a)) = A
      · by_cases hbempty : Sharpness.sources G (ofEdgeFun G (bFull G S b)) = ∅
        · exfalso; apply hcon; rw [haval, hbempty]; simp
        · rw [ite_eq_right hbempty]; ring
      · rw [ite_eq_right haval]; ring
  · rw [ite_eq_right hev, ite_eq_right (fun h => hev (hP.mp h))]; ring

private lemma summable_contextSummandB (β : ℝ) (J : Sym2 V → ℝ) (S B : Finset V)
    (P : Current V → Prop) [DecidablePred P] :
    Summable (contextSummandB G β J S B P) :=
  summable_prod_of_norm_bound
    (summable_norm_weight_bFull G β J S)
    (summable_norm_weight_ofEdgeFun G β J)
    fun _ => norm_triple_le _ _ _ _ _

private lemma summable_factor_contextB (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] :
    Summable (fun abn : ({i : ↥G.edgeFinset // isIn G S i} → ℕ) ×
        (({i : ↥G.edgeFinset // ¬ isIn G S i} → ℕ) × (↥G.edgeFinset → ℕ)) =>
      factorSummand G β J S A abn.1 * contextSummandB G β J S B P abn.2) := by
  have hfn : Summable (fun a => ‖factorSummand G β J S A a‖) :=
    (summable_norm_weight_aFull G β J S).of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_factorSummand_le G β J S A)
  have hgn : Summable (fun bn => ‖contextSummandB G β J S B P bn‖) :=
    summable_norm_prod_of_bound
      (summable_norm_weight_bFull G β J S)
      (summable_norm_weight_ofEdgeFun G β J)
      fun _ => norm_triple_le _ _ _ _ _
  exact summable_mul_of_summable_norm hfn hgn

/-- **Generalized cluster-complement factorization for arbitrary right-current source set `B`:**
if `P` forces `NoCrossing G m S` and depends only on edges outside `S`, then for any `A ⊆ S`
and **any** `B : Finset V`,
`doubleCurrentEventSum G β J A B P = ⟨σ_A⟩_{J|S} · doubleCurrentEventSum G β J ∅ B P`. -/
theorem doubleCurrentEventSum_factor_rightB (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V)
    (P : Current V → Prop) [DecidablePred P]
    (H1 : ∀ m, P m → NoCrossing G m S)
    (H2 : ∀ m m' : Current V,
      (∀ i ∈ G.edgeFinset, ¬ edgeInside S i → m i = m' i) → (P m ↔ P m'))
    (hAS : A ⊆ S) :
    doubleCurrentEventSum G β J A B P =
      expectationJ G β (couplingIn J S) A * doubleCurrentEventSum G β J ∅ B P := by
  classical
  have hfac : ∀ X : Finset V, X ⊆ S →
      doubleCurrentEventSum G β J X B P =
        currentSum G β (couplingIn J S) X *
          (∑' bn : ({i : ↥G.edgeFinset // ¬ isIn G S i} → ℕ) × (↥G.edgeFinset → ℕ),
            contextSummandB G β J S B P bn) := by
    intro X hXS
    unfold doubleCurrentEventSum
    set E := Equiv.piEquivPiSubtypeProd (isIn G S) (fun _ : ↥G.edgeFinset => ℕ)
    set E' := E.prodCongr (Equiv.refl (↥G.edgeFinset → ℕ))
    rw [← E'.symm.tsum_eq]
    have hsummand : ∀ pq : (({i : ↥G.edgeFinset // isIn G S i} → ℕ)
          × ({i : ↥G.edgeFinset // ¬ isIn G S i} → ℕ)) × (↥G.edgeFinset → ℕ),
        ((if Sharpness.sources G (ofEdgeFun G (E'.symm pq).1) = X
            then weight G β J (ofEdgeFun G (E'.symm pq).1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G (E'.symm pq).2) = B
                  then weight G β J (ofEdgeFun G (E'.symm pq).2) else 0)
            * (if P (fun e => ofEdgeFun G (E'.symm pq).1 e + ofEdgeFun G (E'.symm pq).2 e)
                  then 1 else 0))
          = factorSummand G β J S X pq.1.1 * contextSummandB G β J S B P (pq.1.2, pq.2) := by
      rintro ⟨⟨a, b⟩, n₂⟩
      exact summand_factor_rightB G β J S B P H1 H2 X hXS a b n₂
    rw [tsum_congr hsummand]
    rw [show (∑' pq : (({i : ↥G.edgeFinset // isIn G S i} → ℕ)
              × ({i : ↥G.edgeFinset // ¬ isIn G S i} → ℕ)) × (↥G.edgeFinset → ℕ),
            factorSummand G β J S X pq.1.1 * contextSummandB G β J S B P (pq.1.2, pq.2))
          = ∑' pq, (fun abn =>
              factorSummand G β J S X abn.1 * contextSummandB G β J S B P abn.2)
              (Equiv.prodAssoc _ _ _ pq) from rfl]
    rw [(Equiv.prodAssoc _ _ _).tsum_eq (fun abn =>
      factorSummand G β J S X abn.1 * contextSummandB G β J S B P abn.2)]
    rw [← Summable.tsum_mul_tsum (summable_factorSummand G β J S X)
      (summable_contextSummandB G β J S B P) (summable_factor_contextB G β J S X B P),
      currentSum_couplingIn_eq]
    rfl
  rw [hfac A hAS, hfac ∅ (Finset.empty_subset S), current_representation]
  have hZ : currentSum G β (couplingIn J S) ∅ ≠ 0 := (currentSum_empty_pos G β (couplingIn J S)).ne'
  field_simp [hZ]

/-- **GKS-II subgraph monotonicity for `couplingIn J S`:**
for any finite ferromagnetic graph `(G, β, J)` (`β ≥ 0, J ≥ 0`) and `S ⊆ T`,
`⟨σ_A⟩_{J|S} ≤ ⟨σ_A⟩_{J|T}` for every `A : Finset V`. -/
theorem expectationJ_couplingIn_mono {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {S T : Finset V} (hST : S ⊆ T) (A : Finset V) :
    expectationJ G β (couplingIn J S) A ≤ expectationJ G β (couplingIn J T) A := by
  classical
  have hbridge : ∀ U : Finset V,
      expectationJ G β (couplingIn J U) A =
        expJ (G.edgeFinset.filter (edgeInside U)) (fun e => β * J e) 0 (spinProd A) := by
    intro U
    have hboltz : ∀ s : ConfigSpace V,
        boltzmannJ G β (couplingIn J U) s =
          wJ (G.edgeFinset.filter (edgeInside U)) (fun e => β * J e) 0 s := by
      intro s
      unfold boltzmannJ wJ couplingIn
      congr 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hi : edgeInside U e
      · simp only [ite_eq_left hi]; ring
      · simp only [ite_eq_right hi, zero_mul, mul_zero]
    unfold expectationJ partitionJ expJ ZJ
    simp_rw [hboltz]
  rw [hbridge S, hbridge T]
  refine griffiths_mono (G.edgeFinset.filter (edgeInside S))
    (G.edgeFinset.filter (edgeInside T)) (fun e => β * J e) 0 ?_ ?_ (fun _ => le_rfl) ?_ A
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, fun v hv => hST (he.2 v hv)⟩
  · intro e he
    rw [Finset.mem_filter] at he
    exact mul_nonneg hβ (hJ e he.1)
  · intro e he _
    rw [Finset.mem_filter] at he
    exact G.not_isDiag_of_mem_edgeFinset he.1

end GeneralizedClusterFactorization

/-! ## D. ADC (2021, Appendix A.1) Four-Current Decoupling Inequality -/

section ADCDecoupling

open Classical in
/-- Set of vertices in `V` not connected to any vertex of `K` in current `m`. -/
noncomputable def notConnCompSet (m : Current V) (K : Finset V) : Finset V :=
  Finset.univ.filter fun v => ∀ w ∈ K, ¬ CurrentConnected G m w v

omit [DecidableRel G.Adj] in
open Classical in
lemma mem_notConnCompSet {m : Current V} {K : Finset V} {v : V} :
    v ∈ notConnCompSet G m K ↔ ∀ w ∈ K, ¬ CurrentConnected G m w v := by
  simp [notConnCompSet]

omit [DecidableRel G.Adj] in
lemma notConnCompSet_subset_compl (m : Current V) (K : Finset V) :
    notConnCompSet G m K ⊆ Kᶜ := by
  intro v hv
  rw [Finset.mem_compl]
  intro hvK
  exact (mem_notConnCompSet G).mp hv v hvK (SimpleGraph.Reachable.refl v)

lemma noCrossing_of_notConnCompSet (m : Current V) (K T : Finset V)
    (hev : notConnCompSet G m K = T) : NoCrossing G m T := by
  intro e he hpos
  obtain ⟨⟨u, v⟩, huv⟩ := e.exists_rep
  subst huv
  have hadj : G.Adj u v := by rw [mem_edgeFinset, mem_edgeSet] at he; exact he
  by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
  · left; intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
  · exfalso
    have hconn_uv : CurrentConnected G m u v := Adj.reachable ⟨hadj, hpos⟩
    have hvnot : ¬ (∀ w ∈ K, ¬ CurrentConnected G m w v) := fun hc =>
      hv (hev ▸ (mem_notConnCompSet G).mpr hc)
    push Not at hvnot
    obtain ⟨w, hwK, hwv⟩ := hvnot
    have hwu : CurrentConnected G m w u := SimpleGraph.Reachable.trans hwv hconn_uv.symm
    exact (mem_notConnCompSet G).mp (hev ▸ hu) w hwK hwu
  · exfalso
    have hconn_vu : CurrentConnected G m v u :=
      Adj.reachable ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩
    have hunot : ¬ (∀ w ∈ K, ¬ CurrentConnected G m w u) := fun hc =>
      hu (hev ▸ (mem_notConnCompSet G).mpr hc)
    push Not at hunot
    obtain ⟨w, hwK, hwu⟩ := hunot
    have hwv : CurrentConnected G m w v := SimpleGraph.Reachable.trans hwu hconn_vu.symm
    exact (mem_notConnCompSet G).mp (hev ▸ hv) w hwK hwv
  · right; intro w hw; rw [Finset.mem_compl]; rw [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> assumption

lemma notConnCompSet_congr (m m' : Current V) (K T : Finset V) (hKT : Disjoint K T)
    (hev : notConnCompSet G m K = T)
    (hagree : ∀ i ∈ G.edgeFinset, ¬ edgeInside T i → m i = m' i) :
    notConnCompSet G m' K = T := by
  have hnm : NoCrossing G m T := noCrossing_of_notConnCompSet G m K T hev
  have hnm' : NoCrossing G m' T := noCrossing_congr G m m' T hnm hagree
  have hsub := currentSubgraph_restrictCompl_congr G m m' T hagree
  rw [← hev]
  ext v
  rw [mem_notConnCompSet, mem_notConnCompSet]
  by_cases hv : v ∈ T
  · constructor <;> intro _ w hwK
    · exact not_currentConnected_in_S G m T hnm w (Finset.disjoint_left.mp hKT hwK) v (hev ▸ hv)
    · exact not_currentConnected_in_S G m' T hnm' w (Finset.disjoint_left.mp hKT hwK) v (hev ▸ hv)
  · constructor <;> intro h w hwK
    · have hwT : w ∉ T := Finset.disjoint_left.mp hKT hwK
      rw [currentConnected_iff_compl G m T hnm w v hwT]
      unfold CurrentConnected; rw [hsub]
      change ¬ CurrentConnected G (restrictTo m' Tᶜ) w v
      rw [← currentConnected_iff_compl G m' T hnm' w v hwT]
      exact h w hwK
    · have hwT : w ∉ T := Finset.disjoint_left.mp hKT hwK
      rw [currentConnected_iff_compl G m' T hnm' w v hwT]
      unfold CurrentConnected; rw [← hsub]
      change ¬ CurrentConnected G (restrictTo m Tᶜ) w v
      rw [← currentConnected_iff_compl G m T hnm w v hwT]
      exact h w hwK

/-- If `∂n₁ = pairSrc u v`, then `u ↔ v` in `n₁ + n₂`. -/
lemma currentConnected_of_sources_pairSrc (p q : ↥G.edgeFinset → ℕ) {u v : V}
    (hp : Sharpness.sources G (ofEdgeFun G p) = pairSrc u v) :
    CurrentConnected G (fun e => ofEdgeFun G p e + ofEdgeFun G q e) u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · have hconn_p : CurrentConnected G (ofEdgeFun G p) u v := by
      rw [← connK_univ_iff G p u v]
      have hsrc : RandomCurrent.sources (endsM G p) univ = pairSrc u v := by
        rw [sources_eq, profileFlux_univ]; exact hp
      exact connK_univ_of_sources_pairSrc G p univ hsrc
    have hle : currentSubgraph G (ofEdgeFun G p) ≤
        currentSubgraph G (fun e => ofEdgeFun G p e + ofEdgeFun G q e) :=
      fun a b hab => ⟨hab.1, le_trans hab.2 (Nat.le_add_right _ _)⟩
    exact hconn_p.mono hle

lemma summable_doubleCurrentEvent (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] :
    Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
              then weight G β J (ofEdgeFun G pq.2) else 0)
        * (if P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0)) :=
  summable_prod_of_norm_bound
    (summable_norm_weight_ofEdgeFun G β J)
    (summable_norm_weight_ofEdgeFun G β J)
    fun _ => norm_triple_le _ _ _ _ _

/-- **ADC Lemma 1 (Disconnection decomposition by `S = notConnComp(n₁ + n₂, x₃)`):**
`sourcePairDisconnSum (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ =`
`∑_{S : x₃ ∉ S, x₁ ∈ S, pairSrc x₁ x₂ ⊆ S} ⟨σ_{x₁} σ_{x₂}⟩_{J|S} · Z^{∅, x₃x₄}[notConnComp = S]`. -/
theorem adc_disconn_eq_sum_cluster_compl (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ x₃ x₄ : V) :
    sourcePairDisconnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V => x₃ ∉ S ∧ x₁ ∈ S ∧ pairSrc x₁ x₂ ⊆ S),
        expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) *
          doubleCurrentEventSum G β J ∅ (pairSrc x₃ x₄) (fun m => notConnComp G m x₃ = S) := by
  classical
  set F := Finset.univ.filter (fun S : Finset V => x₃ ∉ S ∧ x₁ ∈ S ∧ pairSrc x₁ x₂ ⊆ S)
  have hstep1 : sourcePairDisconnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ =
      ∑ S ∈ F, doubleCurrentEventSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄)
        (fun m => notConnComp G m x₃ = S) := by
    unfold sourcePairDisconnSum doubleCurrentEventSum
    rw [← Summable.tsum_finsetSum (fun S _ =>
      summable_doubleCurrentEvent G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄)
        (fun m => notConnComp G m x₃ = S))]
    refine tsum_congr fun pq => ?_
    rw [← Finset.mul_sum]
    set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
    have hm_eq : ofEdgeFun G (fun e => pq.1 e + pq.2 e) = m := (ofEdgeFun_add G pq.1 pq.2).symm
    rw [hm_eq]
    by_cases hsrc1 : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x₁ x₂
    · by_cases hdis : ¬ CurrentConnected G m x₁ x₃
      · have hdis' : ¬ CurrentConnected G m x₃ x₁ := fun h => hdis h.symm
        set S₀ := notConnComp G m x₃
        have hx3S₀ : x₃ ∉ S₀ := by
          rw [mem_notConnComp]; exact not_not.mpr (SimpleGraph.Reachable.refl x₃)
        have hx1S₀ : x₁ ∈ S₀ := (mem_notConnComp G).mpr hdis'
        have hsub : pairSrc x₁ x₂ ⊆ S₀ := by
          intro v hv
          rw [mem_notConnComp]
          have h12 : CurrentConnected G m x₁ x₂ :=
            currentConnected_of_sources_pairSrc G pq.1 pq.2 hsrc1
          by_cases h12eq : x₁ = x₂
          · subst h12eq; simp [pairSrc_self] at hv
          · rw [pairSrc_of_ne h12eq, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact hdis'
            · intro h32; exact hdis' (SimpleGraph.Reachable.trans h32 h12.symm)
        have hmemS₀ : S₀ ∈ F := by simp [F, hx3S₀, hx1S₀, hsub]
        have hsum1 : (∑ S ∈ F, if notConnComp G m x₃ = S then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single S₀]
          · simp [S₀]
          · intro S _ hne; simp [S₀, Ne.symm hne]
          · intro h; exact absurd hmemS₀ h
        rw [ite_eq_left hdis, hsum1]
      · push Not at hdis
        have hsum0 : (∑ S ∈ F, if notConnComp G m x₃ = S then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          rw [Finset.mem_filter] at hS
          have hne : notConnComp G m x₃ ≠ S := by
            intro hEq
            exact ((mem_notConnComp G).mp (hEq ▸ hS.2.2.1)) hdis.symm
          simp [hne]
        rw [ite_eq_right (not_not.mpr hdis), hsum0]
    · simp [hsrc1]
  rw [hstep1]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_filter] at hS
  exact doubleCurrentEventSum_factor_rightB G β J S (pairSrc x₁ x₂) (pairSrc x₃ x₄)
    (fun m => notConnComp G m x₃ = S)
    (fun m hm => noCrossing_of_event G m S x₃ hS.2.1 hm)
    (fun m m' hagree => ⟨fun hm => notConnComp_congr G m m' S x₃ hS.2.1 hm hagree,
      fun hm' => notConnComp_congr G m' m S x₃ hS.2.1 hm'
        (fun i hi hni => (hagree i hi hni).symm)⟩)
    hS.2.2.2

open Classical in
/-- **ADC Lemma 2 (Set-disconnection bound via cluster-complement factorization + GKS-II):**
for any `S : Finset V` with `x₁ ∈ S` and `pairSrc x₁ x₂ ⊆ S` (letting `K = Sᶜ`),
`Z^{x₁x₂, ∅}[x₁ ↮ Sᶜ in n₁ + n₃] ≤ ⟨σ_{x₁} σ_{x₂}⟩_{J|S} · Z(∅)²`. -/
theorem adc_set_disconn_le_couplingIn {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S : Finset V) (x₁ x₂ : V)
    (_hx1 : x₁ ∈ S) (_h12 : pairSrc x₁ x₂ ⊆ S) :
    doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁) ≤
      expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) * (currentSum G β J ∅) ^ 2 := by
  classical
  set F := Finset.univ.filter (fun T : Finset V => T ⊆ S ∧ x₁ ∈ T ∧ pairSrc x₁ x₂ ⊆ T)
  have hpart : doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁) =
      ∑ T ∈ F, doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => notConnCompSet G m Sᶜ = T) := by
    unfold doubleCurrentEventSum
    rw [← Summable.tsum_finsetSum (fun T _ =>
      summable_doubleCurrentEvent G β J (pairSrc x₁ x₂) ∅
        (fun m => notConnCompSet G m Sᶜ = T))]
    refine tsum_congr fun pq => ?_
    rw [← Finset.mul_sum]
    set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
    by_cases hsrc1 : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x₁ x₂
    · by_cases hdis : ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁
      · set T₀ := notConnCompSet G m Sᶜ
        have hT0S : T₀ ⊆ S := by
          have hsub := notConnCompSet_subset_compl G m Sᶜ
          simpa [compl_compl] using hsub
        have hx1T0 : x₁ ∈ T₀ := (mem_notConnCompSet G).mpr hdis
        have h12T0 : pairSrc x₁ x₂ ⊆ T₀ := by
          intro v hv
          rw [mem_notConnCompSet]
          have h12c : CurrentConnected G m x₁ x₂ :=
            currentConnected_of_sources_pairSrc G pq.1 pq.2 hsrc1
          by_cases h12eq : x₁ = x₂
          · subst h12eq; simp [pairSrc_self] at hv
          · rw [pairSrc_of_ne h12eq, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact hdis
            · intro w hwK hw2; exact hdis w hwK (SimpleGraph.Reachable.trans hw2 h12c.symm)
        have hmemT0 : T₀ ∈ F := by simp [F, hT0S, hx1T0, h12T0]
        have hsum1 : (∑ T ∈ F, if notConnCompSet G m Sᶜ = T then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single T₀]
          · simp [T₀]
          · intro T _ hne; simp [T₀, Ne.symm hne]
          · intro h; exact absurd hmemT0 h
        rw [ite_eq_left hdis, hsum1]
      · have hsum0 : (∑ T ∈ F, if notConnCompSet G m Sᶜ = T then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun T hT => ?_
          rw [Finset.mem_filter] at hT
          have hne : notConnCompSet G m Sᶜ ≠ T := fun hEq =>
            hdis ((mem_notConnCompSet G).mp (hEq ▸ hT.2.2.1))
          simp [hne]
        rw [ite_eq_right hdis, hsum0]
    · simp [hsrc1]
  rw [hpart]
  have hterm_le : ∀ T ∈ F,
      doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅ (fun m => notConnCompSet G m Sᶜ = T) ≤
        expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) *
          doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnCompSet G m Sᶜ = T) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    have hdisj : Disjoint Sᶜ T := Finset.disjoint_left.mpr fun v hvSc hvT =>
      (Finset.mem_compl.mp hvSc) (hT.2.1 hvT)
    rw [doubleCurrentEventSum_factor_rightB G β J T (pairSrc x₁ x₂) ∅
      (fun m => notConnCompSet G m Sᶜ = T)
      (fun m hm => noCrossing_of_notConnCompSet G m Sᶜ T hm)
      (fun m m' hagree => ⟨fun hm => notConnCompSet_congr G m m' Sᶜ T hdisj hm hagree,
        fun hm' => notConnCompSet_congr G m' m Sᶜ T hdisj hm'
          (fun i hi hni => (hagree i hi hni).symm)⟩)
      hT.2.2.2]
    have hmono := expectationJ_couplingIn_mono G hβ hJ hT.2.1 (pairSrc x₁ x₂)
    have hnn : 0 ≤ doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnCompSet G m Sᶜ = T) := by
      unfold doubleCurrentEventSum
      refine tsum_nonneg fun pq => ?_
      have h1 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
          then weight G β J (ofEdgeFun G pq.1) else 0) := by
        split_ifs
        · exact weight_nonneg_of_ferro G hβ hJ _
        · exact le_rfl
      have h2 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
          then weight G β J (ofEdgeFun G pq.2) else 0) := by
        split_ifs
        · exact weight_nonneg_of_ferro G hβ hJ _
        · exact le_rfl
      have h3 : 0 ≤ (if notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) Sᶜ = T
          then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg h1 h2) h3
    exact mul_le_mul_of_nonneg_right hmono hnn
  calc (∑ T ∈ F, doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
          (fun m => notConnCompSet G m Sᶜ = T))
      ≤ ∑ T ∈ F, expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) *
          doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnCompSet G m Sᶜ = T) :=
        Finset.sum_le_sum hterm_le
    _ = expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) *
          ∑ T ∈ F, doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnCompSet G m Sᶜ = T) := by
        rw [Finset.mul_sum]
    _ ≤ expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) * (currentSum G β J ∅) ^ 2 := by
        have hexp_nn : 0 ≤ expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) := by
          rw [current_representation]
          refine div_nonneg (currentSum_nonneg_of_ferro G hβ ?_ _) (currentSum_empty_pos G β _).le
          intro e he; unfold couplingIn; split_ifs
          · exact hJ e he
          · exact le_rfl
        refine mul_le_mul_of_nonneg_left ?_ hexp_nn
        rw [sq, ← sourcePairSum_eq_mul]
        unfold doubleCurrentEventSum sourcePairSum
        rw [← Summable.tsum_finsetSum (fun T _ =>
          summable_doubleCurrentEvent G β J ∅ ∅ (fun m => notConnCompSet G m Sᶜ = T))]
        have hsumm_lhs : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
            ∑ T ∈ F,
              (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
                  then weight G β J (ofEdgeFun G pq.1) else 0)
              * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                    then weight G β J (ofEdgeFun G pq.2) else 0)
              * (if notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) Sᶜ = T
                    then (1 : ℝ) else 0)) :=
          summable_sum fun T _ =>
            summable_doubleCurrentEvent G β J ∅ ∅ (fun m => notConnCompSet G m Sᶜ = T)
        have hsumm_rhs : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
            (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
                then weight G β J (ofEdgeFun G pq.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                  then weight G β J (ofEdgeFun G pq.2) else 0)) :=
          summable_mul_of_summable_norm
            (summable_norm_currentSum_summand G β J ∅)
            (summable_norm_currentSum_summand G β J ∅)
        refine hsumm_lhs.tsum_le_tsum (fun pq => ?_) hsumm_rhs
        rw [← Finset.mul_sum]
        have hw_nn : 0 ≤
            (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
                then weight G β J (ofEdgeFun G pq.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                  then weight G β J (ofEdgeFun G pq.2) else 0) := by
          apply mul_nonneg <;> (split_ifs; exact weight_nonneg_of_ferro G hβ hJ _; exact le_rfl)
        have hind_le : (∑ T ∈ F,
            if notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) Sᶜ = T
              then (1 : ℝ) else 0) ≤ 1 := by
          set T₀ := notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) Sᶜ
          by_cases hmem : T₀ ∈ F
          · rw [Finset.sum_eq_single T₀]
            · simp [T₀]
            · intro T _ hne; simp [T₀, Ne.symm hne]
            · intro h; exact absurd hmem h
          · rw [Finset.sum_eq_zero]
            · norm_num
            · intro T hT; simp only [ite_eq_right_iff, one_ne_zero, imp_false]
              intro hEq; exact hmem (hEq ▸ hT)
        calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hind_le hw_nn
          _ = _ := mul_one _

/-- 4-current weight of two pairs `(n₁, n₃)` and `(n₂, n₄)` with sources
`(A₁, B₁)` and `(A₂, B₂)`. -/
noncomputable def fourCurrentWeight (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    (q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) : ℝ :=
  ((if Sharpness.sources G (ofEdgeFun G q.1.1) = A₁ then weight G β J (ofEdgeFun G q.1.1) else 0)
    * (if Sharpness.sources G (ofEdgeFun G q.1.2) = B₁
          then weight G β J (ofEdgeFun G q.1.2) else 0)) *
  ((if Sharpness.sources G (ofEdgeFun G q.2.1) = A₂ then weight G β J (ofEdgeFun G q.2.1) else 0)
    * (if Sharpness.sources G (ofEdgeFun G q.2.2) = B₂
          then weight G β J (ofEdgeFun G q.2.2) else 0))

/-- Cluster-intersection predicate `C_{n₁+n₃}(x₁) ∩ C_{n₂+n₄}(x₃) ≠ ∅`. -/
def clustersIntersect (m₁ m₂ : Current V) (x₁ x₃ : V) : Prop :=
  ∃ u : V, CurrentConnected G m₁ x₁ u ∧ CurrentConnected G m₂ x₃ u

open Classical in
/-- 4-current sum weighted by the cluster-intersection indicator
`1_{C_{n₁+n₃}(x₁) ∩ C_{n₂+n₄}(x₃) ≠ ∅}`. -/
noncomputable def fourCurrentClusterIntersectSum (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) : ℝ :=
  ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      (if clustersIntersect G
          (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
          (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃
        then 1 else 0)

open Classical in
/-- 4-current sum weighted by the cluster-disjointness indicator
`1_{C_{n₁+n₃}(x₁) ∩ C_{n₂+n₄}(x₃) = ∅}`. -/
noncomputable def fourCurrentClusterDisjointSum (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) : ℝ :=
  ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      (if ¬ clustersIntersect G
          (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
          (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃
        then 1 else 0)

lemma summable_norm_fourCurrentWeight (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V) :
    Summable (fun q => ‖fourCurrentWeight G β J A₁ B₁ A₂ B₂ q‖) := by
  have hpair : ∀ X Y : Finset V,
      Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = X
            then weight G β J (ofEdgeFun G pq.1) else 0) *
         (if Sharpness.sources G (ofEdgeFun G pq.2) = Y
            then weight G β J (ofEdgeFun G pq.2) else 0)‖) := fun X Y =>
    summable_norm_prod_of_bound
      (summable_norm_currentSum_summand G β J X)
      (summable_norm_currentSum_summand G β J Y)
      (fun _ => by rw [norm_mul])
  exact summable_norm_prod_of_bound (hpair A₁ B₁) (hpair A₂ B₂) (fun _ => by
    unfold fourCurrentWeight
    rw [norm_mul])

lemma summable_fourCurrent_mul_ind (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    (Q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) → Prop) [DecidablePred Q] :
    Summable (fun q => fourCurrentWeight G β J A₁ B₁ A₂ B₂ q * (if Q q then 1 else 0)) := by
  refine Summable.of_norm ((summable_norm_fourCurrentWeight G β J A₁ B₁ A₂ B₂).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun q => ?_)
  rw [norm_mul]
  by_cases h : Q q <;> simp [h]

private lemma fourCurrent_intersect_add_disjoint (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) :
    fourCurrentClusterIntersectSum G β J A₁ B₁ A₂ B₂ x₁ x₃ +
      fourCurrentClusterDisjointSum G β J A₁ B₁ A₂ B₂ x₁ x₃ =
    (currentSum G β J A₁ * currentSum G β J B₁) *
      (currentSum G β J A₂ * currentSum G β J B₂) := by
  classical
  unfold fourCurrentClusterIntersectSum fourCurrentClusterDisjointSum
  rw [← (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _).tsum_add
    (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  have hsum1 : ∀ q,
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
              (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ then 1 else 0) +
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if ¬ clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
              (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ then 1 else 0) =
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q := by
    intro q
    by_cases h : clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
        (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ <;> simp [h]
  simp_rw [hsum1]
  rw [← sourcePairSum_eq_mul G β J A₁ B₁, ← sourcePairSum_eq_mul G β J A₂ B₂]
  unfold sourcePairSum fourCurrentWeight
  have h1n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A₁ then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B₁
              then weight G β J (ofEdgeFun G pq.2) else 0)‖) :=
    summable_norm_prod_of_bound
      (summable_norm_currentSum_summand G β J A₁) (summable_norm_currentSum_summand G β J B₁)
      (fun _ => by rw [norm_mul])
  have h2n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A₂ then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B₂
              then weight G β J (ofEdgeFun G pq.2) else 0)‖) :=
    summable_norm_prod_of_bound
      (summable_norm_currentSum_summand G β J A₂) (summable_norm_currentSum_summand G β J B₂)
      (fun _ => by rw [norm_mul])
  exact (tsum_mul_tsum_prod h1n h2n).symm

private lemma sourcePairConnSum_add_disconn (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (u v : V) :
    sourcePairConnSum G β J A B u v + sourcePairDisconnSum G β J A B u v =
      currentSum G β J A * currentSum G β J B := by
  classical
  rw [← sourcePairSum_eq_mul]
  unfold sourcePairConnSum sourcePairDisconnSum sourcePairSum
  have hsumm_c : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ((if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
                then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v then 1 else 0)) := by
    refine (summable_doubleCurrentEvent G β J A B (fun m => CurrentConnected G m u v)).congr
      fun pq => ?_
    rw [ofEdgeFun_add]
  have hsumm_d : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ((if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
                then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if ¬ CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v
            then 1 else 0)) := by
    refine (summable_doubleCurrentEvent G β J A B (fun m => ¬ CurrentConnected G m u v)).congr
      fun pq => ?_
    rw [ofEdgeFun_add]
  rw [← hsumm_c.tsum_add hsumm_d]
  refine tsum_congr fun pq => ?_
  by_cases hc : CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v <;> simp [hc]

/-- **Aizenman–Duminil-Copin (2021, Appendix A.1) 4-current decoupling inequality:**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`) and **all**
`x₁, x₂, x₃, x₄ : V`:
`sourcePairConnSum (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ · Z(∅)² ≤`
`fourCurrentClusterIntersectSum (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃`. -/
theorem adc_four_current_decoupling_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) :
    sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ * (currentSum G β J ∅) ^ 2 ≤
      fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
  classical
  -- Step 1: swap the two right currents (∅, pairSrc x₃ x₄) ↔ (pairSrc x₃ x₄, ∅).
  have hswap : fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ =
      fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ ∅ (pairSrc x₃ x₄) x₁ x₃ := by
    unfold fourCurrentClusterIntersectSum
    let E : (((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) ≃
        (((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) :=
      (Equiv.refl _).prodCongr (Equiv.prodComm _ _)
    rw [← E.tsum_eq]
    refine tsum_congr fun ⟨⟨p₁, p₃⟩, ⟨p₂, p₄⟩⟩ => ?_
    simp only [E, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodComm_apply,
      Prod.map_apply, Prod.swap_prod_mk, fourCurrentWeight]
    have hadd : (fun e => ofEdgeFun G p₄ e + ofEdgeFun G p₂ e) =
        (fun e => ofEdgeFun G p₂ e + ofEdgeFun G p₄ e) := by funext e; exact Nat.add_comm _ _
    rw [hadd]
    ring
  rw [hswap]
  -- Step 2: prove the complementary disjointness inequality:
  --   fourCurrentClusterDisjointSum (pairSrc x₁ x₂) ∅ ∅ (pairSrc x₃ x₄) x₁ x₃
  --     ≤ sourcePairDisconnSum (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ * Z(∅)².
  set F := Finset.univ.filter (fun S : Finset V => x₃ ∉ S ∧ x₁ ∈ S ∧ pairSrc x₁ x₂ ⊆ S)
  have hdisj_eq : fourCurrentClusterDisjointSum G β J (pairSrc x₁ x₂) ∅ ∅ (pairSrc x₃ x₄) x₁ x₃ =
      ∑ S ∈ F,
        doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
          (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁) *
        doubleCurrentEventSum G β J ∅ (pairSrc x₃ x₄) (fun m => notConnComp G m x₃ = S) := by
    have hprod_S : ∀ S ∈ F,
        doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
          (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁) *
        doubleCurrentEventSum G β J ∅ (pairSrc x₃ x₄) (fun m => notConnComp G m x₃ = S) =
        ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
            ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
          fourCurrentWeight G β J (pairSrc x₁ x₂) ∅ ∅ (pairSrc x₃ x₄) q *
            (if (∀ w ∈ Sᶜ, ¬ CurrentConnected G
                  (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) w x₁) ∧
                notConnComp G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ = S
              then 1 else 0) := by
      intro S _
      unfold doubleCurrentEventSum
      have hs1 := summable_doubleCurrentEvent G β J (pairSrc x₁ x₂) ∅
        (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁)
      have hs2 := summable_doubleCurrentEvent G β J ∅ (pairSrc x₃ x₄)
        (fun m => notConnComp G m x₃ = S)
      have hs12 : Summable (fun q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
          ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
          ((if Sharpness.sources G (ofEdgeFun G q.1.1) = pairSrc x₁ x₂
              then weight G β J (ofEdgeFun G q.1.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G q.1.2) = ∅
                  then weight G β J (ofEdgeFun G q.1.2) else 0)
            * (if ∀ w ∈ Sᶜ, ¬ CurrentConnected G
                  (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) w x₁ then 1 else 0)) *
          ((if Sharpness.sources G (ofEdgeFun G q.2.1) = ∅
              then weight G β J (ofEdgeFun G q.2.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G q.2.2) = pairSrc x₃ x₄
                  then weight G β J (ofEdgeFun G q.2.2) else 0)
            * (if notConnComp G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ = S
                  then 1 else 0))) := by
        refine (summable_fourCurrent_mul_ind G β J (pairSrc x₁ x₂) ∅ ∅ (pairSrc x₃ x₄)
          (fun q => (∀ w ∈ Sᶜ, ¬ CurrentConnected G
              (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) w x₁) ∧
            notConnComp G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ = S)).congr
          fun _ => ?_
        unfold fourCurrentWeight
        exact (mul_ite_mul_ite_eq _ _).symm
      rw [Summable.tsum_mul_tsum hs1 hs2 hs12]
      refine tsum_congr fun _ => ?_
      unfold fourCurrentWeight
      exact mul_ite_mul_ite_eq _ _
    rw [Finset.sum_congr rfl hprod_S]
    rw [← Summable.tsum_finsetSum (fun S _ =>
      summable_fourCurrent_mul_ind G β J (pairSrc x₁ x₂) ∅ ∅ (pairSrc x₃ x₄) _)]
    unfold fourCurrentClusterDisjointSum
    refine tsum_congr fun q => ?_
    rw [← Finset.mul_sum]
    set m₁ : Current V := fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e
    set m₂ : Current V := fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e
    by_cases hsrc1 : Sharpness.sources G (ofEdgeFun G q.1.1) = pairSrc x₁ x₂
    · by_cases hdisj : ¬ clustersIntersect G m₁ m₂ x₁ x₃
      · set S₀ := notConnComp G m₂ x₃
        have hSc_iff : ∀ w : V, w ∈ S₀ᶜ ↔ CurrentConnected G m₂ x₃ w := by
          intro w; simp [S₀, mem_notConnComp]
        have hdis1 : ∀ w ∈ S₀ᶜ, ¬ CurrentConnected G m₁ w x₁ := by
          intro w hw hwx1
          exact hdisj ⟨w, hwx1.symm, (hSc_iff w).mp hw⟩
        have hx3S₀ : x₃ ∉ S₀ := by
          rw [mem_notConnComp]; exact not_not.mpr (SimpleGraph.Reachable.refl x₃)
        have hx1S₀ : x₁ ∈ S₀ := by
          by_contra hx1not
          exact hdis1 x₁ (Finset.mem_compl.mpr hx1not) (SimpleGraph.Reachable.refl x₁)
        have h12S₀ : pairSrc x₁ x₂ ⊆ S₀ := by
          intro v hv
          by_contra hvnot
          have h12c : CurrentConnected G m₁ x₁ x₂ :=
            currentConnected_of_sources_pairSrc G q.1.1 q.1.2 hsrc1
          by_cases h12eq : x₁ = x₂
          · subst h12eq; simp [pairSrc_self] at hv
          · rw [pairSrc_of_ne h12eq, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with hvx1 | hvx2
            · rw [hvx1] at hvnot; exact hvnot hx1S₀
            · rw [hvx2] at hvnot
              exact hdis1 x₂ (Finset.mem_compl.mpr hvnot) h12c.symm
        have hmemS₀ : S₀ ∈ F := by simp [F, hx3S₀, hx1S₀, h12S₀]
        have hsum1 : (∑ S ∈ F,
            if (∀ w ∈ Sᶜ, ¬ CurrentConnected G m₁ w x₁) ∧ notConnComp G m₂ x₃ = S
              then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single S₀]
          · exact ite_eq_left ⟨hdis1, rfl⟩
          · intro S _ hne
            exact ite_eq_right (fun h => hne h.2.symm)
          · intro h; exact absurd hmemS₀ h
        rw [ite_eq_left hdisj, hsum1]
      · push Not at hdisj
        obtain ⟨u, h1u, h3u⟩ := hdisj
        have hsum0 : (∑ S ∈ F,
            if (∀ w ∈ Sᶜ, ¬ CurrentConnected G m₁ w x₁) ∧ notConnComp G m₂ x₃ = S
              then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S _ => ?_
          refine ite_eq_right ?_
          rintro ⟨h1, hEq⟩
          have huSc : u ∈ Sᶜ := by
            rw [← hEq, Finset.mem_compl, mem_notConnComp]; exact not_not.mpr h3u
          exact h1 u huSc h1u.symm
        rw [ite_eq_right (not_not.mpr ⟨u, h1u, h3u⟩), hsum0]
    · simp [fourCurrentWeight, hsrc1]
  have hdisj_le : fourCurrentClusterDisjointSum G β J (pairSrc x₁ x₂) ∅ ∅ (pairSrc x₃ x₄) x₁ x₃ ≤
      sourcePairDisconnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ *
        (currentSum G β J ∅) ^ 2 := by
    rw [hdisj_eq, adc_disconn_eq_sum_cluster_compl, Finset.sum_mul]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mem_filter] at hS
    have hnn : 0 ≤ doubleCurrentEventSum G β J ∅ (pairSrc x₃ x₄)
        (fun m => notConnComp G m x₃ = S) := by
      unfold doubleCurrentEventSum
      refine tsum_nonneg fun pq => ?_
      have h1 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
          then weight G β J (ofEdgeFun G pq.1) else 0) := by
        split_ifs
        · exact weight_nonneg_of_ferro G hβ hJ _
        · exact le_rfl
      have h2 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.2) = pairSrc x₃ x₄
          then weight G β J (ofEdgeFun G pq.2) else 0) := by
        split_ifs
        · exact weight_nonneg_of_ferro G hβ hJ _
        · exact le_rfl
      have h3 : 0 ≤ (if notConnComp G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x₃ = S
          then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hL2 := adc_set_disconn_le_couplingIn G hβ hJ S x₁ x₂ hS.2.2.1 hS.2.2.2
    have hmul := mul_le_mul_of_nonneg_right hL2 hnn
    linarith
  have htot1 := congrArg (· * (currentSum G β J ∅) ^ 2)
    (sourcePairConnSum_add_disconn G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃)
  have htot2 := fourCurrent_intersect_add_disjoint G β J (pairSrc x₁ x₂) ∅ ∅ (pairSrc x₃ x₄) x₁ x₃
  have htot_eq :
      (currentSum G β J (pairSrc x₁ x₂) * currentSum G β J ∅) *
        (currentSum G β J ∅ * currentSum G β J (pairSrc x₃ x₄)) =
      (currentSum G β J (pairSrc x₁ x₂) * currentSum G β J (pairSrc x₃ x₄)) *
        (currentSum G β J ∅) ^ 2 := by ring
  rw [add_mul] at htot1
  linarith

end ADCDecoupling

/-! ## E. Aizenman (1982) Tree-Graph Inequality -/

section AizenmanTreeGraph

/-- Union bound over intersection vertices `u : V` for `fourCurrentClusterIntersectSum`:
`fourCurrentClusterIntersectSum A₁ ∅ A₂ ∅ x₁ x₃ ≤`
`∑ u : V, sourcePairConnSum A₁ ∅ x₁ u * sourcePairConnSum A₂ ∅ x₃ u`. -/
theorem fourCurrentClusterIntersectSum_le_sum_connSum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V) (x₁ x₃ : V) :
    fourCurrentClusterIntersectSum G β J A₁ ∅ A₂ ∅ x₁ x₃ ≤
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
        * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) x₁ u then 1 else 0)) := by
      refine (summable_doubleCurrentEvent G β J A₁ ∅ (fun m => CurrentConnected G m x₁ u)).congr
        fun pq => ?_
      rw [ofEdgeFun_add]
    have hs2 : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ((if Sharpness.sources G (ofEdgeFun G pq.1) = A₂
            then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) x₃ u then 1 else 0)) := by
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
        fun q => ?_
      unfold fourCurrentWeight
      rw [ofEdgeFun_add, ofEdgeFun_add]
      by_cases h1 : CurrentConnected G (ofEdgeFun G (fun e => q.1.1 e + q.1.2 e)) x₁ u <;>
        by_cases h2 : CurrentConnected G (ofEdgeFun G (fun e => q.2.1 e + q.2.2 e)) x₃ u <;>
        simp [h1, h2]
    rw [Summable.tsum_mul_tsum hs1 hs2 hs12]
    refine tsum_congr fun q => ?_
    unfold fourCurrentWeight
    rw [ofEdgeFun_add, ofEdgeFun_add]
    by_cases h1 : CurrentConnected G (ofEdgeFun G (fun e => q.1.1 e + q.1.2 e)) x₁ u <;>
      by_cases h2 : CurrentConnected G (ofEdgeFun G (fun e => q.2.1 e + q.2.2 e)) x₃ u <;>
      simp [h1, h2]
  simp_rw [hprod_u]
  rw [← Summable.tsum_finsetSum (fun u _ =>
    summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅ _)]
  unfold fourCurrentClusterIntersectSum
  refine (summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅ _).tsum_le_tsum (fun q => ?_)
    (summable_sum fun u _ => summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅ _)
  rw [← Finset.mul_sum]
  have hw_nn : 0 ≤ fourCurrentWeight G β J A₁ ∅ A₂ ∅ q := by
    unfold fourCurrentWeight
    apply mul_nonneg <;> apply mul_nonneg <;>
      (split_ifs; exact weight_nonneg_of_ferro G hβ hJ _; exact le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  by_cases hex : clustersIntersect G
      (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
      (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃
  · rw [ite_eq_left hex]
    obtain ⟨u₀, hu1, hu2⟩ := hex
    have hle : (if CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u₀ ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u₀
          then (1 : ℝ) else 0) ≤
        ∑ u : V, if CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u
          then (1 : ℝ) else 0 :=
      Finset.single_le_sum (f := fun u : V =>
          if CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
            CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u
          then (1 : ℝ) else 0)
        (fun u _ => by split_ifs <;> norm_num) (Finset.mem_univ u₀)
    simpa [hu1, hu2] using hle
  · rw [ite_eq_right hex]
    exact Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num

/-- **Aizenman (1982) Tree-Graph Inequality:**
on **any** finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`) and for **all**
`x₁, x₂, x₃, x₄ : V` (including all 15 coincidence partitions):
`0 ≤ -U_4(x₁, x₂, x₃, x₄) ≤ 2 * ∑ u : V, ⟨σ_{x₁} σ_u⟩ ⟨σ_{x₂} σ_u⟩ ⟨σ_{x₃} σ_u⟩ ⟨σ_{x₄} σ_u⟩`. -/
theorem aizenman_tree_graph_bound {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) :
    0 ≤ -ursell4 G β J x₁ x₂ x₃ x₄ ∧
    -ursell4 G β J x₁ x₂ x₃ x₄ ≤
      2 * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
        twoPt G β J x₃ u * twoPt G β J x₄ u := by
  refine ⟨neg_nonneg.mpr (lebowitz_ursell4_nonpos G hβ hJ x₁ x₂ x₃ x₄), ?_⟩
  set Z0 := currentSum G β J ∅
  have hZ0 : 0 < Z0 := currentSum_empty_pos G β J
  have hZ4 : 0 < Z0 ^ 4 := pow_pos hZ0 4
  have hswitch := ursell4_mul_Z_sq_eq_neg_two_sourcePairConnSum G β J x₁ x₂ x₃ x₄
  have hdec := adc_four_current_decoupling_le G hβ hJ x₁ x₂ x₃ x₄
  have hunion := fourCurrentClusterIntersectSum_le_sum_connSum G hβ hJ
    (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃
  have hterm_eq : ∀ u : V,
      sourcePairConnSum G β J (pairSrc x₁ x₂) ∅ x₁ u *
        sourcePairConnSum G β J (pairSrc x₃ x₄) ∅ x₃ u =
      (twoPt G β J x₁ u * twoPt G β J x₂ u * twoPt G β J x₃ u * twoPt G β J x₄ u) * Z0 ^ 4 := by
    intro u
    rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, sourcePairConnSum_pairSrc_eq_mul_currentSum,
      pairSrc_symmDiff_pairSrc_left, pairSrc_symmDiff_pairSrc_left]
    unfold twoPt
    simp only [current_representation]
    change (currentSum G β J (pairSrc x₂ u) * currentSum G β J (pairSrc x₁ u)) *
        (currentSum G β J (pairSrc x₄ u) * currentSum G β J (pairSrc x₃ u)) =
      (currentSum G β J (pairSrc x₁ u) / Z0 * (currentSum G β J (pairSrc x₂ u) / Z0) *
        (currentSum G β J (pairSrc x₃ u) / Z0) * (currentSum G β J (pairSrc x₄ u) / Z0)) * Z0 ^ 4
    have hZ0ne : Z0 ≠ 0 := hZ0.ne'
    field_simp [hZ0ne]
  have hmul : -ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 4 ≤
      (2 * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
        twoPt G β J x₃ u * twoPt G β J x₄ u) * Z0 ^ 4 := by
    calc -ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 4
        = -(ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 2) * Z0 ^ 2 := by ring
      _ = 2 * (sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ * Z0 ^ 2) := by
          rw [hswitch]; ring
      _ ≤ 2 * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
          linarith
      _ ≤ 2 * ∑ u : V, sourcePairConnSum G β J (pairSrc x₁ x₂) ∅ x₁ u *
            sourcePairConnSum G β J (pairSrc x₃ x₄) ∅ x₃ u := by
          linarith
      _ = (2 * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
            twoPt G β J x₃ u * twoPt G β J x₄ u) * Z0 ^ 4 := by
          simp_rw [hterm_eq]
          rw [← Finset.sum_mul]
          ring
  exact le_of_mul_le_mul_right hmul hZ4

end AizenmanTreeGraph

end Triviality
end Ising
end StatMech

