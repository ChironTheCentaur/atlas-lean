/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import Domains.Biology.Dynamics.DeficiencyOne
public import Mathlib.Logic.Relation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Feinberg's deficiency-one theorem

This file proves Feinberg's deficiency-one theorem (Feinberg 1987, Theorem 6.2.1; Feinberg 1995;
Johnston 2016, Theorem 2.2) for finite mass-action reaction networks `N : ReactionNetwork S ρ`
(`MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork`):

Suppose that
1. each linkage class `θ` contains a unique terminal strong linkage class
   (`OneTerminalClassPerLinkageClass`),
2. every linkage class has deficiency `δ_θ ≤ 1`, and
3. the linkage-class deficiencies sum to the network deficiency, `∑_θ δ_θ = δ`.

Then for all positive rate constants `k`:
* **Uniqueness (`eq_of_pos_steadyState`):** each positive stoichiometric compatibility class
  contains at most one positive steady state.
* **Existence and uniqueness for weakly reversible networks
  (`existsUnique_pos_steadyState_of_isWeaklyReversible`):** if `N` is weakly reversible, every
  positive stoichiometric compatibility class `(x₀ + 𝒮) ∩ ℝ_{>0}^S` contains a unique positive
  steady state.

## Proof outline

1. **Decoupling (`Domains.Biology.Dynamics.DeficiencyOne`):** Hypothesis (3) gives
   `𝒮 = ⊕_θ 𝒮_θ` (`sum_linkageClassDeficiency_eq_iff`), so the mass-action equilibrium equations
   decouple across linkage classes (`massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq`).
2. **Weighted reaction Laplacian on each linkage class:** On `θ.supp`, the kinetic matrix `A_θ`
   has column sums `0`, nonnegative off-diagonal entries, and maps into the incidence span `Δ_θ`.
   Hence `φ ∈ ker A_θ` implies `|φ| ∈ ker A_θ`, and the support of any nonnegative kernel vector
   is forward-closed under directed reaction paths. Under hypothesis (1), every complex in `θ`
   reaches the unique terminal strong linkage class, so no vector in `ker A_θ` can take both
   strictly positive and strictly negative values.
3. **Uniqueness via Abel summation and cut signs:** For two positive steady states `x, y`, the
   images `A_θ ψ_x, A_θ ψ_y` lie in the space `ker Y_θ ∩ Δ_θ`, which has dimension `δ_θ ≤ 1`, so
   `A_θ ψ_x = λ_x g`, `A_θ ψ_y = λ_y g` for a single `g ∈ ker Y_θ ∩ Δ_θ`. If `c ↦ ⟨c, log(x/y)⟩`
   were nonconstant on `θ`, then for every cut `t` between consecutive values, summing `A_θ (e^t
   ψ_y - ψ_x)` over the upper level set yields `(e^t λ_y - λ_x) ∑_{c ∈ U(t)} g(c) > 0`. By step 2,
   `e^t λ_y - λ_x` cannot vanish at any interior level value either, so `∑_{c ∈ U(t)} g(c)` has
   strictly constant sign across all consecutive gaps, contradicting Abel summation of
   `∑_c g(c) ⟨c, log(x/y)⟩ = 0`. Thus `log(x/y) ⊥ 𝒮`, and Birch's uniqueness theorem
   (`eq_of_sub_mem_log_orthogonal`) gives `x = y`.
4. **Existence for weakly reversible networks:** Each linkage class `θ` is strongly connected, so
   `ker A_θ` is spanned by a strictly positive vector `η_θ` and `im A_θ = Δ_θ`. When `δ_θ = 1`
   (`ker Y_θ ∩ Δ_θ = ℝ g_θ`), lifting `g_θ = A_θ u_θ` spans a 2-D preimage whose strictly positive
   rays are `(1 - s) v⁻ + s v⁺` for `s ∈ (0, 1)`. The single scalar orthogonality equation
   `F_θ(s) = ∑_c g_θ(c) log((1 - s) v⁻(c) + s v⁺(c)) = 0` tends to `-∞` as `s → 0⁺` and `+∞` as
   `s → 1⁻` (by cut sums on the vanishing sets `Z⁻, Z⁺`), so the 1-D intermediate value theorem
   gives `s_θ ∈ (0, 1)`. Dual solvability then produces a positive steady state `x*`, and Birch's
   existence theorem (`exists_pos_sub_mem_log_orthogonal`) shifts `x*` into `(x₀ + 𝒮) ∩ ℝ_{>0}^S`.

## References

* M. Feinberg, "Chemical reaction network structure and the stability of complex isothermal
  reactors — I. The deficiency zero and deficiency one theorems", Chem. Eng. Sci. 42 (1987)
  2229–2268, Theorem 6.2.1.
* M. Feinberg, "The existence and uniqueness of steady states for a class of chemical reaction
  networks", Arch. Rational Mech. Anal. 132 (1995) 311–370.
* M. D. Johnston, "A linear programming approach to dynamical equivalence, linear conjugacy, and
  the Deficiency One Theorem", J. Math. Chem. 54 (2016) 1612–1631, Theorem 2.2.
* M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer (2019), ch. 17.
-/

@[expose] public section

open Finset Module Matrix

namespace MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*}

namespace ReactionNetwork

variable (N : ReactionNetwork S ρ)

/-! ### 1. Terminal complexes and reachability within a linkage class -/

/-- A complex lies in a terminal strong linkage class: every complex reachable from it along a
directed path of reactions reaches it back. -/
def IsTerminalComplex (c : S → ℕ) : Prop :=
  ∀ c', Relation.ReflTransGen N.Reacts c c' → Relation.ReflTransGen N.Reacts c' c

/-- Each linkage class contains exactly one terminal strong linkage class: it contains a complex
of a terminal strong linkage class, and any two such complexes in it are linked by a directed path
of reactions. -/
def OneTerminalClassPerLinkageClass : Prop :=
  ∀ θ : N.linkageGraph.ConnectedComponent,
    (∃ c ∈ θ.supp, N.IsTerminalComplex c.1) ∧
      ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp,
        N.IsTerminalComplex c.1 → N.IsTerminalComplex c'.1 →
          Relation.ReflTransGen N.Reacts c.1 c'.1

variable {N}

/-- A single directed reaction step stays inside the same linkage class. -/
private lemma reacts_mem_supp {θ : N.linkageGraph.ConnectedComponent} {c : θ.supp} {y : S → ℕ}
    (h : N.Reacts c.1.1 y) :
    ∃ hy : y ∈ N.complexes, (⟨y, hy⟩ : N.complexes) ∈ θ.supp := by
  obtain ⟨r, hr1, hr2⟩ := h
  refine ⟨hr2 ▸ prod_mem_complexes r, ?_⟩
  have hθ : N.linkageClassOf r = θ := linkageClassOf_eq_of_src_mem c.2 hr1
  have hprod := linkageClassOf_prod (N := N) r
  rw [hθ] at hprod
  simpa [hr2] using hprod

/-- Any directed path of reactions starting in `θ` stays inside `θ`. -/
private lemma reflTransGen_reacts_mem_supp {θ : N.linkageGraph.ConnectedComponent} {c : θ.supp}
    {y : S → ℕ} (h : Relation.ReflTransGen N.Reacts c.1.1 y) :
    ∃ hy : y ∈ N.complexes, (⟨y, hy⟩ : N.complexes) ∈ θ.supp := by
  induction h with
  | refl => exact ⟨c.1.2, c.2⟩
  | tail _ hbc ih =>
      obtain ⟨hb, hbθ⟩ := ih
      exact reacts_mem_supp (c := ⟨⟨_, hb⟩, hbθ⟩) hbc

/-- Every complex in a finite linkage class can reach a terminal complex in that linkage class. -/
private lemma exists_terminal_reachable [Finite ρ] {θ : N.linkageGraph.ConnectedComponent}
    (c : θ.supp) :
    ∃ u : θ.supp, Relation.ReflTransGen N.Reacts c.1.1 u.1.1 ∧ N.IsTerminalComplex u.1.1 := by
  classical
  have : Fintype θ.supp := Fintype.ofFinite θ.supp
  let R : θ.supp → Finset θ.supp := fun a =>
    Finset.univ.filter fun b => Relation.ReflTransGen N.Reacts a.1.1 b.1.1
  have hmemR : ∀ a b : θ.supp, b ∈ R a ↔ Relation.ReflTransGen N.Reacts a.1.1 b.1.1 := fun a b => by
    simp [R]
  have hc_mem : c ∈ R c := (hmemR c c).2 Relation.ReflTransGen.refl
  obtain ⟨u, huRc, hmin⟩ :=
    Finset.exists_min_image (R c) (fun a => (R a).card) ⟨c, hc_mem⟩
  refine ⟨u, (hmemR c u).1 huRc, fun y huy => ?_⟩
  obtain ⟨hy, hyθ⟩ := reflTransGen_reacts_mem_supp (c := u) huy
  let v : θ.supp := ⟨⟨y, hy⟩, hyθ⟩
  have hvu : v ∈ R u := (hmemR u v).2 huy
  have hvc : v ∈ R c := (hmemR c v).2 (((hmemR c u).1 huRc).trans huy)
  have hsub : R v ⊆ R u := fun w hw =>
    (hmemR u w).2 (huy.trans ((hmemR v w).1 hw))
  have heq : R v = R u := Finset.eq_of_subset_of_card_le hsub (hmin v hvc)
  have huRv : u ∈ R v := heq.symm ▸ (hmemR u u).2 Relation.ReflTransGen.refl
  exact (hmemR v u).1 huRv

/-- In a weakly reversible network, every linkage class is strongly connected under `N.Reacts`. -/
private lemma strongly_connected_of_isWeaklyReversible (hwr : N.IsWeaklyReversible)
    {θ : N.linkageGraph.ConnectedComponent} (c₁ c₂ : θ.supp) :
    Relation.ReflTransGen N.Reacts c₁.1.1 c₂.1.1 := by
  have hreach : θ.toSimpleGraph.Reachable c₁ c₂ := θ.connected_toSimpleGraph c₁ c₂
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons u v _ hadj _ ih =>
      have hstep : Relation.ReflTransGen N.Reacts u.1.1 v.1.1 := by
        have h1 : N.linkageGraph.Adj u.1 v.1 := hadj
        rw [linkageGraph_adj] at h1
        rcases h1.2 with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
        · exact Relation.ReflTransGen.single ⟨r, hr1, hr2⟩
        · simpa [hr1, hr2] using hwr r
      exact hstep.trans ih

/-! ### 2. Linkage-class kinetic Laplacian, complex map, and incidence span -/

section LinkageClassLinearAlgebra

variable (θ : N.linkageGraph.ConnectedComponent)

/-- Source complex of a reaction in `θ`, viewed as a vertex of `θ.supp`. -/
private def srcθ (r : {r : ρ // N.linkageClassOf r = θ}) : θ.supp :=
  ⟨⟨N.src r.1, src_mem_complexes r.1⟩, r.2⟩

/-- Product complex of a reaction in `θ`, viewed as a vertex of `θ.supp`. -/
private def prodθ (r : {r : ρ // N.linkageClassOf r = θ}) : θ.supp :=
  ⟨⟨N.prod r.1, prod_mem_complexes r.1⟩, (linkageClassOf_prod r.1).trans r.2⟩

/-- The complex-composition linear map `Y_θ : ℝ^{θ} → ℝ^S`, `e_c ↦ c`. -/
private noncomputable def Yθ [Fintype θ.supp] : (θ.supp → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (Matrix.of fun (s : S) (c : θ.supp) => (c.1.1 s : ℝ)).mulVecLin

/-- The complex-space incidence span `Δ_θ = span {e_{prod r} - e_{src r} : r ∈ R_θ}`. -/
private def Δθ [DecidableEq θ.supp] : Submodule ℝ (θ.supp → ℝ) :=
  Submodule.span ℝ (Set.range fun r : {r : ρ // N.linkageClassOf r = θ} =>
    (Pi.single (prodθ θ r) 1 - Pi.single (srcθ θ r) 1 : θ.supp → ℝ))

/-- The weighted reaction Laplacian matrix `A_θ` on `θ.supp` for rate constants `k`. -/
private noncomputable def lapMat [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ) : Matrix θ.supp θ.supp ℝ :=
  Matrix.of fun a b =>
    ∑ r : {r : ρ // N.linkageClassOf r = θ},
      if srcθ θ r = b then
        k r.1 * ((if prodθ θ r = a then (1 : ℝ) else 0) - (if srcθ θ r = a then 1 else 0))
      else 0

/-- The weighted reaction Laplacian as a linear endomorphism of `θ.supp → ℝ`. -/
private noncomputable def lapLin [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ) :
    (θ.supp → ℝ) →ₗ[ℝ] (θ.supp → ℝ) :=
  (lapMat θ k).mulVecLin

/-- Monomial vector `ψ_x(c) = ∏_s x_s^{c(s)}` on `θ.supp`. -/
private def monomialθ [Fintype S] (x : S → ℝ) : θ.supp → ℝ :=
  fun c => ∏ s, x s ^ c.1.1 s

private lemma lapLin_apply [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ)
    (φ : θ.supp → ℝ) (a : θ.supp) :
    lapLin θ k φ a = ∑ r : {r : ρ // N.linkageClassOf r = θ},
      k r.1 * φ (srcθ θ r) *
        ((if prodθ θ r = a then (1 : ℝ) else 0) - (if srcθ θ r = a then 1 else 0)) := by
  simp only [lapLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, lapMat, Matrix.of_apply]
  have h1 : ∀ b : θ.supp,
      (∑ r : {r : ρ // N.linkageClassOf r = θ},
        if srcθ θ r = b then
          k r.1 * ((if prodθ θ r = a then (1 : ℝ) else 0) - (if srcθ θ r = a then 1 else 0))
        else 0) * φ b =
      ∑ r : {r : ρ // N.linkageClassOf r = θ},
        if srcθ θ r = b then
          k r.1 * φ (srcθ θ r) *
            ((if prodθ θ r = a then (1 : ℝ) else 0) - (if srcθ θ r = a then 1 else 0))
        else 0 := fun b => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : srcθ θ r = b
    · rw [ite_eq_left h, ite_eq_left h, h]; ring
    · simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]

private lemma lapLin_eq_sum_single [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ) (φ : θ.supp → ℝ) :
    lapLin θ k φ = ∑ r : {r : ρ // N.linkageClassOf r = θ},
      (k r.1 * φ (srcθ θ r)) • (Pi.single (prodθ θ r) 1 - Pi.single (srcθ θ r) 1 : θ.supp → ℝ) := by
  funext a
  rw [lapLin_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, eq_comm]

private lemma lapLin_mem_Δθ [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ) (φ : θ.supp → ℝ) :
    lapLin θ k φ ∈ Δθ θ := by
  rw [lapLin_eq_sum_single]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

private lemma sum_lapLin_subset [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ)
    (φ : θ.supp → ℝ) (U : Finset θ.supp) :
    ∑ a ∈ U, lapLin θ k φ a = ∑ r : {r : ρ // N.linkageClassOf r = θ},
      k r.1 * φ (srcθ θ r) *
        ((if prodθ θ r ∈ U then (1 : ℝ) else 0) - (if srcθ θ r ∈ U then 1 else 0)) := by
  simp_rw [lapLin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

private lemma lapMat_col_sum [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ) (b : θ.supp) :
    ∑ a : θ.supp, lapMat θ k a b = 0 := by
  simp only [lapMat, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h : srcθ θ r = b
  · simp only [h, ↓reduceIte]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  · simp [h]

private lemma lapMat_offDiag_nonneg [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {a b : θ.supp} (hab : a ≠ b) : 0 ≤ lapMat θ k a b := by
  simp only [lapMat, Matrix.of_apply]
  refine Finset.sum_nonneg fun r _ => ?_
  by_cases h1 : srcθ θ r = b
  · have h2 : srcθ θ r ≠ a := fun h2 => hab (h2.symm.trans h1)
    rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
    split_ifs <;> linarith [hk r.1]
  · simp [h1]

private lemma Yθ_lapLin_apply [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ)
    (φ : θ.supp → ℝ) (s : S) :
    Yθ θ (lapLin θ k φ) s = ∑ r : {r : ρ // N.linkageClassOf r = θ},
      k r.1 * φ (srcθ θ r) * ((N.prod r.1 s : ℝ) - N.src r.1 s) := by
  rw [lapLin_eq_sum_single, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Yθ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte, srcθ, prodθ]

private lemma Yθ_lapLin_monomial [Fintype S] [Fintype ρ] [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] (k : ρ → ℝ) (x : S → ℝ) :
    Yθ θ (lapLin θ k (monomialθ θ x)) = N.linkageClassField θ k x := by
  classical
  funext s
  rw [Yθ_lapLin_apply]
  simp only [monomialθ, srcθ, linkageClassField]
  convert (Finset.sum_subtype (p := fun r => N.linkageClassOf r = θ)
    (univ.filter fun r => N.linkageClassOf r = θ) (fun r => by simp)
    (fun r => k r * (∏ s', x s' ^ N.src r s') * ((N.prod r s : ℝ) - N.src r s))).symm

private lemma linkageClass_graph_iff (c c' : θ.supp) :
    θ.toSimpleGraph.Adj c c' ↔
      c ≠ c' ∧ ∃ r : {r : ρ // N.linkageClassOf r = θ},
        (srcθ θ r = c ∧ prodθ θ r = c') ∨ (srcθ θ r = c' ∧ prodθ θ r = c) := by
  change N.linkageGraph.Adj c c' ↔ _
  rw [linkageGraph_adj]
  constructor
  · rintro ⟨hne, ⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩⟩
    · exact ⟨fun h => hne (congrArg Subtype.val h),
        ⟨r, linkageClassOf_eq_of_src_mem c.2 hr⟩,
        .inl ⟨Subtype.ext (Subtype.ext hr), Subtype.ext (Subtype.ext hr')⟩⟩
    · exact ⟨fun h => hne (congrArg Subtype.val h),
        ⟨r, linkageClassOf_eq_of_src_mem c'.2 hr⟩,
        .inr ⟨Subtype.ext (Subtype.ext hr), Subtype.ext (Subtype.ext hr')⟩⟩
  · rintro ⟨hne, r, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
    · exact ⟨fun h => hne (Subtype.ext h),
        .inl ⟨r.1, congrArg (fun c : θ.supp => c.1.1) hs,
          congrArg (fun c : θ.supp => c.1.1) ht⟩⟩
    · exact ⟨fun h => hne (Subtype.ext h),
        .inr ⟨r.1, congrArg (fun c : θ.supp => c.1.1) hs,
          congrArg (fun c : θ.supp => c.1.1) ht⟩⟩

private lemma finrank_Δθ_eq [Finite ρ] [Fintype θ.supp] [DecidableEq θ.supp] :
    finrank ℝ (Δθ θ) = Fintype.card θ.supp - 1 := by
  have h := MathlibExt.Biology.Dynamics.DeficiencyZero.finrank_span_incidence_eq
    (srcθ θ) (prodθ θ) θ.toSimpleGraph (linkageClass_graph_iff θ)
  have hconn := θ.connected_toSimpleGraph
  have h1 : Nat.card θ.toSimpleGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨hconn.preconnected.subsingleton_connectedComponent,
        ⟨θ.toSimpleGraph.connectedComponentMk hconn.nonempty.some⟩⟩
  rw [h1] at h
  exact h

private lemma finrank_ker_Yθ_inf_Δθ [Finite ρ] [Fintype θ.supp] [DecidableEq θ.supp] :
    (finrank ℝ ↥(LinearMap.ker (Yθ θ) ⊓ Δθ θ) : ℤ) = N.linkageClassDeficiency θ := by
  have h := (N.linkageClassNetwork θ).card_sub_card_sub_finrank_eq_finrank_ker_inf
    (fun c : θ.supp => c.1.1) (srcθ θ) (prodθ θ) (fun _ => rfl) (fun _ => rfl)
    θ.toSimpleGraph (linkageClass_graph_iff θ)
  have hconn := θ.connected_toSimpleGraph
  have h1 : Nat.card θ.toSimpleGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨hconn.preconnected.subsingleton_connectedComponent,
        ⟨θ.toSimpleGraph.connectedComponentMk hconn.nonempty.some⟩⟩
  rw [h1, ← Nat.card_eq_fintype_card] at h
  exact h.symm

private lemma sum_eq_zero_of_mem_Δθ [Fintype θ.supp] [DecidableEq θ.supp]
    {g : θ.supp → ℝ} (hg : g ∈ Δθ θ) : ∑ c : θ.supp, g c = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero])
    (fun a x _ hx => by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]) hg
  rintro _ ⟨r, rfl⟩
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq', mem_univ,
    ↓reduceIte, sub_self]

private lemma sum_mul_dot_eq_zero_of_mem_ker_Yθ [Fintype S] [Fintype θ.supp]
    {g : θ.supp → ℝ} (hg : g ∈ LinearMap.ker (Yθ θ)) (μ : S → ℝ) :
    ∑ c : θ.supp, g c * (∑ s : S, (c.1.1 s : ℝ) * μ s) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hs := congrFun hg s
  simp only [Yθ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply] at hs
  have h1 : ∑ c : θ.supp, g c * ((c.1.1 s : ℝ) * μ s) =
      (∑ c : θ.supp, (c.1.1 s : ℝ) * g c) * μ s := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [h1, hs, zero_mul]

/-! ### 3. Kernel structure of the weighted linkage-class Laplacian -/

/-- If `φ ∈ ker A_θ`, then `|φ| ∈ ker A_θ`. -/
private lemma lapLin_abs_eq_zero [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] {k : ρ → ℝ}
    (hk : ∀ r, 0 < k r) {φ : θ.supp → ℝ} (hφ : lapLin θ k φ = 0) :
    lapLin θ k (fun c => |φ c|) = 0 := by
  let M := lapMat θ k
  let φ₀ : θ.supp → ℝ := fun c => |φ c|
  have hrow : ∀ a : θ.supp, 0 ≤ (M *ᵥ φ₀) a := by
    intro a
    have h0 : ∑ b, M a b * φ b = 0 := by
      simpa [lapLin, M, Matrix.mulVec, dotProduct] using congrFun hφ a
    have hdiag : M a a ≤ 0 := by
      have h := lapMat_col_sum θ k a
      rw [← Finset.add_sum_erase _ _ (mem_univ a)] at h
      have hnn : 0 ≤ ∑ a' ∈ univ.erase a, M a' a :=
        Finset.sum_nonneg fun a' ha' => lapMat_offDiag_nonneg θ hk (Finset.ne_of_mem_erase ha')
      linarith
    simp only [Matrix.mulVec, dotProduct, φ₀]
    rw [← Finset.add_sum_erase _ _ (mem_univ a)] at h0 ⊢
    have habs : |M a a * φ a| ≤ ∑ b ∈ univ.erase a, M a b * |φ b| := by
      rw [show M a a * φ a = -∑ b ∈ univ.erase a, M a b * φ b by linarith, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun b hb => ?_))
      rw [abs_mul, abs_of_nonneg (lapMat_offDiag_nonneg θ hk (Finset.ne_of_mem_erase hb).symm)]
    rw [abs_mul, abs_of_nonpos hdiag] at habs
    linarith
  have hsum : ∑ a : θ.supp, (M *ᵥ φ₀) a = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun b _ => by rw [← Finset.sum_mul, lapMat_col_sum θ k b, zero_mul]
  funext a
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hrow a).1 hsum a (mem_univ a)

/-- The support of a nonnegative kernel vector of `A_θ` is closed under a single reaction step. -/
private lemma ker_pos_of_reacts [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] {k : ρ → ℝ}
    (hk : ∀ r, 0 < k r) {η : θ.supp → ℝ} (hη : ∀ c, 0 ≤ η c) (hker : lapLin θ k η = 0)
    (r : {r : ρ // N.linkageClassOf r = θ}) (hpos : 0 < η (srcθ θ r)) :
    0 < η (prodθ θ r) := by
  by_contra hnot
  have h0 : η (prodθ θ r) = 0 := le_antisymm (not_lt.mp hnot) (hη _)
  have hbal := congrFun hker (prodθ θ r)
  rw [lapLin_apply, Pi.zero_apply] at hbal
  have hterm : ∀ r' : {r : ρ // N.linkageClassOf r = θ},
      k r'.1 * η (srcθ θ r') *
        ((if prodθ θ r' = prodθ θ r then (1 : ℝ) else 0) -
          (if srcθ θ r' = prodθ θ r then 1 else 0)) =
      if prodθ θ r' = prodθ θ r then k r'.1 * η (srcθ θ r') else 0 := by
    intro r'
    by_cases hs : srcθ θ r' = prodθ θ r
    · rw [hs, h0, mul_zero, zero_mul]; split_ifs <;> ring
    · rw [ite_eq_right hs, sub_zero]; split_ifs <;> ring
  simp_rw [hterm] at hbal
  have hnn : ∀ r' ∈ (univ : Finset {r : ρ // N.linkageClassOf r = θ}),
      0 ≤ if prodθ θ r' = prodθ θ r then k r'.1 * η (srcθ θ r') else 0 := fun r' _ => by
    split_ifs
    · exact mul_nonneg (hk r'.1).le (hη _)
    · exact le_rfl
  have hr0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hbal r (mem_univ r)
  simp only [↓reduceIte] at hr0
  linarith [mul_pos (hk r.1) hpos]

/-- The support of a nonnegative kernel vector of `A_θ` is forward-closed along directed paths. -/
private lemma ker_pos_of_reflTransGen [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}] {k : ρ → ℝ}
    (hk : ∀ r, 0 < k r) {η : θ.supp → ℝ} (hη : ∀ c, 0 ≤ η c) (hker : lapLin θ k η = 0)
    {c₁ c₂ : θ.supp} (hpath : Relation.ReflTransGen N.Reacts c₁.1.1 c₂.1.1)
    (hpos : 0 < η c₁) : 0 < η c₂ := by
  suffices h : ∀ y : S → ℕ, Relation.ReflTransGen N.Reacts c₁.1.1 y →
      ∀ (hy : y ∈ N.complexes) (hyθ : (⟨y, hy⟩ : N.complexes) ∈ θ.supp),
        0 < η ⟨⟨y, hy⟩, hyθ⟩ from h c₂.1.1 hpath c₂.1.2 c₂.2
  intro y hpy
  induction hpy with
  | refl =>
      intro hy hyθ
      have heq : (⟨⟨c₁.1.1, hy⟩, hyθ⟩ : θ.supp) = c₁ := Subtype.ext (Subtype.ext rfl)
      rwa [heq]
  | tail hca hab ih =>
      intro hy hyθ
      obtain ⟨ha, haθ⟩ := reflTransGen_reacts_mem_supp (c := c₁) hca
      have hpa := ih ha haθ
      obtain ⟨r, hr1, hr2⟩ := hab
      have hrθ : N.linkageClassOf r = θ := linkageClassOf_eq_of_src_mem haθ hr1
      have hsrc : srcθ θ ⟨r, hrθ⟩ = ⟨⟨_, ha⟩, haθ⟩ := Subtype.ext (Subtype.ext hr1)
      have hprod : prodθ θ ⟨r, hrθ⟩ = ⟨⟨_, hy⟩, hyθ⟩ := Subtype.ext (Subtype.ext hr2)
      rw [← hprod]
      exact ker_pos_of_reacts θ hk hη hker ⟨r, hrθ⟩ (hsrc.symm ▸ hpa)

/-- Under `OneTerminalClassPerLinkageClass`, no vector in `ker A_θ` takes both strictly positive
and strictly negative values on `θ.supp`. -/
private lemma ker_sign_consistent_of_oneTerminal [Finite ρ] [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}]
    (hT : N.OneTerminalClassPerLinkageClass) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {φ : θ.supp → ℝ} (hker : lapLin θ k φ = 0)
    {c₁ c₂ : θ.supp} (h1 : 0 < φ c₁) (h2 : φ c₂ < 0) : False := by
  have habs := lapLin_abs_eq_zero θ hk hker
  let ηp : θ.supp → ℝ := fun c => (|φ c| + φ c) / 2
  let ηm : θ.supp → ℝ := fun c => (|φ c| - φ c) / 2
  have hkerp : lapLin θ k ηp = 0 := by
    have h : ηp = (1 / 2 : ℝ) • ((fun c => |φ c|) + φ) := by
      funext c; simp [ηp]; ring
    rw [h, map_smul, map_add, habs, hker, add_zero, smul_zero]
  have hkerm : lapLin θ k ηm = 0 := by
    have h : ηm = (1 / 2 : ℝ) • ((fun c => |φ c|) - φ) := by
      funext c; simp [ηm]; ring
    rw [h, map_smul, map_sub, habs, hker, sub_zero, smul_zero]
  have hnnp : ∀ c, 0 ≤ ηp c := fun c => by
    simp only [ηp]; linarith [neg_abs_le (φ c)]
  have hnnm : ∀ c, 0 ≤ ηm c := fun c => by
    simp only [ηm]; linarith [le_abs_self (φ c)]
  have hpos1 : 0 < ηp c₁ := by simp only [ηp, abs_of_pos h1]; linarith
  have hpos2 : 0 < ηm c₂ := by simp only [ηm, abs_of_neg h2]; linarith
  obtain ⟨u₁, hcu₁, hu₁T⟩ := exists_terminal_reachable c₁
  obtain ⟨u₂, hcu₂, hu₂T⟩ := exists_terminal_reachable c₂
  have hpu₁ : 0 < ηp u₁ := ker_pos_of_reflTransGen θ hk hnnp hkerp hcu₁ hpos1
  have hpu₂ : 0 < ηm u₂ := ker_pos_of_reflTransGen θ hk hnnm hkerm hcu₂ hpos2
  have hu12 : Relation.ReflTransGen N.Reacts u₁.1.1 u₂.1.1 :=
    (hT θ).2 u₁.1 u₁.2 u₂.1 u₂.2 hu₁T hu₂T
  have hpu₂' : 0 < ηp u₂ := ker_pos_of_reflTransGen θ hk hnnp hkerp hu12 hpu₁
  simp only [ηp, ηm] at hpu₂ hpu₂'
  rcases le_total 0 (φ u₂) with h | h
  · rw [abs_of_nonneg h] at hpu₂; linarith
  · rw [abs_of_nonpos h] at hpu₂'; linarith

/-- In a weakly reversible network, `ker A_θ` is 1-dimensional, spanned by a strictly positive
vector `η_θ`, and `im A_θ = Δ_θ`. -/
private lemma exists_pos_ker_and_range_eq_Δθ_of_isWeaklyReversible [Finite ρ] [Fintype θ.supp]
    [DecidableEq θ.supp] [Fintype {r : ρ // N.linkageClassOf r = θ}]
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) :
    ∃ η : θ.supp → ℝ, (∀ c, 0 < η c) ∧ lapLin θ k η = 0 ∧
      LinearMap.range (lapLin θ k) = Δθ θ := by
  have hne : Nonempty θ.supp := θ.connected_toSimpleGraph.nonempty
  have hdet : (lapMat θ k).det = 0 := Matrix.exists_vecMul_eq_zero_iff.1
    ⟨1, one_ne_zero, funext fun b => by
      simpa [Matrix.vecMul, dotProduct] using lapMat_col_sum θ k b⟩
  obtain ⟨φ, hφ0, hMφ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let η : θ.supp → ℝ := fun c => |φ c|
  have hkerη : lapLin θ k η = 0 := lapLin_abs_eq_zero θ hk hMφ
  have hnnη : ∀ c, 0 ≤ η c := fun c => abs_nonneg _
  have hex : ∃ c₀ : θ.supp, 0 < η c₀ := by
    by_contra h
    push Not at h
    apply hφ0
    funext c
    exact abs_eq_zero.mp (le_antisymm (h c) (abs_nonneg _))
  obtain ⟨c₀, hc₀⟩ := hex
  have hposη : ∀ c : θ.supp, 0 < η c := fun c =>
    ker_pos_of_reflTransGen θ hk hnnη hkerη (strongly_connected_of_isWeaklyReversible hwr c₀ c) hc₀
  have hker_span : ∀ ψ : θ.supp → ℝ, lapLin θ k ψ = 0 → ∃ α : ℝ, ψ = α • η := by
    intro ψ hψ
    let α : ℝ := ψ c₀ / η c₀
    refine ⟨α, ?_⟩
    let δ : θ.supp → ℝ := ψ - α • η
    have hkerδ : lapLin θ k δ = 0 := by
      simp only [δ, map_sub, map_smul, hψ, hkerη, smul_zero, sub_zero]
    have habsδ : lapLin θ k (fun c => |δ c|) = 0 := lapLin_abs_eq_zero θ hk hkerδ
    have hδc₀ : |δ c₀| = 0 := by
      simp only [δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α,
        div_mul_cancel₀ _ (hposη c₀).ne', sub_self, abs_zero]
    have hδ0 : ∀ c : θ.supp, δ c = 0 := by
      intro c
      by_contra hc
      have hposc : 0 < |δ c| := abs_pos.2 hc
      have hposc₀ := ker_pos_of_reflTransGen θ hk (fun _ => abs_nonneg _) habsδ
        (strongly_connected_of_isWeaklyReversible hwr c c₀) hposc
      linarith
    funext c
    have := hδ0 c
    simp only [δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have hker_eq : LinearMap.ker (lapLin θ k) = Submodule.span ℝ ({η} : Set (θ.supp → ℝ)) := by
    ext ψ
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hψ
      obtain ⟨α, rfl⟩ := hker_span ψ hψ
      exact ⟨α, rfl⟩
    · rintro ⟨α, rfl⟩
      rw [map_smul, hkerη, smul_zero]
  have hη_ne : η ≠ 0 := fun h => (hposη c₀).ne' (congrFun h c₀)
  have hker_dim : finrank ℝ (LinearMap.ker (lapLin θ k)) = 1 := by
    rw [hker_eq, finrank_span_singleton hη_ne]
  have hrange_le : LinearMap.range (lapLin θ k) ≤ Δθ θ := by
    rintro _ ⟨ψ, rfl⟩
    exact lapLin_mem_Δθ θ k ψ
  have hrn := LinearMap.finrank_range_add_finrank_ker (lapLin θ k)
  rw [hker_dim, Module.finrank_fintype_fun_eq_card] at hrn
  have hcard_pos : 1 ≤ Fintype.card θ.supp := Fintype.card_pos
  have hrange_dim : finrank ℝ (LinearMap.range (lapLin θ k)) = finrank ℝ (Δθ θ) := by
    rw [finrank_Δθ_eq θ]
    omega
  exact ⟨η, hposη, hkerη, Submodule.eq_of_le_of_finrank_eq hrange_le hrange_dim⟩

/-! ### 4. Uniqueness half of the deficiency-one theorem -/

/-- Any two elements of a submodule of dimension at most `1` are scalar multiples of a single
element of that submodule. -/
private lemma exists_common_generator_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {P : Submodule ℝ V} (hP : finrank ℝ P ≤ 1) {u v : V}
    (hu : u ∈ P) (hv : v ∈ P) :
    ∃ g ∈ P, ∃ a b : ℝ, u = a • g ∧ v = b • g := by
  by_cases hu0 : u = 0
  · exact ⟨v, hv, 0, 1, by simp [hu0], by simp⟩
  · refine ⟨u, hu, 1, ?_⟩
    have hsp : Submodule.span ℝ ({(⟨u, hu⟩ : P)} : Set P) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have huP : (⟨u, hu⟩ : P) ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
      have h1 : finrank ℝ (Submodule.span ℝ ({(⟨u, hu⟩ : P)} : Set P)) = 1 :=
        finrank_span_singleton huP
      have hle : finrank ℝ (Submodule.span ℝ ({(⟨u, hu⟩ : P)} : Set P)) ≤ finrank ℝ P :=
        Submodule.finrank_le _
      omega
    have hvmem : (⟨v, hv⟩ : P) ∈ Submodule.span ℝ ({(⟨u, hu⟩ : P)} : Set P) := hsp.symm ▸ trivial
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hvmem
    exact ⟨b, (one_smul ℝ u).symm, (congrArg Subtype.val hb).symm⟩

/-- In a connected simple graph, any nonempty proper subset of vertices has a crossing edge. -/
private lemma exists_crossing_edge_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {U : Finset V} (hU : U.Nonempty)
    (hUc : (Uᶜ : Finset V).Nonempty) :
    ∃ a ∈ U, ∃ b ∈ Uᶜ, G.Adj a b := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hUc
  obtain ⟨p⟩ := hG u v
  induction p with
  | nil => exact absurd hu (Finset.mem_compl.1 hv)
  | @cons x y z hadj rest ih =>
      by_cases hy : y ∈ U
      · exact ih hy hv
      · exact ⟨x, hu, y, Finset.mem_compl.2 hy, hadj⟩

/-- **Core uniqueness lemma on a single linkage class:** if `θ` has a unique terminal strong
linkage class and `δ_θ ≤ 1`, and `x, y > 0` both annihilate `linkageClassField θ k`, then
`c ↦ ⟨c, log(x/y)⟩` is constant on `θ.supp`. -/
private lemma dot_const_on_linkageClass_of_deficiency_le_one [Fintype S] [Fintype ρ]
    (hT : N.OneTerminalClassPerLinkageClass) (hδθ : N.linkageClassDeficiency θ ≤ 1)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x y : S → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxθ : N.linkageClassField θ k x = 0) (hyθ : N.linkageClassField θ k y = 0) :
    ∀ c₁ c₂ : θ.supp,
      ∑ s : S, (c₁.1.1 s : ℝ) * (Real.log (x s) - Real.log (y s)) =
        ∑ s : S, (c₂.1.1 s : ℝ) * (Real.log (x s) - Real.log (y s)) := by
  classical
  let : Fintype θ.supp := Fintype.ofFinite θ.supp
  let μ : S → ℝ := fun s => Real.log (x s) - Real.log (y s)
  let f : θ.supp → ℝ := fun c => ∑ s : S, (c.1.1 s : ℝ) * μ s
  change ∀ c₁ c₂ : θ.supp, f c₁ = f c₂
  by_contra hnot
  push Not at hnot
  obtain ⟨c₁₀, c₂₀, hne12⟩ := hnot
  -- Express `A_θ ψ_x` and `A_θ ψ_y` as multiples of a single `g ∈ ker Y_θ ∩ Δ_θ`.
  have hfin : finrank ℝ ↥(LinearMap.ker (Yθ θ) ⊓ Δθ θ) ≤ 1 := by
    have h := finrank_ker_Yθ_inf_Δθ θ
    omega
  have hx_mem : lapLin θ k (monomialθ θ x) ∈ LinearMap.ker (Yθ θ) ⊓ Δθ θ :=
    Submodule.mem_inf.2
      ⟨LinearMap.mem_ker.2 (by rw [Yθ_lapLin_monomial θ k x, hxθ]), lapLin_mem_Δθ θ k _⟩
  have hy_mem : lapLin θ k (monomialθ θ y) ∈ LinearMap.ker (Yθ θ) ⊓ Δθ θ :=
    Submodule.mem_inf.2
      ⟨LinearMap.mem_ker.2 (by rw [Yθ_lapLin_monomial θ k y, hyθ]), lapLin_mem_Δθ θ k _⟩
  obtain ⟨g, hg_inf, lx, ly, hlx, hly⟩ :=
    exists_common_generator_of_finrank_le_one hfin hx_mem hy_mem
  obtain ⟨hg_ker, hg_Δ⟩ := Submodule.mem_inf.1 hg_inf
  -- Relate `monomialθ x` to `monomialθ y * exp (f c)`.
  have hψy_pos : ∀ c : θ.supp, 0 < monomialθ θ y c := fun c =>
    Finset.prod_pos fun s _ => pow_pos (hy s) _
  have hψx_eq : ∀ c : θ.supp, monomialθ θ x c = monomialθ θ y c * Real.exp (f c) := fun c => by
    simp only [monomialθ, f, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hx s), Real.exp_log (hy s), div_pow,
      mul_div_cancel₀ _ (pow_pos (hy s) _).ne']
  -- Enumerate the distinct values of `f` in strictly increasing order `m_0 < m_1 < ... < m_p`.
  let Svals : Finset ℝ := Finset.univ.image f
  let vals : List ℝ := Svals.sort (· ≤ ·)
  have hvals_sorted : vals.Pairwise (· < ·) :=
    ((Svals.pairwise_sort (· ≤ ·)).and (Svals.sort_nodup (· ≤ ·))).imp fun h =>
      lt_of_le_of_ne h.1 h.2
  have hvals_mem : ∀ v : ℝ, v ∈ vals ↔ v ∈ Svals := fun v => Svals.mem_sort (· ≤ ·)
  have hvals_len : 2 ≤ vals.length := by
    rw [Finset.length_sort]
    have h1 : f c₁₀ ∈ Svals := Finset.mem_image_of_mem f (mem_univ _)
    have h2 : f c₂₀ ∈ Svals := Finset.mem_image_of_mem f (mem_univ _)
    have hsub : ({f c₁₀, f c₂₀} : Finset ℝ) ⊆ Svals := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc 2 = ({f c₁₀, f c₂₀} : Finset ℝ).card := (Finset.card_pair hne12).symm
      _ ≤ Svals.card := Finset.card_le_card hsub
  let p : ℕ := vals.length - 1
  have hp_pos : 0 < p := by omega
  have hp_lt : p < vals.length := by omega
  have h0_lt : 0 < vals.length := by omega
  let m₀ : ℝ := vals[0]
  let mₚ : ℝ := vals[p]
  have hm_strict : ∀ {i j : ℕ} (hi : i < vals.length) (hj : j < vals.length),
      i < j → vals[i] < vals[j] := fun {i j} hi hj hij =>
    List.pairwise_iff_getElem.1 hvals_sorted i j hi hj hij
  have hm₀_lt_mₚ : m₀ < mₚ := hm_strict h0_lt hp_lt hp_pos
  have hf_ge_m₀ : ∀ c : θ.supp, m₀ ≤ f c := by
    intro c
    have hmem : f c ∈ vals := (hvals_mem _).2 (Finset.mem_image_of_mem f (mem_univ _))
    obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hmem
    rw [← hfi]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact le_rfl
    · exact (hm_strict h0_lt hi hpos).le
  have hf_le_mₚ : ∀ c : θ.supp, f c ≤ mₚ := by
    intro c
    have hmem : f c ∈ vals := (hvals_mem _).2 (Finset.mem_image_of_mem f (mem_univ _))
    obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hmem
    rw [← hfi]
    by_cases hip : i = p
    · subst hip; exact le_rfl
    · exact (hm_strict hi hp_lt (by omega)).le
  obtain ⟨c_min, _, hc_min⟩ : ∃ c ∈ (univ : Finset θ.supp), f c = m₀ :=
    Finset.mem_image.1 ((hvals_mem m₀).1 (List.getElem_mem h0_lt))
  obtain ⟨c_max, _, hc_max⟩ : ∃ c ∈ (univ : Finset θ.supp), f c = mₚ :=
    Finset.mem_image.1 ((hvals_mem mₚ).1 (List.getElem_mem hp_lt))
  -- Define `φ_t = e^t ψ_y - ψ_x` and prove cut positivity off `Svals`.
  let φ : ℝ → θ.supp → ℝ := fun t c => Real.exp t * monomialθ θ y c - monomialθ θ x c
  have hlapφ : ∀ t : ℝ, lapLin θ k (φ t) = (Real.exp t * ly - lx) • g := fun t => by
    have h : φ t = Real.exp t • monomialθ θ y - monomialθ θ x := by
      funext c; simp [φ]
    rw [h, map_sub, map_smul, hly, hlx, smul_smul, sub_smul]
  have hφ_eq : ∀ t c, φ t c = monomialθ θ y c * (Real.exp t - Real.exp (f c)) := fun t c => by
    simp only [φ, hψx_eq c]; ring
  have hcut_pos : ∀ t ∈ Set.Ioo m₀ mₚ, t ∉ Svals →
      0 < (Real.exp t * ly - lx) * ∑ a ∈ univ.filter (fun c : θ.supp => t < f c), g a := by
    intro t ⟨ht0, htp⟩ ht_not
    let U : Finset θ.supp := univ.filter fun c => t < f c
    have hU_ne : U.Nonempty := ⟨c_max, mem_filter.2 ⟨mem_univ _, hc_max.symm ▸ htp⟩⟩
    have hUc_ne : (Uᶜ : Finset θ.supp).Nonempty :=
      ⟨c_min, mem_compl.2 (by simp [U, hc_min, ht0.le])⟩
    have hnot_eq : ∀ c : θ.supp, f c ≠ t := fun c h =>
      ht_not (h ▸ Finset.mem_image_of_mem f (mem_univ c))
    have hφ_neg_U : ∀ c ∈ U, φ t c < 0 := fun c hc => by
      rw [hφ_eq]
      have hlt : Real.exp t < Real.exp (f c) := Real.exp_lt_exp.2 (mem_filter.1 hc).2
      exact mul_neg_of_pos_of_neg (hψy_pos c) (by linarith)
    have hφ_pos_Uc : ∀ c ∉ U, 0 < φ t c := fun c hc => by
      rw [hφ_eq]
      have hle : f c ≤ t := not_lt.1 (fun h => hc (mem_filter.2 ⟨mem_univ _, h⟩))
      have hlt : f c < t := lt_of_le_of_ne hle (hnot_eq c)
      exact mul_pos (hψy_pos c) (by linarith [Real.exp_lt_exp.2 hlt])
    have hsum_eq : (Real.exp t * ly - lx) * ∑ a ∈ U, g a =
        ∑ r : {r : ρ // N.linkageClassOf r = θ},
          k r.1 * φ t (srcθ θ r) *
            ((if prodθ θ r ∈ U then (1 : ℝ) else 0) - (if srcθ θ r ∈ U then 1 else 0)) := by
      rw [← sum_lapLin_subset θ k (φ t) U, hlapφ t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by simp
    rw [hsum_eq]
    have hterm_nn : ∀ r ∈ (univ : Finset {r : ρ // N.linkageClassOf r = θ}),
        0 ≤ k r.1 * φ t (srcθ θ r) *
          ((if prodθ θ r ∈ U then (1 : ℝ) else 0) - (if srcθ θ r ∈ U then 1 else 0)) := by
      intro r _
      by_cases hs : srcθ θ r ∈ U <;> by_cases hp : prodθ θ r ∈ U
      · simp [hs, hp]
      · simp only [hs, hp, ↓reduceIte, zero_sub, mul_neg, mul_one]
        linarith [mul_neg_of_pos_of_neg (hk r.1) (hφ_neg_U _ hs)]
      · simp only [hs, hp, ↓reduceIte, sub_zero, mul_one]
        exact (mul_pos (hk r.1) (hφ_pos_Uc _ hs)).le
      · simp [hs, hp]
    obtain ⟨a, haU, b, hbUc, hadj⟩ :=
      exists_crossing_edge_of_connected θ.connected_toSimpleGraph hU_ne hUc_ne
    obtain ⟨_, r₀, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩ := (linkageClass_graph_iff θ a b).1 hadj
    · refine Finset.sum_pos' hterm_nn ⟨r₀, mem_univ r₀, ?_⟩
      have hs : srcθ θ r₀ ∈ U := hr1 ▸ haU
      have hp : prodθ θ r₀ ∉ U := hr2 ▸ mem_compl.1 hbUc
      simp only [hs, hp, ↓reduceIte, zero_sub, mul_neg, mul_one]
      linarith [mul_neg_of_pos_of_neg (hk r₀.1) (hφ_neg_U _ hs)]
    · refine Finset.sum_pos' hterm_nn ⟨r₀, mem_univ r₀, ?_⟩
      have hs : srcθ θ r₀ ∉ U := hr1 ▸ mem_compl.1 hbUc
      have hp : prodθ θ r₀ ∈ U := hr2 ▸ haU
      simp only [hs, hp, ↓reduceIte, sub_zero, mul_one]
      exact mul_pos (hk r₀.1) (hφ_pos_Uc _ hs)
  -- Show `e^t ly - lx ≠ 0` everywhere on `Ioo m₀ mₚ`.
  have hcoeff_ne : ∀ t ∈ Set.Ioo m₀ mₚ, Real.exp t * ly - lx ≠ 0 := by
    intro t ⟨ht0, htp⟩ h0
    by_cases hmem : t ∈ Svals
    · have hker : lapLin θ k (φ t) = 0 := by rw [hlapφ t, h0, zero_smul]
      have hpos : 0 < φ t c_min := by
        rw [hφ_eq, hc_min]
        exact mul_pos (hψy_pos c_min) (by linarith [Real.exp_lt_exp.2 ht0])
      have hneg : φ t c_max < 0 := by
        rw [hφ_eq, hc_max]
        exact mul_neg_of_pos_of_neg (hψy_pos c_max) (by linarith [Real.exp_lt_exp.2 htp])
      exact ker_sign_consistent_of_oneTerminal θ hT hk hker hpos hneg
    · have hpos := hcut_pos t ⟨ht0, htp⟩ hmem
      rw [h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
  -- By IVT, `e^t ly - lx` has strictly constant sign on `Ioo m₀ mₚ`.
  have hconst_sign : (∀ t ∈ Set.Ioo m₀ mₚ, 0 < Real.exp t * ly - lx) ∨
      (∀ t ∈ Set.Ioo m₀ mₚ, Real.exp t * ly - lx < 0) := by
    let t_mid : ℝ := (m₀ + mₚ) / 2
    have htm : t_mid ∈ Set.Ioo m₀ mₚ :=
      ⟨by simp only [t_mid]; linarith, by simp only [t_mid]; linarith⟩
    have hcont : Continuous (fun t : ℝ => Real.exp t * ly - lx) := by fun_prop
    rcases lt_or_gt_of_ne (hcoeff_ne t_mid htm) with hneg | hpos
    · right
      intro t ht
      by_contra hge
      have hge' : 0 < Real.exp t * ly - lx := lt_of_le_of_ne (not_lt.1 hge) (hcoeff_ne t ht).symm
      rcases le_total t_mid t with hle | hle
      · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hle hcont.continuousOn
          ⟨hneg.le, hge'.le⟩
        exact hcoeff_ne t₀ ⟨lt_of_lt_of_le htm.1 ht₀_mem.1, lt_of_le_of_lt ht₀_mem.2 ht.2⟩ ht₀_eq
      · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' hle hcont.continuousOn
          ⟨hneg.le, hge'.le⟩
        exact hcoeff_ne t₀ ⟨lt_of_lt_of_le ht.1 ht₀_mem.1, lt_of_le_of_lt ht₀_mem.2 htm.2⟩ ht₀_eq
    · left
      intro t ht
      by_contra hle
      have hle' : Real.exp t * ly - lx < 0 := lt_of_le_of_ne (not_lt.1 hle) (hcoeff_ne t ht)
      rcases le_total t t_mid with hle0 | hle0
      · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hle0 hcont.continuousOn
          ⟨hle'.le, hpos.le⟩
        exact hcoeff_ne t₀ ⟨lt_of_lt_of_le ht.1 ht₀_mem.1, lt_of_le_of_lt ht₀_mem.2 htm.2⟩ ht₀_eq
      · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' hle0 hcont.continuousOn
          ⟨hle'.le, hpos.le⟩
        exact hcoeff_ne t₀ ⟨lt_of_lt_of_le htm.1 ht₀_mem.1, lt_of_le_of_lt ht₀_mem.2 ht.2⟩ ht₀_eq
  -- Evaluate `G j = ∑_{f c ≥ vals[j+1]} g c` at the midpoint of each gap `(vals[j], vals[j+1])`.
  let G : Fin p → ℝ := fun j =>
    ∑ a ∈ univ.filter (fun c : θ.supp => vals[j.1 + 1]'(by omega) ≤ f c), g a
  have hG_eq_mid : ∀ j : Fin p,
      let tj : ℝ := (vals[j.1]'(by omega) + vals[j.1 + 1]'(by omega)) / 2
      G j = ∑ a ∈ univ.filter (fun c : θ.supp => tj < f c), g a ∧
        tj ∈ Set.Ioo m₀ mₚ ∧ tj ∉ Svals := by
    intro j
    have hjlt : vals[j.1]'(by omega) < vals[j.1 + 1]'(by omega) :=
      hm_strict (by omega) (by omega) (Nat.lt_succ_self j.1)
    let tj : ℝ := (vals[j.1]'(by omega) + vals[j.1 + 1]'(by omega)) / 2
    have ht_gt : vals[j.1]'(by omega) < tj := by simp only [tj]; linarith
    have ht_lt : tj < vals[j.1 + 1]'(by omega) := by simp only [tj]; linarith
    have htm₀ : m₀ < tj := by
      rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
      · simpa [m₀, h0] using ht_gt
      · exact (hm_strict h0_lt (by omega) hpos).trans ht_gt
    have htmₚ : tj < mₚ := by
      by_cases hj1 : j.1 + 1 = p
      · simpa [mₚ, hj1] using ht_lt
      · exact ht_lt.trans (hm_strict (by omega) hp_lt (by omega))
    have ht_not : tj ∉ Svals := by
      intro hmem
      obtain ⟨i, hi, hti⟩ := List.getElem_of_mem ((hvals_mem _).2 hmem)
      rcases le_or_gt i j.1 with hle | hgt
      · have : vals[i] ≤ vals[j.1]'(by omega) := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact (hm_strict hi (by omega) hlt).le
        linarith
      · have hge : j.1 + 1 ≤ i := hgt
        have : vals[j.1 + 1]'(by omega) ≤ vals[i] := by
          rcases eq_or_lt_of_le hge with hEq | hlt
          · subst hEq; exact le_rfl
          · exact (hm_strict (by omega) hi hlt).le
        linarith
    refine ⟨Finset.sum_congr ?_ fun _ _ => rfl, ⟨htm₀, htmₚ⟩, ht_not⟩
    ext c
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact lt_of_lt_of_le ht_lt h
    · intro h
      have hmem : f c ∈ vals := (hvals_mem _).2 (Finset.mem_image_of_mem f (mem_univ c))
      obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hmem
      rw [← hfi] at h ⊢
      by_contra hlt
      have hij : i ≤ j.1 := by
        by_contra hgt
        have hge : j.1 + 1 ≤ i := by omega
        rcases eq_or_lt_of_le hge with hEq | hlt'
        · subst hEq; exact hlt le_rfl
        · exact hlt (hm_strict (by omega) hi hlt').le
      have : vals[i] ≤ vals[j.1]'(by omega) := by
        rcases eq_or_lt_of_le hij with rfl | hlt'
        · exact le_rfl
        · exact (hm_strict hi (by omega) hlt').le
      linarith
  -- Abel summation identity: `∑ j : Fin p, (vals[j+1] - vals[j]) * G j = 0`.
  have habel : ∑ j : Fin p, (vals[j.1 + 1]'(by omega) - vals[j.1]'(by omega)) * G j = 0 := by
    have hswap : ∑ j : Fin p, (vals[j.1 + 1]'(by omega) - vals[j.1]'(by omega)) * G j =
        ∑ c : θ.supp, g c * ∑ j : Fin p,
          if vals[j.1 + 1]'(by omega) ≤ f c
          then vals[j.1 + 1]'(by omega) - vals[j.1]'(by omega) else 0 := by
      simp only [G, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have htele : ∀ c : θ.supp,
        (∑ j : Fin p, if vals[j.1 + 1]'(by omega) ≤ f c
          then vals[j.1 + 1]'(by omega) - vals[j.1]'(by omega) else 0) = f c - m₀ := by
      intro c
      have hmem : f c ∈ vals := (hvals_mem _).2 (Finset.mem_image_of_mem f (mem_univ c))
      obtain ⟨r, hr, hfr⟩ := List.getElem_of_mem hmem
      let v : ℕ → ℝ := fun k => if h : k < vals.length then vals[k] else 0
      have hv_eq : ∀ i (hi : i < vals.length), v i = vals[i] := fun i hi => by simp [v, hi]
      have hsum_range : ∀ k, (∑ j ∈ Finset.range k, (v (j + 1) - v j)) = v k - v 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k' ih =>
            rw [Finset.sum_range_succ, ih]
            ring
      have heq_sum : (∑ j : Fin p, if vals[j.1 + 1]'(by omega) ≤ f c
            then vals[j.1 + 1]'(by omega) - vals[j.1]'(by omega) else 0) =
          ∑ j ∈ Finset.range r, (v (j + 1) - v j) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun j : Fin p => j.1) ?_ ?_ ?_ ?_
        · intro j hj
          have hle : vals[j.1 + 1]'(by omega) ≤ vals[r] := hfr ▸ (mem_filter.1 hj).2
          rw [Finset.mem_range]
          by_contra hge
          exact not_lt_of_ge hle (hm_strict hr (by omega) (by omega))
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          have hkr : k < r := Finset.mem_range.1 hk
          refine ⟨⟨k, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
          rw [← hfr]
          rcases eq_or_lt_of_le (show k + 1 ≤ r by omega) with hEq | hlt
          · subst hEq; exact le_rfl
          · exact (hm_strict (by omega) hr hlt).le
        · intro j _
          rw [hv_eq (j.1 + 1) (by omega), hv_eq j.1 (by omega)]
      rw [heq_sum, hsum_range r, hv_eq r hr, hv_eq 0 h0_lt, hfr]
    rw [hswap]
    simp_rw [htele, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_eq_zero_of_mem_Δθ θ hg_Δ, zero_mul, sub_zero]
    exact sum_mul_dot_eq_zero_of_mem_ker_Yθ θ hg_ker μ
  -- Every term in `habel` has the same strict sign, contradicting `habel = 0` since `p > 0`.
  have hgap_pos : ∀ j : Fin p, 0 < vals[j.1 + 1]'(by omega) - vals[j.1]'(by omega) := fun j =>
    sub_pos.2 (hm_strict (by omega) (by omega) (Nat.lt_succ_self j.1))
  rcases hconst_sign with hpos | hneg
  · have hG_pos : ∀ j : Fin p, 0 < G j := fun j => by
      obtain ⟨hGj, htm, htnot⟩ := hG_eq_mid j
      rw [hGj]
      have hprod := hcut_pos _ htm htnot
      have hc := hpos _ htm
      nlinarith
    have hsum_pos : 0 < ∑ j : Fin p, (vals[j.1 + 1]'(by omega) - vals[j.1]'(by omega)) * G j :=
      Finset.sum_pos (fun j _ => mul_pos (hgap_pos j) (hG_pos j))
        ⟨⟨0, hp_pos⟩, mem_univ _⟩
    linarith
  · have hG_neg : ∀ j : Fin p, G j < 0 := fun j => by
      obtain ⟨hGj, htm, htnot⟩ := hG_eq_mid j
      rw [hGj]
      have hprod := hcut_pos _ htm htnot
      have hc := hneg _ htm
      nlinarith
    have hsum_neg : ∑ j : Fin p, (vals[j.1 + 1]'(by omega) - vals[j.1]'(by omega)) * G j < 0 :=
      Finset.sum_neg (fun j _ => mul_neg_of_pos_of_neg (hgap_pos j) (hG_neg j))
        ⟨⟨0, hp_pos⟩, mem_univ _⟩
    linarith

end LinkageClassLinearAlgebra

/-- **Feinberg's deficiency-one theorem, uniqueness** (Feinberg 1987, Theorem 6.2.1; Feinberg 1995;
Johnston 2016, Theorem 2.2). Under hypotheses (1)–(3), two positive steady states in the same
stoichiometric compatibility class are equal. -/
theorem eq_of_pos_steadyState [Fintype S] [Fintype ρ]
    (hT : N.OneTerminalClassPerLinkageClass)
    [Fintype N.linkageGraph.ConnectedComponent] (hδ : ∀ θ, N.linkageClassDeficiency θ ≤ 1)
    (hsum : ∑ θ, N.linkageClassDeficiency θ = N.deficiency)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x y : S → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxy : x - y ∈ N.stoichiometricSubspace) (hxe : N.massActionField k x = 0)
    (hye : N.massActionField k y = 0) :
    x = y := by
  classical
  have hx_dec := (massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum).1 hxe
  have hy_dec := (massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum).1 hye
  refine eq_of_sub_mem_log_orthogonal hx hy hxy fun v hv => ?_
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [dotProduct_add, ha, hb, add_zero])
    (fun r a _ ha => by rw [dotProduct_smul, ha, smul_zero]) hv
  rintro _ ⟨r, rfl⟩
  let θ := N.linkageClassOf r
  have hconst := dot_const_on_linkageClass_of_deficiency_le_one θ hT (hδ θ) hk hx hy
    (hx_dec θ) (hy_dec θ) (prodθ θ ⟨r, rfl⟩) (srcθ θ ⟨r, rfl⟩)
  simp only [dotProduct, prodθ, srcθ] at hconst ⊢
  have hsub : (∑ s : S, (Real.log (x s) - Real.log (y s)) * ((N.prod r s : ℝ) - N.src r s)) =
      (∑ s : S, (N.prod r s : ℝ) * (Real.log (x s) - Real.log (y s))) -
        (∑ s : S, (N.src r s : ℝ) * (Real.log (x s) - Real.log (y s))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hsub, hconst, sub_self]

/-! ### 5. Existence half for weakly reversible deficiency-one networks -/

/-- For a strongly connected linkage class `θ` with `δ_θ ≤ 1`, there is a strictly positive vector
`ψ_θ` on `θ.supp` such that `A_θ ψ_θ ∈ ker Y_θ ∩ Δ_θ` and `log ψ_θ` is orthogonal to
`ker Y_θ ∩ Δ_θ`. -/
private lemma exists_linkageClass_psi_of_isWeaklyReversible [Finite ρ]
    (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r : ρ // N.linkageClassOf r = θ}]
    (hwr : N.IsWeaklyReversible) (hδθ : N.linkageClassDeficiency θ ≤ 1)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) :
    ∃ ψ : θ.supp → ℝ, (∀ c, 0 < ψ c) ∧ lapLin θ k ψ ∈ LinearMap.ker (Yθ θ) ⊓ Δθ θ ∧
      ∀ v ∈ LinearMap.ker (Yθ θ) ⊓ Δθ θ, ∑ c : θ.supp, v c * Real.log (ψ c) = 0 := by
  obtain ⟨η, hη_pos, hη_ker, hrange⟩ :=
    exists_pos_ker_and_range_eq_Δθ_of_isWeaklyReversible θ hwr hk
  have hfin_le : finrank ℝ ↥(LinearMap.ker (Yθ θ) ⊓ Δθ θ) ≤ 1 := by
    have h := finrank_ker_Yθ_inf_Δθ θ
    omega
  by_cases h0 : finrank ℝ ↥(LinearMap.ker (Yθ θ) ⊓ Δθ θ) = 0
  · have hbot : LinearMap.ker (Yθ θ) ⊓ Δθ θ = ⊥ := Submodule.finrank_eq_zero.1 h0
    refine ⟨η, hη_pos, ?_, ?_⟩
    · rw [hη_ker]; exact Submodule.zero_mem _
    · intro v hv
      rw [hbot, Submodule.mem_bot] at hv
      simp [hv]
  · -- `finrank (ker Y_θ ∩ Δ_θ) = 1`: pick a nonzero generator `g` and lift `A_θ u = g`.
    have hfin1 : finrank ℝ ↥(LinearMap.ker (Yθ θ) ⊓ Δθ θ) = 1 := by omega
    have hne_bot : LinearMap.ker (Yθ θ) ⊓ Δθ θ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hfin1; omega
    obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hg_span : ∀ v ∈ LinearMap.ker (Yθ θ) ⊓ Δθ θ, ∃ α : ℝ, v = α • g := by
      intro v hv
      obtain ⟨w, -, a, b, hg_w, hv_w⟩ :=
        exists_common_generator_of_finrank_le_one hfin_le hg_mem hv
      have ha : a ≠ 0 := fun h => hg_ne (by simp [hg_w, h])
      refine ⟨b / a, ?_⟩
      rw [hv_w, hg_w, smul_smul, div_mul_cancel₀ _ ha]
    have hg_range : g ∈ LinearMap.range (lapLin θ k) := hrange.symm ▸ hg_mem.2
    obtain ⟨u, hu_eq⟩ := hg_range
    let q : θ.supp → ℝ := fun c => u c / η c
    have hne : (univ : Finset θ.supp).Nonempty :=
      Finset.univ_nonempty_iff.2 θ.connected_toSimpleGraph.nonempty
    obtain ⟨c_min, _, hmin⟩ := Finset.exists_min_image univ q hne
    obtain ⟨c_max, _, hmax⟩ := Finset.exists_max_image univ q hne
    let qmin : ℝ := q c_min
    let qmax : ℝ := q c_max
    have hq_lt : qmin < qmax := by
      refine lt_of_le_of_ne (hmin c_max (mem_univ _)) fun hEq => hg_ne ?_
      have hu_eq' : u = qmin • η := by
        funext c
        have h1 : q c = qmin := le_antisymm ((hmax c (mem_univ _)).trans hEq.symm.le)
          (hmin c (mem_univ _))
        have := div_eq_iff (hη_pos c).ne' |>.1 h1
        simpa [Pi.smul_apply, smul_eq_mul] using this
      rw [← hu_eq, hu_eq', map_smul, hη_ker, smul_zero]
    -- Boundary rays `vm = u - qmin • η` and `vp = qmax • η - u`.
    let vm : θ.supp → ℝ := fun c => u c - qmin * η c
    let vp : θ.supp → ℝ := fun c => qmax * η c - u c
    have hvm_nn : ∀ c, 0 ≤ vm c := fun c => by
      have h1 : qmin ≤ u c / η c := hmin c (mem_univ c)
      rw [le_div_iff₀ (hη_pos c)] at h1
      simp only [vm]; linarith
    have hvp_nn : ∀ c, 0 ≤ vp c := fun c => by
      have h1 : u c / η c ≤ qmax := hmax c (mem_univ c)
      rw [div_le_iff₀ (hη_pos c)] at h1
      simp only [vp]; linarith
    have hv_sum_pos : ∀ c, 0 < vm c + vp c := fun c => by
      have : vm c + vp c = (qmax - qmin) * η c := by simp only [vm, vp]; ring
      rw [this]
      exact mul_pos (sub_pos.2 hq_lt) (hη_pos c)
    have hlap_vm : lapLin θ k vm = g := by
      have h : vm = u - qmin • η := by funext c; simp [vm]
      rw [h, map_sub, map_smul, hu_eq, hη_ker, smul_zero, sub_zero]
    have hlap_vp : lapLin θ k vp = -g := by
      have h : vp = qmax • η - u := by funext c; simp [vp]
      rw [h, map_sub, map_smul, hu_eq, hη_ker, smul_zero, zero_sub]
    -- Vanishing sets `Zm` and `Zp` and cut-sum positivity via strong connectivity.
    let Zm : Finset θ.supp := univ.filter fun c => vm c = 0
    let Zp : Finset θ.supp := univ.filter fun c => vp c = 0
    have hZm_ne : Zm.Nonempty := ⟨c_min, mem_filter.2 ⟨mem_univ _, by
      simp only [vm, qmin, q, div_mul_cancel₀ _ (hη_pos c_min).ne', sub_self]⟩⟩
    have hZmc_ne : (Zmᶜ : Finset θ.supp).Nonempty := ⟨c_max, mem_compl.2 (by
      simp only [Zm, mem_filter, mem_univ, true_and, vm]
      have h1 : u c_max = qmax * η c_max := (div_eq_iff (hη_pos c_max).ne').1 rfl
      rw [h1]
      linarith [mul_pos (sub_pos.2 hq_lt) (hη_pos c_max)])⟩
    have hZp_ne : Zp.Nonempty := ⟨c_max, mem_filter.2 ⟨mem_univ _, by
      simp only [vp, qmax, q, div_mul_cancel₀ _ (hη_pos c_max).ne', sub_self]⟩⟩
    have hZpc_ne : (Zpᶜ : Finset θ.supp).Nonempty := ⟨c_min, mem_compl.2 (by
      simp only [Zp, mem_filter, mem_univ, true_and, vp]
      have h1 : u c_min = qmin * η c_min := (div_eq_iff (hη_pos c_min).ne').1 rfl
      rw [h1]
      linarith [mul_pos (sub_pos.2 hq_lt) (hη_pos c_min)])⟩
    have exists_dir_enter : ∀ (Z : Finset θ.supp), Z.Nonempty → (Zᶜ : Finset θ.supp).Nonempty →
        ∃ r : {r : ρ // N.linkageClassOf r = θ}, srcθ θ r ∉ Z ∧ prodθ θ r ∈ Z := by
      intro Z ⟨b, hb⟩ ⟨a, ha⟩
      have hpath := strongly_connected_of_isWeaklyReversible hwr a b
      suffices h : ∀ (y : S → ℕ), Relation.ReflTransGen N.Reacts a.1.1 y →
          ∀ (hy : y ∈ N.complexes) (hyθ : (⟨y, hy⟩ : N.complexes) ∈ θ.supp),
            (⟨⟨y, hy⟩, hyθ⟩ : θ.supp) ∈ Z →
              ∃ r : {r : ρ // N.linkageClassOf r = θ}, srcθ θ r ∉ Z ∧ prodθ θ r ∈ Z from
        h b.1.1 hpath b.1.2 b.2 hb
      intro y hpy
      induction hpy with
      | refl =>
          intro hy hyθ hmem
          have heq : (⟨⟨a.1.1, hy⟩, hyθ⟩ : θ.supp) = a := Subtype.ext (Subtype.ext rfl)
          rw [heq] at hmem
          exact absurd hmem (mem_compl.1 ha)
      | tail hca hab ih =>
          intro hy hyθ hmem
          obtain ⟨hx, hxθ⟩ := reflTransGen_reacts_mem_supp (c := a) hca
          let x : θ.supp := ⟨⟨_, hx⟩, hxθ⟩
          by_cases hxZ : x ∈ Z
          · exact ih hx hxθ hxZ
          · obtain ⟨r, hr1, hr2⟩ := hab
            have hrθ : N.linkageClassOf r = θ := linkageClassOf_eq_of_src_mem hxθ hr1
            refine ⟨⟨r, hrθ⟩, ?_, ?_⟩
            · have : srcθ θ ⟨r, hrθ⟩ = x := Subtype.ext (Subtype.ext hr1)
              rwa [this]
            · have : prodθ θ ⟨r, hrθ⟩ = ⟨⟨_, hy⟩, hyθ⟩ := Subtype.ext (Subtype.ext hr2)
              rwa [this]
    have ham_pos : 0 < ∑ c ∈ Zm, g c := by
      rw [← hlap_vm, sum_lapLin_subset]
      have hnn : ∀ r ∈ (univ : Finset {r : ρ // N.linkageClassOf r = θ}),
          0 ≤ k r.1 * vm (srcθ θ r) *
            ((if prodθ θ r ∈ Zm then (1 : ℝ) else 0) - (if srcθ θ r ∈ Zm then 1 else 0)) := by
        intro r _
        by_cases hs : srcθ θ r ∈ Zm
        · have hv0 : vm (srcθ θ r) = 0 := (mem_filter.1 hs).2
          rw [hv0, mul_zero, zero_mul]
        · rw [ite_eq_right hs, sub_zero]
          split_ifs
          · exact mul_nonneg (mul_nonneg (hk r.1).le (hvm_nn _)) zero_le_one
          · simp
      obtain ⟨r₀, hr₀s, hr₀p⟩ := exists_dir_enter Zm hZm_ne hZmc_ne
      refine Finset.sum_pos' hnn ⟨r₀, mem_univ r₀, ?_⟩
      rw [ite_eq_left hr₀p, ite_eq_right hr₀s, sub_zero, mul_one]
      have hpos : 0 < vm (srcθ θ r₀) :=
        lt_of_le_of_ne (hvm_nn _) (fun h => hr₀s (mem_filter.2 ⟨mem_univ _, h.symm⟩))
      exact mul_pos (hk r₀.1) hpos
    have hap_pos : 0 < ∑ c ∈ Zp, -g c := by
      have h1 : (∑ c ∈ Zp, -g c) = ∑ c ∈ Zp, lapLin θ k vp c := by
        rw [hlap_vp]; rfl
      rw [h1, sum_lapLin_subset]
      have hnn : ∀ r ∈ (univ : Finset {r : ρ // N.linkageClassOf r = θ}),
          0 ≤ k r.1 * vp (srcθ θ r) *
            ((if prodθ θ r ∈ Zp then (1 : ℝ) else 0) - (if srcθ θ r ∈ Zp then 1 else 0)) := by
        intro r _
        by_cases hs : srcθ θ r ∈ Zp
        · have hv0 : vp (srcθ θ r) = 0 := (mem_filter.1 hs).2
          rw [hv0, mul_zero, zero_mul]
        · rw [ite_eq_right hs, sub_zero]
          split_ifs
          · exact mul_nonneg (mul_nonneg (hk r.1).le (hvp_nn _)) zero_le_one
          · simp
      obtain ⟨r₀, hr₀s, hr₀p⟩ := exists_dir_enter Zp hZp_ne hZpc_ne
      refine Finset.sum_pos' hnn ⟨r₀, mem_univ r₀, ?_⟩
      rw [ite_eq_left hr₀p, ite_eq_right hr₀s, sub_zero, mul_one]
      have hpos : 0 < vp (srcθ θ r₀) :=
        lt_of_le_of_ne (hvp_nn _) (fun h => hr₀s (mem_filter.2 ⟨mem_univ _, h.symm⟩))
      exact mul_pos (hk r₀.1) hpos
    -- 1-D orthogonality function `F(s) = ∑_c g(c) log((1-s) vm(c) + s vp(c))` on `(0, 1)`.
    let ψ : ℝ → θ.supp → ℝ := fun s c => (1 - s) * vm c + s * vp c
    have hψ_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ c : θ.supp, 0 < ψ s c := fun s ⟨hs0, hs1⟩ c => by
      simp only [ψ]
      have hmin_s : 0 < min (1 - s) s := lt_min (by linarith) hs0
      have hge : min (1 - s) s * (vm c + vp c) ≤ (1 - s) * vm c + s * vp c := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hvm_nn c))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (hvp_nn c))
      exact lt_of_lt_of_le (mul_pos hmin_s (hv_sum_pos c)) hge
    let F : ℝ → ℝ := fun s => ∑ c : θ.supp, g c * Real.log (ψ s c)
    have hF_cont : ContinuousOn F (Set.Ioo (0 : ℝ) 1) := by
      refine continuousOn_finsetSum _ fun c _ => continuousOn_const.mul ?_
      refine ContinuousOn.log ?_ fun s hs => (hψ_pos s hs c).ne'
      exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const)
    -- Explicit witness `s₁ ∈ (0, 1)` with `F s₁ < 0` near `0⁺`.
    have hex_neg : ∃ s₁ ∈ Set.Ioo (0 : ℝ) 1, F s₁ < 0 := by
      let am : ℝ := ∑ c ∈ Zm, g c
      let C₀ : ℝ := ∑ c ∈ Zm, g c * Real.log (vp c)
      let C₁ : ℝ := ∑ c ∈ Zmᶜ, |g c| * (|Real.log (vm c / 2)| + |Real.log (vm c + vp c)|)
      let s₁ : ℝ := min (1 / 2) (Real.exp (-(|C₀| + |C₁| + 1) / am))
      have hs₁_pos : 0 < s₁ := lt_min (by norm_num) (Real.exp_pos _)
      have hs₁_le : s₁ ≤ 1 / 2 := min_le_left _ _
      have hs₁_mem : s₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₁_pos, by linarith⟩
      refine ⟨s₁, hs₁_mem, ?_⟩
      have hsplit : F s₁ = (∑ c ∈ Zm, g c * Real.log (ψ s₁ c)) +
          (∑ c ∈ Zmᶜ, g c * Real.log (ψ s₁ c)) := (Finset.sum_add_sum_compl Zm _).symm
      have h1 : ∑ c ∈ Zm, g c * Real.log (ψ s₁ c) = am * Real.log s₁ + C₀ := by
        have hterm : ∀ c ∈ Zm, g c * Real.log (ψ s₁ c) =
            g c * Real.log s₁ + g c * Real.log (vp c) := fun c hc => by
          have hv0 : vm c = 0 := (mem_filter.1 hc).2
          have hvpos : 0 < vp c := by linarith [hv_sum_pos c]
          simp only [ψ, hv0, mul_zero, zero_add, Real.log_mul hs₁_pos.ne' hvpos.ne']
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h2 : ∑ c ∈ Zmᶜ, g c * Real.log (ψ s₁ c) ≤ C₁ := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hvc : 0 < vm c := lt_of_le_of_ne (hvm_nn c)
          (fun h => mem_compl.1 hc (mem_filter.2 ⟨mem_univ _, h.symm⟩))
        have hlow : vm c / 2 ≤ ψ s₁ c := by
          simp only [ψ]
          nlinarith [hvp_nn c]
        have hhigh : ψ s₁ c ≤ vm c + vp c := by
          simp only [ψ]
          nlinarith [hvm_nn c, hvp_nn c]
        have hlog_abs : |Real.log (ψ s₁ c)| ≤ |Real.log (vm c / 2)| + |Real.log (vm c + vp c)| := by
          have hl1 : Real.log (vm c / 2) ≤ Real.log (ψ s₁ c) :=
            Real.log_le_log (by linarith) hlow
          have hl2 : Real.log (ψ s₁ c) ≤ Real.log (vm c + vp c) :=
            Real.log_le_log (hψ_pos s₁ hs₁_mem c) hhigh
          rw [abs_le]
          constructor <;> linarith [neg_abs_le (Real.log (vm c / 2)),
            le_abs_self (Real.log (vm c + vp c)), abs_nonneg (Real.log (vm c / 2)),
            abs_nonneg (Real.log (vm c + vp c))]
        calc g c * Real.log (ψ s₁ c) ≤ |g c * Real.log (ψ s₁ c)| := le_abs_self _
          _ = |g c| * |Real.log (ψ s₁ c)| := abs_mul _ _
          _ ≤ |g c| * (|Real.log (vm c / 2)| + |Real.log (vm c + vp c)|) :=
              mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg _)
      have hlog_s₁ : Real.log s₁ ≤ -(|C₀| + |C₁| + 1) / am := by
        calc Real.log s₁ ≤ Real.log (Real.exp (-(|C₀| + |C₁| + 1) / am)) :=
              Real.log_le_log hs₁_pos (min_le_right _ _)
          _ = -(|C₀| + |C₁| + 1) / am := Real.log_exp _
      have ha_mul : am * Real.log s₁ ≤ -(|C₀| + |C₁| + 1) := by
        calc am * Real.log s₁ ≤ am * (-(|C₀| + |C₁| + 1) / am) :=
              mul_le_mul_of_nonneg_left hlog_s₁ ham_pos.le
          _ = -(|C₀| + |C₁| + 1) := mul_div_cancel₀ _ ham_pos.ne'
      linarith [le_abs_self C₀, le_abs_self C₁]
    -- Explicit witness `s₂ ∈ (0, 1)` with `F s₂ > 0` near `1⁻`.
    have hex_pos : ∃ s₂ ∈ Set.Ioo (0 : ℝ) 1, 0 < F s₂ := by
      let ap : ℝ := ∑ c ∈ Zp, -g c
      let D₀ : ℝ := ∑ c ∈ Zp, g c * Real.log (vm c)
      let D₁ : ℝ := ∑ c ∈ Zpᶜ, |g c| * (|Real.log (vp c / 2)| + |Real.log (vm c + vp c)|)
      let r₂ : ℝ := min (1 / 2) (Real.exp (-(|D₀| + |D₁| + 1) / ap))
      have hr₂_pos : 0 < r₂ := lt_min (by norm_num) (Real.exp_pos _)
      have hr₂_le : r₂ ≤ 1 / 2 := min_le_left _ _
      let s₂ : ℝ := 1 - r₂
      have hs₂_mem : s₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨s₂, hs₂_mem, ?_⟩
      have hsplit : F s₂ = (∑ c ∈ Zp, g c * Real.log (ψ s₂ c)) +
          (∑ c ∈ Zpᶜ, g c * Real.log (ψ s₂ c)) := (Finset.sum_add_sum_compl Zp _).symm
      have h1 : ∑ c ∈ Zp, g c * Real.log (ψ s₂ c) = (-ap) * Real.log r₂ + D₀ := by
        have hterm : ∀ c ∈ Zp, g c * Real.log (ψ s₂ c) =
            g c * Real.log r₂ + g c * Real.log (vm c) := fun c hc => by
          have hv0 : vp c = 0 := (mem_filter.1 hc).2
          have hvpos : 0 < vm c := by linarith [hv_sum_pos c]
          have h1s : 1 - s₂ = r₂ := by simp only [s₂]; ring
          simp only [ψ, hv0, mul_zero, add_zero, h1s, Real.log_mul hr₂_pos.ne' hvpos.ne']
          ring
        have hsum_neg : ∑ c ∈ Zp, g c = -ap := by
          simp only [ap, Finset.sum_neg_distrib, neg_neg]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_neg]
      have h2 : -D₁ ≤ ∑ c ∈ Zpᶜ, g c * Real.log (ψ s₂ c) := by
        have h2' : ∑ c ∈ Zpᶜ, -(g c * Real.log (ψ s₂ c)) ≤ D₁ := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hvc : 0 < vp c := lt_of_le_of_ne (hvp_nn c)
            (fun h => mem_compl.1 hc (mem_filter.2 ⟨mem_univ _, h.symm⟩))
          have hlow : vp c / 2 ≤ ψ s₂ c := by
            simp only [ψ, s₂]
            nlinarith [hvm_nn c]
          have hhigh : ψ s₂ c ≤ vm c + vp c := by
            simp only [ψ, s₂]
            nlinarith [hvm_nn c, hvp_nn c]
          have hlog_abs : |Real.log (ψ s₂ c)| ≤
              |Real.log (vp c / 2)| + |Real.log (vm c + vp c)| := by
            have hl1 : Real.log (vp c / 2) ≤ Real.log (ψ s₂ c) :=
              Real.log_le_log (by linarith) hlow
            have hl2 : Real.log (ψ s₂ c) ≤ Real.log (vm c + vp c) :=
              Real.log_le_log (hψ_pos s₂ hs₂_mem c) hhigh
            rw [abs_le]
            constructor <;> linarith [neg_abs_le (Real.log (vp c / 2)),
              le_abs_self (Real.log (vm c + vp c)), abs_nonneg (Real.log (vp c / 2)),
              abs_nonneg (Real.log (vm c + vp c))]
          calc -(g c * Real.log (ψ s₂ c)) ≤ |g c * Real.log (ψ s₂ c)| := neg_le_abs _
            _ = |g c| * |Real.log (ψ s₂ c)| := abs_mul _ _
            _ ≤ |g c| * (|Real.log (vp c / 2)| + |Real.log (vm c + vp c)|) :=
                mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg _)
        rw [Finset.sum_neg_distrib] at h2'
        linarith
      have hlog_r₂ : Real.log r₂ ≤ -(|D₀| + |D₁| + 1) / ap := by
        calc Real.log r₂ ≤ Real.log (Real.exp (-(|D₀| + |D₁| + 1) / ap)) :=
              Real.log_le_log hr₂_pos (min_le_right _ _)
          _ = -(|D₀| + |D₁| + 1) / ap := Real.log_exp _
      have ha_mul : |D₀| + |D₁| + 1 ≤ (-ap) * Real.log r₂ := by
        have h := mul_le_mul_of_nonneg_left hlog_r₂ hap_pos.le
        rw [mul_div_cancel₀ _ hap_pos.ne'] at h
        linarith
      linarith [neg_abs_le D₀, le_abs_self D₁]
    -- Apply 1-D IVT to obtain `s* ∈ (0, 1)` with `F s* = 0`.
    obtain ⟨s₁, hs₁_mem, hs₁_neg⟩ := hex_neg
    obtain ⟨s₂, hs₂_mem, hs₂_pos⟩ := hex_pos
    have hex_zero : ∃ s ∈ Set.Ioo (0 : ℝ) 1, F s = 0 := by
      rcases le_total s₁ s₂ with hle | hle
      · have hsub : Set.Icc s₁ s₂ ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
          ⟨lt_of_lt_of_le hs₁_mem.1 hs.1, lt_of_le_of_lt hs.2 hs₂_mem.2⟩
        obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc hle (hF_cont.mono hsub)
          ⟨hs₁_neg.le, hs₂_pos.le⟩
        exact ⟨s, hsub hs, hFs⟩
      · have hsub : Set.Icc s₂ s₁ ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
          ⟨lt_of_lt_of_le hs₂_mem.1 hs.1, lt_of_le_of_lt hs.2 hs₁_mem.2⟩
        obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc' hle (hF_cont.mono hsub)
          ⟨hs₁_neg.le, hs₂_pos.le⟩
        exact ⟨s, hsub hs, hFs⟩
    obtain ⟨s, hs_mem, hFs⟩ := hex_zero
    refine ⟨ψ s, hψ_pos s hs_mem, ?_, ?_⟩
    · have hlap : lapLin θ k (ψ s) = (1 - 2 * s) • g := by
        have h : ψ s = (1 - s) • vm + s • vp := by funext c; simp [ψ]
        rw [h, map_add, map_smul, map_smul, hlap_vm, hlap_vp, smul_neg]
        module
      rw [hlap]
      exact Submodule.smul_mem _ _ hg_mem
    · intro v hv
      obtain ⟨α, rfl⟩ := hg_span v hv
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      change α * F s = 0
      rw [hFs, mul_zero]

/-- Solvability of the log-linear system `⟨prod r - src r, ξ⟩ = η (prod r) - η (src r)` whenever
`η` annihilates every stoichiometric relation among the reactions. -/
private lemma exists_log_solution_of_annihilates [Fintype S] [Fintype ρ]
    (η : (S → ℕ) → ℝ)
    (hann : ∀ α : ρ → ℝ, ∑ r, α r • (fun s => (N.prod r s : ℝ) - N.src r s) = 0 →
      ∑ r, α r * (η (N.prod r) - η (N.src r)) = 0) :
    ∃ ξ : S → ℝ, ∀ r, ∑ s, ((N.prod r s : ℝ) - N.src r s) * ξ s =
      η (N.prod r) - η (N.src r) := by
  classical
  let v : ρ → S → ℝ := fun r s => (N.prod r s : ℝ) - N.src r s
  let f : (ρ → ℝ) →ₗ[ℝ] (S → ℝ) := Fintype.linearCombination ℝ v
  let β : Module.Dual ℝ (ρ → ℝ) :=
    Fintype.linearCombination ℝ fun r => η (N.prod r) - η (N.src r)
  have hβ : β ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro α hα
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hα
    simpa [β, Fintype.linearCombination_apply, smul_eq_mul] using hann α hα
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hβ
  obtain ⟨φ, hφ⟩ := hβ
  refine ⟨fun s => φ (Pi.single s 1), fun r => ?_⟩
  have h := LinearMap.congr_fun hφ (Pi.single r 1)
  simp only [LinearMap.dualMap_apply, f, β, Fintype.linearCombination_apply_single,
    one_smul] at h
  rw [← h, pi_eq_sum_univ (v r), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul]
  change v r s * φ (Pi.single s 1) = _
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- A weakly reversible deficiency-one network admits at least one positive steady state. -/
private lemma exists_pos_steadyState_of_isWeaklyReversible [Fintype S] [Fintype ρ]
    [Fintype N.linkageGraph.ConnectedComponent] (hδ : ∀ θ, N.linkageClassDeficiency θ ≤ 1)
    (hsum : ∑ θ, N.linkageClassDeficiency θ = N.deficiency)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) :
    ∃ x : S → ℝ, (∀ s, 0 < x s) ∧ N.massActionField k x = 0 := by
  classical
  have hpick : ∀ θ : N.linkageGraph.ConnectedComponent,
      let : Fintype θ.supp := Fintype.ofFinite θ.supp
      ∃ ψ : θ.supp → ℝ, (∀ c, 0 < ψ c) ∧ lapLin θ k ψ ∈ LinearMap.ker (Yθ θ) ⊓ Δθ θ ∧
        ∀ v ∈ LinearMap.ker (Yθ θ) ⊓ Δθ θ, ∑ c : θ.supp, v c * Real.log (ψ c) = 0 := fun θ => by
    let : Fintype θ.supp := Fintype.ofFinite θ.supp
    exact exists_linkageClass_psi_of_isWeaklyReversible θ hwr (hδ θ) hk
  choose ψ hψ_pos hψ_lap hψ_orth using hpick
  -- Assemble `η (y) = log (ψ_θ y)` on all complexes `y ∈ N.complexes`.
  let η : (S → ℕ) → ℝ := fun y =>
    if hy : y ∈ N.complexes then
      let θ := N.linkageGraph.connectedComponentMk ⟨y, hy⟩
      Real.log (ψ θ ⟨⟨y, hy⟩, rfl⟩)
    else 0
  have hη_eq : ∀ (θ : N.linkageGraph.ConnectedComponent) (c : θ.supp),
      η c.1.1 = Real.log (ψ θ c) := by
    intro θ ⟨c, hc⟩
    cases hc
    simp [η, c.2]
  -- Verify `η` annihilates all stoichiometric relations among reactions.
  have hind : iSupIndep N.linkageClassStoichiometricSubspace :=
    (sum_linkageClassDeficiency_eq_iff (N := N)).1 hsum
  have hann : ∀ α : ρ → ℝ, ∑ r, α r • (fun s => (N.prod r s : ℝ) - N.src r s) = 0 →
      ∑ r, α r * (η (N.prod r) - η (N.src r)) = 0 := by
    intro α hα
    let w : N.linkageGraph.ConnectedComponent → S → ℝ := fun θ =>
      ∑ r ∈ univ.filter (fun r => N.linkageClassOf r = θ),
        α r • (fun s => (N.prod r s : ℝ) - N.src r s)
    have hw_mem : ∀ θ, w θ ∈ N.linkageClassStoichiometricSubspace θ := fun θ =>
      Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _
        (reactionVector_mem_linkageClassStoichiometricSubspace (mem_filter.1 hr).2)
    have hw_sum : ∑ θ, w θ = 0 := by
      have := Finset.sum_fiberwise univ N.linkageClassOf
        (fun r => α r • (fun s => (N.prod r s : ℝ) - N.src r s))
      rw [this, hα]
    have hw0 : ∀ θ, w θ = 0 := fun θ =>
      (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hind univ w (fun θ' _ => hw_mem θ')
        hw_sum θ (mem_univ θ)
    have hpart : ∑ r : ρ, α r * (η (N.prod r) - η (N.src r)) =
        ∑ θ : N.linkageGraph.ConnectedComponent,
          ∑ r ∈ univ.filter (fun r => N.linkageClassOf r = θ),
            α r * (η (N.prod r) - η (N.src r)) :=
      (Finset.sum_fiberwise univ N.linkageClassOf
        (fun r => α r * (η (N.prod r) - η (N.src r)))).symm
    rw [hpart]
    refine Finset.sum_eq_zero fun θ _ => ?_
    let : Fintype θ.supp := Fintype.ofFinite θ.supp
    let vθ : θ.supp → ℝ := ∑ r : {r : ρ // N.linkageClassOf r = θ},
      α r.1 • (Pi.single (prodθ θ r) 1 - Pi.single (srcθ θ r) 1 : θ.supp → ℝ)
    have hvθ_Δ : vθ ∈ Δθ θ :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hvθ_ker : vθ ∈ LinearMap.ker (Yθ θ) := by
      rw [LinearMap.mem_ker]
      funext s
      simp only [vθ, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      have h1 : (∑ r : {r : ρ // N.linkageClassOf r = θ},
          α r.1 * Yθ θ (Pi.single (prodθ θ r) 1 - Pi.single (srcθ θ r) 1) s) = w θ s := by
        simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ r : {r : ρ // N.linkageClassOf r = θ},
            α r.1 * Yθ θ (Pi.single (prodθ θ r) 1 - Pi.single (srcθ θ r) 1) s =
              α r.1 * ((N.prod r.1 s : ℝ) - N.src r.1 s) := fun r => by
          congr 1
          simp only [Yθ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte, srcθ, prodθ]
        simp_rw [hterm]
        convert (Finset.sum_subtype (p := fun r => N.linkageClassOf r = θ)
          (univ.filter fun r => N.linkageClassOf r = θ) (fun r => by simp)
          (fun r => α r * ((N.prod r s : ℝ) - N.src r s))).symm
      rw [h1, hw0 θ, Pi.zero_apply]
    have horth := hψ_orth θ vθ (Submodule.mem_inf.2 ⟨hvθ_ker, hvθ_Δ⟩)
    have hdot : ∑ c : θ.supp, vθ c * Real.log (ψ θ c) =
        ∑ r ∈ univ.filter (fun r => N.linkageClassOf r = θ),
          α r * (η (N.prod r) - η (N.src r)) := by
      simp only [vθ, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ r : {r : ρ // N.linkageClassOf r = θ},
          (∑ c : θ.supp,
            α r.1 * ((if c = prodθ θ r then (1 : ℝ) else 0) - (if c = srcθ θ r then 1 else 0)) *
              Real.log (ψ θ c)) =
          α r.1 * (η (N.prod r.1) - η (N.src r.1)) := fun r => by
        have h1 : (∑ c : θ.supp,
            α r.1 * ((if c = prodθ θ r then (1 : ℝ) else 0) - (if c = srcθ θ r then 1 else 0)) *
              Real.log (ψ θ c)) =
            α r.1 * (Real.log (ψ θ (prodθ θ r)) - Real.log (ψ θ (srcθ θ r))) := by
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
          congr 1
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        rw [h1, ← hη_eq θ (prodθ θ r), ← hη_eq θ (srcθ θ r)]
        rfl
      simp_rw [hinner]
      convert (Finset.sum_subtype (p := fun r => N.linkageClassOf r = θ)
        (univ.filter fun r => N.linkageClassOf r = θ) (fun r => by simp)
        (fun r => α r * (η (N.prod r) - η (N.src r)))).symm
    rw [← hdot, horth]
  -- Solve for `ξ` and set `x = exp ξ`.
  obtain ⟨ξ, hξ⟩ := exists_log_solution_of_annihilates (N := N) η hann
  let x : S → ℝ := fun s => Real.exp (ξ s)
  have hx_pos : ∀ s, 0 < x s := fun s => Real.exp_pos _
  refine ⟨x, hx_pos, ?_⟩
  rw [← sum_linkageClassField]
  refine Finset.sum_eq_zero fun θ _ => ?_
  let : Fintype θ.supp := Fintype.ofFinite θ.supp
  -- On `θ.supp`, `monomialθ x c / ψ θ c` is constant across every reaction edge, hence constant.
  let ratio : θ.supp → ℝ := fun c => monomialθ θ x c / ψ θ c
  have hratio_adj : ∀ c₁ c₂ : θ.supp, θ.toSimpleGraph.Adj c₁ c₂ → ratio c₁ = ratio c₂ := by
    intro c₁ c₂ hadj
    have hlog_eq : ∀ r : {r : ρ // N.linkageClassOf r = θ},
        ratio (prodθ θ r) = ratio (srcθ θ r) := by
      intro r
      have hr := hξ r.1
      rw [show η (N.prod r.1) = Real.log (ψ θ (prodθ θ r)) from hη_eq θ (prodθ θ r),
        show η (N.src r.1) = Real.log (ψ θ (srcθ θ r)) from hη_eq θ (srcθ θ r)] at hr
      have hmono : ∀ c : θ.supp,
          monomialθ θ x c = Real.exp (∑ s, (c.1.1 s : ℝ) * ξ s) := fun c => by
        simp only [monomialθ, x, Real.exp_sum, Real.exp_nat_mul]
      simp only [ratio, hmono]
      rw [div_eq_div_iff (hψ_pos θ _).ne' (hψ_pos θ _).ne',
        ← Real.exp_log (hψ_pos θ (srcθ θ r)), ← Real.exp_log (hψ_pos θ (prodθ θ r)),
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, prodθ, srcθ] at hr ⊢
      linarith
    obtain ⟨_, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (linkageClass_graph_iff θ c₁ c₂).1 hadj
    · exact (hlog_eq r).symm
    · exact hlog_eq r
  obtain ⟨c₀⟩ := θ.connected_toSimpleGraph.nonempty
  have hratio_const : ∀ c : θ.supp, ratio c = ratio c₀ := fun c => by
    obtain ⟨p⟩ := θ.connected_toSimpleGraph c c₀
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hratio_adj _ _ hadj).trans ih
  have hmono_eq : monomialθ θ x = ratio c₀ • ψ θ := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hratio_const c, div_mul_cancel₀ _ (hψ_pos θ c).ne']
  rw [← Yθ_lapLin_monomial θ k x, hmono_eq, map_smul, map_smul,
    LinearMap.mem_ker.1 (hψ_lap θ).1, smul_zero]

/-- **Feinberg's deficiency-one theorem, weakly reversible case** (Feinberg 1987, Theorem 6.2.1;
Feinberg 1995; Johnston 2016, Theorem 2.2). Under hypotheses (1)–(3) and weak reversibility, each
positive stoichiometric compatibility class contains a unique positive steady state. -/
theorem existsUnique_pos_steadyState_of_isWeaklyReversible [Fintype S] [Fintype ρ]
    (hT : N.OneTerminalClassPerLinkageClass)
    [Fintype N.linkageGraph.ConnectedComponent] (hδ : ∀ θ, N.linkageClassDeficiency θ ≤ 1)
    (hsum : ∑ θ, N.linkageClassDeficiency θ = N.deficiency)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x₀ : S → ℝ}
    (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! x : S → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k x = 0 := by
  classical
  obtain ⟨xstar, hxstar_pos, hxstar_eq⟩ :=
    exists_pos_steadyState_of_isWeaklyReversible (N := N) hδ hsum hwr hk
  obtain ⟨x, hx_pos, hxx₀, horth⟩ :=
    exists_pos_sub_mem_log_orthogonal N.stoichiometricSubspace hxstar_pos hx₀
  have hx_eq : N.massActionField k x = 0 := by
    have hxstar_dec :=
      (massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum).1 hxstar_eq
    rw [← sum_linkageClassField]
    refine Finset.sum_eq_zero fun θ _ => ?_
    let : Fintype θ.supp := Fintype.ofFinite θ.supp
    let ratio : θ.supp → ℝ := fun c => monomialθ θ x c / monomialθ θ xstar c
    have hψstar_pos : ∀ c : θ.supp, 0 < monomialθ θ xstar c := fun c =>
      Finset.prod_pos fun s _ => pow_pos (hxstar_pos s) _
    have hratio_adj : ∀ c₁ c₂ : θ.supp, θ.toSimpleGraph.Adj c₁ c₂ → ratio c₁ = ratio c₂ := by
      intro c₁ c₂ hadj
      have hedge : ∀ r : {r : ρ // N.linkageClassOf r = θ},
          ratio (prodθ θ r) = ratio (srcθ θ r) := by
        intro r
        have hv : (fun s => (N.prod r.1 s : ℝ) - N.src r.1 s) ∈ N.stoichiometricSubspace :=
          Submodule.subset_span ⟨r.1, rfl⟩
        have h0 := horth _ hv
        simp only [dotProduct] at h0
        have hratio_exp : ∀ c : θ.supp,
            ratio c = Real.exp (∑ s, (c.1.1 s : ℝ) * (Real.log (x s) - Real.log (xstar s))) := by
          intro c
          simp only [ratio, monomialθ, Real.exp_sum, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hx_pos s),
            Real.exp_log (hxstar_pos s), div_pow]
        rw [hratio_exp, hratio_exp]
        congr 1
        have hsub : (∑ s, (N.prod r.1 s : ℝ) * (Real.log (x s) - Real.log (xstar s))) -
            (∑ s, (N.src r.1 s : ℝ) * (Real.log (x s) - Real.log (xstar s))) = 0 := by
          rw [← Finset.sum_sub_distrib]
          simpa only [mul_sub, mul_comm] using h0
        simp only [prodθ, srcθ]
        linarith
      obtain ⟨_, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (linkageClass_graph_iff θ c₁ c₂).1 hadj
      · exact (hedge r).symm
      · exact hedge r
    obtain ⟨c₀⟩ := θ.connected_toSimpleGraph.nonempty
    have hratio_const : ∀ c : θ.supp, ratio c = ratio c₀ := fun c => by
      obtain ⟨p⟩ := θ.connected_toSimpleGraph c c₀
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hratio_adj _ _ hadj).trans ih
    have hmono_eq : monomialθ θ x = ratio c₀ • monomialθ θ xstar := by
      funext c
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← hratio_const c, div_mul_cancel₀ _ (hψstar_pos c).ne']
    rw [← Yθ_lapLin_monomial θ k x, hmono_eq, map_smul, map_smul,
      Yθ_lapLin_monomial θ k xstar, hxstar_dec θ, smul_zero]
  refine ⟨x, ⟨hx_pos, hxx₀, hx_eq⟩, ?_⟩
  rintro y ⟨hy_pos, hyx₀, hy_eq⟩
  have hyx : y - x ∈ N.stoichiometricSubspace := by
    have : y - x = (y - x₀) - (x - x₀) := by abel
    rw [this]
    exact Submodule.sub_mem _ hyx₀ hxx₀
  exact eq_of_pos_steadyState (N := N) hT hδ hsum hk hy_pos hx_pos hyx hy_eq hx_eq

end ReactionNetwork

end MathlibExt.Biology.Dynamics.ComplexBalanced
