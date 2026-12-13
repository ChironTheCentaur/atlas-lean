/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ToricIdeal
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Function.Iterate
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The moduli ideal of toric dynamical systems is a toric ideal

This file proves Theorem 9 of Craciun–Dickenstein–Shiu–Sturmfels (2009):

1. `moduliIdeal_eq_toricIdeal`: for a finite mass-action graph `G`, the moduli ideal
   `M_G = T_G ∩ ℚ[K]` equals the toric ideal `toricIdeal ℚ G.cayley` of the Cayley matrix.
2. `height_toricIdeal_cayley`: the height (codimension) of `toricIdeal ℚ G.cayley` in `ℚ[K]`
   equals `G.deficiency.toNat`, and `0 ≤ G.deficiency`.

## Proof outline

* **Moduli ideal = toric ideal.** Extend the Cayley monomial map `ℚ[K] → ℚ[c, t]` to
  `Φ : ℚ[c, K] → ℚ[c, t]` by `c_s ↦ c_s`, `K_i ↦ t_{comp(i)} c^{y_i}`. Then `binomialIdeal ≤ ker Φ`,
  so cancelling `(∏ c_s)^N` in the domain `ℚ[c, t]` gives `M_G ≤ I_{Cay}`. Conversely, for any
  Cayley binomial `K^a - K^b`, choosing one basepoint `i₀(γ)` per connected component turns
  `c^E K^a` and `c^E K^b` (with `E = ∑_i a_i y_{i₀(comp i)} = ∑_i b_i y_{i₀(comp i)}`) into the
  same product modulo `binomialIdeal`, giving `K^a - K^b ∈ M_G`.
* **Deficiency = nullity of the Cayley matrix.** Projecting the image of
  `Cay_G : ℚ^V → ℚ^Sp × ℚ^Comp` onto `ℚ^Comp` is surjective of rank `l = |Comp|` with kernel
  projecting onto the edge-difference subspace of dimension `σ`, so `rank(Cay_G) = σ + l` and
  `nullity(Cay_G) = |V| - σ - l = δ ≥ 0`.
* **Height = deficiency.** Localizing `ℚ[K]` at the monomials `S = ⟨∏ K_i⟩` preserves the height
  of `P = I_{Cay}` and identifies `P_S` with the kernel of `ℚ[ℤ^V] → ℚ[ℤ^{Sp ⊕ Comp}]`. Because
  `im(Cay_ℤ)` is a submodule of a finite-rank free `ℤ`-module, it is free, splitting
  `ℤ^V ≃+ ℤ^d × ℤ^r` with `d = δ.toNat`. Currying transfers `P_S` to the evaluation-at-`1` ideal
  in `R[u_1^{±1}, …, u_d^{±1}]` (`R = ℚ[ℤ^r]`), and localizing further at `R \ {0}` reduces to the
  maximal ideal `⟨X_1 - 1, …, X_d - 1⟩` in `Frac(R)[X_1, …, X_d]`, whose height is `d`.

## References

* G. Craciun, A. Dickenstein, A. Shiu, B. Sturmfels, *Toric dynamical systems*, J. Symbolic
  Comput. 44 (2009), 1551–1565, Theorem 9.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted

open MvPolynomial

section MassActionGraphs

/-- A mass-action graph: a digraph on the nodes `V` with edge set `E` and no loops, whose node `j`
carries the complex `Y j ∈ ℕ^Sp`. -/
structure MassActionGraph (V Sp : Type*) where
  /-- The edges `(i, j)`, written `i → j`. -/
  E : Set (V × V)
  /-- There are no loops. -/
  irrefl : ∀ i, (i, i) ∉ E
  /-- The complex carried by each node. -/
  Y : V → Sp → ℕ

namespace MassActionGraph

variable {V Sp : Type*} (G : MassActionGraph V Sp)

/-- The underlying undirected graph. -/
def undirected : SimpleGraph V :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ G.E

/-- `i` and `j` lie in the same connected component. -/
def Linked (i j : V) : Prop :=
  G.undirected.Reachable i j

/-- Every connected component is strongly connected: nodes in the same component are joined by a
directed path. -/
def ComponentsStronglyConnected : Prop :=
  ∀ i j, G.Linked i j → Relation.ReflTransGen (fun a b => (a, b) ∈ G.E) i j

/-- `t` encodes an `i`-tree: a spanning tree of the component of `i` in which `j ≠ i` has the
unique outgoing edge `j → t j` and every node reaches the sink `i` by iterating `t`; nodes
outside the component are fixed. -/
def IsInTree (i : V) (t : V → V) : Prop :=
  t i = i ∧ (∀ j, ¬ G.Linked j i → t j = j) ∧
    ∀ j, G.Linked j i → (j ≠ i → (j, t j) ∈ G.E) ∧ ∃ m, t^[m] j = i

open scoped Classical in
/-- For a finite vertex set `V` (`[Fintype V]`), the Matrix-Tree polynomial
`K_i = ∑_{T an i-tree} κ^T` in the rate constants `κ_{jk}`, where `κ^T` is the product of the
`κ_{jk}` over the edges `j → k` of `T`. -/
noncomputable def treePoly [Fintype V] (i : V) : MvPolynomial (V × V) ℚ :=
  ∑ t ∈ Finset.univ.filter (G.IsInTree i),
    ∏ j ∈ Finset.univ.filter (fun j => G.Linked j i ∧ j ≠ i), X (j, t j)

end MassActionGraph

end MassActionGraphs

section ToricSteadyStateIdeal

namespace MassActionGraph

variable {V Sp : Type*} (G : MassActionGraph V Sp)

/-- For a finite species set `Sp` (`[Fintype Sp]`), the monomial
`c^{y_j} = ∏_{s : Sp} c_s ^ (y_j s)` in the concentration variables of `ℚ[c, K]`: the polynomial
ring in the variables `c_s = X (Sum.inl s)` and one variable `K_i = X (Sum.inr i)` for each node
`i`. -/
noncomputable def complexMonomial [Fintype Sp] (j : V) : MvPolynomial (Sp ⊕ V) ℚ :=
  ∏ s, X (Sum.inl s) ^ G.Y j s

/-- For a finite species set `Sp` (`[Fintype Sp]`), the ideal of `ℚ[c, K]` generated by the
binomials `K_i c^{y_j} - K_j c^{y_i}` for `i`, `j` in the same connected component, where
`K_i = X (Sum.inr i)` is the variable of the node `i`. -/
noncomputable def binomialIdeal [Fintype Sp] : Ideal (MvPolynomial (Sp ⊕ V) ℚ) :=
  Ideal.span {p | ∃ i j, G.Linked i j ∧
    p = X (Sum.inr i) * G.complexMonomial j - X (Sum.inr j) * G.complexMonomial i}

/-- For a finite species set `Sp` (`[Fintype Sp]`), the toric steady state ideal `T_G` of
`ℚ[c, K]`: the saturation of the ideal generated by the binomials `K_i c^{y_j} - K_j c^{y_i}`, for
`i`, `j` in the same connected component, with respect to the product `c_1 ⋯ c_s` of the
concentration variables. -/
noncomputable def toricSteadyStateIdeal [Fintype Sp] : Ideal (MvPolynomial (Sp ⊕ V) ℚ) :=
  ⨆ N : ℕ, G.binomialIdeal.colon {(∏ s, X (Sum.inl s)) ^ N}

/-- For a finite species set `Sp` (`[Fintype Sp]`), the moduli ideal `M_G = T_G ∩ ℚ[K]`: the
polynomials in the variables `K_i` alone that lie in the toric steady state ideal `T_G`. -/
noncomputable def moduliIdeal [Fintype Sp] : Ideal (MvPolynomial V ℚ) :=
  G.toricSteadyStateIdeal.comap (rename Sum.inr)

end MassActionGraph

end ToricSteadyStateIdeal

section CayleyMatrix

namespace MassActionGraph

variable {V Sp : Type*} (G : MassActionGraph V Sp)

/-- For a finite species set `Sp` (`[Fintype Sp]`), the columns of the Cayley matrix `Cay_G(Y)`:
the complex `y_j` stacked over the indicator vector of the connected component of `j`. -/
noncomputable def cayley [Fintype Sp] (j : V) : Sp ⊕ G.undirected.ConnectedComponent →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm (G.Y j)).mapDomain Sum.inl +
    Finsupp.single (Sum.inr (G.undirected.connectedComponentMk j)) 1

/-- For a finite vertex set `V` (`[Fintype V]`), the deficiency `δ = n - σ - l`: the number of
nodes `|V|`, minus the `ℚ`-dimension of the span of the edge vectors `y_j - y_i`, minus the number
of connected components. -/
noncomputable def deficiency [Fintype V] : ℤ :=
  (Fintype.card V : ℤ) -
    Module.finrank ℚ (Submodule.span ℚ
      ((fun e : V × V => fun s => (G.Y e.2 s : ℚ) - G.Y e.1 s) '' G.E)) -
    Nat.card G.undirected.ConnectedComponent

end MassActionGraph

end CayleyMatrix

section Proofs

open MassActionGraph MathlibExt.RingTheory.ToricIdeal

/-! ### Part 1: Moduli ideal equals the Cayley toric ideal -/

private lemma finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma prod_monomial_one {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (monomial (f i) (1 : R))) = monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]

private lemma cayley_inl_apply {V Sp : Type*} [Fintype Sp]
    (G : MassActionGraph V Sp) (j : V) (s : Sp) :
    G.cayley j (Sum.inl s) = G.Y j s := by
  rw [cayley, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.coe_equivFunOnFinite_symm, Finsupp.single_eq_of_ne (by simp), add_zero]

open scoped Classical in
private lemma cayley_inr_apply {V Sp : Type*} [Fintype Sp]
    (G : MassActionGraph V Sp) (j : V) (γ : G.undirected.ConnectedComponent) :
    G.cayley j (Sum.inr γ) = if G.undirected.connectedComponentMk j = γ then 1 else 0 := by
  simp only [cayley, Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq]
  have hzero : (Finsupp.equivFunOnFinite.symm (G.Y j)).mapDomain Sum.inl (Sum.inr γ) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨s, hs⟩
    exact Sum.inl_ne_inr hs
  rw [hzero, zero_add]

private lemma statistic_cayley_inl {V Sp : Type*} [Fintype V] [Fintype Sp]
    (G : MassActionGraph V Sp) (a : V →₀ ℕ) (s : Sp) :
    statistic G.cayley a (Sum.inl s) = ∑ i : V, a i * G.Y i s := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [finsupp_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, cayley_inl_apply]

open scoped Classical in
private lemma statistic_cayley_inr {V Sp : Type*} [Fintype V] [Fintype Sp]
    (G : MassActionGraph V Sp) (a : V →₀ ℕ) (γ : G.undirected.ConnectedComponent) :
    statistic G.cayley a (Sum.inr γ) =
      ∑ i : V, if G.undirected.connectedComponentMk i = γ then a i else 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [finsupp_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, cayley_inr_apply]
  split_ifs <;> simp

private lemma monomial_cayley_eq {V Sp : Type*} [Fintype Sp]
    (G : MassActionGraph V Sp) (i : V) :
    (monomial (G.cayley i) (1 : ℚ) :
        MvPolynomial (Sp ⊕ G.undirected.ConnectedComponent) ℚ) =
      (∏ s : Sp, X (Sum.inl s) ^ G.Y i s) *
        X (Sum.inr (G.undirected.connectedComponentMk i)) := by
  classical
  have h1 : (∏ s : Sp, (X (Sum.inl s) :
      MvPolynomial (Sp ⊕ G.undirected.ConnectedComponent) ℚ) ^ G.Y i s) =
      monomial ((Finsupp.equivFunOnFinite.symm (G.Y i)).mapDomain Sum.inl) 1 := by
    simp only [MvPolynomial.X_pow_eq_monomial]
    rw [prod_monomial_one]
    apply congrArg (fun d => monomial d (1 : ℚ))
    ext x
    rw [finsupp_sum_apply]
    cases x with
    | inl s =>
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.coe_equivFunOnFinite_symm]
      simp [Finsupp.single_apply]
    | inr γ =>
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, h⟩; exact Sum.inl_ne_inr h)]
      simp
  rw [h1, MvPolynomial.X, monomial_mul_monomial, one_mul, cayley]

set_option linter.unusedFintypeInType false in
/-- **The moduli ideal is toric** (Craciun–Dickenstein–Shiu–Sturmfels 2009, Theorem 9, first
part). For a mass-action graph whose connected components are strongly connected, with finitely
many nodes (`[Fintype V]`) and species (`[Fintype Sp]`), the moduli ideal `M_G = T_G ∩ ℚ[K]`
equals the toric ideal of the Cayley matrix `Cay_G(Y)`. -/
theorem moduliIdeal_eq_toricIdeal {V Sp : Type*} [Fintype V] [Fintype Sp]
    (G : MassActionGraph V Sp) (hG : G.ComponentsStronglyConnected) :
    G.moduliIdeal = toricIdeal ℚ G.cayley := by
  classical
  have _ := hG
  apply le_antisymm
  · -- `G.moduliIdeal ≤ toricIdeal ℚ G.cayley`
    let Φ : MvPolynomial (Sp ⊕ V) ℚ →ₐ[ℚ]
        MvPolynomial (Sp ⊕ G.undirected.ConnectedComponent) ℚ :=
      aeval (Sum.elim (fun s => X (Sum.inl s)) (fun i => monomial (G.cayley i) 1))
    have hΦ_rename : ∀ p : MvPolynomial V ℚ, Φ (rename Sum.inr p) = toricMap ℚ G.cayley p := by
      intro p
      have hcomp : Φ.comp (rename Sum.inr) = toricMap ℚ G.cayley := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [Φ, toricMap]
      exact congrFun (congrArg DFunLike.coe hcomp) p
    have hΦ_cmon : ∀ j : V, Φ (G.complexMonomial j) = ∏ s : Sp, X (Sum.inl s) ^ G.Y j s := by
      intro j
      simp [Φ, complexMonomial]
    have hΦ_binom : G.binomialIdeal ≤ RingHom.ker Φ.toRingHom := by
      rw [binomialIdeal, Ideal.span_le]
      rintro _ ⟨i, j, hij, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_mul, map_mul, hΦ_cmon j, hΦ_cmon i]
      have hcomp_eq : G.undirected.connectedComponentMk i = G.undirected.connectedComponentMk j :=
        SimpleGraph.ConnectedComponent.eq.mpr hij
      simp only [Φ, aeval_X, Sum.elim_inr, monomial_cayley_eq, hcomp_eq]
      ring
    intro p hp
    have hmem_ts : rename Sum.inr p ∈ G.toricSteadyStateIdeal := hp
    let cProd : MvPolynomial (Sp ⊕ V) ℚ := ∏ s : Sp, X (Sum.inl s)
    have hdir : Directed (· ≤ ·) (fun N : ℕ => G.binomialIdeal.colon {cProd ^ N}) := by
      intro n m
      refine ⟨max n m, ?_, ?_⟩
      · intro q hq
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hq ⊢
        have hpow : cProd ^ max n m = cProd ^ (max n m - n) * cProd ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (le_max_left n m)]
        rw [hpow, mul_left_comm]
        exact G.binomialIdeal.mul_mem_left _ hq
      · intro q hq
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hq ⊢
        have hpow : cProd ^ max n m = cProd ^ (max n m - m) * cProd ^ m := by
          rw [← pow_add, Nat.sub_add_cancel (le_max_right n m)]
        rw [hpow, mul_left_comm]
        exact G.binomialIdeal.mul_mem_left _ hq
    rw [toricSteadyStateIdeal, Submodule.mem_iSup_of_directed _ hdir] at hmem_ts
    obtain ⟨N, hN⟩ := hmem_ts
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hN
    have hker : Φ (rename Sum.inr p * cProd ^ N) = 0 := hΦ_binom hN
    rw [map_mul, map_pow, hΦ_rename] at hker
    have hprod_ne : Φ cProd ^ N ≠ 0 := by
      apply pow_ne_zero
      have hΦc : Φ cProd = ∏ s : Sp, (X (Sum.inl s) :
          MvPolynomial (Sp ⊕ G.undirected.ConnectedComponent) ℚ) := by
        simp [cProd, Φ]
      rw [hΦc, Finset.prod_ne_zero_iff]
      intro s _
      exact MvPolynomial.X_ne_zero (Sum.inl s)
    have hzero : toricMap ℚ G.cayley p = 0 := (mul_eq_zero.mp hker).resolve_right hprod_ne
    exact hzero
  · -- `toricIdeal ℚ G.cayley ≤ G.moduliIdeal`
    rw [toricIdeal_eq_span_binomials, Ideal.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    rw [SetLike.mem_coe, moduliIdeal, Ideal.mem_comap]
    let base : G.undirected.ConnectedComponent → V := fun γ => γ.exists_rep.choose
    have hbase_mk : ∀ γ, G.undirected.connectedComponentMk (base γ) = γ := fun γ =>
      γ.exists_rep.choose_spec
    have hlinked_base : ∀ i : V, G.Linked i (base (G.undirected.connectedComponentMk i)) := by
      intro i
      exact SimpleGraph.ConnectedComponent.eq.mp (hbase_mk _).symm
    let π := Ideal.Quotient.mk G.binomialIdeal
    have hrel : ∀ i : V,
        π (X (Sum.inr i)) * π (G.complexMonomial (base (G.undirected.connectedComponentMk i))) =
          π (X (Sum.inr (base (G.undirected.connectedComponentMk i)))) *
            π (G.complexMonomial i) := by
      intro i
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i, base (G.undirected.connectedComponentMk i), hlinked_base i, rfl⟩
    let _ : Finite G.undirected.ConnectedComponent :=
      Finite.of_surjective G.undirected.connectedComponentMk (fun γ => γ.exists_rep)
    let _ : Fintype G.undirected.ConnectedComponent := Fintype.ofFinite _
    let E : Sp → ℕ :=
      fun s => ∑ i : V, a i * G.Y (base (G.undirected.connectedComponentMk i)) s
    have hE_eq :
        E = fun s => ∑ i : V, b i * G.Y (base (G.undirected.connectedComponentMk i)) s := by
      funext s
      have hgroup (x : V →₀ ℕ) :
          ∑ i : V, x i * G.Y (base (G.undirected.connectedComponentMk i)) s =
            ∑ γ : G.undirected.ConnectedComponent,
              statistic G.cayley x (Sum.inr γ) * G.Y (base γ) s := by
        simp_rw [statistic_cayley_inr, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (G.undirected.connectedComponentMk i)]
        · simp
        · intro γ _ hγ
          have hne : ¬ (G.undirected.connectedComponentMk i = γ) := Ne.symm hγ
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp [E]
      rw [hgroup a, hgroup b, hab]
    let cE : MvPolynomial (Sp ⊕ V) ℚ := ∏ s : Sp, X (Sum.inl s) ^ E s
    have hcE_prod (x : V →₀ ℕ)
        (hx : E = fun s => ∑ i : V, x i * G.Y (base (G.undirected.connectedComponentMk i)) s) :
        cE = ∏ i : V, G.complexMonomial (base (G.undirected.connectedComponentMk i)) ^ x i := by
      simp only [cE, complexMonomial]
      simp_rw [← Finset.prod_pow, ← pow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [hx, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => by rw [mul_comm]
    have hren_mon (x : V →₀ ℕ) :
        rename (Sum.inr : V → Sp ⊕ V) (monomial x (1 : ℚ)) =
          ∏ i : V, (X (Sum.inr i) : MvPolynomial (Sp ⊕ V) ℚ) ^ x i := by
      rw [rename_monomial]
      simp only [MvPolynomial.X_pow_eq_monomial]
      rw [prod_monomial_one]
      apply congrArg (fun d => monomial d (1 : ℚ))
      ext y
      rw [finsupp_sum_apply]
      cases y with
      | inl s =>
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, h⟩; exact Sum.inr_ne_inl h)]
        simp
      | inr i =>
        rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
        simp [Finsupp.single_apply]
    have hquot_eval (x : V →₀ ℕ)
        (hx : E = fun s => ∑ i : V, x i * G.Y (base (G.undirected.connectedComponentMk i)) s) :
        π (cE * rename Sum.inr (monomial x 1)) =
          (∏ γ : G.undirected.ConnectedComponent,
              π (X (Sum.inr (base γ))) ^ statistic G.cayley x (Sum.inr γ)) *
            (∏ s : Sp, π (X (Sum.inl s)) ^ statistic G.cayley x (Sum.inl s)) := by
      rw [hcE_prod x hx, hren_mon x, map_mul, map_prod, map_prod, ← Finset.prod_mul_distrib]
      have hswap :
          (∏ i : V, π (G.complexMonomial (base (G.undirected.connectedComponentMk i)) ^ x i) *
              π (X (Sum.inr i) ^ x i)) =
            (∏ i : V, π (X (Sum.inr (base (G.undirected.connectedComponentMk i)))) ^ x i) *
              (∏ i : V, π (G.complexMonomial i) ^ x i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, map_pow, ← mul_pow, mul_comm, hrel i, mul_pow]
      rw [hswap]
      congr 1
      · simp_rw [statistic_cayley_inr, ← Finset.prod_pow_eq_pow_sum]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_eq_single (G.undirected.connectedComponentMk i)]
        · simp
        · intro γ _ hγ
          have hne : ¬ (G.undirected.connectedComponentMk i = γ) := Ne.symm hγ
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp_rw [complexMonomial, map_prod, map_pow, ← Finset.prod_pow, ← pow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [statistic_cayley_inl, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => by rw [mul_comm]
    have hcE_mem : cE * rename Sum.inr (monomial a 1 - monomial b 1) ∈ G.binomialIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mul_sub, map_sub]
      change π (cE * rename Sum.inr (monomial a 1)) -
          π (cE * rename Sum.inr (monomial b 1)) = 0
      rw [hquot_eval a rfl, hquot_eval b hE_eq, hab, sub_self]
    let N : ℕ := Finset.univ.sup E
    have hle : ∀ s : Sp, E s ≤ N := fun s => Finset.le_sup (f := E) (Finset.mem_univ s)
    have hpow_fac : (∏ s : Sp, (X (Sum.inl s) : MvPolynomial (Sp ⊕ V) ℚ)) ^ N =
        (∏ s : Sp, X (Sum.inl s) ^ (N - E s)) * cE := by
      dsimp [cE]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [← pow_add, Nat.sub_add_cancel (hle s)]
    rw [toricSteadyStateIdeal]
    refine Ideal.mem_iSup_of_mem N ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, hpow_fac, mul_comm, mul_assoc]
    exact G.binomialIdeal.mul_mem_left _ hcE_mem

/-! ### Part 2: Deficiency equals the nullity of the Cayley matrix -/

open scoped Classical in
private noncomputable def cayleyRatMap {V Sp : Type*} [Fintype V] [Fintype Sp]
    (G : MassActionGraph V Sp) :
    (V → ℚ) →ₗ[ℚ] ((Sp → ℚ) × (G.undirected.ConnectedComponent → ℚ)) where
  toFun v :=
    (fun s => ∑ j : V, v j * (G.Y j s : ℚ),
      fun γ => ∑ j : V, if G.undirected.connectedComponentMk j = γ then v j else 0)
  map_add' v w := by
    ext x
    · simp [add_mul, Finset.sum_add_distrib]
    · simp only [Pi.add_apply, Prod.snd_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  map_smul' r v := by
    ext x
    · simp [Finset.mul_sum, mul_assoc]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

private lemma diff_mem_edgeSpan_of_reachable {V Sp : Type*}
    (G : MassActionGraph V Sp) {i j : V} (h : G.undirected.Reachable i j) :
    (fun s => (G.Y j s : ℚ) - G.Y i s) ∈
      Submodule.span ℚ ((fun e : V × V => fun s => (G.Y e.2 s : ℚ) - G.Y e.1 s) '' G.E) := by
  obtain ⟨w⟩ := h
  induction w with
  | @nil a =>
    have : (fun s => (G.Y a s : ℚ) - G.Y a s) = 0 := by ext s; simp
    rw [this]
    exact Submodule.zero_mem _
  | @cons a b c hab _ ih =>
    have hstep : (fun s => (G.Y b s : ℚ) - G.Y a s) ∈
        Submodule.span ℚ ((fun e : V × V => fun s => (G.Y e.2 s : ℚ) - G.Y e.1 s) '' G.E) := by
      have hadj : (a, b) ∈ G.E ∨ (b, a) ∈ G.E := ((SimpleGraph.fromRel_adj _ _ _).mp hab).2
      rcases hadj with h1 | h2
      · exact Submodule.subset_span ⟨(a, b), h1, rfl⟩
      · have hneg : (fun s => (G.Y b s : ℚ) - G.Y a s) =
            -(fun s => (G.Y a s : ℚ) - G.Y b s) := by ext s; simp
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨(b, a), h2, rfl⟩)
    have hsum : (fun s => (G.Y c s : ℚ) - G.Y a s) =
        (fun s => (G.Y c s : ℚ) - G.Y b s) + (fun s => (G.Y b s : ℚ) - G.Y a s) := by
      ext s; simp
    rw [hsum]
    exact Submodule.add_mem _ ih hstep

private lemma finrank_ker_cayleyRatMap_eq_deficiency {V Sp : Type*} [Fintype V] [Fintype Sp]
    (G : MassActionGraph V Sp) :
    (Module.finrank ℚ (LinearMap.ker (cayleyRatMap G)) : ℤ) = G.deficiency := by
  classical
  let _ : Finite G.undirected.ConnectedComponent :=
    Finite.of_surjective G.undirected.connectedComponentMk (fun γ => γ.exists_rep)
  let _ : Fintype G.undirected.ConnectedComponent := Fintype.ofFinite _
  let edgeSpan : Submodule ℚ (Sp → ℚ) :=
    Submodule.span ℚ ((fun e : V × V => fun s => (G.Y e.2 s : ℚ) - G.Y e.1 s) '' G.E)
  let base : G.undirected.ConnectedComponent → V := fun γ => γ.exists_rep.choose
  have hbase_mk : ∀ γ, G.undirected.connectedComponentMk (base γ) = γ := fun γ =>
    γ.exists_rep.choose_spec
  let M := cayleyRatMap G
  let π₂ : LinearMap.range M →ₗ[ℚ] (G.undirected.ConnectedComponent → ℚ) :=
    (LinearMap.snd ℚ (Sp → ℚ) (G.undirected.ConnectedComponent → ℚ)).comp
      (LinearMap.range M).subtype
  have hπ₂_surj : Function.Surjective π₂ := by
    intro g
    let v : V → ℚ := fun j => if j = base (G.undirected.connectedComponentMk j) then
      g (G.undirected.connectedComponentMk j) else 0
    refine ⟨⟨M v, ⟨v, rfl⟩⟩, funext fun γ => ?_⟩
    change (M v).2 γ = g γ
    dsimp only [M, cayleyRatMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (base γ)]
    · simp [v, hbase_mk γ]
    · intro j _ hne
      dsimp only [v]
      split_ifs with h1 h2
      · subst h1; exact absurd h2 hne
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrank_range_π₂ :
      Module.finrank ℚ (LinearMap.range π₂) = Nat.card G.undirected.ConnectedComponent := by
    rw [LinearMap.range_eq_top.mpr hπ₂_surj, finrank_top, Module.finrank_pi,
      Nat.card_eq_fintype_card]
  let φ : LinearMap.ker π₂ →ₗ[ℚ] edgeSpan :=
    { toFun := fun x =>
        ⟨x.1.1.1, by
          obtain ⟨⟨⟨u, g⟩, ⟨v, hv⟩⟩, hx0⟩ := x
          change u ∈ edgeSpan
          have hg0 : g = 0 := hx0
          have hv1 : u = fun s => ∑ j : V, v j * (G.Y j s : ℚ) := (Prod.ext_iff.mp hv).1.symm
          have hv2 : ∀ γ, ∑ j : V,
              (if G.undirected.connectedComponentMk j = γ then v j else 0) = 0 := fun γ => by
            have h2 := congrFun (Prod.ext_iff.mp hv).2 γ
            rw [hg0] at h2
            simpa [M, cayleyRatMap] using h2
          have hu_eq : u = ∑ j : V, v j •
              (fun s => (G.Y j s : ℚ) - G.Y (base (G.undirected.connectedComponentMk j)) s) := by
            ext s
            rw [hv1]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
              Finset.sum_sub_distrib]
            have hbase_zero :
                ∑ j : V, v j * (G.Y (base (G.undirected.connectedComponentMk j)) s : ℚ) = 0 := by
              have hgrp :
                  ∑ j : V, v j * (G.Y (base (G.undirected.connectedComponentMk j)) s : ℚ) =
                    ∑ γ : G.undirected.ConnectedComponent,
                      (∑ j : V, if G.undirected.connectedComponentMk j = γ then v j else 0) *
                        (G.Y (base γ) s : ℚ) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_eq_single (G.undirected.connectedComponentMk j)]
                · simp
                · intro γ _ hγ
                  have hne : ¬ (G.undirected.connectedComponentMk j = γ) := Ne.symm hγ
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hgrp]
              refine Finset.sum_eq_zero fun γ _ => ?_
              rw [hv2 γ, zero_mul]
            linarith
          rw [hu_eq]
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          exact diff_mem_edgeSpan_of_reachable G
            (SimpleGraph.ConnectedComponent.eq.mp (hbase_mk _))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Subtype.val hxy
      · exact x.2.trans y.2.symm
    · intro ⟨u, hu⟩
      have hmem : (u, (0 : G.undirected.ConnectedComponent → ℚ)) ∈ LinearMap.range M := by
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun a b _ _ ha hb => by
            simpa using Submodule.add_mem (LinearMap.range M) ha hb)
          (fun r a _ ha => by
            simpa using Submodule.smul_mem (LinearMap.range M) r ha) hu
        rintro _ ⟨⟨i, j⟩, hij, rfl⟩
        refine ⟨Pi.single j 1 - Pi.single i 1, ?_⟩
        have hcomp : G.undirected.connectedComponentMk i = G.undirected.connectedComponentMk j := by
          apply SimpleGraph.ConnectedComponent.eq.mpr
          exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr
            ⟨fun h => G.irrefl i (h ▸ hij), Or.inl hij⟩)
        ext s
        · simp [M, cayleyRatMap, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
        · simp only [M, cayleyRatMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
            Pi.zero_apply]
          have hsplit : (∑ k : V, if G.undirected.connectedComponentMk k = s then
                (Pi.single j (1 : ℚ) k - Pi.single i 1 k) else 0) =
              (∑ k : V, if G.undirected.connectedComponentMk k = s then
                Pi.single j (1 : ℚ) k else 0) -
              (∑ k : V, if G.undirected.connectedComponentMk k = s then
                Pi.single i (1 : ℚ) k else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          rw [hsplit]
          have h1 : (∑ k : V, if G.undirected.connectedComponentMk k = s then
              Pi.single j (1 : ℚ) k else 0) =
              if G.undirected.connectedComponentMk j = s then 1 else 0 := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : (∑ k : V, if G.undirected.connectedComponentMk k = s then
              Pi.single i (1 : ℚ) k else 0) =
              if G.undirected.connectedComponentMk i = s then 1 else 0 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [hki]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h2, hcomp, sub_self]
      exact ⟨⟨⟨(u, 0), hmem⟩, rfl⟩, rfl⟩
  have hrank_ker_π₂ : Module.finrank ℚ (LinearMap.ker π₂) = Module.finrank ℚ edgeSpan :=
    (LinearEquiv.ofBijective φ hφ_bij).finrank_eq
  have hrange_M : Module.finrank ℚ (LinearMap.range M) =
      Module.finrank ℚ edgeSpan + Nat.card G.undirected.ConnectedComponent := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π₂
    rw [hrank_range_π₂, hrank_ker_π₂] at h1
    omega
  have hM_rn := LinearMap.finrank_range_add_finrank_ker M
  rw [Module.finrank_pi, hrange_M] at hM_rn
  dsimp [edgeSpan, M] at hM_rn
  unfold deficiency
  omega

/-! ### Part 3: Laurent localization and height computation -/

open scoped Classical in
private noncomputable def laurentHom (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] :
    MvPolynomial ι R →+* AddMonoidAlgebra R (ι → ℤ) :=
  MvPolynomial.eval₂Hom (AddMonoidAlgebra.singleZeroRingHom (R := R) (M := ι → ℤ))
    (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : R))

private lemma prod_addMonoidAlgebra_single {R M ι : Type*} [CommRing R] [AddCommMonoid M]
    (s : Finset ι) (f : ι → M) :
    (∏ i ∈ s, AddMonoidAlgebra.single (f i) (1 : R)) =
      AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      one_mul]

private lemma laurentHom_monomial {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι →₀ ℕ) (r : R) :
    laurentHom R ι (monomial a r) = AddMonoidAlgebra.single (fun i => (a i : ℤ)) r := by
  classical
  rw [laurentHom, eval₂Hom_monomial]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp only [AddMonoidAlgebra.single_pow, one_pow]
  rw [prod_addMonoidAlgebra_single]
  change AddMonoidAlgebra.single (0 : ι → ℤ) r *
    AddMonoidAlgebra.single (∑ i : ι, a i • Pi.single i (1 : ℤ)) (1 : R) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma laurentHom_injective (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] :
    Function.Injective (laurentHom R ι) := by
  classical
  intro p q hpq
  ext a
  have hcoeff (f : MvPolynomial ι R) :
      (laurentHom R ι f).coeff (fun i => (a i : ℤ)) = f.coeff a := by
    induction f using MvPolynomial.induction_on' with
    | monomial b r =>
      rw [laurentHom_monomial, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial]
      by_cases hba : b = a
      · subst hba; simp
      · have hne : (fun i => (b i : ℤ)) ≠ (fun i => (a i : ℤ)) := by
          intro h; apply hba; ext i; exact_mod_cast congrFun h i
        simp [hba, hne]
    | add f g hf hg =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hf, hg]
  rw [← hcoeff p, ← hcoeff q, hpq]

private lemma laurentHom_xProd (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] :
    laurentHom R ι (∏ i : ι, MvPolynomial.X i) =
      AddMonoidAlgebra.single (fun _ : ι => (1 : ℤ)) (1 : R) := by
  classical
  have hxprod : (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι R)) =
      monomial (Finsupp.equivFunOnFinite.symm (fun _ => 1)) 1 := by
    simp only [MvPolynomial.X]
    rw [prod_monomial_one]
    apply congrArg (fun d => monomial d (1 : R))
    ext i
    rw [finsupp_sum_apply]
    simp [Finsupp.single_apply]
  rw [hxprod, laurentHom_monomial]
  apply congrArg (fun f => AddMonoidAlgebra.single f (1 : R))
  ext i
  simp

private lemma laurentHom_isLocalization (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] :
    let _ : Algebra (MvPolynomial ι R) (AddMonoidAlgebra R (ι → ℤ)) :=
      (laurentHom R ι).toAlgebra
    IsLocalization.Away (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι R))
      (AddMonoidAlgebra R (ι → ℤ)) := by
  classical
  let _ : Algebra (MvPolynomial ι R) (AddMonoidAlgebra R (ι → ℤ)) :=
    (laurentHom R ι).toAlgebra
  refine IsLocalization.Away.mk (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι R)) ?_ ?_ ?_
  · rw [RingHom.algebraMap_toAlgebra, laurentHom_xProd]
    exact isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1, by
      rw [AddMonoidAlgebra.single_mul_single]
      have : (fun _ : ι => (1 : ℤ)) + (fun _ : ι => (-1 : ℤ)) = 0 := by ext i; simp
      rw [this, mul_one]
      rfl⟩
  · intro p
    let N : ℕ := p.coeff.support.sup fun g => Finset.univ.sup fun i => (-g i).toNat
    have hnonneg : ∀ g ∈ p.coeff.support, ∀ i : ι, 0 ≤ g i + (N : ℤ) := by
      intro g hg i
      have h1 : (-g i).toNat ≤ Finset.univ.sup (fun j => (-g j).toNat) :=
        Finset.le_sup (f := fun j => (-g j).toNat) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun j => (-g j).toNat) ≤ N :=
        Finset.le_sup (f := fun g => Finset.univ.sup fun j => (-g j).toNat) hg
      have h3 : (-g i).toNat ≤ N := le_trans h1 h2
      omega
    let a : MvPolynomial ι R := ∑ g ∈ p.coeff.support,
      monomial (Finsupp.equivFunOnFinite.symm fun i => (g i + (N : ℤ)).toNat) (p.coeff g)
    refine ⟨N, a, ?_⟩
    rw [RingHom.algebraMap_toAlgebra, laurentHom_xProd, AddMonoidAlgebra.single_pow, one_pow]
    have hp_sum : p = ∑ g ∈ p.coeff.support, AddMonoidAlgebra.single g (p.coeff g) := by
      simpa only [Finsupp.sum] using (AddMonoidAlgebra.sum_coeff_single p).symm
    conv_lhs => rw [hp_sum]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [AddMonoidAlgebra.single_mul_single, mul_one, laurentHom_monomial]
    apply congrArg (fun f => AddMonoidAlgebra.single f (p.coeff g))
    ext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, mul_one, Finsupp.coe_equivFunOnFinite_symm]
    have := hnonneg g hg i
    omega
  · intro a b hab
    refine ⟨0, ?_⟩
    have h : a = b := laurentHom_injective R ι hab
    simp [h]

private lemma isDomain_laurentRat (r : ℕ) : IsDomain (AddMonoidAlgebra ℚ (Fin r → ℤ)) := by
  let _ : Algebra (MvPolynomial (Fin r) ℚ) (AddMonoidAlgebra ℚ (Fin r → ℤ)) :=
    (laurentHom ℚ (Fin r)).toAlgebra
  have _ := laurentHom_isLocalization ℚ (Fin r)
  have hne : (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact MvPolynomial.X_ne_zero i
  have hle : Submonoid.powers (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) ℚ)) ≤
      nonZeroDivisors (MvPolynomial (Fin r) ℚ) := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hne)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (AddMonoidAlgebra ℚ (Fin r → ℤ)) hle

private lemma height_evalOne_field (K : Type*) [Field K] (d : ℕ) :
    (RingHom.ker (MvPolynomial.eval (fun _ : Fin d => (1 : K)))).height = (d : ℕ∞) := by
  let ev : MvPolynomial (Fin d) K →+* K := MvPolynomial.eval (fun _ : Fin d => (1 : K))
  let M : Ideal (MvPolynomial (Fin d) K) := RingHom.ker ev
  have hsurj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  have hM_max : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ev hsurj
  have hM_ne_top : M ≠ ⊤ := hM_max.ne_top
  -- Upper bound: `M.height ≤ dim K[X_1, …, X_d] = d`.
  have hle : M.height ≤ (d : ℕ∞) := by
    have h1 : (M.height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin d) K) :=
      Ideal.height_le_ringKrullDim_of_ne_top hM_ne_top
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    exact WithBot.coe_le_coe.mp h1
  -- Lower bound: explicit chain of `d + 1` prime ideals `P 0 < P 1 < ⋯ < P d = M`.
  let φ (k : ℕ) : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
    aeval fun i : Fin d => if i.1 < k then (1 : MvPolynomial (Fin d) K) else MvPolynomial.X i
  have hφX : ∀ (m : ℕ) (i : Fin d),
      φ m (MvPolynomial.X i) = if i.1 < m then 1 else MvPolynomial.X i :=
    fun m i => aeval_X _ i
  let P (k : ℕ) : Ideal (MvPolynomial (Fin d) K) := RingHom.ker (φ k).toRingHom
  have hP_prime : ∀ k, (P k).IsPrime := fun k => RingHom.ker_isPrime (φ k).toRingHom
  have hP_lt : ∀ k < d, P k < P (k + 1) := by
    intro k hk
    have hle_k : P k ≤ P (k + 1) := by
      let step : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
        aeval fun i : Fin d => if i.1 = k then (1 : MvPolynomial (Fin d) K) else MvPolynomial.X i
      have hcomp : φ (k + 1) = step.comp (φ k) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.coe_comp, Function.comp_apply, φ, step, aeval_X]
        by_cases hlt : i.1 < k
        · have h1 : i.1 < k + 1 := by omega
          simp [hlt, h1]
        · by_cases heq : i.1 = k
          · simp [heq]
          · have h1 : ¬ (i.1 < k + 1) := by omega
            simp [hlt, h1, heq]
      intro p hp
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp ⊢
      rw [hcomp, AlgHom.coe_comp, Function.comp_apply, hp, map_zero]
    refine lt_of_le_of_ne hle_k fun heq => ?_
    let q : MvPolynomial (Fin d) K := MvPolynomial.X ⟨k, hk⟩ - 1
    have hq_mem : q ∈ P (k + 1) := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      dsimp only [q]
      rw [map_sub, map_one, hφX]
      simp
    rw [← heq] at hq_mem
    have hq0 : φ k q = 0 := by
      simpa only [P, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq_mem
    have hq_eval : φ k q = MvPolynomial.X ⟨k, hk⟩ - 1 := by
      dsimp only [q]
      rw [map_sub, map_one, hφX]
      simp
    rw [hq_eval] at hq0
    have h0 := congrArg (fun f : MvPolynomial (Fin d) K => f.coeff (Finsupp.single ⟨k, hk⟩ 1)) hq0
    have hcoeff_one : (1 : MvPolynomial (Fin d) K).coeff (Finsupp.single ⟨k, hk⟩ 1) = 0 := by
      rw [MvPolynomial.coeff_one]
      have hne : Finsupp.single (⟨k, hk⟩ : Fin d) 1 ≠ 0 := by
        intro h
        have := congrArg (fun f : Fin d →₀ ℕ => f ⟨k, hk⟩) h
        simp at this
      simp [hne.symm]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_X, hcoeff_one,
      sub_zero] at h0
    simp at h0
  have hP_height : ∀ k ≤ d, (k : ℕ∞) ≤ (P k).height := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have _ := hP_prime k
      have _ := hP_prime (k + 1)
      have hstep := Ideal.height_add_one_le_of_lt_of_isPrime (hP_lt k (by omega))
      have hk_le := ih (by omega)
      calc
        ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ (P k).height + 1 := add_le_add hk_le le_rfl
        _ ≤ (P (k + 1)).height := hstep
  have hPd : P d = M := by
    have hcomp : (φ d).toRingHom = MvPolynomial.C.comp ev := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ, ev]
      · intro i; simp [φ, ev]
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : φ d p = MvPolynomial.C (ev p) := congrFun (congrArg DFunLike.coe hcomp) p
    rw [h1]
    exact ⟨fun h => MvPolynomial.C_injective (Fin d) K (by simpa using h), fun h => by simp [h]⟩
  have hge : (d : ℕ∞) ≤ M.height := by
    rw [← hPd]
    exact hP_height d le_rfl
  exact le_antisymm hle hge

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private lemma height_evalOne_domain (R : Type*) [CommRing R] [IsDomain R] (d : ℕ) :
    (RingHom.ker (MvPolynomial.eval (fun _ : Fin d => (1 : R)))).height = (d : ℕ∞) := by
  let K := FractionRing R
  let J : Ideal (MvPolynomial (Fin d) R) :=
    RingHom.ker (MvPolynomial.eval (fun _ : Fin d => (1 : R)))
  let M : Ideal (MvPolynomial (Fin d) K) :=
    RingHom.ker (MvPolynomial.eval (fun _ : Fin d => (1 : K)))
  have _ : J.IsPrime := RingHom.ker_isPrime _
  have hdisj : Disjoint ((Submonoid.map (MvPolynomial.C (σ := Fin d)) (nonZeroDivisors R)) :
      Set (MvPolynomial (Fin d) R)) (J : Set (MvPolynomial (Fin d) R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hmem
    have h0 : r = 0 := by simpa [J] using hmem
    exact mem_nonZeroDivisors_iff_ne_zero.mp hr h0
  have halg : ∀ p : MvPolynomial (Fin d) R,
      algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K) p =
        MvPolynomial.map (algebraMap R K) p := fun _ => rfl
  have hcomm : ∀ a : MvPolynomial (Fin d) R,
      MvPolynomial.eval (fun _ : Fin d => (1 : K))
        (algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K) a) =
      algebraMap R K (MvPolynomial.eval (fun _ : Fin d => (1 : R)) a) := by
    have heq : (MvPolynomial.eval (fun _ : Fin d => (1 : K))).comp
        (algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K)) =
        (algebraMap R K).comp (MvPolynomial.eval (fun _ : Fin d => (1 : R))) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply, halg, MvPolynomial.map_C,
          MvPolynomial.eval_C]
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply, halg, MvPolynomial.map_X,
          MvPolynomial.eval_X, map_one]
    intro a
    exact congrFun (congrArg DFunLike.coe heq) a
  have hmap_eq : J.map (algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K)) = M := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change MvPolynomial.eval (fun _ : Fin d => (1 : K))
        (algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K) p) = 0
      rw [hcomm p, show MvPolynomial.eval (fun _ : Fin d => (1 : R)) p = 0 from hp, map_zero]
    · intro q hq
      obtain ⟨⟨a, s, hs⟩, hmul⟩ :=
        IsLocalization.surj (Submonoid.map (MvPolynomial.C (σ := Fin d)) (nonZeroDivisors R)) q
      rcases hs with ⟨r, hr, rfl⟩
      have ha_zero : MvPolynomial.eval (fun _ : Fin d => (1 : R)) a = 0 := by
        apply IsFractionRing.injective R K
        rw [map_zero, ← hcomm a]
        have hq' := congrArg (MvPolynomial.eval (fun _ : Fin d => (1 : K))) hmul
        simp only [map_mul] at hq'
        have hq0 : MvPolynomial.eval (fun _ : Fin d => (1 : K)) q = 0 := hq
        rw [hq0, zero_mul] at hq'
        exact hq'.symm
      have hrK : algebraMap R K r ≠ 0 := by
        intro h0
        exact mem_nonZeroDivisors_iff_ne_zero.mp hr
          (IsFractionRing.injective R K (by simpa using h0))
      have hq_eq : q = MvPolynomial.C (algebraMap R K r)⁻¹ *
          algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K) a := by
        have h1 : q * MvPolynomial.C (algebraMap R K r) =
            algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K) a := by
          simpa only [halg, MvPolynomial.map_C] using hmul
        calc
          q = q * (MvPolynomial.C (algebraMap R K r) * MvPolynomial.C (algebraMap R K r)⁻¹) := by
            rw [← map_mul, mul_inv_cancel₀ hrK, map_one, mul_one]
          _ = MvPolynomial.C (algebraMap R K r)⁻¹ * (q * MvPolynomial.C (algebraMap R K r)) := by
            ring
          _ = MvPolynomial.C (algebraMap R K r)⁻¹ *
              algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K) a := by rw [h1]
      rw [hq_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha_zero)
  have hht := IsLocalization.height_map_of_disjoint
    (S := MvPolynomial (Fin d) K)
    (Submonoid.map (MvPolynomial.C (σ := Fin d)) (nonZeroDivisors R)) J hdisj
  rw [hmap_eq, height_evalOne_field K d] at hht
  exact hht.symm

private lemma linearIndependent_int_to_rat {n : ℕ} {α : Type*}
    {u : Fin n → α → ℤ} (hu : LinearIndependent ℤ u) :
    LinearIndependent ℚ (fun i a => (u i a : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let D : ℕ := ∏ i : Fin n, (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
  let cZ : Fin n → ℤ := fun i => (c i).num * ((D / (c i).den : ℕ) : ℤ)
  have hcZ_cast : ∀ i : Fin n, (cZ i : ℚ) = (D : ℚ) * c i := by
    intro i
    have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).pos.ne'
    have hmul_nat : (c i).den * (D / (c i).den) = D := Nat.mul_div_cancel' hdvd
    have hmul_rat : ((c i).den : ℚ) * ((D / (c i).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul_nat
    have hmul_num : c i * ((c i).den : ℚ) = ((c i).num : ℚ) :=
      calc
        c i * ((c i).den : ℚ) = ((c i).num : ℚ) / ((c i).den : ℚ) * ((c i).den : ℚ) := by
          rw [Rat.num_div_den]
        _ = ((c i).num : ℚ) := div_mul_cancel₀ _ hden_ne
    apply mul_right_cancel₀ hden_ne
    dsimp only [cZ]
    rw [Int.cast_mul, Int.cast_natCast]
    calc
      ((c i).num : ℚ) * ((D / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)
          = ((c i).num : ℚ) * (((c i).den : ℚ) * ((D / (c i).den : ℕ) : ℚ)) := by ring
      _ = ((c i).num : ℚ) * (D : ℚ) := by rw [hmul_rat]
      _ = (D : ℚ) * ((c i).num : ℚ) := by ring
      _ = (D : ℚ) * (c i * ((c i).den : ℚ)) := by rw [hmul_num]
      _ = (D : ℚ) * c i * ((c i).den : ℚ) := by ring
  have hZ0 : ∑ i : Fin n, cZ i • u i = 0 := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have haQ : (∑ i : Fin n, c i * (u i a : ℚ)) = 0 := by
      simpa [Finset.sum_apply] using congrFun hc a
    have hmul : ((∑ i : Fin n, cZ i * u i a : ℤ) : ℚ) = 0 := by
      push_cast
      calc
        ∑ i : Fin n, (cZ i : ℚ) * (u i a : ℚ)
            = ∑ i : Fin n, ((D : ℚ) * c i) * (u i a : ℚ) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hcZ_cast i]
        _ = (D : ℚ) * ∑ i : Fin n, c i * (u i a : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [haQ, mul_zero]
    exact_mod_cast hmul
  have hcZ0 := Fintype.linearIndependent_iff.mp hu cZ hZ0
  intro i
  have h1 : (D : ℚ) * c i = 0 := by rw [← hcZ_cast i, hcZ0 i, Int.cast_zero]
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')

private lemma exists_int_cayley_splitting {V Sp : Type*} [Fintype V] [Fintype Sp]
    (G : MassActionGraph V Sp) :
    let _ : Finite G.undirected.ConnectedComponent :=
      Finite.of_surjective G.undirected.connectedComponentMk (fun γ => γ.exists_rep)
    let _ : Fintype G.undirected.ConnectedComponent := Fintype.ofFinite _
    ∃ (d r : ℕ) (e : (V → ℤ) ≃+ (Fin d → ℤ) × (Fin r → ℤ))
      (inj : (Fin r → ℤ) →+ ((Sp ⊕ G.undirected.ConnectedComponent) → ℤ)),
      (d : ℤ) = G.deficiency ∧
      Function.Injective inj ∧
      ∀ v : V → ℤ,
        (fun x : Sp ⊕ G.undirected.ConnectedComponent => ∑ j : V, v j * (G.cayley j x : ℤ)) =
          inj (e v).2 := by
  classical
  let _ : Finite G.undirected.ConnectedComponent :=
    Finite.of_surjective G.undirected.connectedComponentMk (fun γ => γ.exists_rep)
  let _ : Fintype G.undirected.ConnectedComponent := Fintype.ofFinite _
  let Mℤ : (V → ℤ) →ₗ[ℤ] ((Sp ⊕ G.undirected.ConnectedComponent) → ℤ) :=
    { toFun := fun v x => ∑ j : V, v j * (G.cayley j x : ℤ)
      map_add' := fun v w => funext fun x => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have _ : Module.Finite ℤ (LinearMap.ker Mℤ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have _ : Module.Finite ℤ (LinearMap.range Mℤ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have _ : Module.Free ℤ (LinearMap.ker Mℤ) := Module.free_of_finite_type_torsion_free'
  have _ : Module.Free ℤ (LinearMap.range Mℤ) := Module.free_of_finite_type_torsion_free'
  let bKer := Module.Free.chooseBasis ℤ (LinearMap.ker Mℤ)
  let bRng := Module.Free.chooseBasis ℤ (LinearMap.range Mℤ)
  let d := Fintype.card (Module.Free.ChooseBasisIndex ℤ (LinearMap.ker Mℤ))
  let r := Fintype.card (Module.Free.ChooseBasisIndex ℤ (LinearMap.range Mℤ))
  let eKer : LinearMap.ker Mℤ ≃ₗ[ℤ] (Fin d → ℤ) :=
    bKer.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin _).symm)
  let eRng : LinearMap.range Mℤ ≃ₗ[ℤ] (Fin r → ℤ) :=
    bRng.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin _).symm)
  let sec : LinearMap.range Mℤ →ₗ[ℤ] (V → ℤ) := bRng.constr ℤ (fun k => (bRng k).2.choose)
  have hsec : Mℤ.rangeRestrict.comp sec = LinearMap.id := by
    apply bRng.ext
    intro k
    simp only [LinearMap.comp_apply, LinearMap.id_apply, sec, Module.Basis.constr_basis]
    apply Subtype.ext
    exact (bRng k).2.choose_spec
  let splitEquiv : (V → ℤ) ≃ₗ[ℤ] LinearMap.ker Mℤ × LinearMap.range Mℤ :=
    { toFun := fun v =>
        (⟨v - sec (Mℤ.rangeRestrict v), by
          rw [LinearMap.mem_ker, map_sub]
          have h1 : Mℤ (sec (Mℤ.rangeRestrict v)) = Mℤ v := by
            have := congrArg (fun f => (f (Mℤ.rangeRestrict v) : _)) hsec
            exact congrArg Subtype.val this
          rw [h1, sub_self]⟩,
          Mℤ.rangeRestrict v)
      invFun := fun p => p.1.1 + sec p.2
      left_inv := fun v => by simp
      right_inv := fun ⟨⟨k, hk⟩, y⟩ => by
        have hky : Mℤ.rangeRestrict (k + sec y) = y := by
          apply Subtype.ext
          change Mℤ (k + sec y) = y.1
          rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
          have := congrArg (fun f => (f y : _)) hsec
          exact congrArg Subtype.val this
        apply Prod.ext
        · apply Subtype.ext; simp [hky]
        · exact hky
      map_add' := fun v w => by
        apply Prod.ext
        · apply Subtype.ext; simp [sub_add_sub_comm]
        · simp
      map_smul' := fun c v => by
        apply Prod.ext
        · apply Subtype.ext
          change c • v - sec (Mℤ.rangeRestrict (c • v)) = c • (v - sec (Mℤ.rangeRestrict v))
          rw [map_smul, map_smul, smul_sub]
        · exact map_smul Mℤ.rangeRestrict c v }
  let eLin : (V → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) × (Fin r → ℤ) :=
    splitEquiv.trans (LinearEquiv.prodCongr eKer eRng)
  let inj : (Fin r → ℤ) →+ ((Sp ⊕ G.undirected.ConnectedComponent) → ℤ) :=
    ((LinearMap.range Mℤ).subtype.comp eRng.symm.toLinearMap).toAddMonoidHom
  have hinj : Function.Injective inj := Subtype.val_injective.comp eRng.symm.injective
  have hdr_card : d + r = Fintype.card V := by
    have h1 := eLin.finrank_eq
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at h1
    exact h1.symm
  let castRat : (V → ℤ) → (V → ℚ) := fun v j => (v j : ℚ)
  let Mℚ := cayleyRatMap G
  have hcast_ker : ∀ v : V → ℤ, Mℤ v = 0 → Mℚ (castRat v) = 0 := by
    intro v hv
    apply Prod.ext
    · funext s
      have hs : ∑ j : V, v j * (G.cayley j (Sum.inl s) : ℤ) = 0 := congrFun hv (Sum.inl s)
      have hval : (∑ j : V, v j * (G.cayley j (Sum.inl s) : ℤ)) =
          ∑ j : V, v j * (G.Y j s : ℤ) :=
        Finset.sum_congr rfl fun j _ => by rw [cayley_inl_apply]
      rw [hval] at hs
      have hsQ : ((∑ j : V, v j * (G.Y j s : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hs
      simpa [Mℚ, cayleyRatMap, castRat] using hsQ
    · funext γ
      have hγ : ∑ j : V, v j * (G.cayley j (Sum.inr γ) : ℤ) = 0 := congrFun hv (Sum.inr γ)
      have hval : (∑ j : V, v j * (G.cayley j (Sum.inr γ) : ℤ)) =
          ∑ j : V, if G.undirected.connectedComponentMk j = γ then v j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [cayley_inr_apply]
        split_ifs <;> simp
      rw [hval] at hγ
      have hγQ : ((∑ j : V, if G.undirected.connectedComponentMk j = γ then v j else 0 : ℤ) : ℚ) =
          0 := by exact_mod_cast hγ
      simpa [Mℚ, cayleyRatMap, castRat, apply_ite] using hγQ
  have hd_le : d ≤ Module.finrank ℚ (LinearMap.ker Mℚ) := by
    let u : Fin d → V → ℤ := fun i => (eKer.symm (Pi.single i 1)).1
    have hu_int : LinearIndependent ℤ u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hsub : ∑ j : Fin d, c j • eKer.symm (Pi.single j 1) = 0 := by
        apply Subtype.ext
        simpa [u, Submodule.coe_sum, Submodule.coe_smul] using hc
      have hmap := congrArg (fun x => eKer x i) hsub
      rw [map_sum, map_zero, Finset.sum_apply] at hmap
      simp only [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Pi.zero_apply] at hmap
      exact hmap
    have hu_rat := linearIndependent_int_to_rat hu_int
    let uKer : Fin d → LinearMap.ker Mℚ := fun i =>
      ⟨castRat (u i), hcast_ker (u i) (eKer.symm (Pi.single i 1)).2⟩
    have huKer_li : LinearIndependent ℚ uKer := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hu_rat c
      simpa [uKer, castRat, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc
    have hcard := huKer_li.fintype_card_le_finrank
    simpa [Fintype.card_fin] using hcard
  have hr_le : r ≤ Module.finrank ℚ (LinearMap.range Mℚ) := by
    let w : Fin r → (Sp ⊕ G.undirected.ConnectedComponent) → ℤ :=
      fun i => (eRng.symm (Pi.single i 1)).1
    have hw_int : LinearIndependent ℤ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hsub : ∑ j : Fin r, c j • eRng.symm (Pi.single j 1) = 0 := by
        apply Subtype.ext
        simpa [w, Submodule.coe_sum, Submodule.coe_smul] using hc
      have hmap := congrArg (fun x => eRng x i) hsub
      rw [map_sum, map_zero, Finset.sum_apply] at hmap
      simp only [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Pi.zero_apply] at hmap
      exact hmap
    have hw_rat := linearIndependent_int_to_rat hw_int
    let pre : Fin r → V → ℤ := fun i => sec (eRng.symm (Pi.single i 1))
    have hpre_eq : ∀ i, Mℤ (pre i) = w i := fun i => by
      have := congrArg (fun f => (f (eRng.symm (Pi.single i 1)) : _)) hsec
      exact congrArg Subtype.val this
    let wRng : Fin r → LinearMap.range Mℚ := fun i =>
      ⟨Mℚ (castRat (pre i)), ⟨castRat (pre i), rfl⟩⟩
    have hwRng_li : LinearIndependent ℚ wRng := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hw_rat c
      funext x
      have hval := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at hval
      cases x with
      | inl s =>
        have h1 := congrFun (Prod.ext_iff.mp hval).1 s
        simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hs : ∑ j : V, pre i j * (G.cayley j (Sum.inl s) : ℤ) = w i (Sum.inl s) :=
          congrFun (hpre_eq i) (Sum.inl s)
        have hsum : (∑ j : V, pre i j * (G.cayley j (Sum.inl s) : ℤ)) =
            ∑ j : V, pre i j * (G.Y j s : ℤ) :=
          Finset.sum_congr rfl fun j _ => by rw [cayley_inl_apply]
        rw [hsum] at hs
        have hsQ : ((w i (Sum.inl s) : ℤ) : ℚ) = ∑ j : V, (pre i j : ℚ) * (G.Y j s : ℚ) := by
          rw [← hs]; push_cast; rfl
        exact hsQ
      | inr γ =>
        have h2 := congrFun (Prod.ext_iff.mp hval).2 γ
        simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at h2
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Eq.trans ?_ h2
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hγ : ∑ j : V, pre i j * (G.cayley j (Sum.inr γ) : ℤ) = w i (Sum.inr γ) :=
          congrFun (hpre_eq i) (Sum.inr γ)
        have hsum : (∑ j : V, pre i j * (G.cayley j (Sum.inr γ) : ℤ)) =
            ∑ j : V, if G.undirected.connectedComponentMk j = γ then pre i j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [cayley_inr_apply]
          split_ifs <;> simp
        rw [hsum] at hγ
        have hγQ : ((w i (Sum.inr γ) : ℤ) : ℚ) =
            ∑ j : V, if G.undirected.connectedComponentMk j = γ then (pre i j : ℚ) else 0 := by
          rw [← hγ]; push_cast; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        exact hγQ
    have hcard := hwRng_li.fintype_card_le_finrank
    simpa [Fintype.card_fin] using hcard
  have hMℚ_rn := LinearMap.finrank_range_add_finrank_ker Mℚ
  rw [Module.finrank_pi] at hMℚ_rn
  have hd_eq : d = Module.finrank ℚ (LinearMap.ker Mℚ) := by omega
  have hd_def : (d : ℤ) = G.deficiency := by
    rw [hd_eq, finrank_ker_cayleyRatMap_eq_deficiency]
  refine ⟨d, r, eLin.toAddEquiv, inj, hd_def, hinj, fun v => ?_⟩
  change Mℤ v = (eRng.symm (eRng (Mℤ.rangeRestrict v))).1
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- **Codimension of the moduli ideal** (Craciun–Dickenstein–Shiu–Sturmfels 2009, Theorem 9,
second part). For a mass-action graph whose connected components are strongly connected, with
finitely many nodes (`[Fintype V]`) and species (`[Fintype Sp]`), the codimension (height) of the
toric ideal of the Cayley matrix in `ℚ[K_1, …, K_n]` equals the deficiency `δ`, and `0 ≤ δ`. -/
theorem height_toricIdeal_cayley {V Sp : Type*} [Fintype V] [Fintype Sp]
    (G : MassActionGraph V Sp) (hG : G.ComponentsStronglyConnected) :
    ((toricIdeal ℚ G.cayley).height : ℕ∞) = (G.deficiency.toNat : ℕ∞) ∧ 0 ≤ G.deficiency := by
  classical
  have _ := hG
  let _ : Finite G.undirected.ConnectedComponent :=
    Finite.of_surjective G.undirected.connectedComponentMk (fun γ => γ.exists_rep)
  let _ : Fintype G.undirected.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨d, r, e, inj, hd_def, hinj, hsplit⟩ := exists_int_cayley_splitting G
  have hdef_nonneg : 0 ≤ G.deficiency := by omega
  have hd_toNat : G.deficiency.toNat = d := by omega
  refine ⟨?_, hdef_nonneg⟩
  rw [hd_toNat]
  -- Step 1: Localize `ℚ[V]` at `∏ X_i` to `AddMonoidAlgebra ℚ (V → ℤ)`.
  let P : Ideal (MvPolynomial V ℚ) := toricIdeal ℚ G.cayley
  have _ : P.IsPrime := RingHom.ker_isPrime _
  let _ : Algebra (MvPolynomial V ℚ) (AddMonoidAlgebra ℚ (V → ℤ)) :=
    (laurentHom ℚ V).toAlgebra
  have _ := laurentHom_isLocalization ℚ V
  have hdisjV : Disjoint ((Submonoid.powers (∏ i : V, (MvPolynomial.X i : MvPolynomial V ℚ))) :
      Set (MvPolynomial V ℚ)) (P : Set (MvPolynomial V ℚ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    have h0 : (∏ i : V, toricMap ℚ G.cayley (MvPolynomial.X i)) ^ k = 0 := by
      simpa [P, toricIdeal, map_pow, map_prod] using hmem
    have hne : (∏ i : V, toricMap ℚ G.cayley (MvPolynomial.X i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      simp [toricMap]
    exact pow_ne_zero k hne h0
  have hht1 : (P.map (laurentHom ℚ V)).height = P.height :=
    IsLocalization.height_map_of_disjoint
      (S := AddMonoidAlgebra ℚ (V → ℤ))
      (Submonoid.powers (∏ i : V, (MvPolynomial.X i : MvPolynomial V ℚ))) P hdisjV
  -- Step 2: Identify `P.map (laurentHom ℚ V)` with `ker (mapDomainRingHom ℚ Mℤ)`.
  let Mℤ : (V → ℤ) →+ ((Sp ⊕ G.undirected.ConnectedComponent) → ℤ) :=
    { toFun := fun v x => ∑ j : V, v j * (G.cayley j x : ℤ)
      map_zero' := by ext x; simp
      map_add' := fun v w => by ext x; simp [add_mul, Finset.sum_add_distrib] }
  let φL : AddMonoidAlgebra ℚ (V → ℤ) →+*
      AddMonoidAlgebra ℚ ((Sp ⊕ G.undirected.ConnectedComponent) → ℤ) :=
    AddMonoidAlgebra.mapDomainRingHom ℚ Mℤ
  have hφL_comp : φL.comp (laurentHom ℚ V) =
      (laurentHom ℚ (Sp ⊕ G.undirected.ConnectedComponent)).comp
        (toricMap ℚ G.cayley).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [φL, laurentHom, AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain_single]
    · intro j
      have hL : φL (laurentHom ℚ V (MvPolynomial.X j)) =
          AddMonoidAlgebra.single (Mℤ (Pi.single j 1)) (1 : ℚ) := by
        simp [φL, laurentHom, AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain_single]
      have hR : laurentHom ℚ (Sp ⊕ G.undirected.ConnectedComponent)
          (toricMap ℚ G.cayley (MvPolynomial.X j)) =
          AddMonoidAlgebra.single (fun x => (G.cayley j x : ℤ)) (1 : ℚ) := by
        rw [toricMap, aeval_X, laurentHom_monomial]
      change φL (laurentHom ℚ V (MvPolynomial.X j)) =
        laurentHom ℚ (Sp ⊕ G.undirected.ConnectedComponent)
          (toricMap ℚ G.cayley (MvPolynomial.X j))
      rw [hL, hR]
      congr 1
      ext x
      simp [Mℤ, Pi.single_apply]
  have hmapP_eq : P.map (laurentHom ℚ V) = RingHom.ker φL := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have h1 := congrFun (congrArg DFunLike.coe hφL_comp) a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe] at h1
      rw [h1, show toricMap ℚ G.cayley a = 0 from ha, map_zero]
    · intro x hx
      obtain ⟨⟨a, s, hs⟩, hmul⟩ := IsLocalization.surj
        (Submonoid.powers (∏ i : V, (MvPolynomial.X i : MvPolynomial V ℚ))) x
      rcases hs with ⟨k, rfl⟩
      have ha_mem : a ∈ P := by
        change toricMap ℚ G.cayley a = 0
        apply laurentHom_injective ℚ (Sp ⊕ G.undirected.ConnectedComponent)
        rw [map_zero]
        have h1 := congrFun (congrArg DFunLike.coe hφL_comp) a
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe] at h1
        rw [← h1]
        have h2 := congrArg φL hmul
        rw [map_mul, show φL x = 0 from hx, zero_mul] at h2
        simpa [RingHom.algebraMap_toAlgebra] using h2.symm
      have hunit : IsUnit (laurentHom ℚ V ((∏ i : V, MvPolynomial.X i) ^ k)) :=
        IsLocalization.map_units (M := Submonoid.powers (∏ i : V, MvPolynomial.X i))
          (AddMonoidAlgebra ℚ (V → ℤ)) ⟨_, k, rfl⟩
      obtain ⟨u, hu⟩ := hunit
      have hx_eq : x = ↑u⁻¹ * laurentHom ℚ V a := by
        have hmul' : x * ↑u = laurentHom ℚ V a := by
          simpa [RingHom.algebraMap_toAlgebra, hu] using hmul
        calc
          x = x * (↑u * ↑u⁻¹) := by simp
          _ = ↑u⁻¹ * (x * ↑u) := by ring
          _ = ↑u⁻¹ * laurentHom ℚ V a := by rw [hmul']
      rw [hx_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha_mem)
  -- Step 3: Transport via `e : (V → ℤ) ≃+ (Fin d → ℤ) × (Fin r → ℤ)` and `curryRingEquiv`.
  let R := AddMonoidAlgebra ℚ (Fin r → ℤ)
  have _ : IsDomain R := isDomain_laurentRat r
  let E : AddMonoidAlgebra ℚ (V → ℤ) ≃+* AddMonoidAlgebra R (Fin d → ℤ) :=
    (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv.trans AddMonoidAlgebra.curryRingEquiv
  let aug : AddMonoidAlgebra R (Fin d → ℤ) →+* R :=
    AddMonoidAlgebra.liftNCRingHom (RingHom.id R)
      (1 : Multiplicative (Fin d → ℤ) →* R) (fun _ _ => Commute.one_right _)
  have haug_single : ∀ (u : Fin d → ℤ) (c : R), aug (AddMonoidAlgebra.single u c) = c := by
    intro u c
    change AddMonoidAlgebra.liftNC (RingHom.id R).toAddMonoidHom
      (1 : Multiplicative (Fin d → ℤ) →* R) (AddMonoidAlgebra.single u c) = c
    simp [AddMonoidAlgebra.liftNC_single]
  have hE_single : ∀ (v : V → ℤ) (q : ℚ),
      E (AddMonoidAlgebra.single v q) =
        AddMonoidAlgebra.single (e v).1 (AddMonoidAlgebra.single (e v).2 q) := by
    intro v q
    change AddMonoidAlgebra.curryRingEquiv
      (AddMonoidAlgebra.domCongr ℚ ℚ e (AddMonoidAlgebra.single v q)) = _
    have hdom : AddMonoidAlgebra.domCongr ℚ ℚ e (AddMonoidAlgebra.single v q) =
        AddMonoidAlgebra.single ((e v).1, (e v).2) q := by
      simp [AddMonoidAlgebra.domCongr]
    rw [hdom, AddMonoidAlgebra.curryRingEquiv_single]
  have hE_ker : (RingHom.ker φL).map E.toRingHom = RingHom.ker aug := by
    have hfactor : (AddMonoidAlgebra.mapDomainRingHom ℚ inj).comp (aug.comp E.toRingHom) = φL := by
      apply AddMonoidAlgebra.ringHom_ext
      · intro q
        have h0 : e 0 = (0, 0) := map_zero e
        change AddMonoidAlgebra.mapDomainRingHom ℚ inj
          (aug (E (AddMonoidAlgebra.single 0 q))) =
          φL (AddMonoidAlgebra.single 0 q)
        rw [hE_single, haug_single]
        simp [φL, AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain_single, h0]
      · intro v
        have hM : Mℤ v = inj (e v).2 := hsplit v
        change AddMonoidAlgebra.mapDomainRingHom ℚ inj
          (aug (E (AddMonoidAlgebra.single v 1))) =
          φL (AddMonoidAlgebra.single v 1)
        rw [hE_single, haug_single]
        simp [φL, AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain_single, hM]
    have hmap_inj : Function.Injective (AddMonoidAlgebra.mapDomainRingHom ℚ inj) := by
      intro x y hxy
      apply AddMonoidAlgebra.coeff_inj.mp
      exact Finsupp.mapDomain_injective hinj (AddMonoidAlgebra.coeff_inj.mpr hxy)
    ext y
    rw [Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [RingHom.mem_ker]
      apply hmap_inj
      rw [map_zero]
      have h1 := congrFun (congrArg DFunLike.coe hfactor) x
      simpa [RingHom.coe_comp] using h1.trans hx
    · intro hy
      refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
      rw [RingHom.mem_ker]
      have h1 := congrFun (congrArg DFunLike.coe hfactor) (E.symm y)
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h1
      rw [← h1, show aug y = 0 from hy, map_zero]
  -- Step 4: Identify `RingHom.ker aug` with localization of `J = ker (eval 1 : R[Fin d] → R)`.
  let J : Ideal (MvPolynomial (Fin d) R) :=
    RingHom.ker (MvPolynomial.eval (fun _ : Fin d => (1 : R)))
  have _ : J.IsPrime := RingHom.ker_isPrime _
  let _ : Algebra (MvPolynomial (Fin d) R) (AddMonoidAlgebra R (Fin d → ℤ)) :=
    (laurentHom R (Fin d)).toAlgebra
  have _ := laurentHom_isLocalization R (Fin d)
  have haug_comp :
      aug.comp (laurentHom R (Fin d)) = MvPolynomial.eval (fun _ : Fin d => (1 : R)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [laurentHom, haug_single]
    · intro i; simp [laurentHom, haug_single]
  let xProdD : MvPolynomial (Fin d) R := ∏ i : Fin d, MvPolynomial.X i
  have hdisjD : Disjoint ((Submonoid.powers xProdD) : Set (MvPolynomial (Fin d) R))
      (J : Set (MvPolynomial (Fin d) R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    simp [J, xProdD] at hmem
  have hmapJ_eq : J.map (laurentHom R (Fin d)) = RingHom.ker aug := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have h1 := congrFun (congrArg DFunLike.coe haug_comp) a
      simpa using h1.trans ha
    · intro y hy
      obtain ⟨⟨a, s, hs⟩, hmul⟩ := IsLocalization.surj (Submonoid.powers xProdD) y
      rcases hs with ⟨k, rfl⟩
      have ha_mem : a ∈ J := by
        change MvPolynomial.eval (fun _ : Fin d => (1 : R)) a = 0
        rw [← haug_comp]
        have h2 := congrArg aug hmul
        rw [map_mul, show aug y = 0 from hy, zero_mul] at h2
        simpa [RingHom.algebraMap_toAlgebra] using h2.symm
      have hunit : IsUnit (laurentHom R (Fin d) (xProdD ^ k)) :=
        IsLocalization.map_units (M := Submonoid.powers xProdD)
          (AddMonoidAlgebra R (Fin d → ℤ)) ⟨_, k, rfl⟩
      obtain ⟨u, hu⟩ := hunit
      have hy_eq : y = ↑u⁻¹ * laurentHom R (Fin d) a := by
        have hmul' : y * ↑u = laurentHom R (Fin d) a := by
          simpa [RingHom.algebraMap_toAlgebra, hu] using hmul
        calc
          y = y * (↑u * ↑u⁻¹) := by simp
          _ = ↑u⁻¹ * (y * ↑u) := by ring
          _ = ↑u⁻¹ * laurentHom R (Fin d) a := by rw [hmul']
      rw [hy_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha_mem)
  have hhtD : (J.map (laurentHom R (Fin d))).height = J.height :=
    IsLocalization.height_map_of_disjoint
      (S := AddMonoidAlgebra R (Fin d → ℤ)) (Submonoid.powers xProdD) J hdisjD
  calc
    P.height = (P.map (laurentHom ℚ V)).height := hht1.symm
    _ = (RingHom.ker φL).height := by rw [hmapP_eq]
    _ = ((RingHom.ker φL).map E.toRingHom).height := (E.height_map _).symm
    _ = (RingHom.ker aug).height := by rw [hE_ker]
    _ = (J.map (laurentHom R (Fin d))).height := by rw [hmapJ_eq]
    _ = J.height := hhtD
    _ = (d : ℕ∞) := height_evalOne_domain R d

end Proofs

end WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted
