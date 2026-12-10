/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Balanced fluxes with the cycle property are symmetric

Let `F : V → V → ℝ` be a nonnegative flux on a finite vertex set whose support is symmetric
(`F i j > 0 → F j i > 0`). Suppose that

* `F` is **balanced**: at every vertex the inflow `∑ j, F j i` equals the outflow `∑ j, F i j`;
* `F` has the **cycle property**: along every cycle `v_0 → ⋯ → v_{m+2} → v_0` of `m + 3 ≥ 3`
  distinct vertices with positive flux, the product of the fluxes equals the product along the
  reversed cycle.

Then `F` is symmetric: `F i j = F j i` for all `i`, `j`
(`MathlibExt.Biology.Dynamics.ComplexDetailedBalance.flux_symm`).

This is the combinatorial core of the theorem that a reversible mass-action system is detailed
balanced if and only if it is complex balanced and its rate constants are formally balanced
(Feinberg 1989; Dickenstein–Pérez Millán 2011, Theorem 1.1): for a complex-balanced point `c`,
the flux `κ_{ij} c^{y_i}` is balanced, and formal balance of `κ` is the cycle property of the
flux, since the monomials cancel around a cycle.

## Proof outline

Suppose `F i j < F j i` for some pair, and call `a → b` *strict* when `F a b < F b a`. If
`a → b` is strict then, at `b`, the term `F a b - F b a < 0` in the balance
`∑ j, (F j b - F b j) = 0` forces some `c` with `F c b > F b c`, i.e. `b → c` strict. Iterating
gives an infinite strict walk in a finite set, so some vertex repeats; the first repetition
closes a cycle of distinct vertices, of length at least `3` because strictness is irreflexive and
asymmetric (`exists_injective_cycle`). Along that cycle every forward flux is positive (its
reverse is) and strictly below its reverse, so the forward product is strictly below the
backward product, contradicting the cycle property.

This route (strict-flux walk instead of a potential on spanning trees) is our own; the source
argument of Dickenstein–Pérez Millán passes through Feinberg's linear-algebraic criterion.

## References

* M. Feinberg, *Necessary and sufficient conditions for detailed balancing in mass action
  systems of arbitrary complexity*, Chem. Eng. Sci. 44 (1989) 1819–1827.
* A. Dickenstein, M. Pérez Millán, *How far is complex balancing from detailed balancing?*,
  Bull. Math. Biol. 73 (2011) 811–828, Theorem 1.1.
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.ComplexDetailedBalance

open Finset

/-- **Cycle extraction.** An infinite walk `f` along an irreflexive asymmetric relation `R` in a
finite set contains a cycle of `m + 3 ≥ 3` distinct vertices: some injective
`v : Fin (m + 3) → V` has `R (v i) (v (i + 1))` for every `i` (indices mod `m + 3`). -/
theorem exists_injective_cycle {V : Type*} [Finite V] (R : V → V → Prop)
    (hirr : ∀ a, ¬ R a a) (hasymm : ∀ a b, R a b → ¬ R b a)
    (f : ℕ → V) (hf : ∀ n, R (f n) (f (n + 1))) :
    ∃ (m : ℕ) (v : Fin (m + 3) → V), Function.Injective v ∧ ∀ i, R (v i) (v (i + 1)) := by
  classical
  have hex : ∃ b, ∃ a < b, f a = f b := by
    obtain ⟨x, y, hxy, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨y, x, h, he⟩
    · exact ⟨x, y, h, he.symm⟩
  obtain ⟨a, hab, heq⟩ := Nat.find_spec hex
  have hinj : ∀ i j, i < Nat.find hex → j < Nat.find hex → f i = f j → i = j := by
    intro i j hi hj he
    rcases lt_trichotomy i j with h | h | h
    · exact absurd ⟨i, h, he⟩ (Nat.find_min hex hj)
    · exact h
    · exact absurd ⟨j, h, he.symm⟩ (Nat.find_min hex hi)
  have h1 : a + 1 ≠ Nat.find hex := by
    intro h
    have := hf a
    rw [h, ← heq] at this
    exact hirr _ this
  have h2 : a + 2 ≠ Nat.find hex := by
    intro h
    have := hf (a + 1)
    rw [show a + 1 + 1 = Nat.find hex by omega, ← heq] at this
    exact hasymm _ _ (hf a) this
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = a + (m + 3) := ⟨Nat.find hex - a - 3, by omega⟩
  refine ⟨m, fun i => f (a + i), ?_, ?_⟩
  · intro i j he
    have := hinj _ _ (by omega) (by omega) he
    exact Fin.ext (by omega)
  · intro i
    by_cases hi : (i : ℕ) = m + 2
    · have hlast : i + 1 = 0 := by
        ext
        rw [Fin.val_add, hi]
        simp
      simp only [hlast, Fin.val_zero, add_zero]
      have := hf (a + i)
      rwa [show a + i + 1 = Nat.find hex by omega, ← heq] at this
    · have hnext : ((i + 1 : Fin (m + 3)) : ℕ) = i + 1 := by
        rw [Fin.val_add]
        simp only [Fin.val_one', Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hnext, ← add_assoc]
      exact hf (a + i)

/-- **Balanced fluxes with the cycle property are symmetric.** Let `F` be a nonnegative flux on
a finite set with symmetric support. If at every vertex the inflow equals the outflow, and along
every cycle of at least three distinct vertices with positive flux the product of the fluxes
equals the product along the reversed cycle, then `F i j = F j i` for all `i`, `j`. -/
theorem flux_symm {V : Type*} [Fintype V] (F : V → V → ℝ) (hF : ∀ i j, 0 ≤ F i j)
    (hsupp : ∀ i j, 0 < F i j → 0 < F j i)
    (hbal : ∀ i, ∑ j, F j i = ∑ j, F i j)
    (hcyc : ∀ (m : ℕ) (v : Fin (m + 3) → V), Function.Injective v →
      (∀ i, 0 < F (v i) (v (i + 1))) → ∏ i, F (v i) (v (i + 1)) = ∏ i, F (v (i + 1)) (v i)) :
    ∀ i j, F i j = F j i := by
  classical
  let R : V → V → Prop := fun a b => F a b < F b a
  have hstep : ∀ a b, R a b → ∃ c, R b c := by
    intro a b hab
    by_contra hno
    push Not at hno
    have hlt : ∑ j, F j b < ∑ j, F b j :=
      Finset.sum_lt_sum (fun j _ => not_lt.mp (hno j)) ⟨a, Finset.mem_univ _, hab⟩
    exact (hbal b).not_lt hlt
  have key : ∀ i j, ¬ R i j := by
    intro i₀ j₀ h₀
    let T := {p : V × V // R p.1 p.2}
    let next : T → T := fun p =>
      ⟨(p.1.2, Classical.choose (hstep _ _ p.2)), Classical.choose_spec (hstep _ _ p.2)⟩
    let g : ℕ → T := fun n => next^[n] ⟨(i₀, j₀), h₀⟩
    have hg : ∀ n, (g (n + 1)).1.1 = (g n).1.2 := by
      intro n
      simp only [g, Function.iterate_succ_apply']
      rfl
    obtain ⟨m, v, hv, hR⟩ := exists_injective_cycle R (fun a => lt_irrefl _)
      (fun a b h h' => lt_asymm h h') (fun n => (g n).1.1)
      (fun n => by rw [hg]; exact (g n).2)
    have hpos : ∀ i, 0 < F (v i) (v (i + 1)) := fun i =>
      hsupp _ _ (lt_of_le_of_lt (hF _ _) (hR i))
    have hlt : ∏ i, F (v i) (v (i + 1)) < ∏ i, F (v (i + 1)) (v i) :=
      Finset.prod_lt_prod_of_nonempty₀ (fun i _ => hpos i) (fun i _ => hR i)
        Finset.univ_nonempty
    exact (hcyc m v hv hpos).not_lt hlt
  intro i j
  exact le_antisymm (not_lt.mp (key j i)) (not_lt.mp (key i j))

end MathlibExt.Biology.Dynamics.ComplexDetailedBalance
