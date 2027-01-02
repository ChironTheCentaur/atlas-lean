/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
public import MathlibExt.Combinatorics.Graph.HoffmanCirculation
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpanderLaplacian
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MathlibExt.Combinatorics.Graph.DiscreteWindingCochain3D

/-!
# Discrete Winding Cochains, Cut-Dominance Recovery, and Non-Planar `L¹` Integrality

Weighted `L¹` synchronization of integer-valued 1-cochains on arbitrary finite directed graphs
`(V, E, tail, head)` (possibly non-planar, with parallel/antiparallel arcs or loops):

- **Discrete calculus & exactness (`d₁ ∘ d₀ = 0`):** `holonomy_d0_eq_zero`, non-Abelian group
  1-cocycle flatness (`exists_group_potential_iff_closedWalk_holonomy_one`), and three-way integer
  exactness (`exists_int_potential_iff_closedWalk_holonomy_zero`,
  `exists_int_potential_iff_circulation_holonomy_zero`).
- **Graph coarea identity:** `weightedL1_eq_sum_superlevel_cuts`.
- **Sharp cut-dominance exact recovery & adversarial lower bound:**
  `exactRecovery_iff_cutDominance`, `adversarial_counterexample_of_not_cutDominant`.
- **Hoffman dual-circulation certificate:** `exists_cutMargin_of_isCutDominant`,
  `exists_strict_dual_circulation_of_cutMargin`, `dual_circulation_certificate`.
- **Zero-rounding-gap `ℝ → ℤ` LP integrality on arbitrary non-planar graphs:**
  `exists_int_minimizer_le_real`.
- **Margin stability & exact outlier support recovery:** `l1_grad_stability_of_cutMargin`,
  `outlier_support_eq_nonzero_residual`.
- **Min-cut & spectral-expander corruption thresholds:** `isCutDominant_of_sum_lt_half_minCut`,
  `isCutDominant_of_spectralExpander`, `exactRecovery_of_spectralExpander` (`Δ_B < d (1 - λ) / 4`).
- **Oriented `D_∞ = ℤ ⋊ ℤ₂` two-stage sheet-flip synchronization:**
  `ori_exactRecovery_of_cutDominant`, `dihedral_winding_two_stage_exact_recovery`.

## References

- M. Costantini, *A novel phase unwrapping method based on network programming*, IEEE Trans.
  Geosci. Remote Sens. 36 (1998), 813–821.
- A. Schrijver, *A Course in Combinatorial Optimization* (2017), §4.5 (Hoffman circulations).
- P. Hand, C. Lee, and V. Voroninski, *ShapeFit*, Comm. Pure Appl. Math. 71 (2018), 3–50.
- G. Lerman and Y. Shi, *Robust group synchronization*, Found. Comput. Math. 22 (2022), 1665–1741.
-/

open Matrix
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
open MathlibExt.Combinatorics.SpectralExpander

/-! ### 1. Core Definitions -/

/-- Discrete coboundary (gradient) of a real vertex potential along each directed arc. -/
def d0 {V E : Type*} (tail head : E → V) (w : V → ℝ) (e : E) : ℝ :=
  w (head e) - w (tail e)

/-- Integer discrete coboundary of an integer vertex potential along each directed arc. -/
def d0Int {V E : Type*} (tail head : E → V) (w : V → ℤ) (e : E) : ℤ :=
  w (head e) - w (tail e)

/-- Discrete 1-cycle holonomy pairing a flow/cycle `γ` with a 1-cochain `ω`. -/
def holonomy {E : Type*} [Fintype E] (γ ω : E → ℝ) : ℝ :=
  ∑ e, γ e * ω e

/-- Weighted `L¹` synchronization objective `∑ e, c e * |d0 tail head w e - ω e|`. -/
def syncObj {V E : Type*} [Fintype E] (tail head : E → V) (c ω : E → ℝ) (w : V → ℝ) : ℝ :=
  ∑ e, c e * |d0 tail head w e - ω e|

/-- Undirected weighted cut of an arc subset `F` across a vertex subset `S`. -/
def wCut {V E : Type*} [DecidableEq V] (tail head : E → V) (c : E → ℝ)
    (F : Finset E) (S : Finset V) : ℝ :=
  ∑ e ∈ F, if (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S) then c e else 0

/-- Strict cut dominance of a corrupted arc set `B`: on every proper nonempty vertex subset `S`,
the corrupted cut weight is strictly less than the clean cut weight. -/
def IsCutDominant {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (c : E → ℝ) (B : Finset E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    wCut tail head c B S < wCut tail head c Bᶜ S

/-- Quantitative cut-margin condition with parameter `γ`: every cut satisfies
`wCut tail head c B S ≤ (1 - γ) * wCut tail head c Bᶜ S`. -/
def HasCutMargin {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (c : E → ℝ) (B : Finset E) (γ : ℝ) : Prop :=
  ∀ S : Finset V, wCut tail head c B S ≤ (1 - γ) * wCut tail head c Bᶜ S

private abbrev crosses {V E : Type*} (tail head : E → V) (S : Finset V) (e : E) : Prop :=
  (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S)

private lemma wCut_nonneg {V E : Type*} [DecidableEq V] (tail head : E → V) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (F : Finset E) (S : Finset V) : 0 ≤ wCut tail head c F S :=
  Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact hc e
    · exact le_rfl

private lemma wCut_empty_set {V E : Type*} [DecidableEq V] (tail head : E → V) (c : E → ℝ)
    (F : Finset E) : wCut tail head c F ∅ = 0 := by simp [wCut]

private lemma wCut_univ_set {V E : Type*} [Fintype V] [DecidableEq V] (tail head : E → V)
    (c : E → ℝ) (F : Finset E) : wCut tail head c F Finset.univ = 0 := by simp [wCut]

private lemma wCut_add_compl {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (c : E → ℝ) (B : Finset E) (S : Finset V) :
    wCut tail head c B S + wCut tail head c Bᶜ S = wCut tail head c Finset.univ S :=
  Finset.sum_add_sum_compl B _

/-! ### 2. Discrete Exactness & Cycle Holonomy (`d₁ ∘ d₀ = 0`) -/

/-- **Discrete `d₁ ∘ d₀ = 0`.** Every zero-divergence circulation `γ` has zero holonomy against
any exact 1-cochain `d0 tail head w`. -/
theorem holonomy_d0_eq_zero {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (γ : E → ℝ) (w : V → ℝ)
    (hγ : (incidenceMatrix tail head).mulVec γ = 0) :
    holonomy γ (d0 tail head w) = 0 := by
  have hdot : holonomy γ (d0 tail head w) = γ ⬝ᵥ ((incidenceMatrix tail head)ᵀ *ᵥ w) := by
    simp only [holonomy, dotProduct, d0, incidenceMatrix_transpose_mulVec_apply]
  rw [hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hγ, zero_dotProduct]

/-- An undirected walk in the arc network `(tail, head)` preserving arc identity across parallel
and antiparallel arcs. -/
inductive SignedWalk.{u, v} {V : Type u} {E : Type v} (tail head : E → V) :
    V → V → Type (max u v)
  | nil (x : V) : SignedWalk tail head x x
  | fwd {x : V} (e : E) (p : SignedWalk tail head (head e) x) : SignedWalk tail head (tail e) x
  | bwd {x : V} (e : E) (p : SignedWalk tail head (tail e) x) : SignedWalk tail head (head e) x

namespace SignedWalk

/-- Concatenation of two signed walks. -/
def append {V E : Type*} {tail head : E → V} {u v w : V} :
    SignedWalk tail head u v → SignedWalk tail head v w → SignedWalk tail head u w
  | .nil _, q => q
  | .fwd e p, q => .fwd e (append p q)
  | .bwd e p, q => .bwd e (append p q)

/-- Reversal of a signed walk, flipping each forward step to backward and vice versa. -/
def reverse {V E : Type*} {tail head : E → V} {u v : V} :
    SignedWalk tail head u v → SignedWalk tail head v u
  | .nil x => .nil x
  | .fwd e p => append (reverse p) (.bwd e (.nil (tail e)))
  | .bwd e p => append (reverse p) (.fwd e (.nil (head e)))

/-- Group-valued holonomy (ordered product along a walk) of a `G`-valued 1-cochain. -/
def evalGroup {V E G : Type*} [Group G] {tail head : E → V} (g : E → G) :
    ∀ {u v : V}, SignedWalk tail head u v → G
  | _, _, .nil _ => 1
  | _, _, .fwd e p => g e * evalGroup g p
  | _, _, .bwd e p => (g e)⁻¹ * evalGroup g p

/-- Signed integer holonomy of an integer 1-cochain along an undirected walk. -/
def evalInt {V E : Type*} {tail head : E → V} (ω : E → ℤ) :
    ∀ {u v : V}, SignedWalk tail head u v → ℤ
  | _, _, .nil _ => 0
  | _, _, .fwd e p => ω e + evalInt ω p
  | _, _, .bwd e p => -ω e + evalInt ω p

/-- Signed arc-traversal multiplicity of a walk (`+1` forward, `-1` backward). -/
def signedCount {V E : Type*} [DecidableEq E] {tail head : E → V} :
    ∀ {u v : V}, SignedWalk tail head u v → E → ℤ
  | _, _, .nil _, _ => 0
  | _, _, .fwd e p, e' => (if e' = e then 1 else 0) + signedCount p e'
  | _, _, .bwd e p, e' => -(if e' = e then 1 else 0) + signedCount p e'

/-- Group holonomy is multiplicative under walk concatenation. -/
lemma evalGroup_append {V E G : Type*} [Group G] {tail head : E → V} (g : E → G) :
    ∀ {u v w : V} (p : SignedWalk tail head u v) (q : SignedWalk tail head v w),
      (p.append q).evalGroup g = p.evalGroup g * q.evalGroup g
  | _, _, _, .nil _, _ => (one_mul _).symm
  | _, _, _, .fwd e p, q => by simp only [append, evalGroup, evalGroup_append g p q, mul_assoc]
  | _, _, _, .bwd e p, q => by simp only [append, evalGroup, evalGroup_append g p q, mul_assoc]

/-- Reversing a walk inverts its group-valued holonomy. -/
lemma evalGroup_reverse {V E G : Type*} [Group G] {tail head : E → V} (g : E → G) :
    ∀ {u v : V} (p : SignedWalk tail head u v), p.reverse.evalGroup g = (p.evalGroup g)⁻¹
  | _, _, .nil _ => inv_one.symm
  | _, _, .fwd e p => by
      simp only [reverse, evalGroup_append, evalGroup, evalGroup_reverse g p,
        mul_one, _root_.mul_inv_rev]
  | _, _, .bwd e p => by
      simp only [reverse, evalGroup_append, evalGroup, evalGroup_reverse g p,
        mul_one, _root_.mul_inv_rev,
        inv_inv]

private def castTarget {V E : Type*} {tail head : E → V} {u v₁ v₂ : V} (h : v₁ = v₂)
    (p : SignedWalk tail head u v₁) : SignedWalk tail head u v₂ := h ▸ p

private lemma evalGroup_castTarget {V E G : Type*} [Group G] {tail head : E → V}
    (g : E → G) {u v₁ v₂ : V} (h : v₁ = v₂) (p : SignedWalk tail head u v₁) :
    (p.castTarget h).evalGroup g = p.evalGroup g := by subst h; rfl

private lemma evalGroup_exact {V E G : Type*} [Group G] {tail head : E → V}
    (g : E → G) (x : V → G) (hx : ∀ e, g e = (x (tail e))⁻¹ * x (head e)) :
    ∀ {u v : V} (p : SignedWalk tail head u v), p.evalGroup g = (x u)⁻¹ * x v
  | _, _, .nil x0 => (inv_mul_cancel (x x0)).symm
  | _, _, .fwd e p => by
      rw [evalGroup, hx e, evalGroup_exact g x hx p, mul_assoc, mul_inv_cancel_left]
  | _, _, .bwd e p => by
      rw [evalGroup, hx e, evalGroup_exact g x hx p, _root_.mul_inv_rev, inv_inv, mul_assoc,
        mul_inv_cancel_left]

private lemma evalGroup_ofAdd {V E : Type*} {tail head : E → V} (ω : E → ℤ) :
    ∀ {u v : V} (p : SignedWalk tail head u v),
      p.evalGroup (fun e => Multiplicative.ofAdd (ω e)) = Multiplicative.ofAdd (p.evalInt ω)
  | _, _, .nil _ => ofAdd_zero.symm
  | _, _, .fwd e p => by
      simp only [evalGroup, evalInt, evalGroup_ofAdd ω p, ofAdd_add]
  | _, _, .bwd e p => by
      simp only [evalGroup, evalInt, evalGroup_ofAdd ω p, ofAdd_add,
        ofAdd_neg]

/-- Walk holonomy agrees with the algebraic cycle pairing of `signedCount`. -/
theorem evalInt_eq_holonomy_signedCount {V E : Type*} [Fintype E] [DecidableEq E]
    {tail head : E → V} (ω : E → ℤ) :
    ∀ {u v : V} (p : SignedWalk tail head u v),
      (p.evalInt ω : ℝ) = holonomy (fun e => (p.signedCount e : ℝ)) (fun e => (ω e : ℝ))
  | _, _, .nil _ => by simp [evalInt, signedCount, holonomy]
  | _, _, .fwd e p => by
      have ih := evalInt_eq_holonomy_signedCount ω p
      simp only [evalInt, signedCount, holonomy, Int.cast_add] at ih ⊢
      have ht : ∀ e' : E, (((if e' = e then (1 : ℤ) else 0) : ℤ) : ℝ) * (ω e' : ℝ) =
          if e' = e then (ω e' : ℝ) else 0 := fun e' => by split_ifs <;> simp
      simp only [add_mul, Finset.sum_add_distrib, ht, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, ih]
  | _, _, .bwd e p => by
      have ih := evalInt_eq_holonomy_signedCount ω p
      simp only [evalInt, signedCount, holonomy, Int.cast_add, Int.cast_neg] at ih ⊢
      have ht : ∀ e' : E, (-(((if e' = e then (1 : ℤ) else 0) : ℤ) : ℝ)) * (ω e' : ℝ) =
          if e' = e then -(ω e' : ℝ) else 0 := fun e' => by split_ifs <;> simp
      simp only [add_mul, Finset.sum_add_distrib, ht, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, ih]

private lemma incidenceMatrix_mulVec_single {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (e : E) (x : V) :
    (incidenceMatrix tail head).mulVec (fun e' => if e' = e then (1 : ℝ) else 0) x =
      (if head e = x then (1 : ℝ) else 0) - (if tail e = x then 1 else 0) := by
  simp [Matrix.mulVec, dotProduct, mul_ite, incidenceMatrix]

/-- **Walk boundary identity.** The net inflow of `p.signedCount` is `+1` at `v`, `-1` at `u`,
and `0` elsewhere. -/
theorem incidenceMatrix_mulVec_signedCount {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {tail head : E → V} :
    ∀ {u v : V} (p : SignedWalk tail head u v) (x : V),
      (incidenceMatrix tail head).mulVec (fun e => (p.signedCount e : ℝ)) x =
        (if v = x then (1 : ℝ) else 0) - (if u = x then 1 else 0)
  | _, _, .nil _, _ => by simp [signedCount, Matrix.mulVec, dotProduct]
  | _, _, .fwd e p, x => by
      have ih := incidenceMatrix_mulVec_signedCount p x
      have hf : (fun e' : E => ((SignedWalk.fwd e p).signedCount e' : ℝ)) =
          (fun e' => if e' = e then (1 : ℝ) else 0) + (fun e' => (p.signedCount e' : ℝ)) := by
        funext e'; simp only [signedCount, Int.cast_add, Pi.add_apply]; split_ifs <;> simp
      rw [hf, Matrix.mulVec_add, Pi.add_apply, incidenceMatrix_mulVec_single, ih]; ring
  | _, _, .bwd e p, x => by
      have ih := incidenceMatrix_mulVec_signedCount p x
      have hf : (fun e' : E => ((SignedWalk.bwd e p).signedCount e' : ℝ)) =
          -(fun e' => if e' = e then (1 : ℝ) else 0) + (fun e' => (p.signedCount e' : ℝ)) := by
        funext e'; simp only [signedCount, Int.cast_add, Int.cast_neg, Pi.add_apply, Pi.neg_apply]
        split_ifs <;> simp
      rw [hf, Matrix.mulVec_add, Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply,
        incidenceMatrix_mulVec_single, ih]; ring

/-- Every closed undirected walk defines a zero-divergence integer circulation. -/
theorem incidenceMatrix_mulVec_signedCount_closed {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {tail head : E → V} {v : V} (p : SignedWalk tail head v v) :
    (incidenceMatrix tail head).mulVec (fun e => (p.signedCount e : ℝ)) = 0 := by
  funext x; rw [incidenceMatrix_mulVec_signedCount p x, sub_self, Pi.zero_apply]

end SignedWalk

/-- **Non-Abelian group 1-cocycle flatness.** On any arc network `(V, E, tail, head)` and any
group `G`, a `G`-valued 1-cochain `g` is exact (`g e = (x (tail e))⁻¹ * x (head e)`) iff every
closed undirected walk has trivial holonomy `1`. -/
theorem exists_group_potential_iff_closedWalk_holonomy_one {V E G : Type*} [Group G]
    (tail head : E → V) (g : E → G) :
    (∃ x : V → G, ∀ e, g e = (x (tail e))⁻¹ * x (head e)) ↔
      ∀ (v : V) (p : SignedWalk tail head v v), p.evalGroup g = 1 := by
  constructor
  · rintro ⟨x, hx⟩ v p; rw [SignedWalk.evalGroup_exact g x hx p, inv_mul_cancel]
  · intro hclosed
    let R : V → V → Prop := fun u v => Nonempty (SignedWalk tail head u v)
    let s : Setoid V := ⟨R, ⟨fun v => ⟨.nil v⟩, fun ⟨p⟩ => ⟨p.reverse⟩,
      fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩⟩⟩
    let rep : V → V := fun v => Quotient.out (Quotient.mk s v)
    let walkTo : ∀ v : V, SignedWalk tail head (rep v) v :=
      fun v => Classical.choice (Quotient.exact (Quotient.out_eq (Quotient.mk s v)))
    refine ⟨fun v => (walkTo v).evalGroup g, fun e => ?_⟩
    have hq : Quotient.mk s (tail e) = Quotient.mk s (head e) :=
      Quotient.sound ⟨.fwd e (.nil (head e))⟩
    have hreq : rep (head e) = rep (tail e) := congrArg Quotient.out hq.symm
    let loop : SignedWalk tail head (rep (tail e)) (rep (tail e)) :=
      (walkTo (tail e)).append (.fwd e ((walkTo (head e)).reverse.castTarget hreq))
    have hloop : loop.evalGroup g = 1 := hclosed (rep (tail e)) loop
    simp only [loop, SignedWalk.evalGroup_append, SignedWalk.evalGroup,
      SignedWalk.evalGroup_castTarget, SignedWalk.evalGroup_reverse] at hloop
    set a := (walkTo (tail e)).evalGroup g
    set b := (walkTo (head e)).evalGroup g
    calc g e = a⁻¹ * (a * (g e * b⁻¹)) * b := by rw [inv_mul_cancel_left, inv_mul_cancel_right]
      _ = a⁻¹ * 1 * b := by rw [hloop]
      _ = a⁻¹ * b := by rw [mul_one]

/-- **Integer 1-cochain exactness via closed walks.** An integer 1-cochain `ω : E → ℤ` is the
coboundary of an integer vertex potential iff every closed undirected walk has zero holonomy. -/
theorem exists_int_potential_iff_closedWalk_holonomy_zero {V E : Type*}
    (tail head : E → V) (ω : E → ℤ) :
    (∃ w : V → ℤ, ∀ e, d0Int tail head w e = ω e) ↔
      ∀ (v : V) (p : SignedWalk tail head v v), p.evalInt ω = 0 := by
  have hgrp := exists_group_potential_iff_closedWalk_holonomy_one tail head
    (fun e => Multiplicative.ofAdd (ω e))
  constructor
  · rintro ⟨w, hw⟩ v p
    have h1 : p.evalGroup (fun e => Multiplicative.ofAdd (ω e)) = 1 := by
      refine hgrp.mp ⟨fun u => Multiplicative.ofAdd (w u), fun e => ?_⟩ v p
      rw [← ofAdd_neg, ← ofAdd_add]
      congr 1; have hwe := hw e; simp only [d0Int] at hwe; omega
    rw [SignedWalk.evalGroup_ofAdd] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_ofAdd, toAdd_one] at h2
    exact h2
  · intro hzero
    obtain ⟨x, hx⟩ := hgrp.mpr fun v p => by
      rw [SignedWalk.evalGroup_ofAdd, hzero v p, ofAdd_zero]
    refine ⟨fun v => (x v).toAdd, fun e => ?_⟩
    have h2 := congrArg Multiplicative.toAdd (hx e)
    simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv] at h2
    simp only [d0Int]; omega

/-- **Integer 1-cochain exactness via integer circulations.** On a finite arc network, `ω : E → ℤ`
is exact iff its holonomy vanishes on every integer circulation `γ` (`B *ᵥ γ = 0`). -/
theorem exists_int_potential_iff_circulation_holonomy_zero {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] (tail head : E → V) (ω : E → ℤ) :
    (∃ w : V → ℤ, ∀ e, d0Int tail head w e = ω e) ↔
      ∀ γ : E → ℤ, (incidenceMatrix tail head).mulVec (fun e => (γ e : ℝ)) = 0 →
        holonomy (fun e => (γ e : ℝ)) (fun e => (ω e : ℝ)) = 0 := by
  constructor
  · rintro ⟨w, hw⟩ γ hγ
    have hcast : (fun e => (ω e : ℝ)) = d0 tail head (fun v => (w v : ℝ)) := by
      funext e; rw [← hw e]; simp [d0, d0Int]
    rw [hcast]
    exact holonomy_d0_eq_zero tail head (fun e => (γ e : ℝ)) (fun v => (w v : ℝ)) hγ
  · intro hcirc
    rw [exists_int_potential_iff_closedWalk_holonomy_zero]
    intro v p
    have h0 : ((p.evalInt ω : ℤ) : ℝ) = 0 := by
      rw [SignedWalk.evalInt_eq_holonomy_signedCount]
      exact hcirc p.signedCount (SignedWalk.incidenceMatrix_mulVec_signedCount_closed p)
    exact Int.cast_eq_zero.mp h0

/-! ### 3. Graph Coarea Identity -/

/-- Finite set of distinct real values attained by a vertex potential `h`. -/
noncomputable def levelFinset {V : Type*} [Fintype V] (h : V → ℝ) : Finset ℝ :=
  Finset.univ.image h

/-- The `k`-th smallest distinct value of `h` (or `0` when `k ≥ (levelFinset h).card`). -/
noncomputable def sortedLevel {V : Type*} [Fintype V] (h : V → ℝ) (k : ℕ) : ℝ :=
  if hk : k < (levelFinset h).card then (levelFinset h).orderEmbOfFin rfl ⟨k, hk⟩ else 0

/-- Strict superlevel set `{v : V | τ < h v}` of a vertex potential `h`. -/
noncomputable def superlevelSet {V : Type*} [Fintype V] (h : V → ℝ) (τ : ℝ) : Finset V :=
  Finset.univ.filter fun v => τ < h v

private lemma sum_range_gap_indicator (g : ℕ → ℝ) (N : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    ∑ k ∈ Finset.range N, (if a ≤ k ∧ k < b then g (k + 1) - g k else 0) = g b - g a := by
  induction N generalizing b with
  | zero =>
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero hb
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (hab.trans hb)
      subst ha0 hb0; simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rcases lt_or_eq_of_le hb with hlt | rfl
      · rw [ih hab (Nat.le_of_lt_succ hlt), ite_eq_right (by omega), add_zero]
      · rcases eq_or_lt_of_le hab with rfl | halt
        · rw [ite_eq_right (by omega), add_zero,
            Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), sub_self]
        · have han : a ≤ n := Nat.le_of_lt_succ halt
          have hprev : ∑ k ∈ Finset.range n,
              (if a ≤ k ∧ k < n + 1 then g (k + 1) - g k else 0) =
              ∑ k ∈ Finset.range n, (if a ≤ k ∧ k < n then g (k + 1) - g k else 0) :=
            Finset.sum_congr rfl fun k hk => by
              have hkn : k < n := Finset.mem_range.mp hk
              simp only [hkn, Nat.lt_succ_of_lt hkn, and_true]
          rw [hprev, ih han le_rfl,
            ite_eq_left (⟨han, Nat.lt_succ_self n⟩ : a ≤ n ∧ n < n + 1)]; ring

private lemma sortedLevel_lt_succ {V : Type*} [Fintype V] (h : V → ℝ) {k : ℕ}
    (hk : k < (levelFinset h).card - 1) : sortedLevel h k < sortedLevel h (k + 1) := by
  simp only [sortedLevel, dite_eq_left (by omega : k < (levelFinset h).card),
    dite_eq_left (by omega : k + 1 < (levelFinset h).card)]
  exact ((levelFinset h).orderEmbOfFin rfl).lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self k))

private lemma superlevelSet_sortedLevel_proper {V : Type*} [Fintype V] (h : V → ℝ) {k : ℕ}
    (hk : k < (levelFinset h).card - 1) :
    (superlevelSet h (sortedLevel h k)).Nonempty ∧
      superlevelSet h (sortedLevel h k) ≠ Finset.univ := by
  have hk0 : k < (levelFinset h).card := by omega
  have hk1 : k + 1 < (levelFinset h).card := by omega
  have hm0 : sortedLevel h k ∈ levelFinset h := by
    rw [sortedLevel, dite_eq_left hk0]; exact Finset.orderEmbOfFin_mem (levelFinset h) rfl ⟨k, hk0⟩
  have hm1 : sortedLevel h (k + 1) ∈ levelFinset h := by
    rw [sortedLevel, dite_eq_left hk1]
    exact Finset.orderEmbOfFin_mem (levelFinset h) rfl ⟨k + 1, hk1⟩
  obtain ⟨v0, -, hv0⟩ := Finset.mem_image.mp hm0
  obtain ⟨v1, -, hv1⟩ := Finset.mem_image.mp hm1
  refine ⟨⟨v1, ?_⟩, fun huniv => ?_⟩
  · simp only [superlevelSet, Finset.mem_filter, Finset.mem_univ, true_and, hv1]
    exact sortedLevel_lt_succ h hk
  · have hmem : v0 ∈ superlevelSet h (sortedLevel h k) := huniv.symm ▸ Finset.mem_univ v0
    simp only [superlevelSet, Finset.mem_filter, Finset.mem_univ, true_and, hv0] at hmem
    exact lt_irrefl _ hmem

private lemma one_lt_card_levelFinset_of_ne {V : Type*} [Fintype V] (h : V → ℝ)
    {u v : V} (huv : h u ≠ h v) : 1 < (levelFinset h).card := by
  have hsub : ({h u, h v} : Finset ℝ) ⊆ levelFinset h := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem h (Finset.mem_univ u)
    · exact Finset.mem_image_of_mem h (Finset.mem_univ v)
  have h2 : 2 ≤ (levelFinset h).card :=
    (Finset.card_pair huv).symm.trans_le (Finset.card_le_card hsub)
  omega

private lemma abs_d0_eq_sum_superlevel_cuts {V E : Type*} [Fintype V] [DecidableEq V]
    (tail head : E → V) (h : V → ℝ) (e : E) :
    |d0 tail head h e| =
      ∑ k ∈ Finset.range ((levelFinset h).card - 1),
        if crosses tail head (superlevelSet h (sortedLevel h k)) e
        then sortedLevel h (k + 1) - sortedLevel h k else 0 := by
  set s := levelFinset h; set m := s.card; set t : Fin m ↪o ℝ := s.orderEmbOfFin rfl
  have htu : h (tail e) ∈ Set.range t := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem h (Finset.mem_univ _))
  have hhv : h (head e) ∈ Set.range t := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem h (Finset.mem_univ _))
  obtain ⟨i, hi⟩ := htu; obtain ⟨j, hj⟩ := hhv
  have hgi : sortedLevel h i.1 = h (tail e) := by rw [sortedLevel, dite_eq_left i.2]; exact hi
  have hgj : sortedLevel h j.1 = h (head e) := by rw [sortedLevel, dite_eq_left j.2]; exact hj
  have hcond : ∀ k ∈ Finset.range (m - 1),
      crosses tail head (superlevelSet h (sortedLevel h k)) e ↔
        ((k < i.1 ∧ ¬ k < j.1) ∨ (¬ k < i.1 ∧ k < j.1)) := by
    intro k hk
    have hkm : k < m := by have := Finset.mem_range.mp hk; omega
    have htk : sortedLevel h k = t ⟨k, hkm⟩ := by rw [sortedLevel, dite_eq_left hkm]
    have hmt : tail e ∈ superlevelSet h (sortedLevel h k) ↔ k < i.1 := by
      simp only [superlevelSet, Finset.mem_filter, Finset.mem_univ, true_and, htk, ← hi,
        t.lt_iff_lt, Fin.lt_def]
    have hmh : head e ∈ superlevelSet h (sortedLevel h k) ↔ k < j.1 := by
      simp only [superlevelSet, Finset.mem_filter, Finset.mem_univ, true_and, htk, ← hj,
        t.lt_iff_lt, Fin.lt_def]
    simp only [crosses, hmt, hmh]
  rcases le_total i.1 j.1 with hij | hji
  · have hle : h (tail e) ≤ h (head e) := by
      rw [← hi, ← hj]; exact t.le_iff_le.mpr (Fin.le_def.mpr hij)
    rw [d0, abs_of_nonneg (sub_nonneg.mpr hle), ← hgi, ← hgj,
      ← sum_range_gap_indicator (sortedLevel h) (m - 1) hij (Nat.le_sub_one_of_lt j.2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hcond k hk]
    have hiff : ((k < i.1 ∧ ¬ k < j.1) ∨ (¬ k < i.1 ∧ k < j.1)) ↔ (i.1 ≤ k ∧ k < j.1) :=
      ⟨fun h => by omega, fun h => by omega⟩
    simp only [hiff]
  · have hle : h (head e) ≤ h (tail e) := by
      rw [← hi, ← hj]; exact t.le_iff_le.mpr (Fin.le_def.mpr hji)
    rw [d0, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ← hgi, ← hgj,
      ← sum_range_gap_indicator (sortedLevel h) (m - 1) hji (Nat.le_sub_one_of_lt i.2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hcond k hk]
    have hiff : ((k < i.1 ∧ ¬ k < j.1) ∨ (¬ k < i.1 ∧ k < j.1)) ↔ (j.1 ≤ k ∧ k < i.1) :=
      ⟨fun h => by omega, fun h => by omega⟩
    simp only [hiff]

/-- **Graph coarea identity.** For any real vertex potential `h : V → ℝ` and arc subset
`F : Finset E`, `∑ e ∈ F, c e * |d0 h e|` equals the sum of adjacent level gaps times the
weighted cuts of the strict superlevel sets of `h`. -/
theorem weightedL1_eq_sum_superlevel_cuts {V E : Type*} [Fintype V] [DecidableEq V]
    (tail head : E → V) (c : E → ℝ) (F : Finset E) (h : V → ℝ) :
    ∑ e ∈ F, c e * |d0 tail head h e| =
      ∑ k ∈ Finset.range ((levelFinset h).card - 1),
        (sortedLevel h (k + 1) - sortedLevel h k) *
          wCut tail head c F (superlevelSet h (sortedLevel h k)) := by
  calc ∑ e ∈ F, c e * |d0 tail head h e|
      = ∑ e ∈ F, ∑ k ∈ Finset.range ((levelFinset h).card - 1),
          (sortedLevel h (k + 1) - sortedLevel h k) *
            (if crosses tail head (superlevelSet h (sortedLevel h k)) e then c e else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [abs_d0_eq_sum_superlevel_cuts tail head h e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    _ = ∑ k ∈ Finset.range ((levelFinset h).card - 1),
          (sortedLevel h (k + 1) - sortedLevel h k) *
            wCut tail head c F (superlevelSet h (sortedLevel h k)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [wCut, Finset.mul_sum]

/-! ### 4. Sharp Cut-Dominance Exact Recovery & Matching Adversarial Lower Bound -/

private lemma syncObj_sub_ge_clean_sub_corrupt {V E : Type*} [Fintype E] [DecidableEq E]
    (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (B : Finset E)
    (wStar w : V → ℝ) (η ζ : E → ℝ) (hη : ∀ e ∉ B, η e = 0) :
    (∑ e ∈ Bᶜ, c e * |d0 tail head (fun v => w v - wStar v) e|) -
      2 * (∑ e ∈ Bᶜ, c e * |ζ e|) -
      (∑ e ∈ B, c e * |d0 tail head (fun v => w v - wStar v) e|) ≤
    syncObj tail head c (fun e => d0 tail head wStar e + η e + ζ e) w -
      syncObj tail head c (fun e => d0 tail head wStar e + η e + ζ e) wStar := by
  set h : V → ℝ := fun v => w v - wStar v
  set ω : E → ℝ := fun e => d0 tail head wStar e + η e + ζ e
  simp only [syncObj]
  rw [← Finset.sum_add_sum_compl B (fun e => c e * |d0 tail head w e - ω e|),
      ← Finset.sum_add_sum_compl B (fun e => c e * |d0 tail head wStar e - ω e|)]
  have hB : -(∑ e ∈ B, c e * |d0 tail head h e|) ≤
      (∑ e ∈ B, c e * |d0 tail head w e - ω e|) -
      (∑ e ∈ B, c e * |d0 tail head wStar e - ω e|) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 : d0 tail head w e - ω e = d0 tail head h e - (η e + ζ e) := by
      simp only [ω, d0, h]; ring
    have h2 : d0 tail head wStar e - ω e = -(η e + ζ e) := by simp only [ω]; ring
    rw [h1, h2]
    have htri : |-(η e + ζ e)| ≤ |d0 tail head h e - (η e + ζ e)| + |d0 tail head h e| := by
      have ha := abs_add_le (d0 tail head h e - (η e + ζ e)) (-d0 tail head h e)
      have hb : d0 tail head h e - (η e + ζ e) + -d0 tail head h e = -(η e + ζ e) := by ring
      rw [abs_neg (d0 tail head h e), hb] at ha; exact ha
    have hmul := mul_le_mul_of_nonneg_left htri (hc e)
    rw [mul_add] at hmul; linarith
  have hBc : (∑ e ∈ Bᶜ, c e * |d0 tail head h e|) - 2 * (∑ e ∈ Bᶜ, c e * |ζ e|) ≤
      (∑ e ∈ Bᶜ, c e * |d0 tail head w e - ω e|) -
      (∑ e ∈ Bᶜ, c e * |d0 tail head wStar e - ω e|) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have h0 : η e = 0 := hη e (Finset.mem_compl.mp he)
    have h1 : d0 tail head w e - ω e = d0 tail head h e - ζ e := by
      simp only [ω, d0, h, h0, add_zero]; ring
    have h2 : d0 tail head wStar e - ω e = -ζ e := by simp only [ω, h0, add_zero]; ring
    rw [h1, h2, abs_neg]
    have htri : |d0 tail head h e| ≤ |d0 tail head h e - ζ e| + |ζ e| := by
      have ha := abs_add_le (d0 tail head h e - ζ e) (ζ e); rwa [sub_add_cancel] at ha
    have hmul := mul_le_mul_of_nonneg_left htri (hc e)
    rw [mul_add] at hmul; linarith
  linarith

/-- **Matching adversarial lower bound.** Whenever a proper nonempty vertex subset `S` violates
strict cut dominance (`wCut c Bᶜ S ≤ wCut c B S`), there exists an integer corruption `η`
supported on `B` and a nonconstant binary potential `w = 1_S` whose `L¹` objective is at most
that of the ground truth `w* = 0`. -/
theorem adversarial_counterexample_of_not_cutDominant {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (B : Finset E)
    {S : Finset V} (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ)
    (hviol : wCut tail head c Bᶜ S ≤ wCut tail head c B S) :
    ∃ (η : E → ℤ) (w : V → ℝ),
      (∀ e ∉ B, η e = 0) ∧
      syncObj tail head c (fun e => (η e : ℝ)) w ≤
        syncObj tail head c (fun e => (η e : ℝ)) 0 ∧
      ∃ u v : V, w u ≠ w v := by
  let η : E → ℤ := fun e =>
    if e ∈ B then (if head e ∈ S then 1 else 0) - (if tail e ∈ S then 1 else 0) else 0
  let w : V → ℝ := fun v => if v ∈ S then 1 else 0
  refine ⟨η, w, fun e he => ite_eq_right he, ?_, ?_⟩
  · have hobj_w : syncObj tail head c (fun e => (η e : ℝ)) w = wCut tail head c Bᶜ S := by
      rw [syncObj, ← Finset.sum_add_sum_compl B]
      have hB : ∑ e ∈ B, c e * |d0 tail head w e - (η e : ℝ)| = 0 :=
        Finset.sum_eq_zero fun e he => by
          have hd : d0 tail head w e - (η e : ℝ) = 0 := by
            simp only [d0, w, η, ite_eq_left he, Int.cast_sub]
            by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh]
          rw [hd, abs_zero, mul_zero]
      have hBc : ∑ e ∈ Bᶜ, c e * |d0 tail head w e - (η e : ℝ)| = wCut tail head c Bᶜ S := by
        rw [wCut]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [d0, w, η, ite_eq_right (Finset.mem_compl.mp he), Int.cast_zero, sub_zero]
        by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh]
      rw [hB, zero_add, hBc]
    have hobj_0 : syncObj tail head c (fun e => (η e : ℝ)) 0 = wCut tail head c B S := by
      rw [syncObj, ← Finset.sum_add_sum_compl B]
      have hB : ∑ e ∈ B, c e * |d0 tail head 0 e - (η e : ℝ)| = wCut tail head c B S := by
        rw [wCut]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [d0, Pi.zero_apply, sub_self, zero_sub, abs_neg, η, ite_eq_left he, Int.cast_sub]
        by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh]
      have hBc : ∑ e ∈ Bᶜ, c e * |d0 tail head 0 e - (η e : ℝ)| = 0 :=
        Finset.sum_eq_zero fun e he => by simp [d0, η, Finset.mem_compl.mp he]
      rw [hB, hBc, add_zero]
    rw [hobj_w, hobj_0]; exact hviol
  · obtain ⟨u, hu⟩ := hSne
    have hex : ∃ v : V, v ∉ S := by
      by_contra hall
      exact hSnu (Finset.eq_univ_iff_forall.mpr fun v => by_contra fun hv => hall ⟨v, hv⟩)
    obtain ⟨v, hv⟩ := hex
    exact ⟨u, v, by simp [w, hu, hv]⟩

/-- **Sharp cut-dominance exact recovery (`L¹` synchronization).** For nonnegative arc weights `c`
and corrupted arc set `B`, uniform exact recovery (up to a global additive shift, even over the
continuous relaxation `ℝ^V`) holds iff `IsCutDominant tail head c B`. -/
theorem exactRecovery_iff_cutDominance {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (B : Finset E) :
    (∀ (wStar : V → ℤ) (η : E → ℤ), (∀ e ∉ B, η e = 0) →
      ∀ w : V → ℝ,
        syncObj tail head c (fun e => d0 tail head (fun v => (wStar v : ℝ)) e + (η e : ℝ)) w ≤
          syncObj tail head c (fun e => d0 tail head (fun v => (wStar v : ℝ)) e + (η e : ℝ))
            (fun v => (wStar v : ℝ)) →
        ∀ u v : V, w u - (wStar u : ℝ) = w v - (wStar v : ℝ)) ↔
      IsCutDominant tail head c B := by
  constructor
  · intro hrec S hSne hSnu
    by_contra hnot
    obtain ⟨η, w, hη, hle, u, v, huv⟩ :=
      adversarial_counterexample_of_not_cutDominant tail head c B hSne hSnu (not_lt.mp hnot)
    have h0 : (fun v : V => ((0 : V → ℤ) v : ℝ)) = 0 := funext fun _ => by simp
    have hd0 : (fun e : E => d0 tail head (fun v => ((0 : V → ℤ) v : ℝ)) e + (η e : ℝ)) =
        fun e => (η e : ℝ) := funext fun _ => by simp [d0]
    have hconst := hrec 0 η hη w (by rwa [hd0, h0]) u v
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at hconst
    exact huv hconst
  · intro hdom wStar η hη w hle u v
    set h : V → ℝ := fun x => w x - (wStar x : ℝ)
    by_contra hne
    have hlb := syncObj_sub_ge_clean_sub_corrupt tail head c hc B
      (fun x => (wStar x : ℝ)) w (fun e => (η e : ℝ)) 0 (fun e he => by simp [hη e he])
    simp only [Pi.zero_apply, add_zero, abs_zero, mul_zero, Finset.sum_const_zero, sub_zero] at hlb
    rw [weightedL1_eq_sum_superlevel_cuts tail head c Bᶜ h,
        weightedL1_eq_sum_superlevel_cuts tail head c B h, ← Finset.sum_sub_distrib] at hlb
    have hpos : 0 < ∑ k ∈ Finset.range ((levelFinset h).card - 1),
        ((sortedLevel h (k + 1) - sortedLevel h k) *
          wCut tail head c Bᶜ (superlevelSet h (sortedLevel h k)) -
         (sortedLevel h (k + 1) - sortedLevel h k) *
          wCut tail head c B (superlevelSet h (sortedLevel h k))) := by
      refine Finset.sum_pos (fun k hk => ?_) ?_
      · have hk' : k < (levelFinset h).card - 1 := Finset.mem_range.mp hk
        obtain ⟨hSne, hSnu⟩ := superlevelSet_sortedLevel_proper h hk'
        rw [← mul_sub]
        exact mul_pos (sub_pos.mpr (sortedLevel_lt_succ h hk')) (sub_pos.mpr (hdom _ hSne hSnu))
      · have hcard := one_lt_card_levelFinset_of_ne h hne
        exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    linarith

/-! ### 5. Hoffman Dual-Circulation Exact Certificate -/

/-- On a finite vertex set, strict cut dominance implies a strictly positive uniform cut margin
`γ ∈ (0, 1]`. -/
theorem exists_cutMargin_of_isCutDominant {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (B : Finset E) (hdom : IsCutDominant tail head c B) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ HasCutMargin tail head c B γ := by
  let P : Finset (Finset V) := Finset.univ.filter fun S : Finset V => S ≠ ∅ ∧ S ≠ Finset.univ
  rcases P.eq_empty_or_nonempty with hP | hP
  · refine ⟨1, zero_lt_one, le_rfl, fun S => ?_⟩
    by_cases h1 : S = ∅
    · subst h1; simp [wCut_empty_set]
    · by_cases h2 : S = Finset.univ
      · subst h2; simp [wCut_univ_set]
      · exact absurd (hP ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1, h2⟩)
          (Finset.notMem_empty S)
  · let margin : Finset V → ℝ := fun S => 1 - wCut tail head c B S / wCut tail head c Bᶜ S
    obtain ⟨S₀, hS₀P, hS₀min⟩ := Finset.exists_min_image P margin hP
    have hpos : ∀ S ∈ P, 0 < wCut tail head c Bᶜ S := fun S hSP => by
      have hS := (Finset.mem_filter.mp hSP).2
      exact lt_of_le_of_lt (wCut_nonneg tail head c hc B S)
        (hdom S (Finset.nonempty_iff_ne_empty.mpr hS.1) hS.2)
    have hS₀_props := (Finset.mem_filter.mp hS₀P).2
    have hS₀_pos : 0 < wCut tail head c Bᶜ S₀ := hpos S₀ hS₀P
    have hdiv_lt : wCut tail head c B S₀ / wCut tail head c Bᶜ S₀ < 1 :=
      (div_lt_one hS₀_pos).mpr (hdom S₀ (Finset.nonempty_iff_ne_empty.mpr hS₀_props.1) hS₀_props.2)
    have hdiv_nn : 0 ≤ wCut tail head c B S₀ / wCut tail head c Bᶜ S₀ :=
      div_nonneg (wCut_nonneg tail head c hc B S₀) hS₀_pos.le
    refine ⟨margin S₀, by simp only [margin]; linarith, by simp only [margin]; linarith,
      fun S => ?_⟩
    by_cases h1 : S = ∅
    · subst h1; simp [wCut_empty_set]
    · by_cases h2 : S = Finset.univ
      · subst h2; simp [wCut_univ_set]
      · have hSP : S ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1, h2⟩
        have hle := hS₀min S hSP
        exact (div_le_iff₀ (hpos S hSP)).mp (by simp only [margin] at hle ⊢; linarith)

/-- **Hoffman dual-circulation exact certificate.** Under cut margin `HasCutMargin tail head c B γ`
with `γ ≤ 1`, for any sign pattern `s` with `|s e| ≤ 1` on `B`, `hoffman_circulation_iff` yields
a zero-divergence circulation `f` matching `-c e * s e` on `B` and `|f e| ≤ (1 - γ) * c e` on
`Bᶜ`. -/
theorem exists_strict_dual_circulation_of_cutMargin {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (B : Finset E) {γ : ℝ} (hγ1 : γ ≤ 1) (hmargin : HasCutMargin tail head c B γ)
    (s : E → ℝ) (hsB : ∀ e ∈ B, |s e| ≤ 1) :
    ∃ f : E → ℝ,
      (incidenceMatrix tail head).mulVec f = 0 ∧
      (∀ e ∈ B, f e = -c e * s e) ∧
      (∀ e ∉ B, |f e| ≤ (1 - γ) * c e) := by
  let lo : E → ℝ := fun e => if e ∈ B then -c e * s e else -(1 - γ) * c e
  let hi : E → ℝ := fun e => if e ∈ B then -c e * s e else (1 - γ) * c e
  have hdc : lo ≤ hi := fun e => by
    by_cases he : e ∈ B
    · simp [lo, hi, he]
    · simp only [lo, hi, ite_eq_right he]
      have hnn : 0 ≤ (1 - γ) * c e := mul_nonneg (by linarith) (hc e)
      rw [neg_mul]; linarith
  have hcut : ∀ X : Finset V,
      (∑ e ∈ enteringArcs tail head X, lo e) ≤ ∑ e ∈ leavingArcs tail head X, hi e := by
    intro X
    rw [← sub_nonneg]
    simp only [enteringArcs, leavingArcs, Finset.sum_filter, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_add_sum_compl B]
    have hB : -wCut tail head c B X ≤ ∑ e ∈ B,
        ((if tail e ∈ X ∧ head e ∉ X then hi e else 0) -
         (if tail e ∉ X ∧ head e ∈ X then lo e else 0)) := by
      rw [wCut, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have hse := abs_le.mp (hsB e he); have hce := hc e
      simp only [lo, hi, ite_eq_left he]
      by_cases ht : tail e ∈ X <;> by_cases hh : head e ∈ X
      · simp [ht, hh]
      · rw [ite_eq_left (Or.inl ⟨ht, hh⟩), ite_eq_left ⟨ht, hh⟩,
        ite_eq_right (fun h => h.1 ht), sub_zero, neg_mul]
        have hmul := mul_le_mul_of_nonneg_left hse.2 hce; rw [mul_one] at hmul; linarith
      · rw [ite_eq_left (Or.inr ⟨ht, hh⟩), ite_eq_right (fun h => ht h.1), ite_eq_left ⟨ht,
        hh⟩, zero_sub,
          neg_mul, neg_neg]
        have hmul := mul_le_mul_of_nonneg_left hse.1 hce; rw [mul_neg_one] at hmul; linarith
      · simp [ht, hh]
    have hBc : (1 - γ) * wCut tail head c Bᶜ X = ∑ e ∈ Bᶜ,
        ((if tail e ∈ X ∧ head e ∉ X then hi e else 0) -
         (if tail e ∉ X ∧ head e ∈ X then lo e else 0)) := by
      rw [wCut, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [lo, hi, ite_eq_right (Finset.mem_compl.mp he)]
      by_cases ht : tail e ∈ X <;> by_cases hh : head e ∈ X
      · simp [ht, hh]
      · rw [ite_eq_left (Or.inl ⟨ht, hh⟩), ite_eq_left ⟨ht, hh⟩,
        ite_eq_right (fun h => h.1 ht)]; ring
      · rw [ite_eq_left (Or.inr ⟨ht, hh⟩), ite_eq_right (fun h => ht h.1), ite_eq_left ⟨ht,
        hh⟩]; ring
      · simp [ht, hh]
    linarith [hmargin X]
  obtain ⟨f, hlo, hhi, hcirc⟩ := (hoffman_circulation_iff tail head lo hi hdc).mpr hcut
  refine ⟨f, hcirc, fun e he => ?_, fun e he => ?_⟩
  · exact le_antisymm (by simpa [hi, he] using hhi e) (by simpa [lo, he] using hlo e)
  · have h1 : -(1 - γ) * c e ≤ f e := by simpa [lo, he] using hlo e
    have h2 : f e ≤ (1 - γ) * c e := by simpa [hi, he] using hhi e
    exact abs_le.mpr ⟨by rw [← neg_mul]; exact h1, h2⟩

/-- **Optimality certification by a dual circulation.** Any zero-divergence circulation `f`
matching `-c e * s e` on `B` (for a sign vector `s` aligned with `η`) and bounded by
`(1 - γ) * c e` on `Bᶜ` directly certifies global optimality of `wStar` with quantitative
clean-gradient lower bound. -/
theorem dual_circulation_certificate {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (B : Finset E)
    (γ : ℝ) (wStar w : V → ℝ) (η s f : E → ℝ)
    (hη : ∀ e ∉ B, η e = 0)
    (hs_le : ∀ e ∈ B, |s e| ≤ 1)
    (hs_align : ∀ e ∈ B, s e * η e = |η e|)
    (hcirc : (incidenceMatrix tail head).mulVec f = 0)
    (hfB : ∀ e ∈ B, f e = -c e * s e)
    (hfBc : ∀ e ∉ B, |f e| ≤ (1 - γ) * c e) :
    γ * ∑ e ∈ Bᶜ, c e * |d0 tail head (fun v => w v - wStar v) e| ≤
      syncObj tail head c (fun e => d0 tail head wStar e + η e) w -
        syncObj tail head c (fun e => d0 tail head wStar e + η e) wStar := by
  set h : V → ℝ := fun v => w v - wStar v
  set ω : E → ℝ := fun e => d0 tail head wStar e + η e
  have hhol : ∑ e, f e * d0 tail head h e = 0 := holonomy_d0_eq_zero tail head f h hcirc
  rw [← Finset.sum_add_sum_compl B] at hhol
  simp only [syncObj]
  rw [← Finset.sum_add_sum_compl B (fun e => c e * |d0 tail head w e - ω e|),
      ← Finset.sum_add_sum_compl B (fun e => c e * |d0 tail head wStar e - ω e|)]
  have hB : ∑ e ∈ B, f e * d0 tail head h e ≤
      (∑ e ∈ B, c e * |d0 tail head w e - ω e|) -
      (∑ e ∈ B, c e * |d0 tail head wStar e - ω e|) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have h1 : d0 tail head w e - ω e = d0 tail head h e - η e := by simp only [ω, d0, h]; ring
    have h2 : d0 tail head wStar e - ω e = -η e := by simp only [ω]; ring
    rw [h1, h2, abs_neg, hfB e he]
    have hprod : (-s e) * (d0 tail head h e - η e) ≤ |d0 tail head h e - η e| :=
      calc (-s e) * (d0 tail head h e - η e)
          ≤ |(-s e) * (d0 tail head h e - η e)| := le_abs_self _
        _ = |s e| * |d0 tail head h e - η e| := by rw [abs_mul, abs_neg]
        _ ≤ 1 * |d0 tail head h e - η e| := mul_le_mul_of_nonneg_right (hs_le e he) (abs_nonneg _)
        _ = |d0 tail head h e - η e| := one_mul _
    have hsub : -s e * d0 tail head h e ≤ |d0 tail head h e - η e| - |η e| := by
      have hexp : (-s e) * (d0 tail head h e - η e) = -s e * d0 tail head h e + s e * η e := by ring
      linarith [hs_align e he]
    have hmul := mul_le_mul_of_nonneg_left hsub (hc e)
    have hL : -c e * s e * d0 tail head h e = c e * (-s e * d0 tail head h e) := by ring
    have hR : c e * |d0 tail head h e - η e| - c e * |η e| =
        c e * (|d0 tail head h e - η e| - |η e|) := by ring
    linarith
  have hBc : (∑ e ∈ Bᶜ, f e * d0 tail head h e) + γ * ∑ e ∈ Bᶜ, c e * |d0 tail head h e| ≤
      (∑ e ∈ Bᶜ, c e * |d0 tail head w e - ω e|) -
      (∑ e ∈ Bᶜ, c e * |d0 tail head wStar e - ω e|) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hnotB : e ∉ B := Finset.mem_compl.mp he
    have h0 : η e = 0 := hη e hnotB
    have h1 : d0 tail head w e - ω e = d0 tail head h e := by
      simp only [ω, d0, h, h0, add_zero]; ring
    have h2 : d0 tail head wStar e - ω e = 0 := by simp [ω, h0]
    rw [h1, h2, abs_zero, mul_zero, sub_zero]
    have hf_le : f e * d0 tail head h e ≤ (1 - γ) * c e * |d0 tail head h e| :=
      calc f e * d0 tail head h e
          ≤ |f e * d0 tail head h e| := le_abs_self _
        _ = |f e| * |d0 tail head h e| := abs_mul _ _
        _ ≤ ((1 - γ) * c e) * |d0 tail head h e| :=
            mul_le_mul_of_nonneg_right (hfBc e hnotB) (abs_nonneg _)
    have hident : (1 - γ) * c e * |d0 tail head h e| + γ * (c e * |d0 tail head h e|) =
        c e * |d0 tail head h e| := by ring
    linarith
  linarith

/-! ### 6. Zero-Rounding-Gap `ℝ → ℤ` Exact LP Integrality on Non-Planar Graphs -/

/-- Threshold-rounded integer potential at threshold `τ`: rounds `w v` up to `⌊w v⌋ + 1` when
`τ < Int.fract (w v)`, and down to `⌊w v⌋` otherwise. -/
noncomputable def thresholdRound {V : Type*} (w : V → ℝ) (τ : ℝ) (v : V) : ℤ :=
  ⌊w v⌋ + if τ < Int.fract (w v) then 1 else 0

private lemma thresholdRound_cast {V : Type*} (w : V → ℝ) (τ : ℝ) (v : V) :
    (thresholdRound w τ v : ℝ) = (⌊w v⌋ : ℝ) + if τ < Int.fract (w v) then 1 else 0 := by
  simp only [thresholdRound, Int.cast_add]; split_ifs <;> simp

private lemma thresholdRound_edge_const_sign {V E : Type*} (tail head : E → V) (ω : E → ℤ)
    (w : V → ℝ) (e : E) :
    (∀ τ : ℝ, 0 ≤ d0 tail head (fun v => (thresholdRound w τ v : ℝ)) e - (ω e : ℝ)) ∨
    (∀ τ : ℝ, d0 tail head (fun v => (thresholdRound w τ v : ℝ)) e - (ω e : ℝ) ≤ 0) := by
  set a : ℤ := ⌊w (head e)⌋ - ⌊w (tail e)⌋ - ω e
  have hrew : ∀ τ : ℝ, d0 tail head (fun v => (thresholdRound w τ v : ℝ)) e - (ω e : ℝ) =
      (a : ℝ) + (if τ < Int.fract (w (head e)) then (1 : ℝ) else 0) -
        (if τ < Int.fract (w (tail e)) then 1 else 0) := fun τ => by
    simp only [d0, thresholdRound_cast, a, Int.cast_sub]; ring
  rcases le_or_gt (Int.fract (w (tail e))) (Int.fract (w (head e))) with hle | hlt
  · rcases le_or_gt (0 : ℤ) a with ha | ha
    · left; intro τ; rw [hrew τ]
      have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      split_ifs with h1 h2
      · linarith
      · linarith
      · exfalso; linarith
      · linarith
    · right; intro τ; rw [hrew τ]
      have haR : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
      split_ifs <;> linarith
  · rcases le_or_gt (1 : ℤ) a with ha | ha
    · left; intro τ; rw [hrew τ]
      have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      split_ifs <;> linarith
    · right; intro τ; rw [hrew τ]
      have haR : (a : ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
      split_ifs with h1 h2
      · linarith
      · exact absurd (lt_trans h1 hlt) h2
      · linarith
      · linarith

private lemma thresholdRound_edge_avg {V E : Type*} (tail head : E → V) (ω : E → ℤ) (w : V → ℝ)
    (g : ℕ → ℝ) (N : ℕ) (e : E)
    (hgap : ∀ k ∈ Finset.range N, 0 ≤ g (k + 1) - g k)
    (hsum : ∑ k ∈ Finset.range N, (g (k + 1) - g k) = 1)
    (hft : ∑ k ∈ Finset.range N,
      (g (k + 1) - g k) * (if g k < Int.fract (w (tail e)) then (1 : ℝ) else 0) =
      Int.fract (w (tail e)))
    (hfh : ∑ k ∈ Finset.range N,
      (g (k + 1) - g k) * (if g k < Int.fract (w (head e)) then (1 : ℝ) else 0) =
      Int.fract (w (head e))) :
    ∑ k ∈ Finset.range N, (g (k + 1) - g k) *
        |d0 tail head (fun v => (thresholdRound w (g k) v : ℝ)) e - (ω e : ℝ)| =
      |d0 tail head w e - (ω e : ℝ)| := by
  set r : ℕ → ℝ := fun k => d0 tail head (fun v => (thresholdRound w (g k) v : ℝ)) e - (ω e : ℝ)
  have hlin : ∑ k ∈ Finset.range N, (g (k + 1) - g k) * r k = d0 tail head w e - (ω e : ℝ) := by
    have hterm : ∀ k, (g (k + 1) - g k) * r k =
        (g (k + 1) - g k) * ((⌊w (head e)⌋ : ℝ) - (⌊w (tail e)⌋ : ℝ) - (ω e : ℝ)) +
        (g (k + 1) - g k) * (if g k < Int.fract (w (head e)) then 1 else 0) -
        (g (k + 1) - g k) * (if g k < Int.fract (w (tail e)) then 1 else 0) := fun k => by
      simp only [r, d0, thresholdRound_cast]; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsum, one_mul, hft, hfh, d0]
    linarith [Int.floor_add_fract (w (head e)), Int.floor_add_fract (w (tail e))]
  rcases thresholdRound_edge_const_sign tail head ω w e with hnn | hnp
  · have hsum_nn : 0 ≤ d0 tail head w e - (ω e : ℝ) :=
      hlin ▸ Finset.sum_nonneg fun k hk => mul_nonneg (hgap k hk) (hnn (g k))
    rw [abs_of_nonneg hsum_nn, ← hlin]
    exact Finset.sum_congr rfl fun k _ => by rw [abs_of_nonneg (hnn (g k))]
  · have hsum_np : d0 tail head w e - (ω e : ℝ) ≤ 0 :=
      hlin ▸ Finset.sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (hgap k hk) (hnp (g k))
    rw [abs_of_nonpos hsum_np, ← hlin, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [abs_of_nonpos (hnp (g k))]; ring

private lemma exists_fract_grid (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1) :
    ∃ (N : ℕ) (g : ℕ → ℝ), 0 < N ∧
      (∀ k ∈ Finset.range N, 0 ≤ g (k + 1) - g k) ∧
      (∑ k ∈ Finset.range N, (g (k + 1) - g k) = 1) ∧
      ∀ x ∈ S, ∑ k ∈ Finset.range N,
        (g (k + 1) - g k) * (if g k < x then (1 : ℝ) else 0) = x := by
  let T : Finset ℝ := insert 0 (insert 1 S)
  let m : ℕ := T.card; let t : Fin m ↪o ℝ := T.orderEmbOfFin rfl
  let g : ℕ → ℝ := fun k => if hk : k < m then t ⟨k, hk⟩ else 0
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self _ _
  have h1T : (1 : ℝ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hm2 : 2 ≤ m := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0T
      · exact h1T
    exact (Finset.card_pair zero_ne_one).symm.trans_le (Finset.card_le_card hsub)
  have hm0 : 0 < m := by omega
  have hTb : ∀ x ∈ T, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx; simp only [T, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxS
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hS x hxS).1, (hS x hxS).2.le⟩
  have hg0 : g 0 = 0 := by
    have hmin : t ⟨0, hm0⟩ = T.min' (Finset.card_pos.mp hm0) :=
      Finset.orderEmbOfFin_zero (s := T) rfl hm0
    simp only [g, dite_eq_left hm0, hmin]
    exact le_antisymm (Finset.min'_le T 0 h0T) (hTb _ (Finset.min'_mem T _)).1
  have hglast : g (m - 1) = 1 := by
    have hlt : m - 1 < m := by omega
    have hmax : t ⟨m - 1, hlt⟩ = T.max' (Finset.card_pos.mp hm0) :=
      Finset.orderEmbOfFin_last (s := T) rfl hm0
    simp only [g, dite_eq_left hlt, hmax]
    exact le_antisymm (hTb _ (Finset.max'_mem T _)).2 (Finset.le_max' T 1 h1T)
  refine ⟨m - 1, g, by omega, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : k < m - 1 := Finset.mem_range.mp hk
    simp only [g, dite_eq_left (by omega : k < m), dite_eq_left (by omega : k + 1 < m)]
    exact sub_nonneg.mpr (t.le_iff_le.mpr (Fin.le_def.mpr (Nat.le_succ k)))
  · have h1 := sum_range_gap_indicator g (m - 1) (Nat.zero_le (m - 1)) le_rfl
    have hc : ∑ k ∈ Finset.range (m - 1), (if 0 ≤ k ∧ k < m - 1 then g (k + 1) - g k else 0) =
        ∑ k ∈ Finset.range (m - 1), (g (k + 1) - g k) :=
      Finset.sum_congr rfl fun k hk => ite_eq_left ⟨Nat.zero_le k, Finset.mem_range.mp hk⟩
    rw [hc, hg0, hglast, sub_zero] at h1; exact h1
  · intro x hxS
    have hmem : x ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxS))
    obtain ⟨i, hi⟩ := hmem
    have hgi : g i.1 = x := by simp only [g, dite_eq_left i.2, hi]
    have h1 := sum_range_gap_indicator g (m - 1) (Nat.zero_le i.1) (Nat.le_sub_one_of_lt i.2)
    rw [hgi, hg0, sub_zero] at h1; rw [← h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k < m := by have := Finset.mem_range.mp hk; omega
    have hgk : g k = t ⟨k, hkm⟩ := by simp [g, dite_eq_left hkm]
    have hlt_iff : g k < x ↔ (0 ≤ k ∧ k < i.1) := by
      rw [hgk, ← hi, t.lt_iff_lt, Fin.lt_def]
      exact ⟨fun h => ⟨Nat.zero_le k, h⟩, fun h => h.2⟩
    rw [h1]
    by_cases hcond : g k < x
    · simp only [hcond, hlt_iff.mp hcond, and_self, ↓reduceIte, mul_one]
    · simp only [hcond, mt hlt_iff.mpr hcond, ↓reduceIte, mul_zero]

/-- **Zero-rounding-gap `ℝ → ℤ` exact LP integrality on arbitrary directed graphs.**
For any graph with finitely many arcs (no planarity, connectivity, or weight-sign assumption),
any real weights `c`, any integer 1-cochain `ω`, and any real potential `w`, there exists an
integer potential `z` achieving at most the `L¹` synchronization objective of `w`. -/
theorem exists_int_minimizer_le_real {V E : Type*} [Fintype E]
    (tail head : E → V) (c : E → ℝ) (ω : E → ℤ) (w : V → ℝ) :
    ∃ z : V → ℤ,
      syncObj tail head c (fun e => (ω e : ℝ)) (fun v => (z v : ℝ)) ≤
        syncObj tail head c (fun e => (ω e : ℝ)) w := by
  let S : Finset ℝ :=
    (Finset.univ.image fun e => Int.fract (w (tail e))) ∪
      (Finset.univ.image fun e => Int.fract (w (head e)))
  have hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1 := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨N, g, hN, hgap, hsum, hfrac⟩ := exists_fract_grid S hS
  set ωR : E → ℝ := fun e => (ω e : ℝ)
  set zR : ℕ → V → ℝ := fun k v => (thresholdRound w (g k) v : ℝ)
  have hobj_avg : ∑ k ∈ Finset.range N, (g (k + 1) - g k) * syncObj tail head c ωR (zR k) =
      syncObj tail head c ωR w := by
    simp only [syncObj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hft := hfrac (Int.fract (w (tail e)))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
    have hfh := hfrac (Int.fract (w (head e)))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
    calc ∑ k ∈ Finset.range N, (g (k + 1) - g k) * (c e * |d0 tail head (zR k) e - ωR e|)
        = c e * ∑ k ∈ Finset.range N, (g (k + 1) - g k) * |d0 tail head (zR k) e - ωR e| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = c e * |d0 tail head w e - ωR e| := by
          rw [thresholdRound_edge_avg tail head ω w g N e hgap hsum hft hfh]
  obtain ⟨k₀, _, hmin⟩ := Finset.exists_min_image (Finset.range N)
    (fun k => syncObj tail head c ωR (zR k)) ⟨0, Finset.mem_range.mpr hN⟩
  refine ⟨thresholdRound w (g k₀), ?_⟩
  calc syncObj tail head c ωR (zR k₀)
      = (∑ k ∈ Finset.range N, (g (k + 1) - g k)) * syncObj tail head c ωR (zR k₀) := by
          rw [hsum, one_mul]
    _ = ∑ k ∈ Finset.range N, (g (k + 1) - g k) * syncObj tail head c ωR (zR k₀) :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.range N, (g (k + 1) - g k) * syncObj tail head c ωR (zR k) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmin k hk) (hgap k hk)
    _ = syncObj tail head c ωR w := hobj_avg

/-! ### 7. Quantitative Margin Stability & Exact Outlier Support Recovery -/

/-- Coarea consequence of `HasCutMargin`: the corrupted weighted `L¹` gradient variation is at
most `(1 - γ)` times the clean weighted `L¹` gradient variation for every real potential `h`. -/
theorem weightedL1_le_mul_of_hasCutMargin {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (B : Finset E) {γ : ℝ}
    (hmargin : HasCutMargin tail head c B γ) (h : V → ℝ) :
    ∑ e ∈ B, c e * |d0 tail head h e| ≤ (1 - γ) * ∑ e ∈ Bᶜ, c e * |d0 tail head h e| := by
  let _ := Fintype.ofFinite V
  rw [weightedL1_eq_sum_superlevel_cuts tail head c B h,
      weightedL1_eq_sum_superlevel_cuts tail head c Bᶜ h, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hgap : 0 ≤ sortedLevel h (k + 1) - sortedLevel h k :=
    sub_nonneg.mpr (sortedLevel_lt_succ h (Finset.mem_range.mp hk)).le
  calc (sortedLevel h (k + 1) - sortedLevel h k) *
        wCut tail head c B (superlevelSet h (sortedLevel h k))
      ≤ (sortedLevel h (k + 1) - sortedLevel h k) *
          ((1 - γ) * wCut tail head c Bᶜ (superlevelSet h (sortedLevel h k))) :=
        mul_le_mul_of_nonneg_left (hmargin _) hgap
    _ = (1 - γ) * ((sortedLevel h (k + 1) - sortedLevel h k) *
          wCut tail head c Bᶜ (superlevelSet h (sortedLevel h k))) := by ring

/-- **Quantitative margin stability.** Under cut margin `HasCutMargin tail head c B γ` (`γ > 0`),
arbitrary adversarial corruption `η` supported on `B`, and dense clean-edge noise `ζ`, any
minimizer `w` satisfies `∑_{e ∉ B} c_e |d0 (w - w*) e| ≤ (2 / γ) ∑_{e ∉ B} c_e |ζ_e|`. -/
theorem l1_grad_stability_of_cutMargin {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (B : Finset E) {γ : ℝ} (hγ : 0 < γ) (hmargin : HasCutMargin tail head c B γ)
    (wStar w : V → ℝ) (η ζ : E → ℝ) (hη : ∀ e ∉ B, η e = 0)
    (hle : syncObj tail head c (fun e => d0 tail head wStar e + η e + ζ e) w ≤
      syncObj tail head c (fun e => d0 tail head wStar e + η e + ζ e) wStar) :
    ∑ e ∈ Bᶜ, c e * |d0 tail head (fun v => w v - wStar v) e| ≤
      (2 / γ) * ∑ e ∈ Bᶜ, c e * |ζ e| := by
  set h : V → ℝ := fun v => w v - wStar v
  have hlb := syncObj_sub_ge_clean_sub_corrupt tail head c hc B wStar w η ζ hη
  have hcoarea := weightedL1_le_mul_of_hasCutMargin tail head c B hmargin h
  have hident : (1 - γ) * (∑ e ∈ Bᶜ, c e * |d0 tail head h e|) +
      γ * (∑ e ∈ Bᶜ, c e * |d0 tail head h e|) = ∑ e ∈ Bᶜ, c e * |d0 tail head h e| := by ring
  have hmul : γ * (∑ e ∈ Bᶜ, c e * |d0 tail head h e|) ≤ 2 * ∑ e ∈ Bᶜ, c e * |ζ e| := by linarith
  calc ∑ e ∈ Bᶜ, c e * |d0 tail head h e|
      ≤ (2 * ∑ e ∈ Bᶜ, c e * |ζ e|) / γ := (le_div_iff₀ hγ).mpr (by rw [mul_comm]; exact hmul)
    _ = (2 / γ) * ∑ e ∈ Bᶜ, c e * |ζ e| := by ring

/-- **Exact outlier support recovery.** Under strict cut dominance and noiseless clean edges,
every corrupted edge with `η e ≠ 0` is uniquely identified as the exact set of nonzero residuals
`d0 w e ≠ ω e` of any `L¹` minimizer `w`. -/
theorem outlier_support_eq_nonzero_residual {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (B : Finset E) (hdom : IsCutDominant tail head c B)
    (wStar : V → ℤ) (η : E → ℤ) (hη0 : ∀ e ∉ B, η e = 0) (hηB : ∀ e ∈ B, η e ≠ 0)
    (w : V → ℝ)
    (hle : syncObj tail head c (fun e => d0 tail head (fun v => (wStar v : ℝ)) e + (η e : ℝ)) w ≤
      syncObj tail head c (fun e => d0 tail head (fun v => (wStar v : ℝ)) e + (η e : ℝ))
        (fun v => (wStar v : ℝ))) :
    ∀ e : E, d0 tail head w e ≠ d0 tail head (fun v => (wStar v : ℝ)) e + (η e : ℝ) ↔ e ∈ B := by
  have hconst := (exactRecovery_iff_cutDominance tail head c hc B).mpr hdom wStar η hη0 w hle
  intro e
  have hd0_eq : d0 tail head w e = d0 tail head (fun v => (wStar v : ℝ)) e := by
    have h1 := hconst (head e) (tail e); simp only [d0]; linarith
  rw [hd0_eq]
  constructor
  · intro hne; by_contra hnotB; exact hne (by simp [hη0 e hnotB])
  · intro heB heq; exact hηB e heB (Int.cast_eq_zero.mp (by linarith : (η e : ℝ) = 0))

/-! ### 8. Global Min-Cut & Spectral-Expander Corruption Thresholds -/

/-- **Global min-cut corruption threshold.** If the total corrupted weight `∑ e ∈ B, c e` is
strictly less than half the minimum cut weight of the graph, strict cut dominance holds. -/
theorem isCutDominant_of_sum_lt_half_minCut {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (B : Finset E) (minCut : ℝ)
    (hminCut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      minCut ≤ wCut tail head c Finset.univ S)
    (hB : ∑ e ∈ B, c e < minCut / 2) :
    IsCutDominant tail head c B := by
  intro S hSne hSnu
  have hBle : wCut tail head c B S ≤ ∑ e ∈ B, c e :=
    Finset.sum_le_sum fun e _ => by
      split_ifs
      · exact le_rfl
      · exact hc e
  linarith [wCut_add_compl tail head c B S, hminCut S hSne hSnu]

/-- An orientation of a simple graph `G`: each arc joins adjacent vertices of `G`, and every
unordered adjacent pair `{u, v}` of `G` corresponds to a unique arc `e : E`. -/
def IsGraphOrientation {V E : Type*} (G : SimpleGraph V) (tail head : E → V) : Prop :=
  (∀ e, G.Adj (tail e) (head e)) ∧
  ∀ u v, G.Adj u v → ∃! e : E, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)

private lemma wCut_univ_eq_card_interedges {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {G : SimpleGraph V} [DecidableRel G.Adj]
    {tail head : E → V} (hor : IsGraphOrientation G tail head) (S : Finset V) :
    wCut tail head (fun _ => (1 : ℝ)) Finset.univ S =
      ((G.interedges S (Finset.univ \ S)).card : ℝ) := by
  set cutArcs : Finset E := Finset.univ.filter (crosses tail head S)
  have hsum : wCut tail head (fun _ => (1 : ℝ)) Finset.univ S = (cutArcs.card : ℝ) := by
    simp only [wCut, cutArcs, crosses, Finset.sum_boole]
  rw [hsum]; congr 1
  refine Finset.card_bij
    (fun e _ => if tail e ∈ S then (tail e, head e) else (head e, tail e))
    (fun e he => ?_) (fun e₁ _ e₂ _ heq => ?_) (fun p hp => ?_)
  · have hmem := (Finset.mem_filter.mp he).2
    rw [SimpleGraph.mem_interedges_iff]
    by_cases ht : tail e ∈ S
    · rw [ite_eq_left ht]
      rcases hmem with ⟨_, hh⟩ | ⟨hnt, _⟩
      · exact ⟨ht, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩, hor.1 e⟩
      · exact absurd ht hnt
    · rw [ite_eq_right ht]
      rcases hmem with ⟨ht', _⟩ | ⟨_, hh⟩
      · exact absurd ht' ht
      · exact ⟨hh, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩, (hor.1 e).symm⟩
  · set p := if tail e₁ ∈ S then (tail e₁, head e₁) else (head e₁, tail e₁)
    have hp_adj : G.Adj p.1 p.2 := by
      by_cases ht : tail e₁ ∈ S
      · simp only [p, ite_eq_left ht]; exact hor.1 e₁
      · simp only [p, ite_eq_right ht]; exact (hor.1 e₁).symm
    have h1 : (tail e₁ = p.1 ∧ head e₁ = p.2) ∨ (tail e₁ = p.2 ∧ head e₁ = p.1) := by
      by_cases ht : tail e₁ ∈ S
      · exact Or.inl (by simp [p, ht])
      · exact Or.inr (by simp [p, ht])
    have h2 : (tail e₂ = p.1 ∧ head e₂ = p.2) ∨ (tail e₂ = p.2 ∧ head e₂ = p.1) := by
      have hp2 : p = if tail e₂ ∈ S then (tail e₂, head e₂) else (head e₂, tail e₂) := by
        simpa only [p] using heq
      by_cases ht : tail e₂ ∈ S
      · exact Or.inl (by simp [hp2, ht])
      · exact Or.inr (by simp [hp2, ht])
    exact (hor.2 p.1 p.2 hp_adj).unique h1 h2
  · rw [SimpleGraph.mem_interedges_iff] at hp
    obtain ⟨hu, hv', hadj⟩ := hp
    have hv : p.2 ∉ S := (Finset.mem_sdiff.mp hv').2
    obtain ⟨e, he, -⟩ := hor.2 p.1 p.2 hadj
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht ▸ hu, hh ▸ hv⟩⟩, ?_⟩
      rw [ite_eq_left (ht ▸ hu), ht, hh]
    · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht ▸ hv, hh ▸ hu⟩⟩, ?_⟩
      rw [ite_eq_right (ht ▸ hv), hh, ht]

private lemma wCut_le_deg_mul_card {V E : Type*} [DecidableEq V]
    (tail head : E → V) (B : Finset E) (Δ : ℕ)
    (hdeg : ∀ v : V, (B.filter fun e => tail e = v ∨ head e = v).card ≤ Δ) (S : Finset V) :
    wCut tail head (fun _ => (1 : ℝ)) B S ≤ (Δ : ℝ) * (S.card : ℝ) := by
  classical
  set cutB : Finset E := B.filter (crosses tail head S)
  have hsum : wCut tail head (fun _ => (1 : ℝ)) B S = (cutB.card : ℝ) := by
    simp only [wCut, cutB, crosses, Finset.sum_boole]
  rw [hsum]
  have hsub : cutB ⊆ S.biUnion fun v => B.filter fun e => tail e = v ∨ head e = v := by
    intro e he
    obtain ⟨heB, hcross⟩ := Finset.mem_filter.mp he
    rw [Finset.mem_biUnion]
    rcases hcross with ⟨ht, _⟩ | ⟨_, hh⟩
    · exact ⟨tail e, ht, Finset.mem_filter.mpr ⟨heB, Or.inl rfl⟩⟩
    · exact ⟨head e, hh, Finset.mem_filter.mpr ⟨heB, Or.inr rfl⟩⟩
  have hcard : cutB.card ≤ Δ * S.card :=
    calc cutB.card
        ≤ (S.biUnion fun v => B.filter fun e => tail e = v ∨ head e = v).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ S, (B.filter fun e => tail e = v ∨ head e = v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, Δ := Finset.sum_le_sum fun v _ => hdeg v
      _ = S.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ = Δ * S.card := Nat.mul_comm _ _
  exact_mod_cast hcard

/-- **Spectral-expander cut-dominance threshold (`Δ_B < d (1 - λ) / 4`).** On any orientation of
a `d`-regular `λ`-spectral expander with unit weights, if every vertex is incident to at most `Δ`
corrupted edges with `Δ < d (1 - λ) / 4`, then strict cut dominance holds. -/
theorem isCutDominant_of_spectralExpander {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj]
    {tail head : E → V} (hor : IsGraphOrientation G tail head)
    {d : ℕ} {lam : ℝ} (hExp : IsSpectralExpander G d lam)
    (B : Finset E) (Δ : ℕ)
    (hdeg : ∀ v : V, (B.filter fun e => tail e = v ∨ head e = v).card ≤ Δ)
    (hΔ : (Δ : ℝ) < (d : ℝ) * (1 - lam) / 4) :
    IsCutDominant tail head (fun _ => (1 : ℝ)) B := by
  intro S hSne hSnu
  set T : Finset V := Finset.univ \ S
  set c1 : E → ℝ := fun _ => 1
  have hTne : T.Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
    hSnu (Finset.eq_univ_iff_forall.mpr fun v => hsub (Finset.mem_univ v))
  have ha : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hb : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  have hN_eq : (T.card : ℝ) + (S.card : ℝ) = (Fintype.card V : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) S
    rw [Finset.univ_inter, Finset.card_univ] at h1; exact_mod_cast h1
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hexp := mul_card_mul_card_compl_le_card_interedges hExp S
  rw [← wCut_univ_eq_card_interedges hor S] at hexp
  have hcutB_S : wCut tail head c1 B S ≤ (Δ : ℝ) * S.card :=
    wCut_le_deg_mul_card tail head B Δ hdeg S
  have hcutB_T : wCut tail head c1 B S ≤ (Δ : ℝ) * T.card := by
    have hsym : wCut tail head c1 B S = wCut tail head c1 B T :=
      Finset.sum_congr rfl fun e _ => by
        have ht : tail e ∈ T ↔ tail e ∉ S := by simp [T]
        have hh : head e ∈ T ↔ head e ∉ S := by simp [T]
        simp only [ht, hh, not_not, or_comm]
    rw [hsym]; exact wCut_le_deg_mul_card tail head B Δ hdeg T
  have htot := wCut_add_compl tail head c1 B S
  have hdlam : 0 < (d : ℝ) * (1 - lam) := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
  have hbranch : ∀ a b : ℝ, 0 < a → a ≤ b → a + b = (Fintype.card V : ℝ) →
      wCut tail head c1 B S ≤ (Δ : ℝ) * a →
      (Fintype.card V : ℝ) * (2 * wCut tail head c1 B S) < (d : ℝ) * (1 - lam) * a * b :=
    fun a b ha' hab hsum hle =>
      calc (Fintype.card V : ℝ) * (2 * wCut tail head c1 B S)
          ≤ (Fintype.card V : ℝ) * (2 * ((Δ : ℝ) * a)) :=
            mul_le_mul_of_nonneg_left (by linarith) hN.le
        _ = (2 * ((Fintype.card V : ℝ) * a)) * Δ := by ring
        _ < (2 * ((Fintype.card V : ℝ) * a)) * ((d : ℝ) * (1 - lam) / 4) :=
            mul_lt_mul_of_pos_left hΔ (by linarith [mul_pos hN ha'])
        _ = ((d : ℝ) * (1 - lam) * a) * ((Fintype.card V : ℝ) / 2) := by ring
        _ ≤ ((d : ℝ) * (1 - lam) * a) * b :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_pos hdlam ha').le
        _ = (d : ℝ) * (1 - lam) * a * b := by ring
  have hstrict : (Fintype.card V : ℝ) * (2 * wCut tail head c1 B S) <
      (Fintype.card V : ℝ) * wCut tail head c1 Finset.univ S := by
    rcases le_total (S.card : ℝ) (T.card : ℝ) with hST | hTS
    · exact (hbranch S.card T.card ha hST (by linarith) hcutB_S).trans_le hexp
    · exact (hbranch T.card S.card hb hTS hN_eq hcutB_T).trans_le
        (by rw [mul_right_comm]; exact hexp)
  have hlt : 2 * wCut tail head c1 B S < wCut tail head c1 Finset.univ S :=
    lt_of_mul_lt_mul_left hstrict hN.le
  linarith

/-- **Spectral-expander exact recovery.** On any orientation of a `d`-regular `λ`-spectral
expander, unit-weight `L¹` synchronization recovers every integer potential up to a global shift
whenever the corrupted subgraph has maximum degree `Δ < d (1 - λ) / 4`. -/
theorem exactRecovery_of_spectralExpander {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {G : SimpleGraph V} [DecidableRel G.Adj]
    {tail head : E → V} (hor : IsGraphOrientation G tail head)
    {d : ℕ} {lam : ℝ} (hExp : IsSpectralExpander G d lam)
    (B : Finset E) (Δ : ℕ)
    (hdeg : ∀ v : V, (B.filter fun e => tail e = v ∨ head e = v).card ≤ Δ)
    (hΔ : (Δ : ℝ) < (d : ℝ) * (1 - lam) / 4)
    (wStar : V → ℤ) (η : E → ℤ) (hη : ∀ e ∉ B, η e = 0) (w : V → ℝ)
    (hle : syncObj tail head (fun _ => (1 : ℝ))
        (fun e => d0 tail head (fun v => (wStar v : ℝ)) e + (η e : ℝ)) w ≤
      syncObj tail head (fun _ => (1 : ℝ))
        (fun e => d0 tail head (fun v => (wStar v : ℝ)) e + (η e : ℝ))
        (fun v => (wStar v : ℝ))) :
    ∀ u v : V, w u - (wStar u : ℝ) = w v - (wStar v : ℝ) := by
  classical
  exact (exactRecovery_iff_cutDominance tail head (fun _ => (1 : ℝ)) (fun _ => zero_le_one) B).mpr
    (isCutDominant_of_spectralExpander hor hExp B Δ hdeg hΔ) wStar η hη w hle

/-! ### 9. Two-Stage Oriented `D_∞ = ℤ ⋊ ℤ₂` Sheet-Flip Synchronization -/

/-- Weighted Hamming objective for `ℤˣ` (`±1`) patch-orientation synchronization. -/
def oriObj {V E : Type*} [Fintype E] (tail head : E → V) (c : E → ℝ) (τ : E → ℤˣ)
    (σ : V → ℤˣ) : ℝ :=
  ∑ e, if σ (tail e) * σ (head e) ≠ τ e then c e else 0

/-- Gauge-twisted integer 1-cochain `ω̃ e = σ (tail e) * ω e` induced by a patch orientation `σ`. -/
def gaugeTwist {V E : Type*} (tail : E → V) (σ : V → ℤˣ) (ω : E → ℤ) (e : E) : ℤ :=
  (σ (tail e) : ℤ) * ω e

private lemma intUnits_val_mul_self (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma intUnits_mul_eq_mul_iff (a b c d : ℤˣ) : a * b = c * d ↔ (a = c ↔ b = d) := by
  by_cases hac : a = c
  · subst hac; simp
  · have hneg : a = -c := Int.units_ne_iff_eq_neg.mp hac
    constructor
    · intro h
      rw [hneg, neg_mul, ← mul_neg] at h
      have hbd : -b = d := mul_left_cancel h
      have hne : b ≠ d := Int.units_ne_iff_eq_neg.mpr (by rw [← hbd, neg_neg])
      exact ⟨fun heq => absurd heq hac, fun heq => absurd heq hne⟩
    · intro h
      have hne : b ≠ d := fun heq => hac (h.mpr heq)
      rw [hneg, Int.units_ne_iff_eq_neg.mp hne, neg_mul, mul_neg, neg_neg]

/-- **Stage 1 (`ℤ₂` orientation synchronization).** Under strict cut dominance of the corrupted
orientation-edge set `B_ori`, any minimizer `σHat` of `oriObj` agrees with the ground-truth
orientation `σStar` up to a single global sign flip `s : ℤˣ`. -/
theorem ori_exactRecovery_of_cutDominant {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (B_ori : Finset E) (hdom : IsCutDominant tail head c B_ori)
    (σStar σHat : V → ℤˣ) (τ : E → ℤˣ)
    (hτ : ∀ e ∉ B_ori, τ e = σStar (tail e) * σStar (head e))
    (hle : oriObj tail head c τ σHat ≤ oriObj tail head c τ σStar) :
    ∃ s : ℤˣ, ∀ v : V, σHat v = s * σStar v := by
  let S : Finset V := Finset.univ.filter fun v => σHat v ≠ σStar v
  have hcross : ∀ e : E,
      (σHat (tail e) * σHat (head e) ≠ σStar (tail e) * σStar (head e)) ↔
        crosses tail head S e := by
    intro e
    rw [ne_eq, intUnits_mul_eq_mul_iff]
    simp only [S, crosses, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
    by_cases ht : σHat (tail e) = σStar (tail e) <;>
      by_cases hh : σHat (head e) = σStar (head e) <;> simp [ht, hh]
  set fHat : E → ℝ := fun e => if σHat (tail e) * σHat (head e) ≠ τ e then c e else 0
  set fStar : E → ℝ := fun e => if σStar (tail e) * σStar (head e) ≠ τ e then c e else 0
  have hdiff : wCut tail head c B_oriᶜ S - wCut tail head c B_ori S ≤
      oriObj tail head c τ σHat - oriObj tail head c τ σStar := by
    change _ ≤ (∑ e, fHat e) - ∑ e, fStar e
    rw [← Finset.sum_add_sum_compl B_ori fHat, ← Finset.sum_add_sum_compl B_ori fStar]
    have hBc : wCut tail head c B_oriᶜ S = (∑ e ∈ B_oriᶜ, fHat e) - ∑ e ∈ B_oriᶜ, fStar e := by
      have h0 : ∑ e ∈ B_oriᶜ, fStar e = 0 :=
        Finset.sum_eq_zero fun e he =>
          ite_eq_right (not_not.mpr (hτ e (Finset.mem_compl.mp he)).symm)
      rw [h0, sub_zero, wCut]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [fHat, hτ e (Finset.mem_compl.mp he)]
      by_cases hc' : crosses tail head S e
      · rw [ite_eq_left hc', ite_eq_left ((hcross e).mpr hc')]
      · rw [ite_eq_right hc', ite_eq_right (fun h' => hc' ((hcross e).mp h'))]
    have hB : -wCut tail head c B_ori S ≤ (∑ e ∈ B_ori, fHat e) - ∑ e ∈ B_ori, fStar e := by
      rw [wCut, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hc' : crosses tail head S e
      · rw [ite_eq_left hc']; simp only [fHat, fStar]; split_ifs <;> linarith [hc e]
      · rw [ite_eq_right hc', neg_zero]
        have heq : σHat (tail e) * σHat (head e) = σStar (tail e) * σStar (head e) :=
          not_not.mp fun hne => hc' ((hcross e).mp hne)
        simp only [fHat, fStar, heq, sub_self, le_rfl]
    linarith
  by_cases hSne : S.Nonempty
  · by_cases hSnu : S = Finset.univ
    · refine ⟨-1, fun v => ?_⟩
      have hvS : v ∈ S := by rw [hSnu]; exact Finset.mem_univ v
      have hne : σHat v ≠ σStar v := (Finset.mem_filter.mp hvS).2
      rw [Int.units_ne_iff_eq_neg.mp hne, neg_mul, one_mul]
    · exact absurd (hdom S hSne hSnu) (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    refine ⟨1, fun v => ?_⟩
    have hv : v ∉ S := hSne.symm ▸ Finset.notMem_empty v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hv
    rw [hv, one_mul]

/-- **Two-stage oriented `D_∞ = ℤ ⋊ ℤ₂` sheet-flip synchronization.** If the orientation-flip
corruptions `B_ori` and winding-increment corruptions `B_w` each satisfy strict cut dominance,
then Stage 1 (`oriObj` minimization) followed by Stage 2 (gauge-twisted `L¹` winding
minimization) recovers `(wStar, σStar)` uniquely up to the global `D_∞` action
`(w, σ) ↦ (k + s · w, s · σ)`. -/
theorem dihedral_winding_two_stage_exact_recovery {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V)
    (c_ori c_w : E → ℝ) (hc_ori : ∀ e, 0 ≤ c_ori e) (hc_w : ∀ e, 0 ≤ c_w e)
    (B_ori B_w : Finset E)
    (hdom_ori : IsCutDominant tail head c_ori B_ori)
    (hdom_w : IsCutDominant tail head c_w B_w)
    (wStar : V → ℤ) (σStar : V → ℤˣ) (τ : E → ℤˣ) (ω η_w : E → ℤ)
    (hτ : ∀ e ∉ B_ori, τ e = σStar (tail e) * σStar (head e))
    (hω : ∀ e, ω e = (σStar (tail e) : ℤ) * d0Int tail head wStar e + η_w e)
    (hη_w : ∀ e ∉ B_w, η_w e = 0)
    (σHat : V → ℤˣ) (hmin_ori : ∀ σ : V → ℤˣ, oriObj tail head c_ori τ σHat ≤
      oriObj tail head c_ori τ σ)
    (wHat : V → ℝ) (hmin_w : ∀ w : V → ℝ,
      syncObj tail head c_w (fun e => (gaugeTwist tail σHat ω e : ℝ)) wHat ≤
      syncObj tail head c_w (fun e => (gaugeTwist tail σHat ω e : ℝ)) w) :
    ∃ (s : ℤˣ) (k : ℝ),
      (∀ v : V, σHat v = s * σStar v) ∧
      (∀ v : V, wHat v = k + ((s : ℤ) : ℝ) * (wStar v : ℝ)) := by
  obtain ⟨s, hs⟩ := ori_exactRecovery_of_cutDominant tail head c_ori hc_ori B_ori hdom_ori
    σStar σHat τ hτ (hmin_ori σStar)
  let wTw : V → ℤ := fun v => (s : ℤ) * wStar v
  let ηTw : E → ℤ := fun e => (σHat (tail e) : ℤ) * η_w e
  have hηTw : ∀ e ∉ B_w, ηTw e = 0 := fun e he => by simp [ηTw, hη_w e he]
  have htwist : (fun e : E => (gaugeTwist tail σHat ω e : ℝ)) =
      fun e => d0 tail head (fun v => (wTw v : ℝ)) e + (ηTw e : ℝ) := by
    funext e
    have hZ : gaugeTwist tail σHat ω e = d0Int tail head wTw e + ηTw e := by
      simp only [gaugeTwist, hω e, hs (tail e), Units.val_mul, d0Int, wTw, ηTw]
      have hsq := intUnits_val_mul_self (σStar (tail e))
      calc ((s : ℤ) * (σStar (tail e) : ℤ)) *
              ((σStar (tail e) : ℤ) * (wStar (head e) - wStar (tail e)) + η_w e)
          = (s : ℤ) * ((σStar (tail e) : ℤ) * (σStar (tail e) : ℤ)) *
              (wStar (head e) - wStar (tail e)) +
            ((s : ℤ) * (σStar (tail e) : ℤ)) * η_w e := by ring
        _ = (s : ℤ) * 1 * (wStar (head e) - wStar (tail e)) +
            ((s : ℤ) * (σStar (tail e) : ℤ)) * η_w e := by rw [hsq]
        _ = (s : ℤ) * wStar (head e) - (s : ℤ) * wStar (tail e) +
            ((s : ℤ) * (σStar (tail e) : ℤ)) * η_w e := by ring
    rw [hZ]; simp [d0, d0Int]
  have hle_w :
      syncObj tail head c_w (fun e => d0 tail head (fun v => (wTw v : ℝ)) e + (ηTw e : ℝ)) wHat ≤
      syncObj tail head c_w (fun e => d0 tail head (fun v => (wTw v : ℝ)) e + (ηTw e : ℝ))
        (fun v => (wTw v : ℝ)) := by
    rw [← htwist]; exact hmin_w (fun v => (wTw v : ℝ))
  have hconst := (exactRecovery_iff_cutDominance tail head c_w hc_w B_w).mpr hdom_w
    wTw ηTw hηTw wHat hle_w
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · exact ⟨s, 0, hs, fun v => hEmpty.elim v⟩
  · obtain ⟨v₀⟩ := hNe
    refine ⟨s, wHat v₀ - ((s : ℤ) : ℝ) * (wStar v₀ : ℝ), hs, fun v => ?_⟩
    have hv := hconst v v₀; simp only [wTw, Int.cast_mul] at hv; linarith

end MathlibExt.Combinatorics.Graph.DiscreteWindingCochain3D
