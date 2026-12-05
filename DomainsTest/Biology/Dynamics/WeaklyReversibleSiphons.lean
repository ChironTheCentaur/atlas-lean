/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.WeaklyReversibleSiphons

/-! # Checks for siphons of weakly reversible networks

The reversible isomerization `A ⇌ B` is weakly reversible with one linkage class: its only
siphon is `{A, B}`, and the single-linkage-class theorem applies to its mass-action system. The
irreversible reaction `A → B` shows that weak reversibility cannot be dropped: `{A}` is a siphon
that meets the reactant `A` but not the product `B`. -/

open Filter Set
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
open Domains.Biology.Dynamics.WeaklyReversibleSiphons

/-- Species `false = A`, `true = B`; reaction `b` turns the species `b` into the species `!b`. -/
private def isomer : ReactionNetwork Bool Bool where
  src b s := if s = b then 1 else 0
  prod b s := if s = !b then 1 else 0

private theorem isomer_wr : isomer.IsWeaklyReversible := by
  intro b
  refine Relation.ReflTransGen.single ⟨!b, rfl, ?_⟩
  funext s
  simp [isomer]

private theorem isomer_mk (c : isomer.complexes) :
    isomer.linkageGraph.connectedComponentMk c =
      isomer.linkageGraph.connectedComponentMk ⟨isomer.src false, Or.inl ⟨false, rfl⟩⟩ := by
  obtain ⟨y, ⟨b, hb⟩ | ⟨b, hb⟩⟩ := c
  · subst hb
    cases b
    · rfl
    · rw [connectedComponentMk_src_eq_prod isomer true]
      congr 2
  · subst hb
    rw [← connectedComponentMk_src_eq_prod isomer b]
    cases b
    · rfl
    · rw [connectedComponentMk_src_eq_prod isomer true]
      congr 2

private theorem isomer_preconnected : isomer.linkageGraph.Preconnected := fun u v =>
  SimpleGraph.ConnectedComponent.exact ((isomer_mk u).trans (isomer_mk v).symm)

-- The single linkage class meets the siphon `{A, B}` in every complex.
example (c : isomer.complexes) : MeetsComplex {false, true} (c : Bool → ℕ) := by
  have hZ : IsSiphon isomer {false, true} := by
    refine isSiphon_iff_reaction_closed.mpr ⟨⟨false, by simp⟩, fun r _ => ⟨r, ?_, ?_⟩⟩
    · cases r <;> simp
    · simp [isomer]
  exact IsSiphon.meets_of_preconnected hZ isomer_wr isomer_preconnected
    (c₀ := ⟨isomer.src false, Or.inl ⟨false, rfl⟩⟩) ⟨false, by simp, by simp [isomer]⟩ c

-- `{A}` is not a siphon of `A ⇌ B`: the linkage-class characterization rules it out.
example : ¬ IsSiphon isomer {false} := by
  intro hZ
  have h := IsSiphon.meets_prod_of_meets_src hZ isomer_wr false ⟨false, by simp, by simp [isomer]⟩
  obtain ⟨i, hi, hpos⟩ := h
  simp only [Finset.mem_singleton] at hi
  subst hi
  simp [isomer] at hpos

-- Mass-action client: boundary `ω`-limit points of `A ⇌ B` are equilibria with zero monomials.
example {k : Bool → ℝ} (hk : ∀ r, 0 < k r) {x₀ y : Bool → ℝ} {φ : ℝ → Bool → ℝ}
    (hx₀ : ∀ j, 0 < x₀ j) (hφ : IsSolution isomer (massActionRate isomer k) x₀ φ)
    (hcons : IsConservative isomer) (hy : MapClusterPt y atTop φ) (hne : ∃ j, y j = 0) :
    (∀ r, ∏ s, y s ^ isomer.src r s = 0) ∧ isomer.massActionField k y = 0 :=
  massActionField_eq_zero_of_mapClusterPt isomer hk isomer_wr isomer_preconnected hx₀ hφ
    (isBounded_image_of_isConservative isomer hcons hφ) hy hne

-- `A ⇌ B` is conservative (total mass `A + B`), so the boundedness hypothesis is discharged.
example : IsConservative isomer :=
  ⟨fun _ => 1, fun _ => one_pos, fun r => by cases r <;> simp [stoich, isomer]⟩

/-- The irreversible reaction `A → B`. -/
private def irrev : ReactionNetwork Bool Unit where
  src _ s := if s = false then 1 else 0
  prod _ s := if s = true then 1 else 0

-- Without weak reversibility the forward step fails: `{A}` is a siphon of `A → B` meeting the
-- reactant `A` but not the product `B`.
example : IsSiphon irrev {false} ∧ MeetsComplex {false} (irrev.src ()) ∧
    ¬ MeetsComplex {false} (irrev.prod ()) := by
  refine ⟨isSiphon_iff_reaction_closed.mpr ⟨⟨false, by simp⟩, ?_⟩, ⟨false, by simp, by
    simp [irrev]⟩, ?_⟩
  · rintro r ⟨i, hi, hpos⟩
    simp only [Finset.mem_singleton] at hi
    subst hi
    simp [irrev] at hpos
  · rintro ⟨i, hi, hpos⟩
    simp only [Finset.mem_singleton] at hi
    subst hi
    simp [irrev] at hpos

/--
info:
'Domains.Biology.Dynamics.WeaklyReversibleSiphons.isSiphon_iff_linkageClass_closed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSiphon_iff_linkageClass_closed

/--
info:
'Domains.Biology.Dynamics.WeaklyReversibleSiphons.IsSiphon.linkageClass_closed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSiphon.linkageClass_closed

/--
info:
'Domains.Biology.Dynamics.WeaklyReversibleSiphons.isSiphon_zeroSet_of_mapClusterPt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSiphon_zeroSet_of_mapClusterPt

/--
info:
'Domains.Biology.Dynamics.WeaklyReversibleSiphons.rate_eq_zero_of_mapClusterPt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate_eq_zero_of_mapClusterPt

/--
info:
'Domains.Biology.Dynamics.WeaklyReversibleSiphons.field_eq_zero_of_mapClusterPt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms field_eq_zero_of_mapClusterPt

/--
info:
'Domains.Biology.Dynamics.WeaklyReversibleSiphons.massActionField_eq_zero_of_mapClusterPt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms massActionField_eq_zero_of_mapClusterPt
