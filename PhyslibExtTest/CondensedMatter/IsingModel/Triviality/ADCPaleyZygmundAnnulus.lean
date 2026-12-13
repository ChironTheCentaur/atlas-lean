/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCPaleyZygmundAnnulus
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCPaleyZygmundAnnulus`

* Paley–Zygmund for the annulus intersection count of two independent double currents.
* The exact first moment and the two-vertex-diagram second moment on finite graphs.
* The hitting form of the single-annulus Prop implies the cardinality form.
* The diagram Prop gives the box second-moment and hitting bounds.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCPaleyZygmundAnnulus

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) :
    (fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ A x₁ x₃) ^ 2 ≤
      fourCurrentAnnulusIntersectHitSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ *
        fourCurrentAnnulusIntersectCardSqSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ :=
  fourCurrent_annulus_paley_zygmund G hβ hJ A₁ B₁ A₂ B₂ A x₁ x₃

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A : Finset V) (x₁ x₂ x₃ x₄ : V) :
    fourCurrentAnnulusIntersectCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ A x₁ x₃ /
        (currentSum G β J ∅) ^ 4 =
      ∑ u ∈ A, twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J x₃ u * twoPt G β J u x₄ :=
  fourCurrent_annulus_first_moment_eq G hβ hJ A x₁ x₂ x₃ x₄

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A : Finset V) (x₁ x₂ x₃ x₄ : V) :
    fourCurrentAnnulusIntersectCardSqSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ A x₁ x₃ /
        (currentSum G β J ∅) ^ 4 ≤
      ∑ u ∈ A, ∑ v ∈ A,
        twoVertexDiagram G β J x₁ x₂ u v * twoVertexDiagram G β J x₃ x₄ u v :=
  fourCurrent_annulus_second_moment_le G hβ hJ A x₁ x₂ x₃ x₄

example {c : ℝ} (h : InfVol4SingleAnnulusHit c) : InfVol4SingleAnnulusIntersection c :=
  infVol4SingleAnnulusIntersection_of_hit h

example {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) (h : InfVol4AnnulusDiagramBound K) (k : ℕ)
    (hk : IvRegularScale k) (x₁ x₂ x₃ x₄ : StatMech.Lattice.Site 4)
    (hsep : IvSeparated4 (4 ^ (k + 2)) x₁ x₂ x₃ x₄) :=
  infVol4_annulus_card_le_hit_of_diagramBound hK h k hk x₁ x₂ x₃ x₄ hsep

example (x : StatMech.Lattice.Site 4) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ivAnnulusSet x k ⊆ StatMech.Ising.boxFinset 4 n :=
  eventually_ivAnnulusSet_subset x k

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCPaleyZygmundAnnulus
