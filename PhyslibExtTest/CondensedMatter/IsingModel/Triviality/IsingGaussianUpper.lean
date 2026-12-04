/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingGaussianUpper
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingGaussianUpper`

* Newman's Gaussian upper bound, its iterated (Wick-pairing) form and the four- and six-point
  corollaries.
* The diagonal lower bound on #117's three-vertex diagram, and the consequence that #117's lattice
  diagram Prop forces `K k ≥ 4^{4k}`; in particular it fails for `K k = C (k + 1)`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingGaussianUpper

open StatMech StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Lattice StatMech.Percolation
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A : Finset V) {a : V} (ha : a ∈ A) :
    expectationJ G β J A ≤
      ∑ b ∈ A.erase a, twoPt G β J a b * expectationJ G β J ((A.erase a).erase b) :=
  newman_gaussian_upper G hβ hJ A ha

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A : Finset V) : expectationJ G β J A ≤ gaussianPairingBound G β J A :=
  expectationJ_le_gaussianPairingBound G hβ hJ A

/-- A single site: Newman's bound gives `⟨σ_a⟩ ≤ 0` (empty sum), i.e. `⟨σ_a⟩ = 0` at zero
field together with Griffiths I. -/
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a : V) :
    expectationJ G β J {a} ≤ 0 := by
  simpa using newman_gaussian_upper G hβ hJ {a} (Finset.mem_singleton_self a)

/-- The six-point function of #117's diagram is bounded by its Wick pairings. -/
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (u x₂ v w v' w' : V) :
    expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w') ≤
      gaussianPairingBound G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w') :=
  expectationJ_le_gaussianPairingBound G hβ hJ _

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    {x₁ x₂ x₃ x₄ : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃)
    (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    expectationJ G β J {x₁, x₂, x₃, x₄} ≤
      twoPt G β J x₁ x₂ * twoPt G β J x₃ x₄ + twoPt G β J x₁ x₃ * twoPt G β J x₂ x₄ +
        twoPt G β J x₁ x₄ * twoPt G β J x₂ x₃ :=
  expectationJ_four_le_wickPairing4 G hβ hJ h12 h13 h14 h23 h24 h34

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    {x₁ x₂ x₃ x₄ x₅ x₆ : V} (h : [x₁, x₂, x₃, x₄, x₅, x₆].Nodup) :
    expectationJ G β J {x₁, x₂, x₃, x₄, x₅, x₆} ≤
      twoPt G β J x₁ x₂ * wickPairing4 G β J x₃ x₄ x₅ x₆ +
      twoPt G β J x₁ x₃ * wickPairing4 G β J x₂ x₄ x₅ x₆ +
      twoPt G β J x₁ x₄ * wickPairing4 G β J x₂ x₃ x₅ x₆ +
      twoPt G β J x₁ x₅ * wickPairing4 G β J x₂ x₃ x₄ x₆ +
      twoPt G β J x₁ x₆ * wickPairing4 G β J x₂ x₃ x₄ x₅ :=
  expectationJ_six_le_wickPairing6 G hβ hJ h

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x₁ x₂ u v : V) :
    twoPt G β J x₁ u * twoPt G β J u x₂ ≤ threeVertexDiagram G β J x₁ x₂ u v v :=
  threeVertexDiagram_diag_ge G hβ hJ x₁ x₂ u v

example : 4 ^ (4 * 1) ≤ (ivAnnulus 8 0 1).card :=
  pow_le_card_ivAnnulus fun _ => by simp

/-- #117's diagram Prop at the linear threshold `K k = C (k + 1)` still forces
`4^{4k} ≤ C (k + 1)` wherever the two-point functions are positive. -/
example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (C : ℝ)
    (h : InfVol4ThreeVertexDiagramBound L S fun k => C * (k + 1)) :
    ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
      IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
      ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
        (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
        ∀ u : {v // v ∈ boxFinset 4 n}, (∀ i, (u.1 i).natAbs + 2 * 4 ^ k ≤ n) →
          0 < twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁.1, h₁⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₂.1, h₂⟩ *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₃.1, h₃⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₄.1, h₄⟩ →
          (4 : ℝ) ^ (4 * k) ≤ C * (k + 1) :=
  h.pow_le

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingGaussianUpper
