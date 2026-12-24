/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorBand
public import Mathlib

/-!
# Tests for `Scaling.AngularMirrorBand`

Axiom audit of the band form of the separated density (standard axioms only), and a check that it
consumes `BandSep` for exactly the moment functional and chart rotation of `PinnedInputs`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularMirrorBand

open StatMech.Ising.Scaling.AngularInduction StatMech.Ising.Scaling.Law.SepBlock
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Transfer

/--
info: 'StatMech.Ising.Scaling.AngularInduction.bandSep_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bandSep_density

/--
info: 'StatMech.Ising.Scaling.AngularInduction.tendsto_tentAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_tentAvg

/--
info: 'StatMech.Ising.Scaling.AngularInduction.isingMoment_rotTents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingMoment_rotTents

/-- The band form of the even-order moments, as the angular induction produces it from `extBand`
in the pinned inputs, gives the band form of the density at every separated point. -/
theorem band_density_of_extBand {d : ℕ} [StatMech.Ising.Scaling.MomentScales d]
    (hd : 2 < d) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j)
    (A : PinnedInputs hd S hij) (m : ℕ)
    (hQ : ∀ c : TwoConfig d m i j, ∃ c0 c4 cm4 : ℂ, ∀ x : ℝ, evenQ hij S m c x =
      c0 + c4 * Complex.exp (4 * Complex.I * x) + cm4 * Complex.exp (-4 * Complex.I * x))
    {x₀ : Fin (2 * m + 2) → Fin d → ℝ} (hx₀ : x₀ ∈ sepSet d (2 * m + 2)) :
    ∃ c0 c4 cm4 : ℂ, ∀ θ : ℝ, ((S (2 * m + 2) fun l => planeRot i j θ (x₀ l) : ℝ) : ℂ) =
      c0 + c4 * Complex.exp (4 * Complex.I * θ) + cm4 * Complex.exp (-4 * Complex.I * θ) :=
  bandSep_density hd hij (hS _) (A.extBand m hQ) hx₀

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularMirrorBand
