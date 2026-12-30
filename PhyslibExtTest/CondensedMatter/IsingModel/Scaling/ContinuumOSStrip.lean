/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSStrip

/-! Tests for `StripDerivative` and `ContinuumOSStrip` (rung M4c, part a): the derivative law
passes through the `lem:wide` continuation, and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSStrip

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.WideStrip

/-- Sanity: for the trivial group `U ≡ 1` every vector pairs with `0`. -/
example (v : ℂ) : DerivPair (fun _ => (1 : ℂ →L[ℂ] ℂ)) v 0 := fun s => by
  simpa using hasDerivAt_const s v

/-- Necessity control: a derivative pair determines its second entry (derivatives are unique),
so `DerivPair U v w` and `DerivPair U v w'` force `U 0 w = U 0 w'`. -/
example {U : ℝ → ℂ →L[ℂ] ℂ} {v w w' : ℂ} (h : DerivPair U v w) (h' : DerivPair U v w') :
    U 0 w = U 0 w' :=
  (h 0).unique (h' 0)

/-- The Ising derivative law on strip vectors in the diagonal frame of `ℤ³`. -/
example [StatMech.Ising.Scaling.MomentScales 3]
    {C C' r ρ₀ : ℝ} {D D' : ℝ → ℕ → isingSum true} (hD : StripData C ρ₀ r D)
    (hD' : StripData C' ρ₀ r D')
    (h : ∀ x, |x| < r → ∀ k, DerivPair (isingU diagF3) (D x k) (D' x k))
    {z : ℂ} (hz : |z.re| < r) (y : ℝ) :
    HasDerivAt (fun y => isingU diagF3 y (stripExt ρ₀ D z))
      (isingU diagF3 y (stripExt ρ₀ D' z)) y :=
  hasDerivAt_isingU_stripExt diagF3 hD hD' h hz y

/--
info: 'StatMech.Ising.Scaling.WideStrip.DerivPair.of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DerivPair.of_tendsto

/--
info: 'StatMech.Ising.Scaling.WideStrip.DerivPair.tshift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DerivPair.tshift

/--
info: 'StatMech.Ising.Scaling.WideStrip.StripData.derivPair_stripExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StripData.derivPair_stripExt

/--
info: 'StatMech.Ising.Scaling.Transfer.derivPair_tanU_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms derivPair_tanU_hvec

/--
info: 'StatMech.Ising.Scaling.Transfer.hasDerivAt_isingU_stripExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_isingU_stripExt

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSStrip
