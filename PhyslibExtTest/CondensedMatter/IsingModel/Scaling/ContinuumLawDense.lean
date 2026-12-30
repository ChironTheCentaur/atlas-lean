/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawDense

/-! Tests for `ContinuumLawDense`: for a box-dense family the family part is all of `isingOS`,
`isingOS` is isometric to the law's reflection space, a box-dense family exists for the coordinate
mirror on `ℤ³`, and a nonzero cutoff value; axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumLawDense

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law
open MeasureTheory Filter Topology

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- For the mirror `x₀ = 0` on `ℤ³`, some countable test family spans all of `isingOS`. -/
example [MomentScales 3] :
    ∃ T : TestFamily 3, Function.Surjective (toIsingOSₗᵢ T (ChartMirror.coord (0 : Fin 3))) :=
  exists_surjective_toIsingOSₗᵢ _

/-- Every monomial of `isingOS` with arbitrary continuous tests has an image in the law's
reflection space with the moment inner product. -/
example [MomentScales 3]
    (T : TestFamily 3) (F : FamilyReflection T (ChartMirror.coord (0 : Fin 3)).real)
    (hT : T.IsBoxDense (ChartMirror.coord (0 : Fin 3)).real)
    (p q : PosMono (ChartMirror.coord (0 : Fin 3)).real) :
    @inner ℂ _ _ (isingOSLawₗᵢₑ F hT (isingVec _ p))
        (isingOSLawₗᵢₑ F hT (isingVec _ q)) =
      isingMoment (d := 3) (by norm_num) (p.k + q.k) (Fin.append p.A q.A)
        (Fin.append (fun i => p.f i ∘ (ChartMirror.coord (0 : Fin 3)).real.τ) q.f) :=
  inner_isingOSLawₗᵢₑ_isingVec F hT p q

/-- The cutoff is genuinely on: `halfCut 2 1 = 1`, not the zero function. -/
example : halfCut 2 1 = 1 := halfCut_of_one_le (by norm_num)

/-- The cutoff vanishes below the mirror. -/
example : halfCut 5 (-1) = 0 := halfCut_of_nonpos 5 (by norm_num)

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.sub_le_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.sub_le_cube

/--
info: 'StatMech.Ising.Scaling.Law.norm_isingVec_sub_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_isingVec_sub_sq_le

/--
info: 'StatMech.Ising.Scaling.Law.exists_famMono_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_famMono_near

/--
info: 'StatMech.Ising.Scaling.Law.surjective_toIsingOSₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms surjective_toIsingOSₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.surjective_toLawOSₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms surjective_toLawOSₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.isingOSLawₗᵢₑ_isingVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingOSLawₗᵢₑ_isingVec

/--
info: 'StatMech.Ising.Scaling.Law.inner_isingOSLawₗᵢₑ_isingVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_isingOSLawₗᵢₑ_isingVec

/--
info: 'StatMech.Ising.Scaling.Law.isBoxDense_of_cutTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isBoxDense_of_cutTests

/--
info: 'StatMech.Ising.Scaling.Law.exists_isBoxDense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_isBoxDense

/--
info: 'StatMech.Ising.Scaling.Law.exists_surjective_toIsingOSₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_surjective_toIsingOSₗᵢ

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumLawDense
