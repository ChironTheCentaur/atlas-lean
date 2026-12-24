/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawOS

/-! Tests for `ContinuumLawOS`: the family part of the moment OS space `isingOS` (#1114) and the
reflection space of the limit law carry the same inner products, for a coordinate mirror on
`ℤ³`; axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumLawOS

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law
open MeasureTheory Filter Topology

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- For the mirror `x₀ = 0` on `ℤ³` and any test family closed under it, the `L²` reflection form
of two family monomials is the `isingOS` inner product of #1114. -/
example [MomentScales 3]
    (T : TestFamily 3) (F : FamilyReflection T (ChartMirror.coord (0 : Fin 3)).real)
    (a b : FamMono T (ChartMirror.coord (0 : Fin 3)).real) :
    @inner ℂ _ _ (toLawOSₗᵢ F (hvec a)) (toLawOSₗᵢ F (hvec b)) =
      ((isingMoment (d := 3) (by norm_num) (a.k + b.k) (Fin.append a.toPos.A b.toPos.A)
        (Fin.append (fun i => a.toPos.f i ∘ (ChartMirror.coord (0 : Fin 3)).real.τ) b.toPos.f) :
          ℝ) : ℂ) := by
  rw [inner_lawOS_monomial, inner_isingVec]
  rfl

/-- The same reflection form, computed in `L²` of the law. -/
example [MomentScales 3]
    (T : TestFamily 3) (F : FamilyReflection T (ChartMirror.coord (0 : Fin 3)).real)
    (a b : FamMono T (ChartMirror.coord (0 : Fin 3)).real) :
    @inner ℂ _ _ (lawReflL2 (by norm_num) F (monoL2 (by norm_num) a)) (monoL2 (by norm_num) b) =
      (famKernel T _ (by norm_num) a b : ℂ) :=
  inner_reflL2_monoL2 _ F a b

/--
info: 'StatMech.Ising.Scaling.Law.measurePreserving_lawRefl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_lawRefl

/--
info: 'StatMech.Ising.Scaling.Law.inner_reflL2_monoL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_reflL2_monoL2

/--
info: 'StatMech.Ising.Scaling.Law.toLawOSₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toLawOSₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.toIsingOSₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toIsingOSₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.inner_toLawOS_eq_inner_toIsingOS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_toLawOS_eq_inner_toIsingOS

/--
info: 'StatMech.Ising.Scaling.Law.inner_lawOS_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_lawOS_monomial

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumLawOS
