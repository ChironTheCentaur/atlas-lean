/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppModel
public import Mathlib

/-!
# Tests for `Scaling.LawSuppModel`

Axiom audit of the headlines, and a use check: the chart vectors of a test tower are in the domain
of `chartToLawEₗᵢ` with no hypothesis beyond `IsSuppDense`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSuppModel

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling

/-- Use check: the norm of a chart vector is preserved by the repaired map. -/
example {d : ℕ} [MomentScales d] [hd : Fact (2 < d)] {c : ChartMirror d} {T : TestFamily d}
    (F : Law.FamilyReflection T c.real) (hT : LawL4.IsSuppDense T c.real) {B k : ℕ}
    (Tw : TestTower c.real B k) (a : Fin k → ℕ) (s : ℝ) :
    ‖chartToLawEₗᵢ F hT (towerVec (isingMoment hd.out) Tw a s)‖ =
      ‖towerVec (isingMoment hd.out) Tw a s‖ :=
  (chartToLawEₗᵢ F hT).norm_map _

/--
info: 'StatMech.Ising.Scaling.Law.suppOS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms suppOS

/--
info: 'StatMech.Ising.Scaling.Law.isingVec_mem_suppOS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingVec_mem_suppOS

/--
info: 'StatMech.Ising.Scaling.Law.exists_famMono_near_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_famMono_near_supp

/--
info: 'StatMech.Ising.Scaling.Law.isingVec_mem_range_of_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingVec_mem_range_of_supp

/--
info: 'StatMech.Ising.Scaling.Law.suppOS_le_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms suppOS_le_range

/--
info: 'StatMech.Ising.Scaling.Law.toLawSuppₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toLawSuppₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.toLawSuppₗᵢ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toLawSuppₗᵢ_eq

/--
info: 'StatMech.Ising.Scaling.Law.toLawSuppₗᵢ_isingVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toLawSuppₗᵢ_isingVec

/--
info: 'StatMech.Ising.Scaling.Law.inner_toLawSuppₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_toLawSuppₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.inner_toLawSuppₗᵢ_isingVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_toLawSuppₗᵢ_isingVec

/--
info: 'StatMech.Ising.Scaling.Law.cToIsingOSₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cToIsingOSₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.cToIsingOSₗᵢ_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cToIsingOSₗᵢ_hvec

/--
info: 'StatMech.Ising.Scaling.Law.cToIsingOSₗᵢ_mem_suppOS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cToIsingOSₗᵢ_mem_suppOS

/--
info: 'StatMech.Ising.Scaling.Law.cToSuppₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cToSuppₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.chartToLawEₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLawEₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.chartToLawEₗᵢ_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLawEₗᵢ_hvec

/--
info: 'StatMech.Ising.Scaling.Law.inner_chartToLawEₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_chartToLawEₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.chartToLawEₗᵢ_towerVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLawEₗᵢ_towerVec

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSuppModel
