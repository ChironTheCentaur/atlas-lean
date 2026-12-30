/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularFinal
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorData

/-!
# The 3D Ising rotation-invariance theorem from eq.(one) and eq.(two) alone

`AngularFinal.PinnedOpen` has three fields: eq.(one), eq.(two) and the two-mirror data. The
two-mirror data is `mirror_ising` (#1228, `AngularMirrorData`), which imports `AngularFinal`, so
the closing step lives here. `PinnedEq` holds the two remaining fields, copied from `PinnedOpen`;
`pinnedOpen_of_eq` checks them against `PinnedOpen` in the kernel. `momentRotInv_ising3_eq` is
the headline with only eq.(one) and eq.(two) as hypotheses.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.AngularInduction

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law.SepBlock
open StatMech.Ising.Scaling.SepDensity

/-- **The inputs still open** in the plane `(i, j)`: eq.(one) and eq.(two). -/
structure PinnedEq [MomentScales 3] {i j : Fin 3} (hij : i ≠ j) : Prop where
  eqOne : ∀ m : ℕ, RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m) →
    ∀ c : OddConfig 3 m i j,
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = oddQ hij isingSepDensity m c x) ∧
      ∃ Y : ℕ → ℝ, Filter.Tendsto Y Filter.atTop Filter.atTop ∧ ContourGrowth F (2 * qiuμ) Y
  eqTwo : ∀ m : ℕ, RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m) →
    ∀ c : TwoConfig 3 m i j,
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = evenQ hij isingSepDensity m c x) ∧
      ∃ Y : ℕ → ℝ, Filter.Tendsto Y Filter.atTop Filter.atTop ∧ ContourGrowth F (4 * qiuμ) Y

/-- eq.(one), eq.(two) and the two-mirror data of #1228 are `PinnedOpen`. -/
theorem pinnedOpen_of_eq [MomentScales 3]
    {i j : Fin 3} {hij : i ≠ j} (P : PinnedEq hij) : PinnedOpen hij where
  eqOne := P.eqOne
  eqTwo := P.eqTwo
  mirror := mirror_ising hij

/-- **Rotation invariance of the 3D Ising limit** from eq.(one) and eq.(two) in every plane. -/
theorem momentRotInv_ising3_eq [MomentScales 3] (P : ∀ (i j : Fin 3) (hij : i ≠ j), PinnedEq hij) :
    ∀ k, MomentRotInv two_lt_three k :=
  momentRotInv_ising3_open fun i j hij => pinnedOpen_of_eq (P i j hij)

end StatMech.Ising.Scaling.AngularInduction
