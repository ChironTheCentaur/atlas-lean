/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepShrinkBand
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepAnalytic

/-!
# `extConst` and `extBand` for the 3D Ising separated density

The fields `extConst` and `extBand` of `PinnedInputs` (#1202) for the separated density
`SepDensity.S` of the critical 3D Ising limit, with no hypothesis on `S`: the separated-density
representation comes from `CutDecay.rawDiffBound_holds` and real analyticity from
`SepAnalytic.analyticOnNhd_S` (#1213). `extBand_ising` keeps `EvenQBounded` as its one named
hypothesis.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.SepExtension

open Complex
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.LatticeReflection

/-- The separated density of the critical 3D Ising limit, at every order. -/
noncomputable abbrev isingS [MomentScales 3] : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ :=
  fun n => SepDensity.S (by norm_num : 2 < 3) n

theorem isSepDensity_isingS [MomentScales 3]
    (n : ℕ) : IsSepDensity (by norm_num : 2 < 3) n (isingS n) :=
  ⟨SepDensity.continuousOn_S _ (CutDecay.rawDiffBound_holds n), fun _ hδ _ hA _ ht htA =>
    SepDensity.sepRep _ (CutDecay.rawDiffBound_holds n) hδ hA ht htA⟩

/-- **`extConst` for the 3D Ising limit**, unconditional. -/
theorem extConst_ising [MomentScales 3] {i j : Fin 3} (hij : i ≠ j) :
    ∀ m : ℕ, (∀ c : OddConfig 3 m i j, ∀ x : ℝ, oddQ hij isingS m c x = oddQ hij isingS m c 0) →
      RotInvariantSep (isingMoment (by norm_num : 2 < 3)) (coordRot hij).rot (2 * m + 1) :=
  extConst_pinned _ isingS isSepDensity_isingS SepAnalytic.analyticOnNhd_S hij

/-- **`extBand` for the 3D Ising limit**, from the uniform bound `EvenQBounded` only. -/
theorem extBand_ising [MomentScales 3] {i j : Fin 3} (hij : i ≠ j) (hB : EvenQBounded hij isingS) :
    ∀ m : ℕ, (∀ c : TwoConfig 3 m i j, ∃ c0 c4 cm4 : ℂ, ∀ x : ℝ,
      evenQ hij isingS m c x = c0 + c4 * exp (4 * I * x) + cm4 * exp (-4 * I * x)) →
      BandSep (isingMoment (by norm_num : 2 < 3)) (coordRot hij) (2 * m + 2) :=
  extBand_pinned _ isingS isSepDensity_isingS SepAnalytic.analyticOnNhd_S hij hB

end StatMech.Ising.Scaling.SepExtension
