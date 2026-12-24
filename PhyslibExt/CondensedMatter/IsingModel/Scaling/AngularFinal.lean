/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPinned
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensityHolds
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPeriod
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepShrinkIsing
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepUniformHolds

/-!
# The 3D Ising rotation-invariance theorem with only the pinned inputs left

`isingSepDensity n` is a separated density of the 3D Ising limit at order `n`, from the
unconditional `separatedDensity_zero_holds` (#1198). `momentRotInv_ising3` is
`momentRotInv_all_pinned` with this density plugged in: its only hypotheses are the pinned
angular inputs `PinnedInputs` in every coordinate plane.

`PinnedOpen` lists the pinned inputs that are still open: eq.(one), eq.(two) and the two-mirror
data. The periods are proved (#1218), `extConst` and `extBand` are proved (#1223), the latter from
`EvenQBounded`, which `evenQBounded_ising` proves from Newman's Gaussian bound (#1232, #1236) and
the centre-test condition `TwoConfig.f_perp`. `pinnedInputs_of_open` assembles `PinnedInputs`
from them, so the field statements are checked against `AngularInputs` by the kernel.
`momentRotInv_ising3_open` is the headline with only the open inputs as hypotheses.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.AngularInduction

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law.SepBlock
open StatMech.Ising.Scaling.SepDensity

/-- `2 < 3`. -/
theorem two_lt_three : 2 < 3 := by norm_num

/-- The separated density of the 3D Ising limit at order `n`: `SepDensity.S` (#1198), the
density that `SepAnalytic` proves real analytic and #1223's extension steps use. -/
noncomputable abbrev isingSepDensity [MomentScales 3] (n : ℕ) : (Fin n → Fin 3 → ℝ) → ℝ :=
  StatMech.Ising.Scaling.SepExtension.isingS n

theorem isSepDensity_isingSepDensity [MomentScales 3] (n : ℕ) :
    IsSepDensity two_lt_three n (isingSepDensity n) :=
  StatMech.Ising.Scaling.SepExtension.isSepDensity_isingS n

/-- In `d = 3` every coordinate plane has a third axis, so even orders are not vacuous either. -/
theorem twoConfig_nonzero_three {i j : Fin 3} (hij : i ≠ j) (m : ℕ) :
    ∃ c : TwoConfig 3 m i j, (∀ l, c.gm.g l ≠ 0) ∧ (∀ l, c.gp.g l ≠ 0) ∧
      (fun z => c.ρ (z i, z j) * c.fm z) ≠ 0 ∧ (fun z => c.ρ (z i, z j) * c.fp z) ≠ 0 := by
  have h3 : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := h3 i j hij
  exact twoConfig_nonzero hij hki hkj m

/-- **Rotation invariance of the 3D Ising limit** (`LatticeDefect.MomentRotInv`, all orders),
from the pinned angular inputs in every coordinate plane, for the density of #1198. -/
theorem momentRotInv_ising3 [MomentScales 3]
    (A : ∀ (i j : Fin 3) (hij : i ≠ j), PinnedInputs two_lt_three isingSepDensity hij) :
    ∀ k, MomentRotInv two_lt_three k :=
  momentRotInv_all_pinned two_lt_three isingSepDensity isSepDensity_isingSepDensity A

/-- **The pinned inputs still open** in the plane `(i, j)`, for the 3D Ising density. -/
structure PinnedOpen [MomentScales 3] {i j : Fin 3} (hij : i ≠ j) : Prop where
  eqOne : ∀ m : ℕ, RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m) →
    ∀ c : OddConfig 3 m i j,
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = oddQ hij isingSepDensity m c x) ∧
      ∃ Y : ℕ → ℝ, Filter.Tendsto Y Filter.atTop Filter.atTop ∧ ContourGrowth F (2 * qiuμ) Y
  eqTwo : ∀ m : ℕ, RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m) →
    ∀ c : TwoConfig 3 m i j,
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = evenQ hij isingSepDensity m c x) ∧
      ∃ Y : ℕ → ℝ, Filter.Tendsto Y Filter.atTop Filter.atTop ∧ ContourGrowth F (4 * qiuμ) Y
  mirror : ∀ m : ℕ, BandSep (isingMoment two_lt_three) (coordRot hij) (2 * m + 2) →
    MirrorData (isingMoment two_lt_three) (coordRot hij) (2 * m + 2)

/-- **`EvenQBounded` for the 3D Ising density**, unconditionally: #1232's `evenQBounded_S_holds`
(Gaussian bound #1236), with its perp-disjointness hypothesis from `TwoConfig.f_perp`. -/
theorem evenQBounded_ising [MomentScales 3]
    {i j : Fin 3} (hij : i ≠ j) : EvenQBounded hij isingSepDensity := by
  have e : (coordFrame hij).perp = axisPart i j := funext (coordFrame_perp hij)
  exact StatMech.Ising.Scaling.SepUniform.evenQBounded_S_holds hij fun m c => by
    rw [e]; exact c.f_perp

/-- The open inputs plus the proved periods (#1218) and extension steps (#1223) are the pinned
inputs. -/
theorem pinnedInputs_of_open [MomentScales 3] {i j : Fin 3} {hij : i ≠ j} (P : PinnedOpen hij) :
    PinnedInputs two_lt_three isingSepDensity hij where
  eqOne := P.eqOne
  eqTwo := P.eqTwo
  perOdd := perOdd_holds hij two_lt_three isSepDensity_isingSepDensity
  perEven := perEven_holds hij two_lt_three isSepDensity_isingSepDensity
  extConst := StatMech.Ising.Scaling.SepExtension.extConst_ising hij
  extBand := StatMech.Ising.Scaling.SepExtension.extBand_ising hij (evenQBounded_ising hij)
  mirror := P.mirror

/-- **Rotation invariance of the 3D Ising limit** from the inputs that are still open. -/
theorem momentRotInv_ising3_open [MomentScales 3]
    (P : ∀ (i j : Fin 3) (hij : i ≠ j), PinnedOpen hij) :
    ∀ k, MomentRotInv two_lt_three k :=
  momentRotInv_ising3 fun i j hij => pinnedInputs_of_open (P i j hij)

end StatMech.Ising.Scaling.AngularInduction
