/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepStrip
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqTwoFrame

/-!
# Rotation invariance of the 3D Ising limit from the strip vectors of eq. `(two)`

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587).
Eq. `(one)` is `eqOne_ising`, eq. `(two)` is `eqTwo_all_of_strip` from the strip vectors
`EvenStrips` of its outer tests. This file joins the two.

* `EvenStripsHold hij`: the strip vectors of eq. `(two)` exist in the plane `(i, j)`, at every
  order, given rotation invariance at the lower order;
* `pinnedEq_of_evenStrips`: both estimates `PinnedEq hij` from `EvenStripsHold hij`;
* `momentRotInv_ising3_of_evenStrips`: **rotation invariance of the 3D Ising limit** at every order
  from `EvenStripsHold` in every coordinate plane.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.AngularInduction
open scoped ContDiff Real

/-- **The strip vectors of eq. `(two)` exist** in the plane `(i, j)`: the hypothesis of
`eqTwo_all_of_strip`, word for word. -/
def EvenStripsHold {i j : Fin 3} (hij : i ≠ j) : Prop :=
  ∀ m : ℕ, RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m) →
    ∀ (cfg : TwoConfig 3 m i j) (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l))
      (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l)),
      ∃ (r : ℝ) (hr : r < 1) (P : PlanarDensity r) (X : OffsetCut r),
      ∀ s > 0, ∃ (cs : ℝ) (h0 : 0 < cs) (h8 : cs ≤ 1 / 8), cs ≤ s ∧
        EvenStrips (hij := hij) cfg hgm hgp hr P X (π / 24) (3 * π / 8) (pinnedScales h0 h8)

/-- Both estimates in the plane `(i, j)` from the strip vectors of eq. `(two)`. -/
theorem pinnedEq_of_evenStrips {i j : Fin 3} (hij : i ≠ j) (W : EvenStripsHold hij) :
    PinnedEq hij where
  eqOne := Law.SepBlock.eqOne_ising hij
  eqTwo m hm c := eqTwo_all_of_strip hij W m hm c c.gm.smooth c.gp.smooth

/-- **Rotation invariance of the 3D Ising limit** at every order, from the strip vectors of
eq. `(two)` in every coordinate plane. -/
theorem momentRotInv_ising3_of_evenStrips
    (W : ∀ (i j : Fin 3) (hij : i ≠ j), EvenStripsHold hij) :
    ∀ k, MomentRotInv two_lt_three k :=
  momentRotInv_ising3_eq fun i j hij => pinnedEq_of_evenStrips hij (W i j hij)

end StatMech.Ising.Scaling.Law.TwoSep
