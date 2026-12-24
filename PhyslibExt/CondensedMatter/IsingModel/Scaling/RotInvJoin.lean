/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepStrip
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepStrip

/-!
# Rotation invariance of the 3D Ising limit moments

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587).
Eq. `(one)` is `eqOne_ising`, eq. `(two)` is `eqTwo_smooth`; both take rotation invariance at the
lower order, which the angular induction `momentRotInv_ising3_eq` supplies. This file joins them.

* `pinnedEq_ising`: both estimates `PinnedEq hij`, no hypotheses;
* `momentRotInv_ising3_holds`: **`MomentRotInv` at every order in dimension 3, no hypotheses.**

What the theorem says: the moments `isingMoment` of the critical nearest-neighbour Ising model on
`ℤ³` along the fixed subsequence `isingSubseq` of scales are invariant under every orthogonal
matrix, for continuous box-supported tests whose supports are pairwise at positive distance. The
scales of `isingSubseq` are chosen spread (`SpreadScale`), so these moments are not all zero
(`Scaling.RotInvNonzero`). It
does not say that the limit is independent of the subsequence, and it does not cover tests with
touching supports.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.AngularInduction

/-- Both estimates in the plane `(i, j)`, with no hypotheses. -/
theorem pinnedEq_ising {i j : Fin 3} (hij : i ≠ j) : PinnedEq hij where
  eqOne := Law.SepBlock.eqOne_ising hij
  eqTwo _ hm c := eqTwo_smooth hij hm c c.gm.smooth c.gp.smooth

/-- **Rotation invariance of the 3D Ising limit moments** at every order, no hypotheses. -/
theorem momentRotInv_ising3_holds : ∀ k, MomentRotInv two_lt_three k :=
  momentRotInv_ising3_eq fun _ _ hij => pinnedEq_ising hij

end StatMech.Ising.Scaling.Law.TwoSep
