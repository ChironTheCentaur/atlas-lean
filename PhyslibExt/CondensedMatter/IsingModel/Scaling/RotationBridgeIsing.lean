/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotationBridge
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeDefect

/-!
# `MomentRotInvSep` for the Ising limit gives `LatticeDefect.MomentRotInv`

`momentRotInv_of_momentRotInvSep`: for `M = isingMoment hd`, `MomentRotInvSep` at order `k` is
the weakened `MomentRotInv hd k` of #1172 (separate boxes `A`, `A'`, `δ`-separated supports).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open StatMech.Ising.Scaling.Transfer

variable {d : ℕ}

/-- **The bridge for the Ising limit.** -/
theorem momentRotInv_of_momentRotInvSep [MomentScales d] (hd : 2 < d) {k : ℕ}
    (hS : MomentRotInvSep (isingMoment hd) k) : MomentRotInv hd k :=
  fun O hO => momentRotInv_of_sep (tendsto_isingSubseq hd) (isMomentLimit_isingMoment hd) hS O hO

/-- All orders at once. -/
theorem momentRotInv_all [MomentScales d]
    (hd : 2 < d) (hS : ∀ k, MomentRotInvSep (isingMoment hd) k) :
    ∀ k, MomentRotInv hd k :=
  fun k => momentRotInv_of_momentRotInvSep hd (hS k)

end StatMech.Ising.Scaling.AngularInduction
