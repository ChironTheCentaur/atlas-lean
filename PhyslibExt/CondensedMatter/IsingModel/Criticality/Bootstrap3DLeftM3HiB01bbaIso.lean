/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbaIso2

/-!
# Mixed Isolated Block (Final) for `[0.5060, 0.5090] x [1.134375, 1.1421875]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `lm3HiB01bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB01bba_iso_1_1 :
    lm3HiB01bba_isoCellOk 1 1 = true := by decide +kernel

theorem lm3HiB01bba_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm3HiB01bba_m11 lm3HiB01bba_m12 lm3HiB01bba_m22
      lm3HiB01bba_pPos lm3HiB01bba_pNeg
      8096 8144 18150 18275 16000 32 1 16 32 2 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm3HiB01bba_iso_0_0
    | 1 => exact lm3HiB01bba_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact lm3HiB01bba_iso_1_0
    | 1 => exact lm3HiB01bba_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
