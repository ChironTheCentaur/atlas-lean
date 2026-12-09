/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso14

/-!
# Mixed Isolated Block (Final) for `[0.5060, 0.5075] x [1.142187, 1.150000]` (`P46-C2b-7`)

Iso cells `(3, 3)..(3, 3)` for `lm3HiB01bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB01bbba_iso_3_3 :
    lm3HiB01bbba_isoCellOk 3 3 = true := by decide +kernel

theorem lm3HiB01bbba_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm3HiB01bbba_m11 lm3HiB01bbba_m12 lm3HiB01bbba_m22
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      8096 8120 18275 18400 16000 32 1 16 32 4 4 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm3HiB01bbba_iso_0_0
    | 1 => exact lm3HiB01bbba_iso_0_1
    | 2 => exact lm3HiB01bbba_iso_0_2
    | 3 => exact lm3HiB01bbba_iso_0_3
    | _ + 4 => omega
  | 1 =>
    match j with
    | 0 => exact lm3HiB01bbba_iso_1_0
    | 1 => exact lm3HiB01bbba_iso_1_1
    | 2 => exact lm3HiB01bbba_iso_1_2
    | 3 => exact lm3HiB01bbba_iso_1_3
    | _ + 4 => omega
  | 2 =>
    match j with
    | 0 => exact lm3HiB01bbba_iso_2_0
    | 1 => exact lm3HiB01bbba_iso_2_1
    | 2 => exact lm3HiB01bbba_iso_2_2
    | 3 => exact lm3HiB01bbba_iso_2_3
    | _ + 4 => omega
  | 3 =>
    match j with
    | 0 => exact lm3HiB01bbba_iso_3_0
    | 1 => exact lm3HiB01bbba_iso_3_1
    | 2 => exact lm3HiB01bbba_iso_3_2
    | 3 => exact lm3HiB01bbba_iso_3_3
    | _ + 4 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
