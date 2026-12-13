/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA00aaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA00aaIso0

/-!
# Mixed Iso (Final) for `[0.512,0.51275]x[1.3575,1.359375]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `m7bbha_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_00aa_iso_0_1 :
    m7bbha_00aa_isoCellOk 0 1 = true := by decide +kernel

theorem m7bbha_00aa_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s35_scale 11 35 s35_sqrt2I s35_roots
      m7bbha_00aa_m11 m7bbha_00aa_m12 m7bbha_00aa_m22
      m7bbha_00aa_pPos m7bbha_00aa_pNeg
      4096 4102 10860 10875 8000 48 1 24 48 1 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact m7bbha_00aa_iso_0_0
    | 1 => exact m7bbha_00aa_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
