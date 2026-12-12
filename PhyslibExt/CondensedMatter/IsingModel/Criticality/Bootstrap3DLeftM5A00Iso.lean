/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A00Iso0

/-!
# Mixed Iso (Final) for `[0.509,0.5105]x[1.15,1.16]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `m5a_00` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_00_iso_0_1 :
    m5a_00_isoCellOk 0 1 = true := by decide +kernel

theorem m5a_00_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s25_scale 9 35 s25_sqrt2I s25_roots
      m5a_00_m11 m5a_00_m12 m5a_00_m22
      m5a_00_pPos m5a_00_pNeg
      1018 1021 2300 2320 2000 40 1 20 40 1 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact m5a_00_iso_0_0
    | 1 => exact m5a_00_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
