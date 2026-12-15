/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C00aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C00aIso0

/-!
# Mixed Iso (Final) for `[0.517,0.517175]x[1.399,1.3992]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `b6r5c_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_00a_iso_0_1 :
    b6r5c_00a_isoCellOk 0 1 = true := by decide +kernel

theorem b6r5c_00a_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s35_scale 11 35 s35_sqrt2I s35_roots
      b6r5c_00a_m11 b6r5c_00a_m12 b6r5c_00a_m22
      b6r5c_00a_pPos b6r5c_00a_pNeg
      20680 20687 55960 55968 40000 48 1 24 48 1 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact b6r5c_00a_iso_0_0
    | 1 => exact b6r5c_00a_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
