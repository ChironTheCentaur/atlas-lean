/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baIso0

/-!
# Mixed Isolated Block (Final) for `[0.5000, 0.5030] x [0.9750, 0.9875]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `lm1Hi01ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi01ba_iso_0_1 :
    lm1Hi01ba_isoCellOk 0 1 = true := by decide +kernel

theorem lm1Hi01ba_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      1000 1006 1950 1975 2000 36 1 18 36 1 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1Hi01ba_iso_0_0
    | 1 => exact lm1Hi01ba_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
