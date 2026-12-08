/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03aCore

/-!
# Mixed Isolated Block (Final) for `[0.5000, 0.5030] x [1.0450, 1.0675]` (`P46-C2b-7`)

Iso cells `(0, 0)..(0, 0)` for `lm1Hi03a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03a_iso_0_0 :
    lm1Hi03a_isoCellOk 0 0 = true := by decide +kernel

theorem lm1Hi03a_iso_ok :
    checkIsoQuad2FreeScalarSplitSubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1Hi03a_m11 lm1Hi03a_m12 lm1Hi03a_m22
      lm1Hi03a_pPos lm1Hi03a_pNeg
      1000 1006 2090 2135 2000 40 1 20 40 1 1 = true := by
  refine checkIsoQuad2FreeScalarSplitSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1Hi03a_iso_0_0
    | _ + 1 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
