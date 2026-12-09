/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaIso2

/-!
# Mixed Isolated Block (Final) for `[0.5000, 0.5005] x [1.084375, 1.0900]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `lm1Hi03bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03bbba_iso_1_1 :
    lm1Hi03bbba_isoCellOk 1 1 = true := by decide +kernel

theorem lm1Hi03bbba_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1Hi03bbba_m11 lm1Hi03bbba_m12 lm1Hi03bbba_m22
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      4000 4004 8675 8720 8000 40 1 20 40 2 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1Hi03bbba_iso_0_0
    | 1 => exact lm1Hi03bbba_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact lm1Hi03bbba_iso_1_0
    | 1 => exact lm1Hi03bbba_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
