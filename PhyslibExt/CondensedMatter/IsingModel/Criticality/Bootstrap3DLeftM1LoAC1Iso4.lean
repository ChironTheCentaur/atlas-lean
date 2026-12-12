/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Core

/-!
# Mixed Isolated Block Chunk 4 for `[0.5010, 0.5030] x [0.5000, 0.5050]` (`P46-C2b-7`)

Iso cells `(2, 0)..(2, 3)` for `lm1LoAC1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1LoAC1_iso_2_0 :
    lm1LoAC1_isoCellOk 2 0 = true := by decide +kernel
theorem lm1LoAC1_iso_2_1 :
    lm1LoAC1_isoCellOk 2 1 = true := by decide +kernel
theorem lm1LoAC1_iso_2_2 :
    lm1LoAC1_isoCellOk 2 2 = true := by decide +kernel
theorem lm1LoAC1_iso_2_3 :
    lm1LoAC1_isoCellOk 2 3 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
