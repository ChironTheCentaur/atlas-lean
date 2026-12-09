/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Core

/-!
# Mixed Isolated Block Chunk 3 for `[0.5010, 0.5030] x [0.5000, 0.5050]` (`P46-C2b-7`)

Iso cells `(1, 4)..(1, 7)` for `lm1LoAC1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1LoAC1_iso_1_4 :
    lm1LoAC1_isoCellOk 1 4 = true := by decide +kernel
theorem lm1LoAC1_iso_1_5 :
    lm1LoAC1_isoCellOk 1 5 = true := by decide +kernel
theorem lm1LoAC1_iso_1_6 :
    lm1LoAC1_isoCellOk 1 6 = true := by decide +kernel
theorem lm1LoAC1_iso_1_7 :
    lm1LoAC1_isoCellOk 1 7 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
