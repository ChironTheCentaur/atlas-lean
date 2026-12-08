/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Core

/-!
# Mixed Isolated Block Chunk 2 for `[0.5060, 0.5090] x [0.8000, 0.8500]` (`P46-C2b-7`)

Iso cells `(2, 0)..(2, 4)` for `lm3LoB02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3LoB02_iso_2_0 :
    lm3LoB02_isoCellOk 2 0 = true := by decide +kernel
theorem lm3LoB02_iso_2_1 :
    lm3LoB02_isoCellOk 2 1 = true := by decide +kernel
theorem lm3LoB02_iso_2_2 :
    lm3LoB02_isoCellOk 2 2 = true := by decide +kernel
theorem lm3LoB02_iso_2_3 :
    lm3LoB02_isoCellOk 2 3 = true := by decide +kernel
theorem lm3LoB02_iso_2_4 :
    lm3LoB02_isoCellOk 2 4 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
