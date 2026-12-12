/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD1Core

/-!
# Mixed Isolated Block Chunk 0 for `[0.5145, 0.5170] x [0.5050, 0.5200]` (`P46-C2b-7`)

Iso cells `(0, 0)..(0, 1)` for `lm6LoAD1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm6LoAD1_iso_0_0 :
    lm6LoAD1_isoCellOk 0 0 = true := by decide +kernel
theorem lm6LoAD1_iso_0_1 :
    lm6LoAD1_isoCellOk 0 1 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
