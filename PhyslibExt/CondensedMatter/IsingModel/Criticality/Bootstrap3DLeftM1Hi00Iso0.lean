/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi00Core

/-!
# Mixed Isolated Block Chunk 0 for `[0.5000, 0.5030] x [0.9000, 0.9500]` (`P46-C2b-7`)

Iso cells `(0, 0)..(0, 1)` for `lm1Hi00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1Hi00_iso_0_0 :
    lm1Hi00_isoCellOk 0 0 = true := by decide +kernel
theorem lm1Hi00_iso_0_1 :
    lm1Hi00_isoCellOk 0 1 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
