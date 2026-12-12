/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbaCore

/-!
# Mixed Isolated Block Chunk 0 for `[0.5060, 0.5090] x [1.134375, 1.1421875]` (`P46-C2b-7`)

Iso cells `(0, 0)..(0, 0)` for `lm3HiB01bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3HiB01bba_iso_0_0 :
    lm3HiB01bba_isoCellOk 0 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
