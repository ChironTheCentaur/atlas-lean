/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaCore

/-!
# Mixed Isolated Block Chunk 12 for `[0.5060, 0.5075] x [1.142187, 1.150000]` (`P46-C2b-7`)

Iso cells `(3, 0)..(3, 0)` for `lm3HiB01bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3HiB01bbba_iso_3_0 :
    lm3HiB01bbba_isoCellOk 3 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
