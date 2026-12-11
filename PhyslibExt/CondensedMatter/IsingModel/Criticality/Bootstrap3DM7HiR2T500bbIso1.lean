/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T500bbCore

/-!
# Mixed Iso Chunk 1 for `[0.514625,0.515]x[1.371375,1.372]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `m7hr2t5_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m7hr2t5_00bb_iso_0_1 :
    m7hr2t5_00bb_isoCellOk 0 1 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
