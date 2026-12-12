/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34bbCore

/-!
# Mixed Iso Chunk 0 for `[0.51125,0.512]x[1.3225,1.325]` (`P46-C2b-7`)

Iso cells `(0, 0)..(0, 0)` for `m5b_34bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m5b_34bb_iso_0_0 :
    m5b_34bb_isoCellOk 0 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
