/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aabCore

/-!
# Mixed Iso Chunk 2 for `[0.5177,0.517787]x[1.3995,1.3996]` (`P46-C2b-7`)

Iso cells `(1, 0)..(1, 0)` for `b6r4b_04aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r4b_04aab_iso_1_0 :
    b6r4b_04aab_isoCellOk 1 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
