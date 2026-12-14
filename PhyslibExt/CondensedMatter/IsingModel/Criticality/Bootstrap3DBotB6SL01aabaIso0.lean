/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaCore

/-!
# Mixed Iso Chunk 0 for `[0.5177,0.517744]x[1.396875,1.397]` (`P46-C2b-7`)

Iso cells `(0, 0)..(0, 0)` for `b6sl_01aaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6sl_01aaba_iso_0_0 :
    b6sl_01aaba_isoCellOk 0 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
