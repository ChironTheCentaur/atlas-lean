/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaCore

/-!
# Mixed Iso Chunk 11 for `[0.516875,0.517]x[1.4,1.400125]` (`P46-C2b-7`)

Iso cells `(1, 3)..(1, 3)` for `m9t09_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t09_04bbaba_iso_1_3 :
    m9t09_04bbaba_isoCellOk 1 3 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
