/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A02babaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A02babaaCone0

/-!
# Mixed Cone (Final) for `[0.517613,0.517656]x[1.3975,1.397625]` (`P46-C2b-7`)

Cone slices `[6..7]` for `b6r2a_02babaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_02babaa_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_hσI b6r2a_02babaa_heI
      b6r2a_02babaa_m11 b6r2a_02babaa_m12 b6r2a_02babaa_m22
      (2048) (2192) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2a_02babaa_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_heI
      b6r2a_02babaa_pPos (2048) (2192) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2a_02babaa_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_heI
      b6r2a_02babaa_pNeg (2048) (2192) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2a_02babaa_cE_7 :
    allPsdConeSliceC3 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_hσI b6r2a_02babaa_heI
      b6r2a_02babaa_m11 b6r2a_02babaa_m12 b6r2a_02babaa_m22
      (2192) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2a_02babaa_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_heI
      b6r2a_02babaa_pPos (2192) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2a_02babaa_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_heI
      b6r2a_02babaa_pNeg (2192) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r2a_02babaa_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_hσI b6r2a_02babaa_heI
      b6r2a_02babaa_m11 b6r2a_02babaa_m12 b6r2a_02babaa_m22
      48 3200 1 b6r2a_02babaa_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r2a_02babaa_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r2a_02babaa_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r2a_02babaa_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r2a_02babaa_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6r2a_02babaa_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6r2a_02babaa_cE_5 <|
  allPsdConePartitionC3_cons (by decide) b6r2a_02babaa_cE_6 <|
  allPsdConePartitionC3_pair (by decide) b6r2a_02babaa_cE_7
theorem b6r2a_02babaa_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_heI
      b6r2a_02babaa_pPos 48 3200 1 b6r2a_02babaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cP_6 <|
  allNonnegConePartitionQ2_pair (by decide) b6r2a_02babaa_cP_7
theorem b6r2a_02babaa_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r2a_02babaa_hsI b6r2a_02babaa_heI
      b6r2a_02babaa_pNeg 48 3200 1 b6r2a_02babaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2a_02babaa_cN_6 <|
  allNonnegConePartitionQ2_pair (by decide) b6r2a_02babaa_cN_7

end Bootstrap3D
end Criticality
end Ising
end StatMech
