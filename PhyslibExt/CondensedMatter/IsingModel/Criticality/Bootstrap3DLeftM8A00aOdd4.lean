/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00aCore

/-!
# Mixed Odd Chunk 4 for `[0.515,0.516]x[1.2,1.2025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8a_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_00a_od4_0 :
    m8a_00a_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_1 :
    m8a_00a_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_2 :
    m8a_00a_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_3 :
    m8a_00a_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_4 :
    m8a_00a_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_5 :
    m8a_00a_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_6 :
    m8a_00a_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_7 :
    m8a_00a_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_8 :
    m8a_00a_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_9 :
    m8a_00a_odBoxOk 4
      ⟨177, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_10 :
    m8a_00a_odBoxOk 4
      ⟨179, 181, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_11 :
    m8a_00a_odBoxOk 4
      ⟨181, 183, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_12 :
    m8a_00a_odBoxOk 4
      ⟨183, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_13 :
    m8a_00a_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_14 :
    m8a_00a_odBoxOk 4
      ⟨187, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_15 :
    m8a_00a_odBoxOk 4
      ⟨189, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_16 :
    m8a_00a_odBoxOk 4
      ⟨191, 193, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_17 :
    m8a_00a_odBoxOk 4
      ⟨193, 195, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_18 :
    m8a_00a_odBoxOk 4
      ⟨195, 197, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_19 :
    m8a_00a_odBoxOk 4
      ⟨197, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_20 :
    m8a_00a_odBoxOk 4
      ⟨199, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_21 :
    m8a_00a_odBoxOk 4
      ⟨201, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_22 :
    m8a_00a_odBoxOk 4
      ⟨205, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_23 :
    m8a_00a_odBoxOk 4
      ⟨209, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_24 :
    m8a_00a_odBoxOk 4
      ⟨213, 217, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_25 :
    m8a_00a_odBoxOk 4
      ⟨217, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_26 :
    m8a_00a_odBoxOk 4
      ⟨221, 225, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_27 :
    m8a_00a_odBoxOk 4
      ⟨225, 229, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_28 :
    m8a_00a_odBoxOk 4
      ⟨229, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_29 :
    m8a_00a_odBoxOk 4
      ⟨237, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_30 :
    m8a_00a_odBoxOk 4
      ⟨245, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_31 :
    m8a_00a_odBoxOk 4
      ⟨253, 261, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_32 :
    m8a_00a_odBoxOk 4
      ⟨261, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_33 :
    m8a_00a_odBoxOk 4
      ⟨269, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_34 :
    m8a_00a_odBoxOk 4
      ⟨277, 285, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_35 :
    m8a_00a_odBoxOk 4
      ⟨285, 293, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_36 :
    m8a_00a_odBoxOk 4
      ⟨293, 301, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_37 :
    m8a_00a_odBoxOk 4
      ⟨301, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_38 :
    m8a_00a_odBoxOk 4
      ⟨317, 333, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_39 :
    m8a_00a_odBoxOk 4
      ⟨333, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_40 :
    m8a_00a_odBoxOk 4
      ⟨349, 365, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_41 :
    m8a_00a_odBoxOk 4
      ⟨365, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_42 :
    m8a_00a_odBoxOk 4
      ⟨381, 397, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_43 :
    m8a_00a_odBoxOk 4
      ⟨397, 413, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_44 :
    m8a_00a_odBoxOk 4
      ⟨413, 429, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_45 :
    m8a_00a_odBoxOk 4
      ⟨429, 461, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_46 :
    m8a_00a_odBoxOk 4
      ⟨461, 493, 32, 34, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_47 :
    m8a_00a_odBoxOk 4
      ⟨493, 525, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_48 :
    m8a_00a_odBoxOk 4
      ⟨525, 557, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_49 :
    m8a_00a_odBoxOk 4
      ⟨557, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_50 :
    m8a_00a_odBoxOk 4
      ⟨589, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_51 :
    m8a_00a_odBoxOk 4
      ⟨621, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_52 :
    m8a_00a_odBoxOk 4
      ⟨653, 717, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_53 :
    m8a_00a_odBoxOk 4
      ⟨717, 781, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_54 :
    m8a_00a_odBoxOk 4
      ⟨781, 845, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_55 :
    m8a_00a_odBoxOk 4
      ⟨845, 909, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_56 :
    m8a_00a_odBoxOk 4
      ⟨909, 973, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_57 :
    m8a_00a_odBoxOk 4
      ⟨973, 1037, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_58 :
    m8a_00a_odBoxOk 4
      ⟨1037, 1101, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_59 :
    m8a_00a_odBoxOk 4
      ⟨1101, 1229, 32, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_60 :
    m8a_00a_odBoxOk 4
      ⟨1229, 1357, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_61 :
    m8a_00a_odBoxOk 4
      ⟨1357, 1485, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00a_od4_62 :
    m8a_00a_odBoxOk 4
      ⟨1485, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8a_00a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00a_pPos m8a_00a_pNeg m8a_00a_pPosCol m8a_00a_pNegCol
      1030 1032 2400 2405 2000 4
      48 1 5 1 m8a_00a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00a_od4_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
