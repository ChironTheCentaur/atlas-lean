/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A17baCore

/-!
# Mixed Odd Chunk 4 for `[0.516,0.517]x[1.2075,1.20875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8a_17ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_17ba_od4_0 :
    m8a_17ba_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_1 :
    m8a_17ba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_2 :
    m8a_17ba_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_3 :
    m8a_17ba_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_4 :
    m8a_17ba_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_5 :
    m8a_17ba_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_6 :
    m8a_17ba_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_7 :
    m8a_17ba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_8 :
    m8a_17ba_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_9 :
    m8a_17ba_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_10 :
    m8a_17ba_odBoxOk 4
      ⟨178, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_11 :
    m8a_17ba_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_12 :
    m8a_17ba_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_13 :
    m8a_17ba_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_14 :
    m8a_17ba_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_15 :
    m8a_17ba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_16 :
    m8a_17ba_odBoxOk 4
      ⟨92, 93, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_17 :
    m8a_17ba_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_18 :
    m8a_17ba_odBoxOk 4
      ⟨94, 95, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_19 :
    m8a_17ba_odBoxOk 4
      ⟨95, 96, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_20 :
    m8a_17ba_odBoxOk 4
      ⟨96, 97, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_21 :
    m8a_17ba_odBoxOk 4
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_22 :
    m8a_17ba_odBoxOk 4
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_23 :
    m8a_17ba_odBoxOk 4
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_24 :
    m8a_17ba_odBoxOk 4
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_25 :
    m8a_17ba_odBoxOk 4
      ⟨101, 103, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_26 :
    m8a_17ba_odBoxOk 4
      ⟨103, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_27 :
    m8a_17ba_odBoxOk 4
      ⟨105, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_28 :
    m8a_17ba_odBoxOk 4
      ⟨107, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_29 :
    m8a_17ba_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_30 :
    m8a_17ba_odBoxOk 4
      ⟨111, 113, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_31 :
    m8a_17ba_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_32 :
    m8a_17ba_odBoxOk 4
      ⟨115, 119, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_33 :
    m8a_17ba_odBoxOk 4
      ⟨119, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_34 :
    m8a_17ba_odBoxOk 4
      ⟨123, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_35 :
    m8a_17ba_odBoxOk 4
      ⟨127, 131, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_36 :
    m8a_17ba_odBoxOk 4
      ⟨131, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_37 :
    m8a_17ba_odBoxOk 4
      ⟨135, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_38 :
    m8a_17ba_odBoxOk 4
      ⟨139, 143, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_39 :
    m8a_17ba_odBoxOk 4
      ⟨143, 147, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_40 :
    m8a_17ba_odBoxOk 4
      ⟨147, 151, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_41 :
    m8a_17ba_odBoxOk 4
      ⟨151, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_42 :
    m8a_17ba_odBoxOk 4
      ⟨159, 167, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_43 :
    m8a_17ba_odBoxOk 4
      ⟨167, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_44 :
    m8a_17ba_odBoxOk 4
      ⟨175, 183, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_45 :
    m8a_17ba_odBoxOk 4
      ⟨183, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_46 :
    m8a_17ba_odBoxOk 4
      ⟨191, 199, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_47 :
    m8a_17ba_odBoxOk 4
      ⟨199, 207, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_48 :
    m8a_17ba_odBoxOk 4
      ⟨207, 215, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_49 :
    m8a_17ba_odBoxOk 4
      ⟨215, 231, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_50 :
    m8a_17ba_odBoxOk 4
      ⟨231, 247, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_51 :
    m8a_17ba_odBoxOk 4
      ⟨247, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_52 :
    m8a_17ba_odBoxOk 4
      ⟨263, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_53 :
    m8a_17ba_odBoxOk 4
      ⟨279, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_54 :
    m8a_17ba_odBoxOk 4
      ⟨295, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_55 :
    m8a_17ba_odBoxOk 4
      ⟨311, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_56 :
    m8a_17ba_odBoxOk 4
      ⟨327, 359, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_57 :
    m8a_17ba_odBoxOk 4
      ⟨359, 391, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_58 :
    m8a_17ba_odBoxOk 4
      ⟨391, 423, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_59 :
    m8a_17ba_odBoxOk 4
      ⟨423, 455, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_60 :
    m8a_17ba_odBoxOk 4
      ⟨455, 487, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_61 :
    m8a_17ba_odBoxOk 4
      ⟨487, 519, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_62 :
    m8a_17ba_odBoxOk 4
      ⟨519, 551, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_63 :
    m8a_17ba_odBoxOk 4
      ⟨551, 615, 16, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_64 :
    m8a_17ba_odBoxOk 4
      ⟨615, 679, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_65 :
    m8a_17ba_odBoxOk 4
      ⟨679, 743, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od4_66 :
    m8a_17ba_odBoxOk 4
      ⟨743, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8a_17ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_17ba_pPos m8a_17ba_pNeg m8a_17ba_pPosCol m8a_17ba_pNegCol
      2064 2068 4830 4835 4000 4
      48 1 5 1 m8a_17ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od4_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
