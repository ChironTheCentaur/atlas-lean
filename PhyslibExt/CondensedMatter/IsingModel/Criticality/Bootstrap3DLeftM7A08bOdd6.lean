/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A08bCore

/-!
# Mixed Odd Chunk 6 for `[0.512,0.5135]x[1.2425,1.245]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7a_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_08b_od6_0 :
    m7a_08b_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_1 :
    m7a_08b_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_2 :
    m7a_08b_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_3 :
    m7a_08b_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_4 :
    m7a_08b_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_5 :
    m7a_08b_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_6 :
    m7a_08b_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_7 :
    m7a_08b_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_8 :
    m7a_08b_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_9 :
    m7a_08b_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_10 :
    m7a_08b_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_11 :
    m7a_08b_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_12 :
    m7a_08b_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_13 :
    m7a_08b_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_14 :
    m7a_08b_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_15 :
    m7a_08b_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_16 :
    m7a_08b_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_17 :
    m7a_08b_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_18 :
    m7a_08b_odBoxOk 6
      ⟨123, 124, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_19 :
    m7a_08b_odBoxOk 6
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_20 :
    m7a_08b_odBoxOk 6
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_21 :
    m7a_08b_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_22 :
    m7a_08b_odBoxOk 6
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_23 :
    m7a_08b_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_24 :
    m7a_08b_odBoxOk 6
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_25 :
    m7a_08b_odBoxOk 6
      ⟨65, 66, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_26 :
    m7a_08b_odBoxOk 6
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_27 :
    m7a_08b_odBoxOk 6
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_28 :
    m7a_08b_odBoxOk 6
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_29 :
    m7a_08b_odBoxOk 6
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_30 :
    m7a_08b_odBoxOk 6
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_31 :
    m7a_08b_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_32 :
    m7a_08b_odBoxOk 6
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_33 :
    m7a_08b_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_34 :
    m7a_08b_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_35 :
    m7a_08b_odBoxOk 6
      ⟨75, 76, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_36 :
    m7a_08b_odBoxOk 6
      ⟨76, 77, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_37 :
    m7a_08b_odBoxOk 6
      ⟨77, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_38 :
    m7a_08b_odBoxOk 6
      ⟨79, 81, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_39 :
    m7a_08b_odBoxOk 6
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_40 :
    m7a_08b_odBoxOk 6
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_41 :
    m7a_08b_odBoxOk 6
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_42 :
    m7a_08b_odBoxOk 6
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_43 :
    m7a_08b_odBoxOk 6
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_44 :
    m7a_08b_odBoxOk 6
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_45 :
    m7a_08b_odBoxOk 6
      ⟨93, 95, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_46 :
    m7a_08b_odBoxOk 6
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_47 :
    m7a_08b_odBoxOk 6
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_48 :
    m7a_08b_odBoxOk 6
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_49 :
    m7a_08b_odBoxOk 6
      ⟨101, 105, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_50 :
    m7a_08b_odBoxOk 6
      ⟨105, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_51 :
    m7a_08b_odBoxOk 6
      ⟨109, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_52 :
    m7a_08b_odBoxOk 6
      ⟨113, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_53 :
    m7a_08b_odBoxOk 6
      ⟨117, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_54 :
    m7a_08b_odBoxOk 6
      ⟨121, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_55 :
    m7a_08b_odBoxOk 6
      ⟨125, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_56 :
    m7a_08b_odBoxOk 6
      ⟨129, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_57 :
    m7a_08b_odBoxOk 6
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_58 :
    m7a_08b_odBoxOk 6
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_59 :
    m7a_08b_odBoxOk 6
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_60 :
    m7a_08b_odBoxOk 6
      ⟨145, 153, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_61 :
    m7a_08b_odBoxOk 6
      ⟨153, 161, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_62 :
    m7a_08b_odBoxOk 6
      ⟨161, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_63 :
    m7a_08b_odBoxOk 6
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_64 :
    m7a_08b_odBoxOk 6
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_65 :
    m7a_08b_odBoxOk 6
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_66 :
    m7a_08b_odBoxOk 6
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_67 :
    m7a_08b_odBoxOk 6
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_68 :
    m7a_08b_odBoxOk 6
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_69 :
    m7a_08b_odBoxOk 6
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_70 :
    m7a_08b_odBoxOk 6
      ⟨225, 241, 8, 20, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_71 :
    m7a_08b_odBoxOk 6
      ⟨241, 257, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_72 :
    m7a_08b_odBoxOk 6
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_73 :
    m7a_08b_odBoxOk 6
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_74 :
    m7a_08b_odBoxOk 6
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_75 :
    m7a_08b_odBoxOk 6
      ⟨305, 321, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_76 :
    m7a_08b_odBoxOk 6
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_77 :
    m7a_08b_odBoxOk 6
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_78 :
    m7a_08b_odBoxOk 6
      ⟨706, 737, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_08b_od6_79 :
    m7a_08b_odBoxOk 6
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_08b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_08b_pPos m7a_08b_pNeg m7a_08b_pPosCol m7a_08b_pNegCol
      1024 1027 2485 2490 2000 6
      48 1 7 1 m7a_08b_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_08b_od6_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
