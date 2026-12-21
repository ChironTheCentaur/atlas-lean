/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP058Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[131/100,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp058_od4_s0_0 :
    pcp058_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_1 :
    pcp058_odBoxOk 4
      ⟨81, 82, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_2 :
    pcp058_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_3 :
    pcp058_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_4 :
    pcp058_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_5 :
    pcp058_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_6 :
    pcp058_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_7 :
    pcp058_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_8 :
    pcp058_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_9 :
    pcp058_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_10 :
    pcp058_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_11 :
    pcp058_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_12 :
    pcp058_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_13 :
    pcp058_odBoxOk 4
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_14 :
    pcp058_odBoxOk 4
      ⟨364, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_15 :
    pcp058_odBoxOk 4
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_16 :
    pcp058_odBoxOk 4
      ⟨732, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_17 :
    pcp058_odBoxOk 4
      ⟨733, 734, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_18 :
    pcp058_odBoxOk 4
      ⟨2936, 2937, 512, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s0_19 :
    pcp058_odBoxOk 4
      ⟨2937, 2938, 512, 49, 16, 1, false⟩ = true := by
  decide +kernel
def pcp058_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 4, true⟩, ⟨81, 82, 16, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 10, 1, false⟩,
   ⟨177, 178, 32, 43, 10, 1, false⟩, ⟨178, 179, 32, 43, 10, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 11, 1, false⟩,
   ⟨181, 182, 32, 43, 12, 1, false⟩, ⟨364, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 366, 64, 43, 12, 1, false⟩, ⟨732, 733, 128, 43, 12, 1, false⟩,
   ⟨733, 734, 128, 43, 13, 1, false⟩, ⟨2936, 2937, 512, 49, 13, 1, false⟩,
   ⟨2937, 2938, 512, 49, 16, 1, false⟩]
theorem pcp058_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 4 48 1 2938 512 80 16 pcp058_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp058_od4_s0 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 4
        80 16 2938 512) :=
  pcp058_oddSeg 4 80 16 (by decide) 2938 512 (by decide)
    pcp058_od4_s0_boxes rfl pcp058_od4_s0_ok

theorem pcp058_od4_s1_0 :
    pcp058_odBoxOk 4
      ⟨1641, 1642, 256, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_1 :
    pcp058_odBoxOk 4
      ⟨821, 822, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_2 :
    pcp058_odBoxOk 4
      ⟨411, 412, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_3 :
    pcp058_odBoxOk 4
      ⟨206, 207, 32, 42, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_4 :
    pcp058_odBoxOk 4
      ⟨207, 208, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_5 :
    pcp058_odBoxOk 4
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_6 :
    pcp058_odBoxOk 4
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_7 :
    pcp058_odBoxOk 4
      ⟨210, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_8 :
    pcp058_odBoxOk 4
      ⟨211, 212, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_9 :
    pcp058_odBoxOk 4
      ⟨212, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_10 :
    pcp058_odBoxOk 4
      ⟨213, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_11 :
    pcp058_odBoxOk 4
      ⟨215, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_12 :
    pcp058_odBoxOk 4
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_13 :
    pcp058_odBoxOk 4
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_14 :
    pcp058_odBoxOk 4
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_15 :
    pcp058_odBoxOk 4
      ⟨223, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_16 :
    pcp058_odBoxOk 4
      ⟨225, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_17 :
    pcp058_odBoxOk 4
      ⟨227, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_18 :
    pcp058_odBoxOk 4
      ⟨229, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_19 :
    pcp058_odBoxOk 4
      ⟨231, 233, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_20 :
    pcp058_odBoxOk 4
      ⟨233, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_21 :
    pcp058_odBoxOk 4
      ⟨235, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_22 :
    pcp058_odBoxOk 4
      ⟨237, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_23 :
    pcp058_odBoxOk 4
      ⟨239, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_24 :
    pcp058_odBoxOk 4
      ⟨241, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_25 :
    pcp058_odBoxOk 4
      ⟨243, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_26 :
    pcp058_odBoxOk 4
      ⟨245, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_27 :
    pcp058_odBoxOk 4
      ⟨247, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_28 :
    pcp058_odBoxOk 4
      ⟨249, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_29 :
    pcp058_odBoxOk 4
      ⟨251, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_30 :
    pcp058_odBoxOk 4
      ⟨253, 257, 32, 41, 12, 2, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_31 :
    pcp058_odBoxOk 4
      ⟨257, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_32 :
    pcp058_odBoxOk 4
      ⟨261, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_33 :
    pcp058_odBoxOk 4
      ⟨265, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_34 :
    pcp058_odBoxOk 4
      ⟨269, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_35 :
    pcp058_odBoxOk 4
      ⟨273, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_36 :
    pcp058_odBoxOk 4
      ⟨277, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_37 :
    pcp058_odBoxOk 4
      ⟨281, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_38 :
    pcp058_odBoxOk 4
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_39 :
    pcp058_odBoxOk 4
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_40 :
    pcp058_odBoxOk 4
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_41 :
    pcp058_odBoxOk 4
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_42 :
    pcp058_odBoxOk 4
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_43 :
    pcp058_odBoxOk 4
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_44 :
    pcp058_odBoxOk 4
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_45 :
    pcp058_odBoxOk 4
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_46 :
    pcp058_odBoxOk 4
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_47 :
    pcp058_odBoxOk 4
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_48 :
    pcp058_odBoxOk 4
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_49 :
    pcp058_odBoxOk 4
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_50 :
    pcp058_odBoxOk 4
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_51 :
    pcp058_odBoxOk 4
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_52 :
    pcp058_odBoxOk 4
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_53 :
    pcp058_odBoxOk 4
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_54 :
    pcp058_odBoxOk 4
      ⟨349, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_55 :
    pcp058_odBoxOk 4
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_56 :
    pcp058_odBoxOk 4
      ⟨357, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_57 :
    pcp058_odBoxOk 4
      ⟨361, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_58 :
    pcp058_odBoxOk 4
      ⟨365, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_59 :
    pcp058_odBoxOk 4
      ⟨369, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_60 :
    pcp058_odBoxOk 4
      ⟨373, 377, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_61 :
    pcp058_odBoxOk 4
      ⟨377, 381, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_62 :
    pcp058_odBoxOk 4
      ⟨381, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_63 :
    pcp058_odBoxOk 4
      ⟨385, 389, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_64 :
    pcp058_odBoxOk 4
      ⟨389, 393, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_65 :
    pcp058_odBoxOk 4
      ⟨393, 397, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_66 :
    pcp058_odBoxOk 4
      ⟨397, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_67 :
    pcp058_odBoxOk 4
      ⟨401, 409, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_68 :
    pcp058_odBoxOk 4
      ⟨409, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_69 :
    pcp058_odBoxOk 4
      ⟨417, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_70 :
    pcp058_odBoxOk 4
      ⟨425, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_71 :
    pcp058_odBoxOk 4
      ⟨433, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_72 :
    pcp058_odBoxOk 4
      ⟨441, 449, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_73 :
    pcp058_odBoxOk 4
      ⟨449, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_74 :
    pcp058_odBoxOk 4
      ⟨457, 465, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_75 :
    pcp058_odBoxOk 4
      ⟨465, 473, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_76 :
    pcp058_odBoxOk 4
      ⟨473, 481, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_77 :
    pcp058_odBoxOk 4
      ⟨481, 489, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_78 :
    pcp058_odBoxOk 4
      ⟨489, 497, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_79 :
    pcp058_odBoxOk 4
      ⟨497, 505, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_80 :
    pcp058_odBoxOk 4
      ⟨505, 513, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_81 :
    pcp058_odBoxOk 4
      ⟨513, 521, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_82 :
    pcp058_odBoxOk 4
      ⟨521, 529, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_83 :
    pcp058_odBoxOk 4
      ⟨529, 537, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_84 :
    pcp058_odBoxOk 4
      ⟨537, 553, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_85 :
    pcp058_odBoxOk 4
      ⟨553, 569, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_86 :
    pcp058_odBoxOk 4
      ⟨569, 585, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_87 :
    pcp058_odBoxOk 4
      ⟨585, 601, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_88 :
    pcp058_odBoxOk 4
      ⟨601, 617, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_89 :
    pcp058_odBoxOk 4
      ⟨617, 633, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_90 :
    pcp058_odBoxOk 4
      ⟨633, 649, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_91 :
    pcp058_odBoxOk 4
      ⟨649, 665, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_92 :
    pcp058_odBoxOk 4
      ⟨665, 681, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_93 :
    pcp058_odBoxOk 4
      ⟨681, 697, 32, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_94 :
    pcp058_odBoxOk 4
      ⟨697, 713, 32, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_95 :
    pcp058_odBoxOk 4
      ⟨713, 729, 32, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_96 :
    pcp058_odBoxOk 4
      ⟨729, 745, 32, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_97 :
    pcp058_odBoxOk 4
      ⟨745, 761, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_98 :
    pcp058_odBoxOk 4
      ⟨761, 777, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_99 :
    pcp058_odBoxOk 4
      ⟨777, 809, 32, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_100 :
    pcp058_odBoxOk 4
      ⟨809, 841, 32, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_101 :
    pcp058_odBoxOk 4
      ⟨841, 873, 32, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_102 :
    pcp058_odBoxOk 4
      ⟨873, 905, 32, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_103 :
    pcp058_odBoxOk 4
      ⟨905, 937, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_104 :
    pcp058_odBoxOk 4
      ⟨937, 969, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_105 :
    pcp058_odBoxOk 4
      ⟨969, 1001, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_106 :
    pcp058_odBoxOk 4
      ⟨1001, 1033, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_107 :
    pcp058_odBoxOk 4
      ⟨1033, 1065, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_108 :
    pcp058_odBoxOk 4
      ⟨1065, 1097, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_109 :
    pcp058_odBoxOk 4
      ⟨1097, 1129, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_110 :
    pcp058_odBoxOk 4
      ⟨1129, 1161, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_111 :
    pcp058_odBoxOk 4
      ⟨1161, 1193, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_112 :
    pcp058_odBoxOk 4
      ⟨1193, 1225, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_113 :
    pcp058_odBoxOk 4
      ⟨1225, 1257, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_114 :
    pcp058_odBoxOk 4
      ⟨1257, 1321, 32, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_115 :
    pcp058_odBoxOk 4
      ⟨1321, 1385, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_116 :
    pcp058_odBoxOk 4
      ⟨1385, 1449, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_117 :
    pcp058_odBoxOk 4
      ⟨2898, 2985, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od4_s1_118 :
    pcp058_odBoxOk 4
      ⟨2985, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp058_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨1641, 1642, 256, 48, 12, 1, false⟩, ⟨821, 822, 128, 42, 11, 1, false⟩,
   ⟨411, 412, 64, 42, 11, 1, false⟩, ⟨206, 207, 32, 42, 13, 2, false⟩,
   ⟨207, 208, 32, 42, 11, 1, false⟩, ⟨208, 209, 32, 42, 10, 1, false⟩,
   ⟨209, 210, 32, 42, 10, 1, false⟩, ⟨210, 211, 32, 42, 9, 1, false⟩,
   ⟨211, 212, 32, 42, 9, 1, false⟩, ⟨212, 213, 32, 42, 9, 1, false⟩,
   ⟨213, 215, 32, 42, 11, 1, false⟩, ⟨215, 217, 32, 42, 10, 1, false⟩,
   ⟨217, 219, 32, 42, 9, 1, false⟩, ⟨219, 221, 32, 42, 9, 1, false⟩,
   ⟨221, 223, 32, 42, 9, 1, false⟩, ⟨223, 225, 32, 42, 9, 1, false⟩,
   ⟨225, 227, 32, 41, 9, 1, false⟩, ⟨227, 229, 32, 41, 9, 1, false⟩,
   ⟨229, 231, 32, 41, 8, 1, false⟩, ⟨231, 233, 32, 41, 8, 1, false⟩,
   ⟨233, 235, 32, 41, 8, 1, false⟩, ⟨235, 237, 32, 41, 7, 1, false⟩,
   ⟨237, 239, 32, 41, 7, 1, false⟩, ⟨239, 241, 32, 41, 7, 1, false⟩,
   ⟨241, 243, 32, 41, 7, 1, false⟩, ⟨243, 245, 32, 41, 7, 1, false⟩,
   ⟨245, 247, 32, 41, 7, 1, false⟩, ⟨247, 249, 32, 41, 7, 1, false⟩,
   ⟨249, 251, 32, 41, 7, 1, false⟩, ⟨251, 253, 32, 41, 7, 1, false⟩,
   ⟨253, 257, 32, 41, 12, 2, false⟩, ⟨257, 261, 32, 40, 9, 1, false⟩,
   ⟨261, 265, 32, 40, 9, 1, false⟩, ⟨265, 269, 32, 40, 9, 1, false⟩,
   ⟨269, 273, 32, 40, 9, 1, false⟩, ⟨273, 277, 32, 40, 9, 1, false⟩,
   ⟨277, 281, 32, 40, 8, 1, false⟩, ⟨281, 285, 32, 40, 8, 1, false⟩,
   ⟨285, 289, 32, 40, 7, 1, false⟩, ⟨289, 293, 32, 39, 7, 1, false⟩,
   ⟨293, 297, 32, 39, 7, 1, false⟩, ⟨297, 301, 32, 39, 7, 1, false⟩,
   ⟨301, 305, 32, 39, 7, 1, false⟩, ⟨305, 309, 32, 39, 7, 1, false⟩,
   ⟨309, 313, 32, 39, 7, 1, false⟩, ⟨313, 317, 32, 39, 7, 1, false⟩,
   ⟨317, 321, 32, 39, 7, 1, false⟩, ⟨321, 325, 32, 38, 7, 1, false⟩,
   ⟨325, 329, 32, 38, 7, 1, false⟩, ⟨329, 333, 32, 38, 7, 1, false⟩,
   ⟨333, 337, 32, 38, 7, 1, false⟩, ⟨337, 341, 32, 38, 7, 1, false⟩,
   ⟨341, 345, 32, 38, 7, 1, false⟩, ⟨345, 349, 32, 38, 7, 1, false⟩,
   ⟨349, 353, 32, 38, 7, 1, false⟩, ⟨353, 357, 32, 37, 7, 1, false⟩,
   ⟨357, 361, 32, 37, 6, 1, false⟩, ⟨361, 365, 32, 37, 6, 1, false⟩,
   ⟨365, 369, 32, 37, 6, 1, false⟩, ⟨369, 373, 32, 37, 6, 1, false⟩]
def pcp058_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨373, 377, 32, 37, 5, 1, false⟩, ⟨377, 381, 32, 37, 5, 1, false⟩,
   ⟨381, 385, 32, 37, 5, 1, false⟩, ⟨385, 389, 32, 36, 5, 1, false⟩,
   ⟨389, 393, 32, 36, 5, 1, false⟩, ⟨393, 397, 32, 36, 5, 1, false⟩,
   ⟨397, 401, 32, 36, 5, 1, false⟩, ⟨401, 409, 32, 36, 8, 1, false⟩,
   ⟨409, 417, 32, 36, 7, 1, false⟩, ⟨417, 425, 32, 35, 7, 1, false⟩,
   ⟨425, 433, 32, 35, 6, 1, false⟩, ⟨433, 441, 32, 35, 6, 1, false⟩,
   ⟨441, 449, 32, 35, 5, 1, false⟩, ⟨449, 457, 32, 34, 5, 1, false⟩,
   ⟨457, 465, 32, 34, 5, 1, false⟩, ⟨465, 473, 32, 34, 5, 1, false⟩,
   ⟨473, 481, 32, 34, 5, 1, false⟩, ⟨481, 489, 32, 33, 5, 1, false⟩,
   ⟨489, 497, 32, 33, 5, 1, false⟩, ⟨497, 505, 32, 33, 5, 1, false⟩,
   ⟨505, 513, 32, 33, 5, 1, false⟩, ⟨513, 521, 32, 32, 5, 1, false⟩,
   ⟨521, 529, 32, 32, 5, 1, false⟩, ⟨529, 537, 32, 32, 5, 1, false⟩,
   ⟨537, 553, 32, 32, 7, 1, false⟩, ⟨553, 569, 32, 31, 6, 1, false⟩,
   ⟨569, 585, 32, 31, 5, 1, false⟩, ⟨585, 601, 32, 30, 5, 1, false⟩,
   ⟨601, 617, 32, 30, 5, 1, false⟩, ⟨617, 633, 32, 29, 5, 1, false⟩,
   ⟨633, 649, 32, 29, 5, 1, false⟩, ⟨649, 665, 32, 28, 5, 1, false⟩,
   ⟨665, 681, 32, 28, 5, 1, false⟩, ⟨681, 697, 32, 27, 5, 1, false⟩,
   ⟨697, 713, 32, 27, 4, 1, false⟩, ⟨713, 729, 32, 26, 4, 1, false⟩,
   ⟨729, 745, 32, 26, 4, 1, false⟩, ⟨745, 761, 32, 25, 5, 0, false⟩,
   ⟨761, 777, 32, 25, 5, 0, false⟩, ⟨777, 809, 32, 24, 7, 1, false⟩,
   ⟨809, 841, 32, 23, 5, 1, false⟩, ⟨841, 873, 32, 22, 5, 1, false⟩,
   ⟨873, 905, 32, 21, 7, 0, false⟩, ⟨905, 937, 32, 20, 5, 0, false⟩,
   ⟨937, 969, 32, 19, 5, 0, false⟩, ⟨969, 1001, 32, 18, 5, 0, false⟩,
   ⟨1001, 1033, 32, 17, 5, 0, false⟩, ⟨1033, 1065, 32, 16, 5, 0, false⟩,
   ⟨1065, 1097, 32, 15, 5, 0, false⟩, ⟨1097, 1129, 32, 14, 4, 0, false⟩,
   ⟨1129, 1161, 32, 13, 4, 0, false⟩, ⟨1161, 1193, 32, 12, 4, 0, false⟩,
   ⟨1193, 1225, 32, 11, 4, 0, false⟩, ⟨1225, 1257, 32, 10, 4, 0, false⟩,
   ⟨1257, 1321, 32, 9, 6, 1, false⟩, ⟨1321, 1385, 32, 7, 5, 0, false⟩,
   ⟨1385, 1449, 32, 5, 5, 0, false⟩, ⟨2898, 2985, 64, 3, 3, 0, false⟩,
   ⟨2985, 3072, 64, 2, 2, 0, false⟩]
def pcp058_od4_s1_boxes : List OddFastBox :=
  pcp058_od4_s1_boxes_c0 ++ pcp058_od4_s1_boxes_c1
private theorem pcp058_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 4 48 1 3072 64
      373 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 4 48 1 3072 64
      1641 256 (pcp058_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_59 <|
  hr
private theorem pcp058_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 4 48 1 3072 64
      373 32 pcp058_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od4_s1_118 <|
  checkOddSegFast_nil (by decide)
theorem pcp058_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 4 48 1 3072 64
      1641 256 pcp058_od4_s1_boxes = true :=
  pcp058_od4_s1_ok_s0 <|
  pcp058_od4_s1_ok_last

theorem pcp058_od4_s1 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 4
        1641 256 3072 64) :=
  pcp058_oddSeg 4 1641 256 (by decide) 3072 64 (by decide)
    pcp058_od4_s1_boxes rfl pcp058_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
