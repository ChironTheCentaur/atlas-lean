/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP027Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[2199/1600,69/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp027_od4_s0_0 :
    pcp027_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_1 :
    pcp027_odBoxOk 4
      ⟨41, 42, 8, 43, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_2 :
    pcp027_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_3 :
    pcp027_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_4 :
    pcp027_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_5 :
    pcp027_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_6 :
    pcp027_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_7 :
    pcp027_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_8 :
    pcp027_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_9 :
    pcp027_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_10 :
    pcp027_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_11 :
    pcp027_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_12 :
    pcp027_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_13 :
    pcp027_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_14 :
    pcp027_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_15 :
    pcp027_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_16 :
    pcp027_odBoxOk 4
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_17 :
    pcp027_odBoxOk 4
      ⟨187, 188, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_18 :
    pcp027_odBoxOk 4
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_19 :
    pcp027_odBoxOk 4
      ⟨377, 378, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_20 :
    pcp027_odBoxOk 4
      ⟨378, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_21 :
    pcp027_odBoxOk 4
      ⟨379, 380, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_22 :
    pcp027_odBoxOk 4
      ⟨760, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_23 :
    pcp027_odBoxOk 4
      ⟨761, 762, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_24 :
    pcp027_odBoxOk 4
      ⟨1524, 1525, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s0_25 :
    pcp027_odBoxOk 4
      ⟨1525, 1526, 256, 49, 17, 1, false⟩ = true := by
  decide +kernel
def pcp027_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 14, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩,
   ⟨85, 86, 16, 43, 10, 1, true⟩, ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩,
   ⟨176, 177, 32, 43, 10, 1, false⟩, ⟨177, 178, 32, 43, 10, 1, false⟩,
   ⟨178, 179, 32, 43, 10, 1, false⟩, ⟨179, 180, 32, 43, 10, 1, false⟩,
   ⟨180, 181, 32, 43, 10, 1, false⟩, ⟨181, 182, 32, 43, 10, 1, false⟩,
   ⟨182, 183, 32, 43, 11, 1, false⟩, ⟨183, 184, 32, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 11, 1, false⟩, ⟨185, 186, 32, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 12, 1, false⟩, ⟨187, 188, 32, 43, 13, 1, false⟩,
   ⟨376, 377, 64, 43, 11, 1, false⟩, ⟨377, 378, 64, 43, 12, 1, false⟩,
   ⟨378, 379, 64, 43, 12, 1, false⟩, ⟨379, 380, 64, 43, 13, 1, false⟩,
   ⟨760, 761, 128, 43, 13, 1, false⟩, ⟨761, 762, 128, 43, 13, 1, false⟩,
   ⟨1524, 1525, 256, 49, 14, 1, false⟩, ⟨1525, 1526, 256, 49, 17, 1, false⟩]
theorem pcp027_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 4 48 1 1526 256 40 8 pcp027_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od4_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 4
        40 8 1526 256) :=
  pcp027_oddSeg 4 40 8 (by decide) 1526 256 (by decide)
    pcp027_od4_s0_boxes rfl pcp027_od4_s0_ok

theorem pcp027_od4_s1_0 :
    pcp027_odBoxOk 4
      ⟨807, 808, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_1 :
    pcp027_odBoxOk 4
      ⟨404, 405, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_2 :
    pcp027_odBoxOk 4
      ⟨405, 406, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_3 :
    pcp027_odBoxOk 4
      ⟨406, 407, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_4 :
    pcp027_odBoxOk 4
      ⟨407, 408, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_5 :
    pcp027_odBoxOk 4
      ⟨204, 205, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_6 :
    pcp027_odBoxOk 4
      ⟨205, 206, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_7 :
    pcp027_odBoxOk 4
      ⟨206, 207, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_8 :
    pcp027_odBoxOk 4
      ⟨207, 208, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_9 :
    pcp027_odBoxOk 4
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_10 :
    pcp027_odBoxOk 4
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_11 :
    pcp027_odBoxOk 4
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_12 :
    pcp027_odBoxOk 4
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_13 :
    pcp027_odBoxOk 4
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_14 :
    pcp027_odBoxOk 4
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_15 :
    pcp027_odBoxOk 4
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_16 :
    pcp027_odBoxOk 4
      ⟨215, 216, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_17 :
    pcp027_odBoxOk 4
      ⟨216, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_18 :
    pcp027_odBoxOk 4
      ⟨217, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_19 :
    pcp027_odBoxOk 4
      ⟨219, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_20 :
    pcp027_odBoxOk 4
      ⟨221, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_21 :
    pcp027_odBoxOk 4
      ⟨223, 225, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_22 :
    pcp027_odBoxOk 4
      ⟨225, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_23 :
    pcp027_odBoxOk 4
      ⟨227, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_24 :
    pcp027_odBoxOk 4
      ⟨229, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_25 :
    pcp027_odBoxOk 4
      ⟨231, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_26 :
    pcp027_odBoxOk 4
      ⟨233, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_27 :
    pcp027_odBoxOk 4
      ⟨235, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_28 :
    pcp027_odBoxOk 4
      ⟨237, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_29 :
    pcp027_odBoxOk 4
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_30 :
    pcp027_odBoxOk 4
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_31 :
    pcp027_odBoxOk 4
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_32 :
    pcp027_odBoxOk 4
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_33 :
    pcp027_odBoxOk 4
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_34 :
    pcp027_odBoxOk 4
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_35 :
    pcp027_odBoxOk 4
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_36 :
    pcp027_odBoxOk 4
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_37 :
    pcp027_odBoxOk 4
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_38 :
    pcp027_odBoxOk 4
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_39 :
    pcp027_odBoxOk 4
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_40 :
    pcp027_odBoxOk 4
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_41 :
    pcp027_odBoxOk 4
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_42 :
    pcp027_odBoxOk 4
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_43 :
    pcp027_odBoxOk 4
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_44 :
    pcp027_odBoxOk 4
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_45 :
    pcp027_odBoxOk 4
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_46 :
    pcp027_odBoxOk 4
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_47 :
    pcp027_odBoxOk 4
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_48 :
    pcp027_odBoxOk 4
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_49 :
    pcp027_odBoxOk 4
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_50 :
    pcp027_odBoxOk 4
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_51 :
    pcp027_odBoxOk 4
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_52 :
    pcp027_odBoxOk 4
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_53 :
    pcp027_odBoxOk 4
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_54 :
    pcp027_odBoxOk 4
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_55 :
    pcp027_odBoxOk 4
      ⟨291, 295, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_56 :
    pcp027_odBoxOk 4
      ⟨295, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_57 :
    pcp027_odBoxOk 4
      ⟨299, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_58 :
    pcp027_odBoxOk 4
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_59 :
    pcp027_odBoxOk 4
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_60 :
    pcp027_odBoxOk 4
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_61 :
    pcp027_odBoxOk 4
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_62 :
    pcp027_odBoxOk 4
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_63 :
    pcp027_odBoxOk 4
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_64 :
    pcp027_odBoxOk 4
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_65 :
    pcp027_odBoxOk 4
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_66 :
    pcp027_odBoxOk 4
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_67 :
    pcp027_odBoxOk 4
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_68 :
    pcp027_odBoxOk 4
      ⟨343, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_69 :
    pcp027_odBoxOk 4
      ⟨347, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_70 :
    pcp027_odBoxOk 4
      ⟨351, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_71 :
    pcp027_odBoxOk 4
      ⟨355, 359, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_72 :
    pcp027_odBoxOk 4
      ⟨359, 363, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_73 :
    pcp027_odBoxOk 4
      ⟨363, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_74 :
    pcp027_odBoxOk 4
      ⟨371, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_75 :
    pcp027_odBoxOk 4
      ⟨379, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_76 :
    pcp027_odBoxOk 4
      ⟨387, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_77 :
    pcp027_odBoxOk 4
      ⟨395, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_78 :
    pcp027_odBoxOk 4
      ⟨403, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_79 :
    pcp027_odBoxOk 4
      ⟨411, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_80 :
    pcp027_odBoxOk 4
      ⟨419, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_81 :
    pcp027_odBoxOk 4
      ⟨427, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_82 :
    pcp027_odBoxOk 4
      ⟨435, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_83 :
    pcp027_odBoxOk 4
      ⟨443, 451, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_84 :
    pcp027_odBoxOk 4
      ⟨451, 459, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_85 :
    pcp027_odBoxOk 4
      ⟨459, 467, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_86 :
    pcp027_odBoxOk 4
      ⟨467, 475, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_87 :
    pcp027_odBoxOk 4
      ⟨475, 491, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_88 :
    pcp027_odBoxOk 4
      ⟨491, 507, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_89 :
    pcp027_odBoxOk 4
      ⟨507, 523, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_90 :
    pcp027_odBoxOk 4
      ⟨523, 539, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_91 :
    pcp027_odBoxOk 4
      ⟨539, 555, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_92 :
    pcp027_odBoxOk 4
      ⟨555, 571, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_93 :
    pcp027_odBoxOk 4
      ⟨571, 587, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_94 :
    pcp027_odBoxOk 4
      ⟨587, 603, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_95 :
    pcp027_odBoxOk 4
      ⟨603, 619, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_96 :
    pcp027_odBoxOk 4
      ⟨619, 635, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_97 :
    pcp027_odBoxOk 4
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_98 :
    pcp027_odBoxOk 4
      ⟨651, 667, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_99 :
    pcp027_odBoxOk 4
      ⟨667, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_100 :
    pcp027_odBoxOk 4
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_101 :
    pcp027_odBoxOk 4
      ⟨699, 731, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_102 :
    pcp027_odBoxOk 4
      ⟨731, 763, 32, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_103 :
    pcp027_odBoxOk 4
      ⟨763, 795, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_104 :
    pcp027_odBoxOk 4
      ⟨795, 827, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_105 :
    pcp027_odBoxOk 4
      ⟨827, 859, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_106 :
    pcp027_odBoxOk 4
      ⟨859, 891, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_107 :
    pcp027_odBoxOk 4
      ⟨891, 923, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_108 :
    pcp027_odBoxOk 4
      ⟨923, 955, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_109 :
    pcp027_odBoxOk 4
      ⟨955, 987, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_110 :
    pcp027_odBoxOk 4
      ⟨987, 1019, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_111 :
    pcp027_odBoxOk 4
      ⟨1019, 1051, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_112 :
    pcp027_odBoxOk 4
      ⟨1051, 1083, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_113 :
    pcp027_odBoxOk 4
      ⟨1083, 1115, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_114 :
    pcp027_odBoxOk 4
      ⟨1115, 1147, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_115 :
    pcp027_odBoxOk 4
      ⟨1147, 1211, 32, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_116 :
    pcp027_odBoxOk 4
      ⟨1211, 1275, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_117 :
    pcp027_odBoxOk 4
      ⟨1275, 1339, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_118 :
    pcp027_odBoxOk 4
      ⟨1339, 1403, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_119 :
    pcp027_odBoxOk 4
      ⟨1403, 1467, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od4_s1_120 :
    pcp027_odBoxOk 4
      ⟨1467, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp027_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨807, 808, 128, 42, 13, 1, false⟩, ⟨404, 405, 64, 42, 13, 1, false⟩,
   ⟨405, 406, 64, 42, 12, 1, false⟩, ⟨406, 407, 64, 42, 12, 1, false⟩,
   ⟨407, 408, 64, 42, 11, 1, false⟩, ⟨204, 205, 32, 42, 14, 1, false⟩,
   ⟨205, 206, 32, 42, 12, 1, false⟩, ⟨206, 207, 32, 42, 11, 1, false⟩,
   ⟨207, 208, 32, 42, 11, 1, false⟩, ⟨208, 209, 32, 42, 11, 1, false⟩,
   ⟨209, 210, 32, 42, 11, 1, false⟩, ⟨210, 211, 32, 42, 10, 1, false⟩,
   ⟨211, 212, 32, 42, 10, 1, false⟩, ⟨212, 213, 32, 42, 10, 1, false⟩,
   ⟨213, 214, 32, 42, 10, 1, false⟩, ⟨214, 215, 32, 42, 10, 1, false⟩,
   ⟨215, 216, 32, 42, 9, 1, false⟩, ⟨216, 217, 32, 42, 9, 1, false⟩,
   ⟨217, 219, 32, 42, 12, 1, false⟩, ⟨219, 221, 32, 42, 11, 1, false⟩,
   ⟨221, 223, 32, 42, 11, 1, false⟩, ⟨223, 225, 32, 42, 10, 1, false⟩,
   ⟨225, 227, 32, 41, 10, 1, false⟩, ⟨227, 229, 32, 41, 10, 1, false⟩,
   ⟨229, 231, 32, 41, 9, 1, false⟩, ⟨231, 233, 32, 41, 9, 1, false⟩,
   ⟨233, 235, 32, 41, 9, 1, false⟩, ⟨235, 237, 32, 41, 9, 1, false⟩,
   ⟨237, 239, 32, 41, 9, 1, false⟩, ⟨239, 241, 32, 41, 9, 1, false⟩,
   ⟨241, 243, 32, 41, 9, 1, false⟩, ⟨243, 245, 32, 41, 9, 1, false⟩,
   ⟨245, 247, 32, 41, 9, 1, false⟩, ⟨247, 249, 32, 41, 9, 1, false⟩,
   ⟨249, 251, 32, 41, 9, 1, false⟩, ⟨251, 253, 32, 41, 9, 1, false⟩,
   ⟨253, 255, 32, 41, 9, 1, false⟩, ⟨255, 257, 32, 41, 9, 1, false⟩,
   ⟨257, 259, 32, 40, 8, 1, false⟩, ⟨259, 261, 32, 40, 8, 1, false⟩,
   ⟨261, 263, 32, 40, 8, 1, false⟩, ⟨263, 265, 32, 40, 8, 1, false⟩,
   ⟨265, 267, 32, 40, 8, 1, false⟩, ⟨267, 269, 32, 40, 8, 1, false⟩,
   ⟨269, 271, 32, 40, 8, 1, false⟩, ⟨271, 273, 32, 40, 8, 1, false⟩,
   ⟨273, 275, 32, 40, 8, 1, false⟩, ⟨275, 277, 32, 40, 7, 1, false⟩,
   ⟨277, 279, 32, 40, 7, 1, false⟩, ⟨279, 281, 32, 40, 7, 1, false⟩,
   ⟨281, 283, 32, 40, 7, 1, false⟩, ⟨283, 285, 32, 40, 7, 1, false⟩,
   ⟨285, 287, 32, 40, 7, 1, false⟩, ⟨287, 289, 32, 40, 7, 1, false⟩,
   ⟨289, 291, 32, 39, 7, 1, false⟩, ⟨291, 295, 32, 39, 10, 1, false⟩,
   ⟨295, 299, 32, 39, 9, 1, false⟩, ⟨299, 303, 32, 39, 9, 1, false⟩,
   ⟨303, 307, 32, 39, 8, 1, false⟩, ⟨307, 311, 32, 39, 7, 1, false⟩]
def pcp027_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨311, 315, 32, 39, 7, 1, false⟩, ⟨315, 319, 32, 39, 7, 1, false⟩,
   ⟨319, 323, 32, 39, 7, 1, false⟩, ⟨323, 327, 32, 38, 7, 1, false⟩,
   ⟨327, 331, 32, 38, 7, 1, false⟩, ⟨331, 335, 32, 38, 7, 1, false⟩,
   ⟨335, 339, 32, 38, 7, 1, false⟩, ⟨339, 343, 32, 38, 6, 1, false⟩,
   ⟨343, 347, 32, 38, 6, 1, false⟩, ⟨347, 351, 32, 38, 6, 1, false⟩,
   ⟨351, 355, 32, 38, 6, 1, false⟩, ⟨355, 359, 32, 37, 5, 1, false⟩,
   ⟨359, 363, 32, 37, 5, 1, false⟩, ⟨363, 371, 32, 37, 8, 1, false⟩,
   ⟨371, 379, 32, 37, 7, 1, false⟩, ⟨379, 387, 32, 37, 7, 1, false⟩,
   ⟨387, 395, 32, 36, 6, 1, false⟩, ⟨395, 403, 32, 36, 6, 1, false⟩,
   ⟨403, 411, 32, 36, 6, 1, false⟩, ⟨411, 419, 32, 36, 5, 1, false⟩,
   ⟨419, 427, 32, 35, 5, 1, false⟩, ⟨427, 435, 32, 35, 5, 1, false⟩,
   ⟨435, 443, 32, 35, 5, 1, false⟩, ⟨443, 451, 32, 35, 5, 1, false⟩,
   ⟨451, 459, 32, 34, 5, 1, false⟩, ⟨459, 467, 32, 34, 5, 1, false⟩,
   ⟨467, 475, 32, 34, 5, 1, false⟩, ⟨475, 491, 32, 34, 7, 1, false⟩,
   ⟨491, 507, 32, 33, 6, 1, false⟩, ⟨507, 523, 32, 33, 6, 1, false⟩,
   ⟨523, 539, 32, 32, 5, 1, false⟩, ⟨539, 555, 32, 32, 5, 1, false⟩,
   ⟨555, 571, 32, 31, 5, 1, false⟩, ⟨571, 587, 32, 31, 5, 1, false⟩,
   ⟨587, 603, 32, 30, 5, 1, false⟩, ⟨603, 619, 32, 30, 5, 1, false⟩,
   ⟨619, 635, 32, 29, 6, 0, false⟩, ⟨635, 651, 32, 29, 5, 0, false⟩,
   ⟨651, 667, 32, 28, 5, 0, false⟩, ⟨667, 683, 32, 28, 5, 0, false⟩,
   ⟨683, 699, 32, 27, 5, 0, false⟩, ⟨699, 731, 32, 27, 7, 1, false⟩,
   ⟨731, 763, 32, 26, 5, 1, false⟩, ⟨763, 795, 32, 25, 6, 0, false⟩,
   ⟨795, 827, 32, 24, 5, 0, false⟩, ⟨827, 859, 32, 23, 5, 0, false⟩,
   ⟨859, 891, 32, 22, 5, 0, false⟩, ⟨891, 923, 32, 21, 5, 0, false⟩,
   ⟨923, 955, 32, 20, 5, 0, false⟩, ⟨955, 987, 32, 19, 4, 0, false⟩,
   ⟨987, 1019, 32, 18, 4, 0, false⟩, ⟨1019, 1051, 32, 17, 4, 0, false⟩,
   ⟨1051, 1083, 32, 16, 4, 0, false⟩, ⟨1083, 1115, 32, 15, 4, 0, false⟩,
   ⟨1115, 1147, 32, 14, 4, 0, false⟩, ⟨1147, 1211, 32, 13, 6, 1, false⟩,
   ⟨1211, 1275, 32, 11, 6, 0, false⟩, ⟨1275, 1339, 32, 9, 5, 0, false⟩,
   ⟨1339, 1403, 32, 7, 5, 0, false⟩, ⟨1403, 1467, 32, 5, 5, 0, false⟩]
def pcp027_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨1467, 1536, 32, 3, 3, 0, false⟩]
def pcp027_od4_s1_boxes : List OddFastBox :=
  pcp027_od4_s1_boxes_c0 ++ pcp027_od4_s1_boxes_c1 ++ pcp027_od4_s1_boxes_c2
private theorem pcp027_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 4 48 1 1536 32
      311 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 4 48 1 1536 32
      807 128 (pcp027_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_59 <|
  hr
private theorem pcp027_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 4 48 1 1536 32
      1467 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 4 48 1 1536 32
      311 32 (pcp027_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_119 <|
  hr
private theorem pcp027_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 4 48 1 1536 32
      1467 32 pcp027_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od4_s1_120 <|
  checkOddSegFast_nil (by decide)
theorem pcp027_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 4 48 1 1536 32
      807 128 pcp027_od4_s1_boxes = true :=
  pcp027_od4_s1_ok_s0 <|
  pcp027_od4_s1_ok_s1 <|
  pcp027_od4_s1_ok_last

theorem pcp027_od4_s1 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 4
        807 128 1536 32) :=
  pcp027_oddSeg 4 807 128 (by decide) 1536 32 (by decide)
    pcp027_od4_s1_boxes rfl pcp027_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
