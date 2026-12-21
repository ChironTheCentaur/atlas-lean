/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022Core

/-!
# Parent Odd Continuum Chunk 8 for `[517/1000,324/625]x[11/8,2767/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp022_od8_s0_0 :
    pcp022_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_1 :
    pcp022_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_2 :
    pcp022_odBoxOk 8
      ⟨74, 75, 8, 39, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_3 :
    pcp022_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_4 :
    pcp022_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_5 :
    pcp022_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_6 :
    pcp022_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_7 :
    pcp022_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_8 :
    pcp022_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_9 :
    pcp022_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_10 :
    pcp022_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_11 :
    pcp022_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_12 :
    pcp022_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_13 :
    pcp022_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_14 :
    pcp022_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_15 :
    pcp022_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_16 :
    pcp022_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_17 :
    pcp022_odBoxOk 8
      ⟨644, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_18 :
    pcp022_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_19 :
    pcp022_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_20 :
    pcp022_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_21 :
    pcp022_odBoxOk 8
      ⟨1296, 1297, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_22 :
    pcp022_odBoxOk 8
      ⟨1297, 1298, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_23 :
    pcp022_odBoxOk 8
      ⟨2596, 2597, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s0_24 :
    pcp022_odBoxOk 8
      ⟨2597, 2598, 256, 44, 15, 2, false⟩ = true := by
  decide +kernel
def pcp022_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 4, true⟩, ⟨73, 74, 8, 39, 10, 1, true⟩, ⟨74, 75, 8, 39, 12, 4, true⟩,
   ⟨150, 151, 16, 39, 7, 1, true⟩, ⟨151, 152, 16, 39, 7, 1, true⟩,
   ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 11, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 9, 1, false⟩,
   ⟨320, 321, 32, 38, 9, 1, false⟩, ⟨321, 322, 32, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 9, 1, false⟩, ⟨645, 646, 64, 38, 10, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨647, 648, 64, 38, 11, 1, false⟩,
   ⟨1296, 1297, 128, 38, 11, 1, false⟩, ⟨1297, 1298, 128, 38, 12, 1, false⟩,
   ⟨2596, 2597, 256, 44, 12, 1, false⟩, ⟨2597, 2598, 256, 44, 15, 2, false⟩]
theorem pcp022_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 8 48 1 2598 256 72 8 pcp022_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od8_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 8
        72 8 2598 256) :=
  pcp022_oddSeg 8 72 8 (by decide) 2598 256 (by decide)
    pcp022_od8_s0_boxes rfl pcp022_od8_s0_ok

theorem pcp022_od8_s1_0 :
    pcp022_odBoxOk 8
      ⟨1319, 1320, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_1 :
    pcp022_odBoxOk 8
      ⟨660, 661, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_2 :
    pcp022_odBoxOk 8
      ⟨661, 662, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_3 :
    pcp022_odBoxOk 8
      ⟨662, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_4 :
    pcp022_odBoxOk 8
      ⟨663, 664, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_5 :
    pcp022_odBoxOk 8
      ⟨332, 333, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_6 :
    pcp022_odBoxOk 8
      ⟨333, 334, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_7 :
    pcp022_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_8 :
    pcp022_odBoxOk 8
      ⟨335, 336, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_9 :
    pcp022_odBoxOk 8
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_10 :
    pcp022_odBoxOk 8
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_11 :
    pcp022_odBoxOk 8
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_12 :
    pcp022_odBoxOk 8
      ⟨339, 340, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_13 :
    pcp022_odBoxOk 8
      ⟨170, 171, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_14 :
    pcp022_odBoxOk 8
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_15 :
    pcp022_odBoxOk 8
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_16 :
    pcp022_odBoxOk 8
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_17 :
    pcp022_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_18 :
    pcp022_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_19 :
    pcp022_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_20 :
    pcp022_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_21 :
    pcp022_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_22 :
    pcp022_odBoxOk 8
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_23 :
    pcp022_odBoxOk 8
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_24 :
    pcp022_odBoxOk 8
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_25 :
    pcp022_odBoxOk 8
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_26 :
    pcp022_odBoxOk 8
      ⟨183, 185, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_27 :
    pcp022_odBoxOk 8
      ⟨185, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_28 :
    pcp022_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_29 :
    pcp022_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_30 :
    pcp022_odBoxOk 8
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_31 :
    pcp022_odBoxOk 8
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_32 :
    pcp022_odBoxOk 8
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_33 :
    pcp022_odBoxOk 8
      ⟨197, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_34 :
    pcp022_odBoxOk 8
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_35 :
    pcp022_odBoxOk 8
      ⟨201, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_36 :
    pcp022_odBoxOk 8
      ⟨203, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_37 :
    pcp022_odBoxOk 8
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_38 :
    pcp022_odBoxOk 8
      ⟨207, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_39 :
    pcp022_odBoxOk 8
      ⟨209, 211, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_40 :
    pcp022_odBoxOk 8
      ⟨211, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_41 :
    pcp022_odBoxOk 8
      ⟨213, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_42 :
    pcp022_odBoxOk 8
      ⟨215, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_43 :
    pcp022_odBoxOk 8
      ⟨217, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_44 :
    pcp022_odBoxOk 8
      ⟨219, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_45 :
    pcp022_odBoxOk 8
      ⟨221, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_46 :
    pcp022_odBoxOk 8
      ⟨223, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_47 :
    pcp022_odBoxOk 8
      ⟨225, 227, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_48 :
    pcp022_odBoxOk 8
      ⟨227, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_49 :
    pcp022_odBoxOk 8
      ⟨229, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_50 :
    pcp022_odBoxOk 8
      ⟨231, 233, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_51 :
    pcp022_odBoxOk 8
      ⟨233, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_52 :
    pcp022_odBoxOk 8
      ⟨235, 239, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_53 :
    pcp022_odBoxOk 8
      ⟨239, 243, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_54 :
    pcp022_odBoxOk 8
      ⟨243, 247, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_55 :
    pcp022_odBoxOk 8
      ⟨247, 251, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_56 :
    pcp022_odBoxOk 8
      ⟨251, 255, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_57 :
    pcp022_odBoxOk 8
      ⟨255, 259, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_58 :
    pcp022_odBoxOk 8
      ⟨259, 263, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_59 :
    pcp022_odBoxOk 8
      ⟨263, 267, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_60 :
    pcp022_odBoxOk 8
      ⟨267, 271, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_61 :
    pcp022_odBoxOk 8
      ⟨271, 275, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_62 :
    pcp022_odBoxOk 8
      ⟨275, 279, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_63 :
    pcp022_odBoxOk 8
      ⟨279, 283, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_64 :
    pcp022_odBoxOk 8
      ⟨283, 287, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_65 :
    pcp022_odBoxOk 8
      ⟨287, 291, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_66 :
    pcp022_odBoxOk 8
      ⟨291, 295, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_67 :
    pcp022_odBoxOk 8
      ⟨295, 299, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_68 :
    pcp022_odBoxOk 8
      ⟨299, 303, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_69 :
    pcp022_odBoxOk 8
      ⟨303, 307, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_70 :
    pcp022_odBoxOk 8
      ⟨307, 311, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_71 :
    pcp022_odBoxOk 8
      ⟨311, 315, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_72 :
    pcp022_odBoxOk 8
      ⟨315, 323, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_73 :
    pcp022_odBoxOk 8
      ⟨323, 331, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_74 :
    pcp022_odBoxOk 8
      ⟨331, 339, 16, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_75 :
    pcp022_odBoxOk 8
      ⟨339, 347, 16, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_76 :
    pcp022_odBoxOk 8
      ⟨347, 355, 16, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_77 :
    pcp022_odBoxOk 8
      ⟨355, 363, 16, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_78 :
    pcp022_odBoxOk 8
      ⟨363, 371, 16, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_79 :
    pcp022_odBoxOk 8
      ⟨371, 379, 16, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_80 :
    pcp022_odBoxOk 8
      ⟨379, 387, 16, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_81 :
    pcp022_odBoxOk 8
      ⟨387, 395, 16, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_82 :
    pcp022_odBoxOk 8
      ⟨395, 403, 16, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_83 :
    pcp022_odBoxOk 8
      ⟨403, 411, 16, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_84 :
    pcp022_odBoxOk 8
      ⟨411, 419, 16, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_85 :
    pcp022_odBoxOk 8
      ⟨419, 427, 16, 22, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_86 :
    pcp022_odBoxOk 8
      ⟨427, 435, 16, 22, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_87 :
    pcp022_odBoxOk 8
      ⟨435, 443, 16, 21, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_88 :
    pcp022_odBoxOk 8
      ⟨443, 451, 16, 21, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_89 :
    pcp022_odBoxOk 8
      ⟨451, 467, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_90 :
    pcp022_odBoxOk 8
      ⟨467, 483, 16, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_91 :
    pcp022_odBoxOk 8
      ⟨483, 499, 16, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_92 :
    pcp022_odBoxOk 8
      ⟨499, 515, 16, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_93 :
    pcp022_odBoxOk 8
      ⟨515, 531, 16, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_94 :
    pcp022_odBoxOk 8
      ⟨531, 547, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_95 :
    pcp022_odBoxOk 8
      ⟨547, 563, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_96 :
    pcp022_odBoxOk 8
      ⟨563, 579, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_97 :
    pcp022_odBoxOk 8
      ⟨579, 595, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_98 :
    pcp022_odBoxOk 8
      ⟨595, 611, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_99 :
    pcp022_odBoxOk 8
      ⟨611, 627, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_100 :
    pcp022_odBoxOk 8
      ⟨627, 643, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_101 :
    pcp022_odBoxOk 8
      ⟨643, 659, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_102 :
    pcp022_odBoxOk 8
      ⟨659, 675, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_103 :
    pcp022_odBoxOk 8
      ⟨675, 691, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_104 :
    pcp022_odBoxOk 8
      ⟨691, 707, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_105 :
    pcp022_odBoxOk 8
      ⟨707, 739, 16, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od8_s1_106 :
    pcp022_odBoxOk 8
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp022_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨1319, 1320, 128, 38, 12, 1, false⟩, ⟨660, 661, 64, 38, 13, 1, false⟩,
   ⟨661, 662, 64, 38, 11, 1, false⟩, ⟨662, 663, 64, 38, 10, 1, false⟩,
   ⟨663, 664, 64, 38, 9, 1, false⟩, ⟨332, 333, 32, 38, 12, 1, false⟩,
   ⟨333, 334, 32, 38, 10, 1, false⟩, ⟨334, 335, 32, 38, 9, 1, false⟩,
   ⟨335, 336, 32, 38, 9, 1, false⟩, ⟨336, 337, 32, 38, 9, 1, false⟩,
   ⟨337, 338, 32, 38, 9, 1, false⟩, ⟨338, 339, 32, 38, 8, 1, false⟩,
   ⟨339, 340, 32, 38, 8, 1, false⟩, ⟨170, 171, 16, 38, 10, 1, false⟩,
   ⟨171, 172, 16, 38, 9, 1, false⟩, ⟨172, 173, 16, 38, 9, 1, false⟩,
   ⟨173, 174, 16, 38, 8, 1, false⟩, ⟨174, 175, 16, 38, 7, 1, false⟩,
   ⟨175, 176, 16, 38, 7, 1, false⟩, ⟨176, 177, 16, 37, 7, 1, false⟩,
   ⟨177, 178, 16, 37, 7, 1, false⟩, ⟨178, 179, 16, 37, 7, 1, false⟩,
   ⟨179, 180, 16, 37, 7, 1, false⟩, ⟨180, 181, 16, 37, 7, 1, false⟩,
   ⟨181, 182, 16, 37, 7, 1, false⟩, ⟨182, 183, 16, 37, 7, 1, false⟩,
   ⟨183, 185, 16, 37, 10, 1, false⟩, ⟨185, 187, 16, 37, 8, 1, false⟩,
   ⟨187, 189, 16, 37, 7, 1, false⟩, ⟨189, 191, 16, 37, 7, 1, false⟩,
   ⟨191, 193, 16, 37, 7, 1, false⟩, ⟨193, 195, 16, 36, 7, 1, false⟩,
   ⟨195, 197, 16, 36, 7, 1, false⟩, ⟨197, 199, 16, 36, 7, 1, false⟩,
   ⟨199, 201, 16, 36, 7, 1, false⟩, ⟨201, 203, 16, 36, 7, 1, false⟩,
   ⟨203, 205, 16, 36, 7, 1, false⟩, ⟨205, 207, 16, 36, 7, 1, false⟩,
   ⟨207, 209, 16, 36, 6, 1, false⟩, ⟨209, 211, 16, 35, 6, 1, false⟩,
   ⟨211, 213, 16, 35, 6, 1, false⟩, ⟨213, 215, 16, 35, 6, 1, false⟩,
   ⟨215, 217, 16, 35, 6, 1, false⟩, ⟨217, 219, 16, 35, 5, 1, false⟩,
   ⟨219, 221, 16, 35, 5, 1, false⟩, ⟨221, 223, 16, 35, 5, 1, false⟩,
   ⟨223, 225, 16, 35, 5, 1, false⟩, ⟨225, 227, 16, 34, 5, 1, false⟩,
   ⟨227, 229, 16, 34, 5, 1, false⟩, ⟨229, 231, 16, 34, 5, 1, false⟩,
   ⟨231, 233, 16, 34, 5, 1, false⟩, ⟨233, 235, 16, 34, 5, 1, false⟩,
   ⟨235, 239, 16, 34, 8, 1, false⟩, ⟨239, 243, 16, 34, 7, 1, false⟩,
   ⟨243, 247, 16, 33, 7, 1, false⟩, ⟨247, 251, 16, 33, 7, 1, false⟩,
   ⟨251, 255, 16, 33, 6, 1, false⟩, ⟨255, 259, 16, 33, 6, 1, false⟩,
   ⟨259, 263, 16, 32, 5, 1, false⟩, ⟨263, 267, 16, 32, 5, 1, false⟩]
def pcp022_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨267, 271, 16, 32, 5, 1, false⟩, ⟨271, 275, 16, 32, 5, 1, false⟩,
   ⟨275, 279, 16, 31, 5, 1, false⟩, ⟨279, 283, 16, 31, 5, 1, false⟩,
   ⟨283, 287, 16, 31, 5, 1, false⟩, ⟨287, 291, 16, 31, 5, 1, false⟩,
   ⟨291, 295, 16, 30, 5, 1, false⟩, ⟨295, 299, 16, 30, 5, 1, false⟩,
   ⟨299, 303, 16, 30, 5, 1, false⟩, ⟨303, 307, 16, 30, 5, 1, false⟩,
   ⟨307, 311, 16, 29, 5, 1, false⟩, ⟨311, 315, 16, 29, 5, 1, false⟩,
   ⟨315, 323, 16, 29, 7, 1, false⟩, ⟨323, 331, 16, 28, 6, 1, false⟩,
   ⟨331, 339, 16, 28, 5, 1, false⟩, ⟨339, 347, 16, 27, 5, 1, false⟩,
   ⟨347, 355, 16, 27, 5, 1, false⟩, ⟨355, 363, 16, 26, 5, 1, false⟩,
   ⟨363, 371, 16, 26, 5, 1, false⟩, ⟨371, 379, 16, 25, 5, 1, false⟩,
   ⟨379, 387, 16, 25, 5, 1, false⟩, ⟨387, 395, 16, 24, 5, 1, false⟩,
   ⟨395, 403, 16, 24, 5, 1, false⟩, ⟨403, 411, 16, 23, 5, 1, false⟩,
   ⟨411, 419, 16, 23, 5, 1, false⟩, ⟨419, 427, 16, 22, 4, 1, false⟩,
   ⟨427, 435, 16, 22, 4, 1, false⟩, ⟨435, 443, 16, 21, 4, 1, false⟩,
   ⟨443, 451, 16, 21, 4, 1, false⟩, ⟨451, 467, 16, 20, 6, 1, false⟩,
   ⟨467, 483, 16, 19, 5, 1, false⟩, ⟨483, 499, 16, 18, 5, 1, false⟩,
   ⟨499, 515, 16, 17, 5, 1, false⟩, ⟨515, 531, 16, 16, 7, 0, false⟩,
   ⟨531, 547, 16, 15, 5, 0, false⟩, ⟨547, 563, 16, 14, 5, 0, false⟩,
   ⟨563, 579, 16, 13, 5, 0, false⟩, ⟨579, 595, 16, 12, 5, 0, false⟩,
   ⟨595, 611, 16, 11, 5, 0, false⟩, ⟨611, 627, 16, 10, 5, 0, false⟩,
   ⟨627, 643, 16, 9, 5, 0, false⟩, ⟨643, 659, 16, 8, 4, 0, false⟩, ⟨659, 675, 16, 7, 4, 0, false⟩,
   ⟨675, 691, 16, 6, 4, 0, false⟩, ⟨691, 707, 16, 5, 3, 0, false⟩, ⟨707, 739, 16, 4, 4, 1, false⟩,
   ⟨739, 768, 16, 2, 2, 0, false⟩]
def pcp022_od8_s1_boxes : List OddFastBox :=
  pcp022_od8_s1_boxes_c0 ++ pcp022_od8_s1_boxes_c1
private theorem pcp022_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 8 48 1 768 16
      267 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 8 48 1 768 16
      1319 128 (pcp022_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_59 <|
  hr
private theorem pcp022_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 8 48 1 768 16
      267 16 pcp022_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od8_s1_106 <|
  checkOddSegFast_nil (by decide)
theorem pcp022_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 8 48 1 768 16
      1319 128 pcp022_od8_s1_boxes = true :=
  pcp022_od8_s1_ok_s0 <|
  pcp022_od8_s1_ok_last

theorem pcp022_od8_s1 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 8
        1319 128 768 16) :=
  pcp022_oddSeg 8 1319 128 (by decide) 768 16 (by decide)
    pcp022_od8_s1_boxes rfl pcp022_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
