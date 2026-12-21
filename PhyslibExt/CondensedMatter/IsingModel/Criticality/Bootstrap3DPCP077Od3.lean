/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP077Core

/-!
# Parent Odd Continuum Chunk 3 for `[509/1000,1021/2000]x[513/400,517/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp077_od3_s0_0 :
    pcp077_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od3_s0_1 :
    pcp077_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od3_s0_2 :
    pcp077_odBoxOk 3
      ⟨130, 131, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od3_s0_3 :
    pcp077_odBoxOk 3
      ⟨131, 132, 32, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp077_od3_s0_4 :
    pcp077_odBoxOk 3
      ⟨264, 265, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp077_od3_s0_5 :
    pcp077_odBoxOk 3
      ⟨1060, 1061, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp077_od3_s0_6 :
    pcp077_odBoxOk 3
      ⟨2122, 2123, 512, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp077_od3_s0_7 :
    pcp077_odBoxOk 3
      ⟨4246, 4247, 1024, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp077_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 17, 1, true⟩, ⟨131, 132, 32, 44, 15, 5, true⟩,
   ⟨264, 265, 64, 44, 14, 4, true⟩, ⟨1060, 1061, 256, 50, 15, 4, true⟩,
   ⟨2122, 2123, 512, 50, 16, 4, true⟩, ⟨4246, 4247, 1024, 50, 17, 5, true⟩]
theorem pcp077_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 3 48 1 4247 1024 128 32 pcp077_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp077_od3_s0 :
    OnRect 1018 1021 2565 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp077_alpha 48 1 3
        128 32 4247 1024) :=
  pcp077_oddSeg 3 128 32 (by decide) 4247 1024 (by decide)
    pcp077_od3_s0_boxes rfl pcp077_od3_s0_ok

theorem pcp077_od3_s1_0 :
    pcp077_odBoxOk 3
      ⟨4983, 4985, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_1 :
    pcp077_odBoxOk 3
      ⟨4985, 4989, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_2 :
    pcp077_odBoxOk 3
      ⟨4989, 4997, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_3 :
    pcp077_odBoxOk 3
      ⟨4997, 5013, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_4 :
    pcp077_odBoxOk 3
      ⟨5013, 5045, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_5 :
    pcp077_odBoxOk 3
      ⟨5045, 5077, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_6 :
    pcp077_odBoxOk 3
      ⟨5077, 5109, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_7 :
    pcp077_odBoxOk 3
      ⟨5109, 5141, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_8 :
    pcp077_odBoxOk 3
      ⟨5141, 5173, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_9 :
    pcp077_odBoxOk 3
      ⟨5173, 5237, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_10 :
    pcp077_odBoxOk 3
      ⟨5237, 5301, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_11 :
    pcp077_odBoxOk 3
      ⟨5301, 5365, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_12 :
    pcp077_odBoxOk 3
      ⟨5365, 5429, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_13 :
    pcp077_odBoxOk 3
      ⟨5429, 5493, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_14 :
    pcp077_odBoxOk 3
      ⟨5493, 5557, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_15 :
    pcp077_odBoxOk 3
      ⟨5557, 5621, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_16 :
    pcp077_odBoxOk 3
      ⟨5621, 5685, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_17 :
    pcp077_odBoxOk 3
      ⟨5685, 5749, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_18 :
    pcp077_odBoxOk 3
      ⟨5749, 5877, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_19 :
    pcp077_odBoxOk 3
      ⟨5877, 6005, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_20 :
    pcp077_odBoxOk 3
      ⟨6005, 6133, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_21 :
    pcp077_odBoxOk 3
      ⟨6133, 6261, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_22 :
    pcp077_odBoxOk 3
      ⟨6261, 6389, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_23 :
    pcp077_odBoxOk 3
      ⟨6389, 6517, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_24 :
    pcp077_odBoxOk 3
      ⟨6517, 6645, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_25 :
    pcp077_odBoxOk 3
      ⟨6645, 6773, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_26 :
    pcp077_odBoxOk 3
      ⟨6773, 6901, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_27 :
    pcp077_odBoxOk 3
      ⟨6901, 7029, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_28 :
    pcp077_odBoxOk 3
      ⟨7029, 7157, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_29 :
    pcp077_odBoxOk 3
      ⟨7157, 7285, 1024, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_30 :
    pcp077_odBoxOk 3
      ⟨7285, 7541, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_31 :
    pcp077_odBoxOk 3
      ⟨7541, 7797, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_32 :
    pcp077_odBoxOk 3
      ⟨7797, 8053, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_33 :
    pcp077_odBoxOk 3
      ⟨8053, 8309, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_34 :
    pcp077_odBoxOk 3
      ⟨8309, 8565, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_35 :
    pcp077_odBoxOk 3
      ⟨8565, 8821, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_36 :
    pcp077_odBoxOk 3
      ⟨8821, 9077, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_37 :
    pcp077_odBoxOk 3
      ⟨9077, 9333, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_38 :
    pcp077_odBoxOk 3
      ⟨9333, 9589, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_39 :
    pcp077_odBoxOk 3
      ⟨9589, 9845, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_40 :
    pcp077_odBoxOk 3
      ⟨9845, 10101, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_41 :
    pcp077_odBoxOk 3
      ⟨10101, 10357, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_42 :
    pcp077_odBoxOk 3
      ⟨10357, 10869, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_43 :
    pcp077_odBoxOk 3
      ⟨10869, 11381, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_44 :
    pcp077_odBoxOk 3
      ⟨11381, 11893, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_45 :
    pcp077_odBoxOk 3
      ⟨11893, 12405, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_46 :
    pcp077_odBoxOk 3
      ⟨12405, 12917, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_47 :
    pcp077_odBoxOk 3
      ⟨12917, 13429, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_48 :
    pcp077_odBoxOk 3
      ⟨13429, 13941, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_49 :
    pcp077_odBoxOk 3
      ⟨13941, 14453, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_50 :
    pcp077_odBoxOk 3
      ⟨14453, 14965, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_51 :
    pcp077_odBoxOk 3
      ⟨14965, 15477, 1024, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_52 :
    pcp077_odBoxOk 3
      ⟨15477, 15989, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_53 :
    pcp077_odBoxOk 3
      ⟨15989, 16501, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_54 :
    pcp077_odBoxOk 3
      ⟨16501, 17525, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_55 :
    pcp077_odBoxOk 3
      ⟨17525, 18549, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_56 :
    pcp077_odBoxOk 3
      ⟨18549, 19573, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_57 :
    pcp077_odBoxOk 3
      ⟨19573, 20597, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_58 :
    pcp077_odBoxOk 3
      ⟨20597, 21621, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_59 :
    pcp077_odBoxOk 3
      ⟨21621, 22645, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_60 :
    pcp077_odBoxOk 3
      ⟨22645, 23669, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_61 :
    pcp077_odBoxOk 3
      ⟨23669, 24693, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_62 :
    pcp077_odBoxOk 3
      ⟨24693, 25717, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_63 :
    pcp077_odBoxOk 3
      ⟨25717, 26741, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_64 :
    pcp077_odBoxOk 3
      ⟨26741, 27765, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_65 :
    pcp077_odBoxOk 3
      ⟨27765, 28789, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_66 :
    pcp077_odBoxOk 3
      ⟨28789, 30837, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_67 :
    pcp077_odBoxOk 3
      ⟨30837, 32885, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_68 :
    pcp077_odBoxOk 3
      ⟨32885, 34933, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_69 :
    pcp077_odBoxOk 3
      ⟨34933, 36981, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_70 :
    pcp077_odBoxOk 3
      ⟨36981, 39029, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_71 :
    pcp077_odBoxOk 3
      ⟨39029, 41077, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_72 :
    pcp077_odBoxOk 3
      ⟨41077, 43125, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_73 :
    pcp077_odBoxOk 3
      ⟨43125, 45173, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_74 :
    pcp077_odBoxOk 3
      ⟨90346, 94325, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od3_s1_75 :
    pcp077_odBoxOk 3
      ⟨94325, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp077_od3_s1_boxes : List OddFastBox :=
  [⟨4983, 4985, 1024, 50, 13, 1, false⟩, ⟨4985, 4989, 1024, 50, 12, 1, false⟩,
   ⟨4989, 4997, 1024, 44, 12, 1, false⟩, ⟨4997, 5013, 1024, 44, 12, 1, false⟩,
   ⟨5013, 5045, 1024, 44, 13, 1, false⟩, ⟨5045, 5077, 1024, 44, 12, 1, false⟩,
   ⟨5077, 5109, 1024, 44, 11, 1, false⟩, ⟨5109, 5141, 1024, 44, 11, 1, false⟩,
   ⟨5141, 5173, 1024, 43, 10, 1, false⟩, ⟨5173, 5237, 1024, 43, 12, 1, false⟩,
   ⟨5237, 5301, 1024, 43, 11, 1, false⟩, ⟨5301, 5365, 1024, 43, 10, 1, false⟩,
   ⟨5365, 5429, 1024, 43, 10, 1, false⟩, ⟨5429, 5493, 1024, 43, 9, 1, false⟩,
   ⟨5493, 5557, 1024, 43, 9, 1, false⟩, ⟨5557, 5621, 1024, 43, 9, 1, false⟩,
   ⟨5621, 5685, 1024, 43, 9, 1, false⟩, ⟨5685, 5749, 1024, 43, 8, 1, false⟩,
   ⟨5749, 5877, 1024, 43, 11, 1, false⟩, ⟨5877, 6005, 1024, 43, 9, 1, false⟩,
   ⟨6005, 6133, 1024, 43, 9, 1, false⟩, ⟨6133, 6261, 1024, 43, 8, 1, false⟩,
   ⟨6261, 6389, 1024, 42, 8, 1, false⟩, ⟨6389, 6517, 1024, 42, 8, 1, false⟩,
   ⟨6517, 6645, 1024, 42, 7, 1, false⟩, ⟨6645, 6773, 1024, 42, 7, 1, false⟩,
   ⟨6773, 6901, 1024, 42, 7, 1, false⟩, ⟨6901, 7029, 1024, 42, 7, 1, false⟩,
   ⟨7029, 7157, 1024, 42, 7, 1, false⟩, ⟨7157, 7285, 1024, 42, 6, 1, false⟩,
   ⟨7285, 7541, 1024, 41, 9, 1, false⟩, ⟨7541, 7797, 1024, 41, 8, 1, false⟩,
   ⟨7797, 8053, 1024, 41, 7, 1, false⟩, ⟨8053, 8309, 1024, 41, 7, 1, false⟩,
   ⟨8309, 8565, 1024, 40, 6, 1, false⟩, ⟨8565, 8821, 1024, 40, 6, 1, false⟩,
   ⟨8821, 9077, 1024, 40, 6, 1, false⟩, ⟨9077, 9333, 1024, 40, 6, 1, false⟩,
   ⟨9333, 9589, 1024, 39, 5, 1, false⟩, ⟨9589, 9845, 1024, 39, 5, 1, false⟩,
   ⟨9845, 10101, 1024, 39, 5, 1, false⟩, ⟨10101, 10357, 1024, 39, 5, 1, false⟩,
   ⟨10357, 10869, 1024, 38, 8, 1, false⟩, ⟨10869, 11381, 1024, 38, 7, 1, false⟩,
   ⟨11381, 11893, 1024, 37, 6, 1, false⟩, ⟨11893, 12405, 1024, 37, 6, 1, false⟩,
   ⟨12405, 12917, 1024, 36, 5, 1, false⟩, ⟨12917, 13429, 1024, 36, 5, 1, false⟩,
   ⟨13429, 13941, 1024, 35, 5, 1, false⟩, ⟨13941, 14453, 1024, 35, 5, 1, false⟩,
   ⟨14453, 14965, 1024, 34, 5, 1, false⟩, ⟨14965, 15477, 1024, 34, 4, 1, false⟩,
   ⟨15477, 15989, 1024, 33, 6, 0, false⟩, ⟨15989, 16501, 1024, 33, 5, 0, false⟩,
   ⟨16501, 17525, 1024, 32, 7, 1, false⟩, ⟨17525, 18549, 1024, 31, 6, 1, false⟩,
   ⟨18549, 19573, 1024, 30, 8, 0, false⟩, ⟨19573, 20597, 1024, 29, 6, 0, false⟩,
   ⟨20597, 21621, 1024, 28, 5, 0, false⟩, ⟨21621, 22645, 1024, 27, 5, 0, false⟩,
   ⟨22645, 23669, 1024, 26, 5, 0, false⟩, ⟨23669, 24693, 1024, 25, 4, 0, false⟩,
   ⟨24693, 25717, 1024, 24, 4, 0, false⟩, ⟨25717, 26741, 1024, 23, 4, 0, false⟩,
   ⟨26741, 27765, 1024, 22, 4, 0, false⟩, ⟨27765, 28789, 1024, 21, 4, 0, false⟩,
   ⟨28789, 30837, 1024, 20, 7, 0, false⟩, ⟨30837, 32885, 1024, 18, 5, 0, false⟩,
   ⟨32885, 34933, 1024, 16, 5, 0, false⟩, ⟨34933, 36981, 1024, 14, 5, 0, false⟩,
   ⟨36981, 39029, 1024, 12, 5, 0, false⟩, ⟨39029, 41077, 1024, 10, 4, 0, false⟩,
   ⟨41077, 43125, 1024, 8, 4, 0, false⟩, ⟨43125, 45173, 1024, 6, 4, 0, false⟩,
   ⟨90346, 94325, 2048, 4, 3, 0, false⟩, ⟨94325, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp077_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 3 48 1 98304 2048 4983 1024 pcp077_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp077_od3_s1 :
    OnRect 1018 1021 2565 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp077_alpha 48 1 3
        4983 1024 98304 2048) :=
  pcp077_oddSeg 3 4983 1024 (by decide) 98304 2048 (by decide)
    pcp077_od3_s1_boxes rfl pcp077_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
