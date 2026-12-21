/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_od3_s0_0 :
    pcp015_odBoxOk 3
      ⟨257, 259, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_1 :
    pcp015_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_2 :
    pcp015_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_3 :
    pcp015_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_4 :
    pcp015_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_5 :
    pcp015_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_6 :
    pcp015_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_7 :
    pcp015_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_8 :
    pcp015_odBoxOk 3
      ⟨273, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_9 :
    pcp015_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_10 :
    pcp015_odBoxOk 3
      ⟨277, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_11 :
    pcp015_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_12 :
    pcp015_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_13 :
    pcp015_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_14 :
    pcp015_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_15 :
    pcp015_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_16 :
    pcp015_odBoxOk 3
      ⟨284, 285, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_17 :
    pcp015_odBoxOk 3
      ⟨285, 286, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_18 :
    pcp015_odBoxOk 3
      ⟨572, 573, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_19 :
    pcp015_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_20 :
    pcp015_odBoxOk 3
      ⟨574, 575, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od3_s0_21 :
    pcp015_odBoxOk 3
      ⟨575, 576, 128, 44, 18, 5, true⟩ = true := by
  decide +kernel
def pcp015_od3_s0_boxes : List OddFastBox :=
  [⟨257, 259, 64, 44, 16, 4, true⟩, ⟨259, 261, 64, 44, 14, 1, true⟩,
   ⟨261, 263, 64, 44, 13, 1, true⟩, ⟨263, 265, 64, 44, 13, 1, true⟩,
   ⟨265, 267, 64, 44, 13, 1, true⟩, ⟨267, 269, 64, 44, 13, 1, true⟩,
   ⟨269, 271, 64, 44, 13, 1, true⟩, ⟨271, 273, 64, 44, 13, 1, true⟩,
   ⟨273, 275, 64, 44, 14, 1, true⟩, ⟨275, 277, 64, 44, 14, 1, true⟩,
   ⟨277, 279, 64, 44, 16, 1, true⟩, ⟨279, 280, 64, 44, 13, 1, true⟩,
   ⟨280, 281, 64, 44, 14, 1, true⟩, ⟨281, 282, 64, 44, 14, 1, true⟩,
   ⟨282, 283, 64, 44, 14, 1, true⟩, ⟨283, 284, 64, 44, 14, 1, true⟩,
   ⟨284, 285, 64, 44, 15, 1, true⟩, ⟨285, 286, 64, 44, 15, 4, true⟩,
   ⟨572, 573, 128, 44, 16, 1, true⟩, ⟨573, 574, 128, 44, 14, 4, true⟩,
   ⟨574, 575, 128, 44, 15, 4, true⟩, ⟨575, 576, 128, 44, 18, 5, true⟩]
theorem pcp015_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 3 48 1 576 128 257 64 pcp015_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od3_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 3
        257 64 576 128) :=
  pcp015_oddSeg 3 257 64 (by decide) 576 128 (by decide)
    pcp015_od3_s0_boxes rfl pcp015_od3_s0_ok

theorem pcp015_od3_s1_0 :
    pcp015_odBoxOk 3
      ⟨610, 611, 128, 44, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_1 :
    pcp015_odBoxOk 3
      ⟨611, 612, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_2 :
    pcp015_odBoxOk 3
      ⟨612, 613, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_3 :
    pcp015_odBoxOk 3
      ⟨613, 614, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_4 :
    pcp015_odBoxOk 3
      ⟨614, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_5 :
    pcp015_odBoxOk 3
      ⟨615, 616, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_6 :
    pcp015_odBoxOk 3
      ⟨616, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_7 :
    pcp015_odBoxOk 3
      ⟨617, 618, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_8 :
    pcp015_odBoxOk 3
      ⟨618, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_9 :
    pcp015_odBoxOk 3
      ⟨619, 621, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_10 :
    pcp015_odBoxOk 3
      ⟨621, 623, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_11 :
    pcp015_odBoxOk 3
      ⟨623, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_12 :
    pcp015_odBoxOk 3
      ⟨625, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_13 :
    pcp015_odBoxOk 3
      ⟨627, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_14 :
    pcp015_odBoxOk 3
      ⟨629, 631, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_15 :
    pcp015_odBoxOk 3
      ⟨631, 633, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_16 :
    pcp015_odBoxOk 3
      ⟨633, 635, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_17 :
    pcp015_odBoxOk 3
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_18 :
    pcp015_odBoxOk 3
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_19 :
    pcp015_odBoxOk 3
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_20 :
    pcp015_odBoxOk 3
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_21 :
    pcp015_odBoxOk 3
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_22 :
    pcp015_odBoxOk 3
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_23 :
    pcp015_odBoxOk 3
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_24 :
    pcp015_odBoxOk 3
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_25 :
    pcp015_odBoxOk 3
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_26 :
    pcp015_odBoxOk 3
      ⟨653, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_27 :
    pcp015_odBoxOk 3
      ⟨655, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_28 :
    pcp015_odBoxOk 3
      ⟨657, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_29 :
    pcp015_odBoxOk 3
      ⟨659, 661, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_30 :
    pcp015_odBoxOk 3
      ⟨661, 663, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_31 :
    pcp015_odBoxOk 3
      ⟨663, 665, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_32 :
    pcp015_odBoxOk 3
      ⟨665, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_33 :
    pcp015_odBoxOk 3
      ⟨667, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_34 :
    pcp015_odBoxOk 3
      ⟨669, 671, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_35 :
    pcp015_odBoxOk 3
      ⟨671, 673, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_36 :
    pcp015_odBoxOk 3
      ⟨673, 675, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_37 :
    pcp015_odBoxOk 3
      ⟨675, 677, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_38 :
    pcp015_odBoxOk 3
      ⟨677, 679, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_39 :
    pcp015_odBoxOk 3
      ⟨679, 681, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_40 :
    pcp015_odBoxOk 3
      ⟨681, 683, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_41 :
    pcp015_odBoxOk 3
      ⟨683, 685, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_42 :
    pcp015_odBoxOk 3
      ⟨685, 686, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_43 :
    pcp015_odBoxOk 3
      ⟨686, 687, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_44 :
    pcp015_odBoxOk 3
      ⟨687, 688, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_45 :
    pcp015_odBoxOk 3
      ⟨688, 689, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_46 :
    pcp015_odBoxOk 3
      ⟨689, 690, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_47 :
    pcp015_odBoxOk 3
      ⟨690, 691, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_48 :
    pcp015_odBoxOk 3
      ⟨691, 692, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_49 :
    pcp015_odBoxOk 3
      ⟨692, 693, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_50 :
    pcp015_odBoxOk 3
      ⟨693, 694, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_51 :
    pcp015_odBoxOk 3
      ⟨1388, 1389, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_52 :
    pcp015_odBoxOk 3
      ⟨1389, 1390, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_53 :
    pcp015_odBoxOk 3
      ⟨1390, 1391, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_54 :
    pcp015_odBoxOk 3
      ⟨1391, 1392, 256, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_55 :
    pcp015_odBoxOk 3
      ⟨2784, 2785, 512, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_56 :
    pcp015_odBoxOk 3
      ⟨2785, 2786, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_57 :
    pcp015_odBoxOk 3
      ⟨5572, 5573, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s1_58 :
    pcp015_odBoxOk 3
      ⟨5573, 5574, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
def pcp015_od3_s1_boxes : List OddFastBox :=
  [⟨610, 611, 128, 44, 18, 1, false⟩, ⟨611, 612, 128, 44, 16, 1, false⟩,
   ⟨612, 613, 128, 44, 15, 1, false⟩, ⟨613, 614, 128, 44, 14, 1, false⟩,
   ⟨614, 615, 128, 44, 14, 1, false⟩, ⟨615, 616, 128, 44, 14, 1, false⟩,
   ⟨616, 617, 128, 44, 14, 1, false⟩, ⟨617, 618, 128, 44, 14, 1, false⟩,
   ⟨618, 619, 128, 44, 14, 1, false⟩, ⟨619, 621, 128, 44, 16, 1, false⟩,
   ⟨621, 623, 128, 44, 15, 1, false⟩, ⟨623, 625, 128, 44, 14, 1, false⟩,
   ⟨625, 627, 128, 44, 14, 1, false⟩, ⟨627, 629, 128, 44, 14, 1, false⟩,
   ⟨629, 631, 128, 44, 14, 1, false⟩, ⟨631, 633, 128, 44, 14, 1, false⟩,
   ⟨633, 635, 128, 44, 14, 1, false⟩, ⟨635, 637, 128, 44, 13, 1, false⟩,
   ⟨637, 639, 128, 44, 13, 1, false⟩, ⟨639, 641, 128, 44, 13, 1, false⟩,
   ⟨641, 643, 128, 43, 13, 1, false⟩, ⟨643, 645, 128, 43, 13, 1, false⟩,
   ⟨645, 647, 128, 43, 13, 1, false⟩, ⟨647, 649, 128, 43, 13, 1, false⟩,
   ⟨649, 651, 128, 43, 13, 1, false⟩, ⟨651, 653, 128, 43, 13, 1, false⟩,
   ⟨653, 655, 128, 43, 13, 1, false⟩, ⟨655, 657, 128, 43, 13, 1, false⟩,
   ⟨657, 659, 128, 43, 13, 1, false⟩, ⟨659, 661, 128, 43, 13, 1, false⟩,
   ⟨661, 663, 128, 43, 13, 1, false⟩, ⟨663, 665, 128, 43, 13, 1, false⟩,
   ⟨665, 667, 128, 43, 13, 1, false⟩, ⟨667, 669, 128, 43, 13, 1, false⟩,
   ⟨669, 671, 128, 43, 14, 1, false⟩, ⟨671, 673, 128, 43, 14, 1, false⟩,
   ⟨673, 675, 128, 43, 14, 1, false⟩, ⟨675, 677, 128, 43, 14, 1, false⟩,
   ⟨677, 679, 128, 43, 14, 1, false⟩, ⟨679, 681, 128, 43, 14, 1, false⟩,
   ⟨681, 683, 128, 43, 15, 1, false⟩, ⟨683, 685, 128, 43, 16, 1, false⟩,
   ⟨685, 686, 128, 43, 14, 1, false⟩, ⟨686, 687, 128, 43, 14, 1, false⟩,
   ⟨687, 688, 128, 43, 14, 1, false⟩, ⟨688, 689, 128, 43, 14, 1, false⟩,
   ⟨689, 690, 128, 43, 14, 1, false⟩, ⟨690, 691, 128, 43, 14, 1, false⟩,
   ⟨691, 692, 128, 43, 15, 1, false⟩, ⟨692, 693, 128, 43, 16, 1, false⟩,
   ⟨693, 694, 128, 43, 16, 1, false⟩, ⟨1388, 1389, 256, 49, 15, 1, false⟩,
   ⟨1389, 1390, 256, 49, 16, 1, false⟩, ⟨1390, 1391, 256, 49, 16, 1, false⟩,
   ⟨1391, 1392, 256, 49, 17, 1, false⟩, ⟨2784, 2785, 512, 49, 17, 1, false⟩,
   ⟨2785, 2786, 512, 49, 17, 2, false⟩, ⟨5572, 5573, 1024, 49, 17, 2, false⟩,
   ⟨5573, 5574, 1024, 49, 18, 2, false⟩]
theorem pcp015_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 3 48 1 5574 1024 610 128 pcp015_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s1_58 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od3_s1 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 3
        610 128 5574 1024) :=
  pcp015_oddSeg 3 610 128 (by decide) 5574 1024 (by decide)
    pcp015_od3_s1_boxes rfl pcp015_od3_s1_ok

theorem pcp015_od3_s2_0 :
    pcp015_odBoxOk 3
      ⟨2843, 2844, 512, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_1 :
    pcp015_odBoxOk 3
      ⟨1422, 1423, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_2 :
    pcp015_odBoxOk 3
      ⟨1423, 1425, 256, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_3 :
    pcp015_odBoxOk 3
      ⟨1425, 1427, 256, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_4 :
    pcp015_odBoxOk 3
      ⟨1427, 1429, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_5 :
    pcp015_odBoxOk 3
      ⟨1429, 1431, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_6 :
    pcp015_odBoxOk 3
      ⟨1431, 1433, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_7 :
    pcp015_odBoxOk 3
      ⟨1433, 1435, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_8 :
    pcp015_odBoxOk 3
      ⟨1435, 1439, 256, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_9 :
    pcp015_odBoxOk 3
      ⟨1439, 1443, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_10 :
    pcp015_odBoxOk 3
      ⟨1443, 1447, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_11 :
    pcp015_odBoxOk 3
      ⟨1447, 1451, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_12 :
    pcp015_odBoxOk 3
      ⟨1451, 1455, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_13 :
    pcp015_odBoxOk 3
      ⟨1455, 1459, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_14 :
    pcp015_odBoxOk 3
      ⟨1459, 1463, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_15 :
    pcp015_odBoxOk 3
      ⟨1463, 1467, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_16 :
    pcp015_odBoxOk 3
      ⟨1467, 1471, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_17 :
    pcp015_odBoxOk 3
      ⟨1471, 1475, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_18 :
    pcp015_odBoxOk 3
      ⟨1475, 1483, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_19 :
    pcp015_odBoxOk 3
      ⟨1483, 1491, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_20 :
    pcp015_odBoxOk 3
      ⟨1491, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_21 :
    pcp015_odBoxOk 3
      ⟨1499, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_22 :
    pcp015_odBoxOk 3
      ⟨1507, 1515, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_23 :
    pcp015_odBoxOk 3
      ⟨1515, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_24 :
    pcp015_odBoxOk 3
      ⟨1523, 1531, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_25 :
    pcp015_odBoxOk 3
      ⟨1531, 1539, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_26 :
    pcp015_odBoxOk 3
      ⟨1539, 1547, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_27 :
    pcp015_odBoxOk 3
      ⟨1547, 1555, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_28 :
    pcp015_odBoxOk 3
      ⟨1555, 1563, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_29 :
    pcp015_odBoxOk 3
      ⟨1563, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_30 :
    pcp015_odBoxOk 3
      ⟨1579, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_31 :
    pcp015_odBoxOk 3
      ⟨1595, 1611, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_32 :
    pcp015_odBoxOk 3
      ⟨1611, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_33 :
    pcp015_odBoxOk 3
      ⟨1627, 1643, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_34 :
    pcp015_odBoxOk 3
      ⟨1643, 1659, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_35 :
    pcp015_odBoxOk 3
      ⟨1659, 1675, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_36 :
    pcp015_odBoxOk 3
      ⟨1675, 1691, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_37 :
    pcp015_odBoxOk 3
      ⟨1691, 1707, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_38 :
    pcp015_odBoxOk 3
      ⟨1707, 1723, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_39 :
    pcp015_odBoxOk 3
      ⟨1723, 1739, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_40 :
    pcp015_odBoxOk 3
      ⟨1739, 1755, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_41 :
    pcp015_odBoxOk 3
      ⟨1755, 1787, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_42 :
    pcp015_odBoxOk 3
      ⟨1787, 1819, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_43 :
    pcp015_odBoxOk 3
      ⟨1819, 1851, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_44 :
    pcp015_odBoxOk 3
      ⟨1851, 1883, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_45 :
    pcp015_odBoxOk 3
      ⟨1883, 1915, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_46 :
    pcp015_odBoxOk 3
      ⟨1915, 1947, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_47 :
    pcp015_odBoxOk 3
      ⟨1947, 1979, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_48 :
    pcp015_odBoxOk 3
      ⟨1979, 2011, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_49 :
    pcp015_odBoxOk 3
      ⟨2011, 2043, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_50 :
    pcp015_odBoxOk 3
      ⟨2043, 2075, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_51 :
    pcp015_odBoxOk 3
      ⟨2075, 2107, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_52 :
    pcp015_odBoxOk 3
      ⟨2107, 2139, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_53 :
    pcp015_odBoxOk 3
      ⟨2139, 2171, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_54 :
    pcp015_odBoxOk 3
      ⟨2171, 2203, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_55 :
    pcp015_odBoxOk 3
      ⟨2203, 2235, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_56 :
    pcp015_odBoxOk 3
      ⟨2235, 2267, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_57 :
    pcp015_odBoxOk 3
      ⟨2267, 2331, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_58 :
    pcp015_odBoxOk 3
      ⟨2331, 2395, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_59 :
    pcp015_odBoxOk 3
      ⟨2395, 2459, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_60 :
    pcp015_odBoxOk 3
      ⟨2459, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_61 :
    pcp015_odBoxOk 3
      ⟨2523, 2587, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_62 :
    pcp015_odBoxOk 3
      ⟨2587, 2651, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_63 :
    pcp015_odBoxOk 3
      ⟨2651, 2715, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_64 :
    pcp015_odBoxOk 3
      ⟨2715, 2779, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_65 :
    pcp015_odBoxOk 3
      ⟨2779, 2843, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_66 :
    pcp015_odBoxOk 3
      ⟨2843, 2907, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_67 :
    pcp015_odBoxOk 3
      ⟨2907, 2971, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_68 :
    pcp015_odBoxOk 3
      ⟨2971, 3035, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_69 :
    pcp015_odBoxOk 3
      ⟨3035, 3099, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_70 :
    pcp015_odBoxOk 3
      ⟨3099, 3163, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_71 :
    pcp015_odBoxOk 3
      ⟨3163, 3227, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_72 :
    pcp015_odBoxOk 3
      ⟨3227, 3291, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_73 :
    pcp015_odBoxOk 3
      ⟨3291, 3355, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_74 :
    pcp015_odBoxOk 3
      ⟨3355, 3419, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_75 :
    pcp015_odBoxOk 3
      ⟨3419, 3483, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_76 :
    pcp015_odBoxOk 3
      ⟨3483, 3547, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_77 :
    pcp015_odBoxOk 3
      ⟨3547, 3611, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_78 :
    pcp015_odBoxOk 3
      ⟨3611, 3675, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_79 :
    pcp015_odBoxOk 3
      ⟨3675, 3803, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_80 :
    pcp015_odBoxOk 3
      ⟨3803, 3931, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_81 :
    pcp015_odBoxOk 3
      ⟨3931, 4059, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_82 :
    pcp015_odBoxOk 3
      ⟨4059, 4187, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_83 :
    pcp015_odBoxOk 3
      ⟨4187, 4315, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_84 :
    pcp015_odBoxOk 3
      ⟨4315, 4443, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_85 :
    pcp015_odBoxOk 3
      ⟨4443, 4571, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_86 :
    pcp015_odBoxOk 3
      ⟨4571, 4699, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_87 :
    pcp015_odBoxOk 3
      ⟨4699, 4827, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_88 :
    pcp015_odBoxOk 3
      ⟨4827, 4955, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_89 :
    pcp015_odBoxOk 3
      ⟨4955, 5083, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_90 :
    pcp015_odBoxOk 3
      ⟨5083, 5211, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_91 :
    pcp015_odBoxOk 3
      ⟨5211, 5339, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_92 :
    pcp015_odBoxOk 3
      ⟨5339, 5467, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_93 :
    pcp015_odBoxOk 3
      ⟨5467, 5723, 256, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_94 :
    pcp015_odBoxOk 3
      ⟨5723, 5979, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_95 :
    pcp015_odBoxOk 3
      ⟨5979, 6235, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_96 :
    pcp015_odBoxOk 3
      ⟨6235, 6491, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_97 :
    pcp015_odBoxOk 3
      ⟨6491, 6747, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_98 :
    pcp015_odBoxOk 3
      ⟨6747, 7003, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_99 :
    pcp015_odBoxOk 3
      ⟨7003, 7259, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_100 :
    pcp015_odBoxOk 3
      ⟨7259, 7515, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_101 :
    pcp015_odBoxOk 3
      ⟨7515, 7771, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_102 :
    pcp015_odBoxOk 3
      ⟨7771, 8027, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_103 :
    pcp015_odBoxOk 3
      ⟨8027, 8283, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_104 :
    pcp015_odBoxOk 3
      ⟨8283, 8539, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_105 :
    pcp015_odBoxOk 3
      ⟨8539, 9051, 256, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_106 :
    pcp015_odBoxOk 3
      ⟨9051, 9563, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_107 :
    pcp015_odBoxOk 3
      ⟨9563, 10075, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_108 :
    pcp015_odBoxOk 3
      ⟨10075, 10587, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_109 :
    pcp015_odBoxOk 3
      ⟨10587, 11099, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_110 :
    pcp015_odBoxOk 3
      ⟨11099, 11611, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od3_s2_111 :
    pcp015_odBoxOk 3
      ⟨11611, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp015_od3_s2_boxes_c0 : List OddFastBox :=
  [⟨2843, 2844, 512, 49, 16, 1, false⟩, ⟨1422, 1423, 256, 49, 16, 1, false⟩,
   ⟨1423, 1425, 256, 43, 16, 2, false⟩, ⟨1425, 1427, 256, 43, 16, 1, false⟩,
   ⟨1427, 1429, 256, 43, 15, 1, false⟩, ⟨1429, 1431, 256, 43, 14, 1, false⟩,
   ⟨1431, 1433, 256, 43, 14, 1, false⟩, ⟨1433, 1435, 256, 43, 14, 1, false⟩,
   ⟨1435, 1439, 256, 43, 17, 1, false⟩, ⟨1439, 1443, 256, 43, 14, 1, false⟩,
   ⟨1443, 1447, 256, 43, 14, 1, false⟩, ⟨1447, 1451, 256, 43, 13, 1, false⟩,
   ⟨1451, 1455, 256, 43, 13, 1, false⟩, ⟨1455, 1459, 256, 43, 12, 1, false⟩,
   ⟨1459, 1463, 256, 43, 12, 1, false⟩, ⟨1463, 1467, 256, 43, 12, 1, false⟩,
   ⟨1467, 1471, 256, 43, 12, 1, false⟩, ⟨1471, 1475, 256, 43, 12, 1, false⟩,
   ⟨1475, 1483, 256, 43, 14, 1, false⟩, ⟨1483, 1491, 256, 43, 12, 1, false⟩,
   ⟨1491, 1499, 256, 43, 12, 1, false⟩, ⟨1499, 1507, 256, 43, 12, 1, false⟩,
   ⟨1507, 1515, 256, 43, 11, 1, false⟩, ⟨1515, 1523, 256, 43, 11, 1, false⟩,
   ⟨1523, 1531, 256, 43, 11, 1, false⟩, ⟨1531, 1539, 256, 43, 10, 1, false⟩,
   ⟨1539, 1547, 256, 42, 10, 1, false⟩, ⟨1547, 1555, 256, 42, 10, 1, false⟩,
   ⟨1555, 1563, 256, 42, 10, 1, false⟩, ⟨1563, 1579, 256, 42, 12, 1, false⟩,
   ⟨1579, 1595, 256, 42, 11, 1, false⟩, ⟨1595, 1611, 256, 42, 10, 1, false⟩,
   ⟨1611, 1627, 256, 42, 10, 1, false⟩, ⟨1627, 1643, 256, 42, 10, 1, false⟩,
   ⟨1643, 1659, 256, 42, 9, 1, false⟩, ⟨1659, 1675, 256, 42, 9, 1, false⟩,
   ⟨1675, 1691, 256, 42, 9, 1, false⟩, ⟨1691, 1707, 256, 42, 9, 1, false⟩,
   ⟨1707, 1723, 256, 42, 9, 1, false⟩, ⟨1723, 1739, 256, 42, 8, 1, false⟩,
   ⟨1739, 1755, 256, 42, 8, 1, false⟩, ⟨1755, 1787, 256, 42, 11, 1, false⟩,
   ⟨1787, 1819, 256, 42, 10, 1, false⟩, ⟨1819, 1851, 256, 41, 9, 1, false⟩,
   ⟨1851, 1883, 256, 41, 9, 1, false⟩, ⟨1883, 1915, 256, 41, 8, 1, false⟩,
   ⟨1915, 1947, 256, 41, 8, 1, false⟩, ⟨1947, 1979, 256, 41, 8, 1, false⟩,
   ⟨1979, 2011, 256, 41, 7, 1, false⟩, ⟨2011, 2043, 256, 41, 7, 1, false⟩,
   ⟨2043, 2075, 256, 41, 7, 1, false⟩, ⟨2075, 2107, 256, 40, 7, 1, false⟩,
   ⟨2107, 2139, 256, 40, 7, 1, false⟩, ⟨2139, 2171, 256, 40, 7, 1, false⟩,
   ⟨2171, 2203, 256, 40, 7, 1, false⟩, ⟨2203, 2235, 256, 40, 7, 1, false⟩,
   ⟨2235, 2267, 256, 40, 7, 1, false⟩, ⟨2267, 2331, 256, 40, 10, 1, false⟩,
   ⟨2331, 2395, 256, 39, 8, 1, false⟩, ⟨2395, 2459, 256, 39, 8, 1, false⟩]
def pcp015_od3_s2_boxes_c1 : List OddFastBox :=
  [⟨2459, 2523, 256, 39, 7, 1, false⟩, ⟨2523, 2587, 256, 39, 7, 1, false⟩,
   ⟨2587, 2651, 256, 38, 7, 1, false⟩, ⟨2651, 2715, 256, 38, 7, 1, false⟩,
   ⟨2715, 2779, 256, 38, 7, 1, false⟩, ⟨2779, 2843, 256, 38, 6, 1, false⟩,
   ⟨2843, 2907, 256, 37, 6, 1, false⟩, ⟨2907, 2971, 256, 37, 6, 1, false⟩,
   ⟨2971, 3035, 256, 37, 6, 1, false⟩, ⟨3035, 3099, 256, 37, 6, 1, false⟩,
   ⟨3099, 3163, 256, 36, 6, 1, false⟩, ⟨3163, 3227, 256, 36, 5, 1, false⟩,
   ⟨3227, 3291, 256, 36, 5, 1, false⟩, ⟨3291, 3355, 256, 36, 5, 1, false⟩,
   ⟨3355, 3419, 256, 35, 5, 1, false⟩, ⟨3419, 3483, 256, 35, 5, 1, false⟩,
   ⟨3483, 3547, 256, 35, 5, 1, false⟩, ⟨3547, 3611, 256, 35, 5, 1, false⟩,
   ⟨3611, 3675, 256, 34, 5, 1, false⟩, ⟨3675, 3803, 256, 34, 8, 1, false⟩,
   ⟨3803, 3931, 256, 34, 7, 1, false⟩, ⟨3931, 4059, 256, 33, 6, 1, false⟩,
   ⟨4059, 4187, 256, 33, 6, 1, false⟩, ⟨4187, 4315, 256, 32, 6, 1, false⟩,
   ⟨4315, 4443, 256, 32, 5, 1, false⟩, ⟨4443, 4571, 256, 31, 7, 0, false⟩,
   ⟨4571, 4699, 256, 31, 6, 0, false⟩, ⟨4699, 4827, 256, 30, 5, 0, false⟩,
   ⟨4827, 4955, 256, 30, 5, 0, false⟩, ⟨4955, 5083, 256, 29, 5, 0, false⟩,
   ⟨5083, 5211, 256, 29, 5, 0, false⟩, ⟨5211, 5339, 256, 28, 4, 0, false⟩,
   ⟨5339, 5467, 256, 28, 4, 0, false⟩, ⟨5467, 5723, 256, 27, 7, 1, false⟩,
   ⟨5723, 5979, 256, 26, 7, 0, false⟩, ⟨5979, 6235, 256, 25, 6, 0, false⟩,
   ⟨6235, 6491, 256, 24, 5, 0, false⟩, ⟨6491, 6747, 256, 23, 5, 0, false⟩,
   ⟨6747, 7003, 256, 22, 5, 0, false⟩, ⟨7003, 7259, 256, 21, 5, 0, false⟩,
   ⟨7259, 7515, 256, 20, 4, 0, false⟩, ⟨7515, 7771, 256, 19, 4, 0, false⟩,
   ⟨7771, 8027, 256, 18, 4, 0, false⟩, ⟨8027, 8283, 256, 17, 4, 0, false⟩,
   ⟨8283, 8539, 256, 16, 4, 0, false⟩, ⟨8539, 9051, 256, 15, 7, 0, false⟩,
   ⟨9051, 9563, 256, 13, 6, 0, false⟩, ⟨9563, 10075, 256, 11, 5, 0, false⟩,
   ⟨10075, 10587, 256, 9, 5, 0, false⟩, ⟨10587, 11099, 256, 7, 5, 0, false⟩,
   ⟨11099, 11611, 256, 5, 4, 0, false⟩, ⟨11611, 12288, 256, 3, 3, 0, false⟩]
def pcp015_od3_s2_boxes : List OddFastBox :=
  pcp015_od3_s2_boxes_c0 ++ pcp015_od3_s2_boxes_c1
private theorem pcp015_od3_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 3 48 1 12288 256
      2459 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 3 48 1 12288 256
      2843 512 (pcp015_od3_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_59 <|
  hr
private theorem pcp015_od3_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 3 48 1 12288 256
      2459 256 pcp015_od3_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od3_s2_111 <|
  checkOddSegFast_nil (by decide)
theorem pcp015_od3_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 3 48 1 12288 256
      2843 512 pcp015_od3_s2_boxes = true :=
  pcp015_od3_s2_ok_s0 <|
  pcp015_od3_s2_ok_last

theorem pcp015_od3_s2 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 3
        2843 512 12288 256) :=
  pcp015_oddSeg 3 2843 512 (by decide) 12288 256 (by decide)
    pcp015_od3_s2_boxes rfl pcp015_od3_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
