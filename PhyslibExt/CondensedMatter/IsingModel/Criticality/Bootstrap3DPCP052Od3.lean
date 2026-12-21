/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP052Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[257/200,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp052_od3_s0_0 :
    pcp052_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_1 :
    pcp052_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_2 :
    pcp052_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_3 :
    pcp052_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_4 :
    pcp052_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_5 :
    pcp052_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_6 :
    pcp052_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_7 :
    pcp052_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_8 :
    pcp052_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_9 :
    pcp052_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_10 :
    pcp052_odBoxOk 3
      ⟨275, 276, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_11 :
    pcp052_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_12 :
    pcp052_odBoxOk 3
      ⟨554, 555, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_13 :
    pcp052_odBoxOk 3
      ⟨555, 556, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp052_od3_s0_14 :
    pcp052_odBoxOk 3
      ⟨4448, 4449, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp052_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 4, true⟩, ⟨274, 275, 64, 44, 14, 1, true⟩,
   ⟨275, 276, 64, 44, 15, 1, true⟩, ⟨276, 277, 64, 44, 14, 4, true⟩,
   ⟨554, 555, 128, 44, 14, 4, true⟩, ⟨555, 556, 128, 44, 16, 5, true⟩,
   ⟨4448, 4449, 1024, 50, 16, 5, true⟩]
theorem pcp052_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 3 48 1 4449 1024 128 32 pcp052_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od3_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 3
        128 32 4449 1024) :=
  pcp052_oddSeg 3 128 32 (by decide) 4449 1024 (by decide)
    pcp052_od3_s0_boxes rfl pcp052_od3_s0_ok

theorem pcp052_od3_s1_0 :
    pcp052_odBoxOk 3
      ⟨4785, 4787, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_1 :
    pcp052_odBoxOk 3
      ⟨4787, 4791, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_2 :
    pcp052_odBoxOk 3
      ⟨4791, 4799, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_3 :
    pcp052_odBoxOk 3
      ⟨4799, 4807, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_4 :
    pcp052_odBoxOk 3
      ⟨4807, 4823, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_5 :
    pcp052_odBoxOk 3
      ⟨4823, 4839, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_6 :
    pcp052_odBoxOk 3
      ⟨4839, 4855, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_7 :
    pcp052_odBoxOk 3
      ⟨4855, 4871, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_8 :
    pcp052_odBoxOk 3
      ⟨4871, 4887, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_9 :
    pcp052_odBoxOk 3
      ⟨4887, 4919, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_10 :
    pcp052_odBoxOk 3
      ⟨4919, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_11 :
    pcp052_odBoxOk 3
      ⟨4951, 4983, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_12 :
    pcp052_odBoxOk 3
      ⟨4983, 5015, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_13 :
    pcp052_odBoxOk 3
      ⟨5015, 5047, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_14 :
    pcp052_odBoxOk 3
      ⟨5047, 5079, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_15 :
    pcp052_odBoxOk 3
      ⟨5079, 5111, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_16 :
    pcp052_odBoxOk 3
      ⟨5111, 5143, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_17 :
    pcp052_odBoxOk 3
      ⟨5143, 5175, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_18 :
    pcp052_odBoxOk 3
      ⟨5175, 5207, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_19 :
    pcp052_odBoxOk 3
      ⟨5207, 5271, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_20 :
    pcp052_odBoxOk 3
      ⟨5271, 5335, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_21 :
    pcp052_odBoxOk 3
      ⟨5335, 5399, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_22 :
    pcp052_odBoxOk 3
      ⟨5399, 5463, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_23 :
    pcp052_odBoxOk 3
      ⟨5463, 5527, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_24 :
    pcp052_odBoxOk 3
      ⟨5527, 5591, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_25 :
    pcp052_odBoxOk 3
      ⟨5591, 5655, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_26 :
    pcp052_odBoxOk 3
      ⟨5655, 5719, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_27 :
    pcp052_odBoxOk 3
      ⟨5719, 5783, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_28 :
    pcp052_odBoxOk 3
      ⟨5783, 5847, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_29 :
    pcp052_odBoxOk 3
      ⟨5847, 5911, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_30 :
    pcp052_odBoxOk 3
      ⟨5911, 5975, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_31 :
    pcp052_odBoxOk 3
      ⟨5975, 6039, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_32 :
    pcp052_odBoxOk 3
      ⟨6039, 6103, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_33 :
    pcp052_odBoxOk 3
      ⟨6103, 6167, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_34 :
    pcp052_odBoxOk 3
      ⟨6167, 6231, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_35 :
    pcp052_odBoxOk 3
      ⟨6231, 6295, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_36 :
    pcp052_odBoxOk 3
      ⟨6295, 6359, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_37 :
    pcp052_odBoxOk 3
      ⟨6359, 6423, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_38 :
    pcp052_odBoxOk 3
      ⟨6423, 6487, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_39 :
    pcp052_odBoxOk 3
      ⟨6487, 6551, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_40 :
    pcp052_odBoxOk 3
      ⟨6551, 6615, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_41 :
    pcp052_odBoxOk 3
      ⟨6615, 6679, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_42 :
    pcp052_odBoxOk 3
      ⟨6679, 6743, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_43 :
    pcp052_odBoxOk 3
      ⟨6743, 6807, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_44 :
    pcp052_odBoxOk 3
      ⟨6807, 6871, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_45 :
    pcp052_odBoxOk 3
      ⟨6871, 6935, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_46 :
    pcp052_odBoxOk 3
      ⟨6935, 6999, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_47 :
    pcp052_odBoxOk 3
      ⟨6999, 7063, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_48 :
    pcp052_odBoxOk 3
      ⟨7063, 7127, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_49 :
    pcp052_odBoxOk 3
      ⟨7127, 7191, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_50 :
    pcp052_odBoxOk 3
      ⟨7191, 7255, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_51 :
    pcp052_odBoxOk 3
      ⟨7255, 7319, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_52 :
    pcp052_odBoxOk 3
      ⟨7319, 7383, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_53 :
    pcp052_odBoxOk 3
      ⟨7383, 7447, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_54 :
    pcp052_odBoxOk 3
      ⟨7447, 7511, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_55 :
    pcp052_odBoxOk 3
      ⟨7511, 7575, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_56 :
    pcp052_odBoxOk 3
      ⟨7575, 7639, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_57 :
    pcp052_odBoxOk 3
      ⟨7639, 7703, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_58 :
    pcp052_odBoxOk 3
      ⟨7703, 7767, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_59 :
    pcp052_odBoxOk 3
      ⟨7767, 7831, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_60 :
    pcp052_odBoxOk 3
      ⟨7831, 7895, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_61 :
    pcp052_odBoxOk 3
      ⟨7895, 7959, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_62 :
    pcp052_odBoxOk 3
      ⟨7959, 8023, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_63 :
    pcp052_odBoxOk 3
      ⟨8023, 8087, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_64 :
    pcp052_odBoxOk 3
      ⟨8087, 8151, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_65 :
    pcp052_odBoxOk 3
      ⟨8151, 8215, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_66 :
    pcp052_odBoxOk 3
      ⟨8215, 8279, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_67 :
    pcp052_odBoxOk 3
      ⟨8279, 8343, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_68 :
    pcp052_odBoxOk 3
      ⟨8343, 8407, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_69 :
    pcp052_odBoxOk 3
      ⟨8407, 8471, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_70 :
    pcp052_odBoxOk 3
      ⟨8471, 8535, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_71 :
    pcp052_odBoxOk 3
      ⟨8535, 8599, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_72 :
    pcp052_odBoxOk 3
      ⟨8599, 8663, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_73 :
    pcp052_odBoxOk 3
      ⟨8663, 8727, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_74 :
    pcp052_odBoxOk 3
      ⟨8727, 8791, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_75 :
    pcp052_odBoxOk 3
      ⟨8791, 8919, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_76 :
    pcp052_odBoxOk 3
      ⟨8919, 9047, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_77 :
    pcp052_odBoxOk 3
      ⟨9047, 9175, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_78 :
    pcp052_odBoxOk 3
      ⟨9175, 9303, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_79 :
    pcp052_odBoxOk 3
      ⟨9303, 9431, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_80 :
    pcp052_odBoxOk 3
      ⟨9431, 9559, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_81 :
    pcp052_odBoxOk 3
      ⟨9559, 9687, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_82 :
    pcp052_odBoxOk 3
      ⟨9687, 9815, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_83 :
    pcp052_odBoxOk 3
      ⟨9815, 9943, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_84 :
    pcp052_odBoxOk 3
      ⟨9943, 10071, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_85 :
    pcp052_odBoxOk 3
      ⟨10071, 10199, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_86 :
    pcp052_odBoxOk 3
      ⟨10199, 10327, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_87 :
    pcp052_odBoxOk 3
      ⟨10327, 10455, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_88 :
    pcp052_odBoxOk 3
      ⟨10455, 10583, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_89 :
    pcp052_odBoxOk 3
      ⟨10583, 10711, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_90 :
    pcp052_odBoxOk 3
      ⟨10711, 10967, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_91 :
    pcp052_odBoxOk 3
      ⟨10967, 11223, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_92 :
    pcp052_odBoxOk 3
      ⟨11223, 11479, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_93 :
    pcp052_odBoxOk 3
      ⟨11479, 11735, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_94 :
    pcp052_odBoxOk 3
      ⟨11735, 11991, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_95 :
    pcp052_odBoxOk 3
      ⟨11991, 12247, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_96 :
    pcp052_odBoxOk 3
      ⟨12247, 12503, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_97 :
    pcp052_odBoxOk 3
      ⟨12503, 12759, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_98 :
    pcp052_odBoxOk 3
      ⟨12759, 13015, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_99 :
    pcp052_odBoxOk 3
      ⟨13015, 13271, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_100 :
    pcp052_odBoxOk 3
      ⟨13271, 13527, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_101 :
    pcp052_odBoxOk 3
      ⟨13527, 13783, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_102 :
    pcp052_odBoxOk 3
      ⟨13783, 14039, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_103 :
    pcp052_odBoxOk 3
      ⟨14039, 14551, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_104 :
    pcp052_odBoxOk 3
      ⟨14551, 15063, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_105 :
    pcp052_odBoxOk 3
      ⟨15063, 15575, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_106 :
    pcp052_odBoxOk 3
      ⟨15575, 16087, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_107 :
    pcp052_odBoxOk 3
      ⟨16087, 16599, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_108 :
    pcp052_odBoxOk 3
      ⟨16599, 17111, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_109 :
    pcp052_odBoxOk 3
      ⟨17111, 17623, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_110 :
    pcp052_odBoxOk 3
      ⟨17623, 18135, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_111 :
    pcp052_odBoxOk 3
      ⟨18135, 18647, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_112 :
    pcp052_odBoxOk 3
      ⟨18647, 19159, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_113 :
    pcp052_odBoxOk 3
      ⟨19159, 19671, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_114 :
    pcp052_odBoxOk 3
      ⟨19671, 20183, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_115 :
    pcp052_odBoxOk 3
      ⟨20183, 21207, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_116 :
    pcp052_odBoxOk 3
      ⟨21207, 22231, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_117 :
    pcp052_odBoxOk 3
      ⟨22231, 23255, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_118 :
    pcp052_odBoxOk 3
      ⟨23255, 24279, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_119 :
    pcp052_odBoxOk 3
      ⟨24279, 25303, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_120 :
    pcp052_odBoxOk 3
      ⟨25303, 26327, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_121 :
    pcp052_odBoxOk 3
      ⟨26327, 27351, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_122 :
    pcp052_odBoxOk 3
      ⟨27351, 28375, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_123 :
    pcp052_odBoxOk 3
      ⟨28375, 29399, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_124 :
    pcp052_odBoxOk 3
      ⟨29399, 30423, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_125 :
    pcp052_odBoxOk 3
      ⟨30423, 31447, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_126 :
    pcp052_odBoxOk 3
      ⟨31447, 32471, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_127 :
    pcp052_odBoxOk 3
      ⟨32471, 33495, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_128 :
    pcp052_odBoxOk 3
      ⟨33495, 35543, 1024, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_129 :
    pcp052_odBoxOk 3
      ⟨35543, 37591, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_130 :
    pcp052_odBoxOk 3
      ⟨37591, 39639, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_131 :
    pcp052_odBoxOk 3
      ⟨39639, 41687, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_132 :
    pcp052_odBoxOk 3
      ⟨41687, 43735, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_133 :
    pcp052_odBoxOk 3
      ⟨43735, 45783, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_134 :
    pcp052_odBoxOk 3
      ⟨91566, 94935, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od3_s1_135 :
    pcp052_odBoxOk 3
      ⟨94935, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨4785, 4787, 1024, 50, 18, 1, false⟩, ⟨4787, 4791, 1024, 50, 16, 1, false⟩,
   ⟨4791, 4799, 1024, 44, 16, 1, false⟩, ⟨4799, 4807, 1024, 44, 14, 1, false⟩,
   ⟨4807, 4823, 1024, 44, 15, 1, false⟩, ⟨4823, 4839, 1024, 44, 14, 1, false⟩,
   ⟨4839, 4855, 1024, 44, 13, 1, false⟩, ⟨4855, 4871, 1024, 44, 13, 1, false⟩,
   ⟨4871, 4887, 1024, 44, 12, 1, false⟩, ⟨4887, 4919, 1024, 44, 15, 1, false⟩,
   ⟨4919, 4951, 1024, 44, 13, 1, false⟩, ⟨4951, 4983, 1024, 44, 12, 1, false⟩,
   ⟨4983, 5015, 1024, 44, 12, 1, false⟩, ⟨5015, 5047, 1024, 44, 12, 1, false⟩,
   ⟨5047, 5079, 1024, 44, 11, 1, false⟩, ⟨5079, 5111, 1024, 44, 11, 1, false⟩,
   ⟨5111, 5143, 1024, 44, 11, 1, false⟩, ⟨5143, 5175, 1024, 43, 11, 1, false⟩,
   ⟨5175, 5207, 1024, 43, 10, 1, false⟩, ⟨5207, 5271, 1024, 43, 13, 1, false⟩,
   ⟨5271, 5335, 1024, 43, 12, 1, false⟩, ⟨5335, 5399, 1024, 43, 11, 1, false⟩,
   ⟨5399, 5463, 1024, 43, 11, 1, false⟩, ⟨5463, 5527, 1024, 43, 10, 1, false⟩,
   ⟨5527, 5591, 1024, 43, 10, 1, false⟩, ⟨5591, 5655, 1024, 43, 10, 1, false⟩,
   ⟨5655, 5719, 1024, 43, 10, 1, false⟩, ⟨5719, 5783, 1024, 43, 10, 1, false⟩,
   ⟨5783, 5847, 1024, 43, 10, 1, false⟩, ⟨5847, 5911, 1024, 43, 10, 1, false⟩,
   ⟨5911, 5975, 1024, 43, 9, 1, false⟩, ⟨5975, 6039, 1024, 43, 9, 1, false⟩,
   ⟨6039, 6103, 1024, 43, 9, 1, false⟩, ⟨6103, 6167, 1024, 43, 9, 1, false⟩,
   ⟨6167, 6231, 1024, 42, 9, 1, false⟩, ⟨6231, 6295, 1024, 42, 9, 1, false⟩,
   ⟨6295, 6359, 1024, 42, 9, 1, false⟩, ⟨6359, 6423, 1024, 42, 9, 1, false⟩,
   ⟨6423, 6487, 1024, 42, 9, 1, false⟩, ⟨6487, 6551, 1024, 42, 9, 1, false⟩,
   ⟨6551, 6615, 1024, 42, 9, 1, false⟩, ⟨6615, 6679, 1024, 42, 9, 1, false⟩,
   ⟨6679, 6743, 1024, 42, 9, 1, false⟩, ⟨6743, 6807, 1024, 42, 9, 1, false⟩,
   ⟨6807, 6871, 1024, 42, 9, 1, false⟩, ⟨6871, 6935, 1024, 42, 9, 1, false⟩,
   ⟨6935, 6999, 1024, 42, 9, 1, false⟩, ⟨6999, 7063, 1024, 42, 9, 1, false⟩,
   ⟨7063, 7127, 1024, 42, 9, 1, false⟩, ⟨7127, 7191, 1024, 42, 9, 1, false⟩,
   ⟨7191, 7255, 1024, 41, 9, 1, false⟩, ⟨7255, 7319, 1024, 41, 9, 1, false⟩,
   ⟨7319, 7383, 1024, 41, 9, 1, false⟩, ⟨7383, 7447, 1024, 41, 9, 1, false⟩,
   ⟨7447, 7511, 1024, 41, 9, 1, false⟩, ⟨7511, 7575, 1024, 41, 9, 1, false⟩,
   ⟨7575, 7639, 1024, 41, 8, 1, false⟩, ⟨7639, 7703, 1024, 41, 8, 1, false⟩,
   ⟨7703, 7767, 1024, 41, 8, 1, false⟩, ⟨7767, 7831, 1024, 41, 8, 1, false⟩]
def pcp052_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨7831, 7895, 1024, 41, 8, 1, false⟩, ⟨7895, 7959, 1024, 41, 8, 1, false⟩,
   ⟨7959, 8023, 1024, 41, 8, 1, false⟩, ⟨8023, 8087, 1024, 41, 8, 1, false⟩,
   ⟨8087, 8151, 1024, 41, 8, 1, false⟩, ⟨8151, 8215, 1024, 41, 8, 1, false⟩,
   ⟨8215, 8279, 1024, 40, 8, 1, false⟩, ⟨8279, 8343, 1024, 40, 8, 1, false⟩,
   ⟨8343, 8407, 1024, 40, 8, 1, false⟩, ⟨8407, 8471, 1024, 40, 8, 1, false⟩,
   ⟨8471, 8535, 1024, 40, 8, 1, false⟩, ⟨8535, 8599, 1024, 40, 8, 1, false⟩,
   ⟨8599, 8663, 1024, 40, 8, 1, false⟩, ⟨8663, 8727, 1024, 40, 8, 1, false⟩,
   ⟨8727, 8791, 1024, 40, 8, 1, false⟩, ⟨8791, 8919, 1024, 40, 10, 1, false⟩,
   ⟨8919, 9047, 1024, 40, 9, 1, false⟩, ⟨9047, 9175, 1024, 40, 9, 1, false⟩,
   ⟨9175, 9303, 1024, 40, 8, 1, false⟩, ⟨9303, 9431, 1024, 39, 8, 1, false⟩,
   ⟨9431, 9559, 1024, 39, 8, 1, false⟩, ⟨9559, 9687, 1024, 39, 7, 1, false⟩,
   ⟨9687, 9815, 1024, 39, 7, 1, false⟩, ⟨9815, 9943, 1024, 39, 7, 1, false⟩,
   ⟨9943, 10071, 1024, 39, 7, 1, false⟩, ⟨10071, 10199, 1024, 39, 7, 1, false⟩,
   ⟨10199, 10327, 1024, 39, 7, 1, false⟩, ⟨10327, 10455, 1024, 38, 7, 1, false⟩,
   ⟨10455, 10583, 1024, 38, 6, 1, false⟩, ⟨10583, 10711, 1024, 38, 6, 1, false⟩,
   ⟨10711, 10967, 1024, 38, 10, 1, false⟩, ⟨10967, 11223, 1024, 38, 8, 1, false⟩,
   ⟨11223, 11479, 1024, 38, 7, 1, false⟩, ⟨11479, 11735, 1024, 37, 7, 1, false⟩,
   ⟨11735, 11991, 1024, 37, 6, 1, false⟩, ⟨11991, 12247, 1024, 37, 6, 1, false⟩,
   ⟨12247, 12503, 1024, 37, 6, 1, false⟩, ⟨12503, 12759, 1024, 36, 6, 1, false⟩,
   ⟨12759, 13015, 1024, 36, 5, 1, false⟩, ⟨13015, 13271, 1024, 36, 5, 1, false⟩,
   ⟨13271, 13527, 1024, 36, 5, 1, false⟩, ⟨13527, 13783, 1024, 35, 5, 1, false⟩,
   ⟨13783, 14039, 1024, 35, 5, 1, false⟩, ⟨14039, 14551, 1024, 35, 8, 1, false⟩,
   ⟨14551, 15063, 1024, 34, 7, 1, false⟩, ⟨15063, 15575, 1024, 34, 6, 1, false⟩,
   ⟨15575, 16087, 1024, 33, 6, 1, false⟩, ⟨16087, 16599, 1024, 33, 5, 1, false⟩,
   ⟨16599, 17111, 1024, 32, 5, 1, false⟩, ⟨17111, 17623, 1024, 32, 7, 0, false⟩,
   ⟨17623, 18135, 1024, 31, 6, 0, false⟩, ⟨18135, 18647, 1024, 31, 5, 0, false⟩,
   ⟨18647, 19159, 1024, 30, 5, 0, false⟩, ⟨19159, 19671, 1024, 30, 5, 0, false⟩,
   ⟨19671, 20183, 1024, 29, 5, 0, false⟩, ⟨20183, 21207, 1024, 29, 8, 1, false⟩,
   ⟨21207, 22231, 1024, 28, 6, 1, false⟩, ⟨22231, 23255, 1024, 27, 6, 0, false⟩,
   ⟨23255, 24279, 1024, 26, 6, 0, false⟩, ⟨24279, 25303, 1024, 25, 5, 0, false⟩]
def pcp052_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨25303, 26327, 1024, 24, 5, 0, false⟩, ⟨26327, 27351, 1024, 23, 5, 0, false⟩,
   ⟨27351, 28375, 1024, 22, 5, 0, false⟩, ⟨28375, 29399, 1024, 21, 4, 0, false⟩,
   ⟨29399, 30423, 1024, 20, 4, 0, false⟩, ⟨30423, 31447, 1024, 19, 4, 0, false⟩,
   ⟨31447, 32471, 1024, 18, 4, 0, false⟩, ⟨32471, 33495, 1024, 17, 4, 0, false⟩,
   ⟨33495, 35543, 1024, 16, 7, 0, false⟩, ⟨35543, 37591, 1024, 14, 6, 0, false⟩,
   ⟨37591, 39639, 1024, 12, 5, 0, false⟩, ⟨39639, 41687, 1024, 10, 5, 0, false⟩,
   ⟨41687, 43735, 1024, 8, 5, 0, false⟩, ⟨43735, 45783, 1024, 6, 4, 0, false⟩,
   ⟨91566, 94935, 2048, 4, 4, 0, false⟩, ⟨94935, 98304, 2048, 2, 2, 0, false⟩]
def pcp052_od3_s1_boxes : List OddFastBox :=
  pcp052_od3_s1_boxes_c0 ++ pcp052_od3_s1_boxes_c1 ++ pcp052_od3_s1_boxes_c2
private theorem pcp052_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 3 48 1 98304 2048
      7831 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 3 48 1 98304 2048
      4785 1024 (pcp052_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_59 <|
  hr
private theorem pcp052_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 3 48 1 98304 2048
      25303 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 3 48 1 98304 2048
      7831 1024 (pcp052_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_119 <|
  hr
private theorem pcp052_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 3 48 1 98304 2048
      25303 1024 pcp052_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od3_s1_135 <|
  checkOddSegFast_nil (by decide)
theorem pcp052_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 3 48 1 98304 2048
      4785 1024 pcp052_od3_s1_boxes = true :=
  pcp052_od3_s1_ok_s0 <|
  pcp052_od3_s1_ok_s1 <|
  pcp052_od3_s1_ok_last

theorem pcp052_od3_s1 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 3
        4785 1024 98304 2048) :=
  pcp052_oddSeg 3 4785 1024 (by decide) 98304 2048 (by decide)
    pcp052_od3_s1_boxes rfl pcp052_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
