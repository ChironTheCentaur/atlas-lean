/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP076Core

/-!
# Parent Odd Continuum Chunk 2 for `[1021/2000,64/125]x[511/400,103/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp076_od2_s0_0 :
    pcp076_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp076_od2_s0_1 :
    pcp076_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od2_s0_2 :
    pcp076_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od2_s0_3 :
    pcp076_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp076_od2_s0_4 :
    pcp076_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od2_s0_5 :
    pcp076_odBoxOk 2
      ⟨214, 215, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od2_s0_6 :
    pcp076_odBoxOk 2
      ⟨430, 431, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od2_s0_7 :
    pcp076_odBoxOk 2
      ⟨862, 863, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp076_od2_s0_8 :
    pcp076_odBoxOk 2
      ⟨1726, 1727, 512, 51, 16, 5, true⟩ = true := by
  decide +kernel
def pcp076_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 12, 1, true⟩,
   ⟨52, 53, 16, 45, 13, 4, true⟩, ⟨106, 107, 32, 45, 13, 1, true⟩,
   ⟨214, 215, 64, 45, 14, 1, true⟩, ⟨430, 431, 128, 45, 15, 1, true⟩,
   ⟨862, 863, 256, 51, 14, 4, true⟩, ⟨1726, 1727, 512, 51, 16, 5, true⟩]
theorem pcp076_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 2 48 1 1727 512 24 8 pcp076_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp076_od2_s0 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 2
        24 8 1727 512) :=
  pcp076_oddSeg 2 24 8 (by decide) 1727 512 (by decide)
    pcp076_od2_s0_boxes rfl pcp076_od2_s0_ok

theorem pcp076_od2_s1_0 :
    pcp076_odBoxOk 2
      ⟨2511, 2513, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_1 :
    pcp076_odBoxOk 2
      ⟨2513, 2517, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_2 :
    pcp076_odBoxOk 2
      ⟨2517, 2525, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_3 :
    pcp076_odBoxOk 2
      ⟨2525, 2541, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_4 :
    pcp076_odBoxOk 2
      ⟨2541, 2557, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_5 :
    pcp076_odBoxOk 2
      ⟨2557, 2573, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_6 :
    pcp076_odBoxOk 2
      ⟨2573, 2605, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_7 :
    pcp076_odBoxOk 2
      ⟨2605, 2637, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_8 :
    pcp076_odBoxOk 2
      ⟨2637, 2669, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_9 :
    pcp076_odBoxOk 2
      ⟨2669, 2701, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_10 :
    pcp076_odBoxOk 2
      ⟨2701, 2733, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_11 :
    pcp076_odBoxOk 2
      ⟨2733, 2765, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_12 :
    pcp076_odBoxOk 2
      ⟨2765, 2797, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_13 :
    pcp076_odBoxOk 2
      ⟨2797, 2829, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_14 :
    pcp076_odBoxOk 2
      ⟨2829, 2861, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_15 :
    pcp076_odBoxOk 2
      ⟨2861, 2925, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_16 :
    pcp076_odBoxOk 2
      ⟨2925, 2989, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_17 :
    pcp076_odBoxOk 2
      ⟨2989, 3053, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_18 :
    pcp076_odBoxOk 2
      ⟨3053, 3117, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_19 :
    pcp076_odBoxOk 2
      ⟨3117, 3181, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_20 :
    pcp076_odBoxOk 2
      ⟨3181, 3245, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_21 :
    pcp076_odBoxOk 2
      ⟨3245, 3309, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_22 :
    pcp076_odBoxOk 2
      ⟨3309, 3373, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_23 :
    pcp076_odBoxOk 2
      ⟨3373, 3437, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_24 :
    pcp076_odBoxOk 2
      ⟨3437, 3501, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_25 :
    pcp076_odBoxOk 2
      ⟨3501, 3565, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_26 :
    pcp076_odBoxOk 2
      ⟨3565, 3629, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_27 :
    pcp076_odBoxOk 2
      ⟨3629, 3693, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_28 :
    pcp076_odBoxOk 2
      ⟨3693, 3757, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_29 :
    pcp076_odBoxOk 2
      ⟨3757, 3821, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_30 :
    pcp076_odBoxOk 2
      ⟨3821, 3885, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_31 :
    pcp076_odBoxOk 2
      ⟨3885, 3949, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_32 :
    pcp076_odBoxOk 2
      ⟨3949, 4013, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_33 :
    pcp076_odBoxOk 2
      ⟨4013, 4077, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_34 :
    pcp076_odBoxOk 2
      ⟨4077, 4141, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_35 :
    pcp076_odBoxOk 2
      ⟨4141, 4205, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_36 :
    pcp076_odBoxOk 2
      ⟨4205, 4269, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_37 :
    pcp076_odBoxOk 2
      ⟨4269, 4333, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_38 :
    pcp076_odBoxOk 2
      ⟨4333, 4397, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_39 :
    pcp076_odBoxOk 2
      ⟨4397, 4461, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_40 :
    pcp076_odBoxOk 2
      ⟨4461, 4525, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_41 :
    pcp076_odBoxOk 2
      ⟨4525, 4653, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_42 :
    pcp076_odBoxOk 2
      ⟨4653, 4781, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_43 :
    pcp076_odBoxOk 2
      ⟨4781, 4909, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_44 :
    pcp076_odBoxOk 2
      ⟨4909, 5037, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_45 :
    pcp076_odBoxOk 2
      ⟨5037, 5165, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_46 :
    pcp076_odBoxOk 2
      ⟨5165, 5293, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_47 :
    pcp076_odBoxOk 2
      ⟨5293, 5421, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_48 :
    pcp076_odBoxOk 2
      ⟨5421, 5549, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_49 :
    pcp076_odBoxOk 2
      ⟨5549, 5677, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_50 :
    pcp076_odBoxOk 2
      ⟨5677, 5805, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_51 :
    pcp076_odBoxOk 2
      ⟨5805, 5933, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_52 :
    pcp076_odBoxOk 2
      ⟨5933, 6061, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_53 :
    pcp076_odBoxOk 2
      ⟨6061, 6189, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_54 :
    pcp076_odBoxOk 2
      ⟨6189, 6317, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_55 :
    pcp076_odBoxOk 2
      ⟨6317, 6445, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_56 :
    pcp076_odBoxOk 2
      ⟨6445, 6573, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_57 :
    pcp076_odBoxOk 2
      ⟨6573, 6829, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_58 :
    pcp076_odBoxOk 2
      ⟨6829, 7085, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_59 :
    pcp076_odBoxOk 2
      ⟨7085, 7341, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_60 :
    pcp076_odBoxOk 2
      ⟨7341, 7597, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_61 :
    pcp076_odBoxOk 2
      ⟨7597, 7853, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_62 :
    pcp076_odBoxOk 2
      ⟨7853, 8109, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_63 :
    pcp076_odBoxOk 2
      ⟨8109, 8365, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_64 :
    pcp076_odBoxOk 2
      ⟨8365, 8621, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_65 :
    pcp076_odBoxOk 2
      ⟨8621, 8877, 512, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_66 :
    pcp076_odBoxOk 2
      ⟨8877, 9133, 512, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_67 :
    pcp076_odBoxOk 2
      ⟨9133, 9645, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_68 :
    pcp076_odBoxOk 2
      ⟨9645, 10157, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_69 :
    pcp076_odBoxOk 2
      ⟨10157, 10669, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_70 :
    pcp076_odBoxOk 2
      ⟨10669, 11181, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_71 :
    pcp076_odBoxOk 2
      ⟨11181, 11693, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_72 :
    pcp076_odBoxOk 2
      ⟨11693, 12205, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_73 :
    pcp076_odBoxOk 2
      ⟨12205, 12717, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_74 :
    pcp076_odBoxOk 2
      ⟨12717, 13229, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_75 :
    pcp076_odBoxOk 2
      ⟨13229, 13741, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_76 :
    pcp076_odBoxOk 2
      ⟨13741, 14765, 512, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_77 :
    pcp076_odBoxOk 2
      ⟨14765, 15789, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_78 :
    pcp076_odBoxOk 2
      ⟨15789, 16813, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_79 :
    pcp076_odBoxOk 2
      ⟨16813, 17837, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_80 :
    pcp076_odBoxOk 2
      ⟨17837, 18861, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_81 :
    pcp076_odBoxOk 2
      ⟨18861, 19885, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_82 :
    pcp076_odBoxOk 2
      ⟨19885, 20909, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_83 :
    pcp076_odBoxOk 2
      ⟨20909, 21933, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_84 :
    pcp076_odBoxOk 2
      ⟨21933, 22957, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od2_s1_85 :
    pcp076_odBoxOk 2
      ⟨22957, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp076_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2511, 2513, 512, 50, 13, 1, false⟩, ⟨2513, 2517, 512, 44, 12, 1, false⟩,
   ⟨2517, 2525, 512, 44, 12, 1, false⟩, ⟨2525, 2541, 512, 44, 12, 1, false⟩,
   ⟨2541, 2557, 512, 44, 11, 1, false⟩, ⟨2557, 2573, 512, 44, 11, 1, false⟩,
   ⟨2573, 2605, 512, 43, 13, 1, false⟩, ⟨2605, 2637, 512, 43, 11, 1, false⟩,
   ⟨2637, 2669, 512, 43, 10, 1, false⟩, ⟨2669, 2701, 512, 43, 10, 1, false⟩,
   ⟨2701, 2733, 512, 43, 9, 1, false⟩, ⟨2733, 2765, 512, 43, 9, 1, false⟩,
   ⟨2765, 2797, 512, 43, 9, 1, false⟩, ⟨2797, 2829, 512, 43, 9, 1, false⟩,
   ⟨2829, 2861, 512, 43, 9, 1, false⟩, ⟨2861, 2925, 512, 43, 11, 1, false⟩,
   ⟨2925, 2989, 512, 43, 10, 1, false⟩, ⟨2989, 3053, 512, 43, 9, 1, false⟩,
   ⟨3053, 3117, 512, 43, 9, 1, false⟩, ⟨3117, 3181, 512, 42, 9, 1, false⟩,
   ⟨3181, 3245, 512, 42, 8, 1, false⟩, ⟨3245, 3309, 512, 42, 8, 1, false⟩,
   ⟨3309, 3373, 512, 42, 8, 1, false⟩, ⟨3373, 3437, 512, 42, 8, 1, false⟩,
   ⟨3437, 3501, 512, 42, 7, 1, false⟩, ⟨3501, 3565, 512, 42, 7, 1, false⟩,
   ⟨3565, 3629, 512, 42, 7, 1, false⟩, ⟨3629, 3693, 512, 41, 7, 1, false⟩,
   ⟨3693, 3757, 512, 41, 7, 1, false⟩, ⟨3757, 3821, 512, 41, 7, 1, false⟩,
   ⟨3821, 3885, 512, 41, 7, 1, false⟩, ⟨3885, 3949, 512, 41, 7, 1, false⟩,
   ⟨3949, 4013, 512, 41, 7, 1, false⟩, ⟨4013, 4077, 512, 41, 7, 1, false⟩,
   ⟨4077, 4141, 512, 41, 7, 1, false⟩, ⟨4141, 4205, 512, 40, 7, 1, false⟩,
   ⟨4205, 4269, 512, 40, 7, 1, false⟩, ⟨4269, 4333, 512, 40, 7, 1, false⟩,
   ⟨4333, 4397, 512, 40, 7, 1, false⟩, ⟨4397, 4461, 512, 40, 7, 1, false⟩,
   ⟨4461, 4525, 512, 40, 6, 1, false⟩, ⟨4525, 4653, 512, 40, 10, 1, false⟩,
   ⟨4653, 4781, 512, 39, 9, 1, false⟩, ⟨4781, 4909, 512, 39, 8, 1, false⟩,
   ⟨4909, 5037, 512, 39, 8, 1, false⟩, ⟨5037, 5165, 512, 39, 7, 1, false⟩,
   ⟨5165, 5293, 512, 38, 7, 1, false⟩, ⟨5293, 5421, 512, 38, 7, 1, false⟩,
   ⟨5421, 5549, 512, 38, 7, 1, false⟩, ⟨5549, 5677, 512, 38, 6, 1, false⟩,
   ⟨5677, 5805, 512, 37, 6, 1, false⟩, ⟨5805, 5933, 512, 37, 6, 1, false⟩,
   ⟨5933, 6061, 512, 37, 6, 1, false⟩, ⟨6061, 6189, 512, 37, 5, 1, false⟩,
   ⟨6189, 6317, 512, 36, 5, 1, false⟩, ⟨6317, 6445, 512, 36, 5, 1, false⟩,
   ⟨6445, 6573, 512, 36, 5, 1, false⟩, ⟨6573, 6829, 512, 36, 8, 1, false⟩,
   ⟨6829, 7085, 512, 35, 6, 1, false⟩, ⟨7085, 7341, 512, 35, 6, 1, false⟩]
def pcp076_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7341, 7597, 512, 34, 5, 1, false⟩, ⟨7597, 7853, 512, 34, 5, 1, false⟩,
   ⟨7853, 8109, 512, 33, 5, 1, false⟩, ⟨8109, 8365, 512, 33, 5, 1, false⟩,
   ⟨8365, 8621, 512, 32, 5, 1, false⟩, ⟨8621, 8877, 512, 32, 4, 1, false⟩,
   ⟨8877, 9133, 512, 31, 4, 1, false⟩, ⟨9133, 9645, 512, 31, 6, 1, false⟩,
   ⟨9645, 10157, 512, 30, 6, 1, false⟩, ⟨10157, 10669, 512, 29, 5, 1, false⟩,
   ⟨10669, 11181, 512, 28, 6, 0, false⟩, ⟨11181, 11693, 512, 27, 5, 0, false⟩,
   ⟨11693, 12205, 512, 26, 5, 0, false⟩, ⟨12205, 12717, 512, 25, 4, 0, false⟩,
   ⟨12717, 13229, 512, 24, 4, 0, false⟩, ⟨13229, 13741, 512, 23, 4, 0, false⟩,
   ⟨13741, 14765, 512, 22, 6, 1, false⟩, ⟨14765, 15789, 512, 20, 6, 0, false⟩,
   ⟨15789, 16813, 512, 18, 5, 0, false⟩, ⟨16813, 17837, 512, 16, 5, 0, false⟩,
   ⟨17837, 18861, 512, 14, 5, 0, false⟩, ⟨18861, 19885, 512, 12, 4, 0, false⟩,
   ⟨19885, 20909, 512, 10, 4, 0, false⟩, ⟨20909, 21933, 512, 8, 4, 0, false⟩,
   ⟨21933, 22957, 512, 6, 4, 0, false⟩, ⟨22957, 24576, 512, 4, 4, 0, false⟩]
def pcp076_od2_s1_boxes : List OddFastBox :=
  pcp076_od2_s1_boxes_c0 ++ pcp076_od2_s1_boxes_c1
private theorem pcp076_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 2 48 1 24576 512
      7341 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 2 48 1 24576 512
      2511 512 (pcp076_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_59 <|
  hr
private theorem pcp076_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 2 48 1 24576 512
      7341 512 pcp076_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od2_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp076_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 2 48 1 24576 512
      2511 512 pcp076_od2_s1_boxes = true :=
  pcp076_od2_s1_ok_s0 <|
  pcp076_od2_s1_ok_last

theorem pcp076_od2_s1 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 2
        2511 512 24576 512) :=
  pcp076_oddSeg 2 2511 512 (by decide) 24576 512 (by decide)
    pcp076_od2_s1_boxes rfl pcp076_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
