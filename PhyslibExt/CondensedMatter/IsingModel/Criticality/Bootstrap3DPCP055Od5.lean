/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP055Core

/-!
# Parent Odd Continuum Chunk 5 for `[129/250,517/1000]x[961/800,969/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp055_od5_s0_0 :
    pcp055_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od5_s0_1 :
    pcp055_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od5_s0_2 :
    pcp055_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od5_s0_3 :
    pcp055_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od5_s0_4 :
    pcp055_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od5_s0_5 :
    pcp055_odBoxOk 5
      ⟨202, 203, 32, 42, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od5_s0_6 :
    pcp055_odBoxOk 5
      ⟨812, 813, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od5_s0_7 :
    pcp055_odBoxOk 5
      ⟨1626, 1627, 256, 48, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od5_s0_8 :
    pcp055_odBoxOk 5
      ⟨3254, 3255, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp055_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 12, 4, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 10, 1, true⟩, ⟨201, 202, 32, 42, 11, 1, true⟩,
   ⟨202, 203, 32, 42, 15, 4, true⟩, ⟨812, 813, 128, 42, 13, 1, true⟩,
   ⟨1626, 1627, 256, 48, 13, 4, true⟩, ⟨3254, 3255, 512, 48, 14, 4, true⟩]
theorem pcp055_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 5 48 1 3255 512 48 8 pcp055_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od5_s0 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 5
        48 8 3255 512) :=
  pcp055_oddSeg 5 48 8 (by decide) 3255 512 (by decide)
    pcp055_od5_s0_boxes rfl pcp055_od5_s0_ok

theorem pcp055_od5_s1_0 :
    pcp055_odBoxOk 5
      ⟨3383, 3385, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_1 :
    pcp055_odBoxOk 5
      ⟨3385, 3389, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_2 :
    pcp055_odBoxOk 5
      ⟨3389, 3397, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_3 :
    pcp055_odBoxOk 5
      ⟨3397, 3405, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_4 :
    pcp055_odBoxOk 5
      ⟨3405, 3421, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_5 :
    pcp055_odBoxOk 5
      ⟨3421, 3437, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_6 :
    pcp055_odBoxOk 5
      ⟨3437, 3453, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_7 :
    pcp055_odBoxOk 5
      ⟨3453, 3469, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_8 :
    pcp055_odBoxOk 5
      ⟨3469, 3485, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_9 :
    pcp055_odBoxOk 5
      ⟨3485, 3501, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_10 :
    pcp055_odBoxOk 5
      ⟨3501, 3533, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_11 :
    pcp055_odBoxOk 5
      ⟨3533, 3565, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_12 :
    pcp055_odBoxOk 5
      ⟨3565, 3597, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_13 :
    pcp055_odBoxOk 5
      ⟨3597, 3629, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_14 :
    pcp055_odBoxOk 5
      ⟨3629, 3661, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_15 :
    pcp055_odBoxOk 5
      ⟨3661, 3693, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_16 :
    pcp055_odBoxOk 5
      ⟨3693, 3725, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_17 :
    pcp055_odBoxOk 5
      ⟨3725, 3757, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_18 :
    pcp055_odBoxOk 5
      ⟨3757, 3789, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_19 :
    pcp055_odBoxOk 5
      ⟨3789, 3821, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_20 :
    pcp055_odBoxOk 5
      ⟨3821, 3853, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_21 :
    pcp055_odBoxOk 5
      ⟨3853, 3885, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_22 :
    pcp055_odBoxOk 5
      ⟨3885, 3917, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_23 :
    pcp055_odBoxOk 5
      ⟨3917, 3949, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_24 :
    pcp055_odBoxOk 5
      ⟨3949, 3981, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_25 :
    pcp055_odBoxOk 5
      ⟨3981, 4013, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_26 :
    pcp055_odBoxOk 5
      ⟨4013, 4045, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_27 :
    pcp055_odBoxOk 5
      ⟨4045, 4077, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_28 :
    pcp055_odBoxOk 5
      ⟨4077, 4109, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_29 :
    pcp055_odBoxOk 5
      ⟨4109, 4141, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_30 :
    pcp055_odBoxOk 5
      ⟨4141, 4173, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_31 :
    pcp055_odBoxOk 5
      ⟨4173, 4205, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_32 :
    pcp055_odBoxOk 5
      ⟨4205, 4237, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_33 :
    pcp055_odBoxOk 5
      ⟨4237, 4269, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_34 :
    pcp055_odBoxOk 5
      ⟨4269, 4301, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_35 :
    pcp055_odBoxOk 5
      ⟨4301, 4333, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_36 :
    pcp055_odBoxOk 5
      ⟨4333, 4365, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_37 :
    pcp055_odBoxOk 5
      ⟨4365, 4397, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_38 :
    pcp055_odBoxOk 5
      ⟨4397, 4429, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_39 :
    pcp055_odBoxOk 5
      ⟨4429, 4461, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_40 :
    pcp055_odBoxOk 5
      ⟨4461, 4493, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_41 :
    pcp055_odBoxOk 5
      ⟨4493, 4525, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_42 :
    pcp055_odBoxOk 5
      ⟨4525, 4557, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_43 :
    pcp055_odBoxOk 5
      ⟨4557, 4589, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_44 :
    pcp055_odBoxOk 5
      ⟨4589, 4621, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_45 :
    pcp055_odBoxOk 5
      ⟨4621, 4653, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_46 :
    pcp055_odBoxOk 5
      ⟨4653, 4685, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_47 :
    pcp055_odBoxOk 5
      ⟨4685, 4717, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_48 :
    pcp055_odBoxOk 5
      ⟨4717, 4749, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_49 :
    pcp055_odBoxOk 5
      ⟨4749, 4781, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_50 :
    pcp055_odBoxOk 5
      ⟨4781, 4845, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_51 :
    pcp055_odBoxOk 5
      ⟨4845, 4909, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_52 :
    pcp055_odBoxOk 5
      ⟨4909, 4973, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_53 :
    pcp055_odBoxOk 5
      ⟨4973, 5037, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_54 :
    pcp055_odBoxOk 5
      ⟨5037, 5101, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_55 :
    pcp055_odBoxOk 5
      ⟨5101, 5165, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_56 :
    pcp055_odBoxOk 5
      ⟨5165, 5229, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_57 :
    pcp055_odBoxOk 5
      ⟨5229, 5293, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_58 :
    pcp055_odBoxOk 5
      ⟨5293, 5357, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_59 :
    pcp055_odBoxOk 5
      ⟨5357, 5421, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_60 :
    pcp055_odBoxOk 5
      ⟨5421, 5485, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_61 :
    pcp055_odBoxOk 5
      ⟨5485, 5549, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_62 :
    pcp055_odBoxOk 5
      ⟨5549, 5613, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_63 :
    pcp055_odBoxOk 5
      ⟨5613, 5677, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_64 :
    pcp055_odBoxOk 5
      ⟨5677, 5805, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_65 :
    pcp055_odBoxOk 5
      ⟨5805, 5933, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_66 :
    pcp055_odBoxOk 5
      ⟨5933, 6061, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_67 :
    pcp055_odBoxOk 5
      ⟨6061, 6189, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_68 :
    pcp055_odBoxOk 5
      ⟨6189, 6317, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_69 :
    pcp055_odBoxOk 5
      ⟨6317, 6445, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_70 :
    pcp055_odBoxOk 5
      ⟨6445, 6573, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_71 :
    pcp055_odBoxOk 5
      ⟨6573, 6701, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_72 :
    pcp055_odBoxOk 5
      ⟨6701, 6829, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_73 :
    pcp055_odBoxOk 5
      ⟨6829, 6957, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_74 :
    pcp055_odBoxOk 5
      ⟨6957, 7085, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_75 :
    pcp055_odBoxOk 5
      ⟨7085, 7213, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_76 :
    pcp055_odBoxOk 5
      ⟨7213, 7341, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_77 :
    pcp055_odBoxOk 5
      ⟨7341, 7597, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_78 :
    pcp055_odBoxOk 5
      ⟨7597, 7853, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_79 :
    pcp055_odBoxOk 5
      ⟨7853, 8109, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_80 :
    pcp055_odBoxOk 5
      ⟨8109, 8365, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_81 :
    pcp055_odBoxOk 5
      ⟨8365, 8621, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_82 :
    pcp055_odBoxOk 5
      ⟨8621, 8877, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_83 :
    pcp055_odBoxOk 5
      ⟨8877, 9133, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_84 :
    pcp055_odBoxOk 5
      ⟨9133, 9389, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_85 :
    pcp055_odBoxOk 5
      ⟨9389, 9645, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_86 :
    pcp055_odBoxOk 5
      ⟨9645, 9901, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_87 :
    pcp055_odBoxOk 5
      ⟨9901, 10157, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_88 :
    pcp055_odBoxOk 5
      ⟨10157, 10413, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_89 :
    pcp055_odBoxOk 5
      ⟨10413, 10669, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_90 :
    pcp055_odBoxOk 5
      ⟨10669, 11181, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_91 :
    pcp055_odBoxOk 5
      ⟨11181, 11693, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_92 :
    pcp055_odBoxOk 5
      ⟨11693, 12205, 512, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_93 :
    pcp055_odBoxOk 5
      ⟨12205, 12717, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_94 :
    pcp055_odBoxOk 5
      ⟨12717, 13229, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_95 :
    pcp055_odBoxOk 5
      ⟨13229, 13741, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_96 :
    pcp055_odBoxOk 5
      ⟨13741, 14253, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_97 :
    pcp055_odBoxOk 5
      ⟨14253, 14765, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_98 :
    pcp055_odBoxOk 5
      ⟨14765, 15277, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_99 :
    pcp055_odBoxOk 5
      ⟨15277, 15789, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_100 :
    pcp055_odBoxOk 5
      ⟨15789, 16301, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_101 :
    pcp055_odBoxOk 5
      ⟨16301, 16813, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_102 :
    pcp055_odBoxOk 5
      ⟨16813, 17325, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_103 :
    pcp055_odBoxOk 5
      ⟨17325, 17837, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_104 :
    pcp055_odBoxOk 5
      ⟨17837, 18861, 512, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_105 :
    pcp055_odBoxOk 5
      ⟨18861, 19885, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_106 :
    pcp055_odBoxOk 5
      ⟨19885, 20909, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_107 :
    pcp055_odBoxOk 5
      ⟨20909, 21933, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_108 :
    pcp055_odBoxOk 5
      ⟨21933, 22957, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_109 :
    pcp055_odBoxOk 5
      ⟨45914, 47533, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od5_s1_110 :
    pcp055_odBoxOk 5
      ⟨47533, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp055_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨3383, 3385, 512, 48, 14, 1, false⟩, ⟨3385, 3389, 512, 42, 13, 1, false⟩,
   ⟨3389, 3397, 512, 42, 12, 1, false⟩, ⟨3397, 3405, 512, 42, 12, 1, false⟩,
   ⟨3405, 3421, 512, 42, 13, 1, false⟩, ⟨3421, 3437, 512, 42, 11, 1, false⟩,
   ⟨3437, 3453, 512, 42, 10, 1, false⟩, ⟨3453, 3469, 512, 42, 10, 1, false⟩,
   ⟨3469, 3485, 512, 42, 10, 1, false⟩, ⟨3485, 3501, 512, 42, 10, 1, false⟩,
   ⟨3501, 3533, 512, 42, 12, 1, false⟩, ⟨3533, 3565, 512, 42, 11, 1, false⟩,
   ⟨3565, 3597, 512, 42, 10, 1, false⟩, ⟨3597, 3629, 512, 41, 10, 1, false⟩,
   ⟨3629, 3661, 512, 41, 9, 1, false⟩, ⟨3661, 3693, 512, 41, 9, 1, false⟩,
   ⟨3693, 3725, 512, 41, 9, 1, false⟩, ⟨3725, 3757, 512, 41, 9, 1, false⟩,
   ⟨3757, 3789, 512, 41, 9, 1, false⟩, ⟨3789, 3821, 512, 41, 9, 1, false⟩,
   ⟨3821, 3853, 512, 41, 9, 1, false⟩, ⟨3853, 3885, 512, 41, 9, 1, false⟩,
   ⟨3885, 3917, 512, 41, 9, 1, false⟩, ⟨3917, 3949, 512, 41, 9, 1, false⟩,
   ⟨3949, 3981, 512, 41, 8, 1, false⟩, ⟨3981, 4013, 512, 41, 8, 1, false⟩,
   ⟨4013, 4045, 512, 41, 8, 1, false⟩, ⟨4045, 4077, 512, 41, 8, 1, false⟩,
   ⟨4077, 4109, 512, 41, 8, 1, false⟩, ⟨4109, 4141, 512, 40, 8, 1, false⟩,
   ⟨4141, 4173, 512, 40, 8, 1, false⟩, ⟨4173, 4205, 512, 40, 8, 1, false⟩,
   ⟨4205, 4237, 512, 40, 8, 1, false⟩, ⟨4237, 4269, 512, 40, 8, 1, false⟩,
   ⟨4269, 4301, 512, 40, 8, 1, false⟩, ⟨4301, 4333, 512, 40, 8, 1, false⟩,
   ⟨4333, 4365, 512, 40, 8, 1, false⟩, ⟨4365, 4397, 512, 40, 8, 1, false⟩,
   ⟨4397, 4429, 512, 40, 8, 1, false⟩, ⟨4429, 4461, 512, 40, 8, 1, false⟩,
   ⟨4461, 4493, 512, 40, 8, 1, false⟩, ⟨4493, 4525, 512, 40, 8, 1, false⟩,
   ⟨4525, 4557, 512, 40, 8, 1, false⟩, ⟨4557, 4589, 512, 40, 8, 1, false⟩,
   ⟨4589, 4621, 512, 40, 7, 1, false⟩, ⟨4621, 4653, 512, 39, 7, 1, false⟩,
   ⟨4653, 4685, 512, 39, 7, 1, false⟩, ⟨4685, 4717, 512, 39, 7, 1, false⟩,
   ⟨4717, 4749, 512, 39, 7, 1, false⟩, ⟨4749, 4781, 512, 39, 7, 1, false⟩,
   ⟨4781, 4845, 512, 39, 10, 1, false⟩, ⟨4845, 4909, 512, 39, 9, 1, false⟩,
   ⟨4909, 4973, 512, 39, 8, 1, false⟩, ⟨4973, 5037, 512, 39, 7, 1, false⟩,
   ⟨5037, 5101, 512, 39, 7, 1, false⟩, ⟨5101, 5165, 512, 39, 7, 1, false⟩,
   ⟨5165, 5229, 512, 38, 7, 1, false⟩, ⟨5229, 5293, 512, 38, 7, 1, false⟩,
   ⟨5293, 5357, 512, 38, 7, 1, false⟩, ⟨5357, 5421, 512, 38, 6, 1, false⟩]
def pcp055_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨5421, 5485, 512, 38, 6, 1, false⟩, ⟨5485, 5549, 512, 38, 6, 1, false⟩,
   ⟨5549, 5613, 512, 38, 6, 1, false⟩, ⟨5613, 5677, 512, 38, 5, 1, false⟩,
   ⟨5677, 5805, 512, 37, 8, 1, false⟩, ⟨5805, 5933, 512, 37, 7, 1, false⟩,
   ⟨5933, 6061, 512, 37, 7, 1, false⟩, ⟨6061, 6189, 512, 37, 6, 1, false⟩,
   ⟨6189, 6317, 512, 36, 6, 1, false⟩, ⟨6317, 6445, 512, 36, 6, 1, false⟩,
   ⟨6445, 6573, 512, 36, 5, 1, false⟩, ⟨6573, 6701, 512, 36, 5, 1, false⟩,
   ⟨6701, 6829, 512, 35, 5, 1, false⟩, ⟨6829, 6957, 512, 35, 5, 1, false⟩,
   ⟨6957, 7085, 512, 35, 5, 1, false⟩, ⟨7085, 7213, 512, 35, 5, 1, false⟩,
   ⟨7213, 7341, 512, 34, 5, 1, false⟩, ⟨7341, 7597, 512, 34, 7, 1, false⟩,
   ⟨7597, 7853, 512, 34, 6, 1, false⟩, ⟨7853, 8109, 512, 33, 6, 1, false⟩,
   ⟨8109, 8365, 512, 33, 5, 1, false⟩, ⟨8365, 8621, 512, 32, 5, 1, false⟩,
   ⟨8621, 8877, 512, 32, 5, 1, false⟩, ⟨8877, 9133, 512, 31, 5, 1, false⟩,
   ⟨9133, 9389, 512, 31, 5, 1, false⟩, ⟨9389, 9645, 512, 30, 5, 1, false⟩,
   ⟨9645, 9901, 512, 30, 6, 0, false⟩, ⟨9901, 10157, 512, 29, 5, 0, false⟩,
   ⟨10157, 10413, 512, 29, 5, 0, false⟩, ⟨10413, 10669, 512, 28, 5, 0, false⟩,
   ⟨10669, 11181, 512, 28, 7, 1, false⟩, ⟨11181, 11693, 512, 27, 6, 1, false⟩,
   ⟨11693, 12205, 512, 26, 8, 0, false⟩, ⟨12205, 12717, 512, 25, 6, 0, false⟩,
   ⟨12717, 13229, 512, 24, 5, 0, false⟩, ⟨13229, 13741, 512, 23, 5, 0, false⟩,
   ⟨13741, 14253, 512, 22, 5, 0, false⟩, ⟨14253, 14765, 512, 21, 5, 0, false⟩,
   ⟨14765, 15277, 512, 20, 4, 0, false⟩, ⟨15277, 15789, 512, 19, 4, 0, false⟩,
   ⟨15789, 16301, 512, 18, 4, 0, false⟩, ⟨16301, 16813, 512, 17, 4, 0, false⟩,
   ⟨16813, 17325, 512, 16, 4, 0, false⟩, ⟨17325, 17837, 512, 15, 4, 0, false⟩,
   ⟨17837, 18861, 512, 14, 6, 1, false⟩, ⟨18861, 19885, 512, 12, 6, 0, false⟩,
   ⟨19885, 20909, 512, 10, 5, 0, false⟩, ⟨20909, 21933, 512, 8, 5, 0, false⟩,
   ⟨21933, 22957, 512, 6, 4, 0, false⟩, ⟨45914, 47533, 1024, 4, 3, 0, false⟩,
   ⟨47533, 49152, 1024, 2, 2, 0, false⟩]
def pcp055_od5_s1_boxes : List OddFastBox :=
  pcp055_od5_s1_boxes_c0 ++ pcp055_od5_s1_boxes_c1
private theorem pcp055_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 5 48 1 49152 1024
      5421 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 5 48 1 49152 1024
      3383 512 (pcp055_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_59 <|
  hr
private theorem pcp055_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 5 48 1 49152 1024
      5421 512 pcp055_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od5_s1_110 <|
  checkOddSegFast_nil (by decide)
theorem pcp055_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 5 48 1 49152 1024
      3383 512 pcp055_od5_s1_boxes = true :=
  pcp055_od5_s1_ok_s0 <|
  pcp055_od5_s1_ok_last

theorem pcp055_od5_s1 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 5
        3383 512 49152 1024) :=
  pcp055_oddSeg 5 3383 512 (by decide) 49152 1024 (by decide)
    pcp055_od5_s1_boxes rfl pcp055_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
