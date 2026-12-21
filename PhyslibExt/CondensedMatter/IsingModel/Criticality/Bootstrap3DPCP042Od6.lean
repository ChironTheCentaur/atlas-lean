/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 6 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od6_s0_0 :
    pcp042_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_1 :
    pcp042_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_2 :
    pcp042_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_3 :
    pcp042_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_4 :
    pcp042_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_5 :
    pcp042_odBoxOk 6
      ⟨118, 119, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_6 :
    pcp042_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_7 :
    pcp042_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_8 :
    pcp042_odBoxOk 6
      ⟨240, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_9 :
    pcp042_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_10 :
    pcp042_odBoxOk 6
      ⟨483, 484, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_11 :
    pcp042_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_12 :
    pcp042_odBoxOk 6
      ⟨485, 486, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_13 :
    pcp042_odBoxOk 6
      ⟨972, 973, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_14 :
    pcp042_odBoxOk 6
      ⟨1946, 1947, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s0_15 :
    pcp042_odBoxOk 6
      ⟨3894, 3895, 512, 47, 15, 2, false⟩ = true := by
  decide +kernel
def pcp042_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 11, 1, true⟩, ⟨114, 115, 16, 41, 9, 1, true⟩, ⟨115, 116, 16, 41, 9, 1, true⟩,
   ⟨116, 117, 16, 41, 10, 1, true⟩, ⟨117, 118, 16, 41, 10, 1, true⟩,
   ⟨118, 119, 16, 41, 11, 1, true⟩, ⟨238, 239, 32, 41, 10, 1, true⟩,
   ⟨239, 240, 32, 41, 11, 1, true⟩, ⟨240, 241, 32, 41, 12, 1, false⟩,
   ⟨482, 483, 64, 41, 11, 1, false⟩, ⟨483, 484, 64, 41, 12, 1, false⟩,
   ⟨484, 485, 64, 41, 12, 1, false⟩, ⟨485, 486, 64, 41, 14, 1, false⟩,
   ⟨972, 973, 128, 41, 14, 1, false⟩, ⟨1946, 1947, 256, 47, 15, 1, false⟩,
   ⟨3894, 3895, 512, 47, 15, 2, false⟩]
theorem pcp042_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 6 48 1 3895 512 56 8 pcp042_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od6_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 6
        56 8 3895 512) :=
  pcp042_oddSeg 6 56 8 (by decide) 3895 512 (by decide)
    pcp042_od6_s0_boxes rfl pcp042_od6_s0_ok

theorem pcp042_od6_s1_0 :
    pcp042_odBoxOk 6
      ⟨3935, 3937, 512, 47, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_1 :
    pcp042_odBoxOk 6
      ⟨3937, 3941, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_2 :
    pcp042_odBoxOk 6
      ⟨3941, 3949, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_3 :
    pcp042_odBoxOk 6
      ⟨3949, 3957, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_4 :
    pcp042_odBoxOk 6
      ⟨3957, 3965, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_5 :
    pcp042_odBoxOk 6
      ⟨3965, 3981, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_6 :
    pcp042_odBoxOk 6
      ⟨3981, 3997, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_7 :
    pcp042_odBoxOk 6
      ⟨3997, 4013, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_8 :
    pcp042_odBoxOk 6
      ⟨4013, 4029, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_9 :
    pcp042_odBoxOk 6
      ⟨4029, 4061, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_10 :
    pcp042_odBoxOk 6
      ⟨4061, 4093, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_11 :
    pcp042_odBoxOk 6
      ⟨4093, 4125, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_12 :
    pcp042_odBoxOk 6
      ⟨4125, 4157, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_13 :
    pcp042_odBoxOk 6
      ⟨4157, 4189, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_14 :
    pcp042_odBoxOk 6
      ⟨4189, 4221, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_15 :
    pcp042_odBoxOk 6
      ⟨4221, 4253, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_16 :
    pcp042_odBoxOk 6
      ⟨4253, 4285, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_17 :
    pcp042_odBoxOk 6
      ⟨4285, 4349, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_18 :
    pcp042_odBoxOk 6
      ⟨4349, 4413, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_19 :
    pcp042_odBoxOk 6
      ⟨4413, 4477, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_20 :
    pcp042_odBoxOk 6
      ⟨4477, 4541, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_21 :
    pcp042_odBoxOk 6
      ⟨4541, 4605, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_22 :
    pcp042_odBoxOk 6
      ⟨4605, 4669, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_23 :
    pcp042_odBoxOk 6
      ⟨4669, 4733, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_24 :
    pcp042_odBoxOk 6
      ⟨4733, 4797, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_25 :
    pcp042_odBoxOk 6
      ⟨4797, 4861, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_26 :
    pcp042_odBoxOk 6
      ⟨4861, 4925, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_27 :
    pcp042_odBoxOk 6
      ⟨4925, 4989, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_28 :
    pcp042_odBoxOk 6
      ⟨4989, 5053, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_29 :
    pcp042_odBoxOk 6
      ⟨5053, 5117, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_30 :
    pcp042_odBoxOk 6
      ⟨5117, 5181, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_31 :
    pcp042_odBoxOk 6
      ⟨5181, 5245, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_32 :
    pcp042_odBoxOk 6
      ⟨5245, 5309, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_33 :
    pcp042_odBoxOk 6
      ⟨5309, 5373, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_34 :
    pcp042_odBoxOk 6
      ⟨5373, 5437, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_35 :
    pcp042_odBoxOk 6
      ⟨5437, 5501, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_36 :
    pcp042_odBoxOk 6
      ⟨5501, 5565, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_37 :
    pcp042_odBoxOk 6
      ⟨5565, 5629, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_38 :
    pcp042_odBoxOk 6
      ⟨5629, 5693, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_39 :
    pcp042_odBoxOk 6
      ⟨5693, 5757, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_40 :
    pcp042_odBoxOk 6
      ⟨5757, 5821, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_41 :
    pcp042_odBoxOk 6
      ⟨5821, 5885, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_42 :
    pcp042_odBoxOk 6
      ⟨5885, 5949, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_43 :
    pcp042_odBoxOk 6
      ⟨5949, 6013, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_44 :
    pcp042_odBoxOk 6
      ⟨6013, 6077, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_45 :
    pcp042_odBoxOk 6
      ⟨6077, 6141, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_46 :
    pcp042_odBoxOk 6
      ⟨6141, 6205, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_47 :
    pcp042_odBoxOk 6
      ⟨6205, 6269, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_48 :
    pcp042_odBoxOk 6
      ⟨6269, 6333, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_49 :
    pcp042_odBoxOk 6
      ⟨6333, 6397, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_50 :
    pcp042_odBoxOk 6
      ⟨6397, 6461, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_51 :
    pcp042_odBoxOk 6
      ⟨6461, 6525, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_52 :
    pcp042_odBoxOk 6
      ⟨6525, 6589, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_53 :
    pcp042_odBoxOk 6
      ⟨6589, 6653, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_54 :
    pcp042_odBoxOk 6
      ⟨6653, 6717, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_55 :
    pcp042_odBoxOk 6
      ⟨6717, 6781, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_56 :
    pcp042_odBoxOk 6
      ⟨6781, 6845, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_57 :
    pcp042_odBoxOk 6
      ⟨6845, 6909, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_58 :
    pcp042_odBoxOk 6
      ⟨6909, 6973, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_59 :
    pcp042_odBoxOk 6
      ⟨6973, 7037, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_60 :
    pcp042_odBoxOk 6
      ⟨7037, 7165, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_61 :
    pcp042_odBoxOk 6
      ⟨7165, 7293, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_62 :
    pcp042_odBoxOk 6
      ⟨7293, 7421, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_63 :
    pcp042_odBoxOk 6
      ⟨7421, 7549, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_64 :
    pcp042_odBoxOk 6
      ⟨7549, 7677, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_65 :
    pcp042_odBoxOk 6
      ⟨7677, 7805, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_66 :
    pcp042_odBoxOk 6
      ⟨7805, 7933, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_67 :
    pcp042_odBoxOk 6
      ⟨7933, 8061, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_68 :
    pcp042_odBoxOk 6
      ⟨8061, 8189, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_69 :
    pcp042_odBoxOk 6
      ⟨8189, 8317, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_70 :
    pcp042_odBoxOk 6
      ⟨8317, 8573, 512, 32, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_71 :
    pcp042_odBoxOk 6
      ⟨8573, 8829, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_72 :
    pcp042_odBoxOk 6
      ⟨8829, 9085, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_73 :
    pcp042_odBoxOk 6
      ⟨9085, 9341, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_74 :
    pcp042_odBoxOk 6
      ⟨9341, 9597, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_75 :
    pcp042_odBoxOk 6
      ⟨9597, 9853, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_76 :
    pcp042_odBoxOk 6
      ⟨9853, 10109, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_77 :
    pcp042_odBoxOk 6
      ⟨10109, 10365, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_78 :
    pcp042_odBoxOk 6
      ⟨10365, 10621, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_79 :
    pcp042_odBoxOk 6
      ⟨10621, 10877, 512, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_80 :
    pcp042_odBoxOk 6
      ⟨10877, 11133, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_81 :
    pcp042_odBoxOk 6
      ⟨11133, 11645, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_82 :
    pcp042_odBoxOk 6
      ⟨11645, 12157, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_83 :
    pcp042_odBoxOk 6
      ⟨12157, 12669, 512, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_84 :
    pcp042_odBoxOk 6
      ⟨12669, 13181, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_85 :
    pcp042_odBoxOk 6
      ⟨13181, 13693, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_86 :
    pcp042_odBoxOk 6
      ⟨13693, 14205, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_87 :
    pcp042_odBoxOk 6
      ⟨14205, 14717, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_88 :
    pcp042_odBoxOk 6
      ⟨14717, 15229, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_89 :
    pcp042_odBoxOk 6
      ⟨15229, 15741, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_90 :
    pcp042_odBoxOk 6
      ⟨15741, 16253, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_91 :
    pcp042_odBoxOk 6
      ⟨16253, 16765, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_92 :
    pcp042_odBoxOk 6
      ⟨16765, 17789, 512, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_93 :
    pcp042_odBoxOk 6
      ⟨17789, 18813, 512, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_94 :
    pcp042_odBoxOk 6
      ⟨18813, 19837, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_95 :
    pcp042_odBoxOk 6
      ⟨19837, 20861, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_96 :
    pcp042_odBoxOk 6
      ⟨20861, 21885, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_97 :
    pcp042_odBoxOk 6
      ⟨21885, 22909, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_98 :
    pcp042_odBoxOk 6
      ⟨45818, 47485, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od6_s1_99 :
    pcp042_odBoxOk 6
      ⟨47485, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨3935, 3937, 512, 47, 16, 1, false⟩, ⟨3937, 3941, 512, 41, 14, 1, false⟩,
   ⟨3941, 3949, 512, 41, 14, 1, false⟩, ⟨3949, 3957, 512, 41, 12, 1, false⟩,
   ⟨3957, 3965, 512, 41, 11, 1, false⟩, ⟨3965, 3981, 512, 41, 13, 1, false⟩,
   ⟨3981, 3997, 512, 41, 11, 1, false⟩, ⟨3997, 4013, 512, 41, 10, 1, false⟩,
   ⟨4013, 4029, 512, 41, 10, 1, false⟩, ⟨4029, 4061, 512, 41, 13, 1, false⟩,
   ⟨4061, 4093, 512, 41, 10, 1, false⟩, ⟨4093, 4125, 512, 41, 9, 1, false⟩,
   ⟨4125, 4157, 512, 40, 9, 1, false⟩, ⟨4157, 4189, 512, 40, 9, 1, false⟩,
   ⟨4189, 4221, 512, 40, 8, 1, false⟩, ⟨4221, 4253, 512, 40, 8, 1, false⟩,
   ⟨4253, 4285, 512, 40, 7, 1, false⟩, ⟨4285, 4349, 512, 40, 10, 1, false⟩,
   ⟨4349, 4413, 512, 40, 9, 1, false⟩, ⟨4413, 4477, 512, 40, 8, 1, false⟩,
   ⟨4477, 4541, 512, 40, 8, 1, false⟩, ⟨4541, 4605, 512, 40, 7, 1, false⟩,
   ⟨4605, 4669, 512, 40, 7, 1, false⟩, ⟨4669, 4733, 512, 39, 7, 1, false⟩,
   ⟨4733, 4797, 512, 39, 7, 1, false⟩, ⟨4797, 4861, 512, 39, 7, 1, false⟩,
   ⟨4861, 4925, 512, 39, 7, 1, false⟩, ⟨4925, 4989, 512, 39, 7, 1, false⟩,
   ⟨4989, 5053, 512, 39, 7, 1, false⟩, ⟨5053, 5117, 512, 39, 7, 1, false⟩,
   ⟨5117, 5181, 512, 39, 7, 1, false⟩, ⟨5181, 5245, 512, 38, 7, 1, false⟩,
   ⟨5245, 5309, 512, 38, 7, 1, false⟩, ⟨5309, 5373, 512, 38, 7, 1, false⟩,
   ⟨5373, 5437, 512, 38, 7, 1, false⟩, ⟨5437, 5501, 512, 38, 7, 1, false⟩,
   ⟨5501, 5565, 512, 38, 7, 1, false⟩, ⟨5565, 5629, 512, 38, 7, 1, false⟩,
   ⟨5629, 5693, 512, 38, 7, 1, false⟩, ⟨5693, 5757, 512, 37, 7, 1, false⟩,
   ⟨5757, 5821, 512, 37, 7, 1, false⟩, ⟨5821, 5885, 512, 37, 7, 1, false⟩,
   ⟨5885, 5949, 512, 37, 7, 1, false⟩, ⟨5949, 6013, 512, 37, 7, 1, false⟩,
   ⟨6013, 6077, 512, 37, 8, 1, false⟩, ⟨6077, 6141, 512, 37, 8, 1, false⟩,
   ⟨6141, 6205, 512, 37, 8, 1, false⟩, ⟨6205, 6269, 512, 36, 8, 1, false⟩,
   ⟨6269, 6333, 512, 36, 7, 1, false⟩, ⟨6333, 6397, 512, 36, 7, 1, false⟩,
   ⟨6397, 6461, 512, 36, 7, 1, false⟩, ⟨6461, 6525, 512, 36, 7, 1, false⟩,
   ⟨6525, 6589, 512, 36, 7, 1, false⟩, ⟨6589, 6653, 512, 36, 7, 1, false⟩,
   ⟨6653, 6717, 512, 36, 7, 1, false⟩, ⟨6717, 6781, 512, 35, 7, 1, false⟩,
   ⟨6781, 6845, 512, 35, 6, 1, false⟩, ⟨6845, 6909, 512, 35, 6, 1, false⟩,
   ⟨6909, 6973, 512, 35, 6, 1, false⟩, ⟨6973, 7037, 512, 35, 5, 1, false⟩]
def pcp042_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨7037, 7165, 512, 35, 8, 1, false⟩, ⟨7165, 7293, 512, 35, 7, 1, false⟩,
   ⟨7293, 7421, 512, 34, 7, 1, false⟩, ⟨7421, 7549, 512, 34, 6, 1, false⟩,
   ⟨7549, 7677, 512, 34, 6, 1, false⟩, ⟨7677, 7805, 512, 34, 5, 1, false⟩,
   ⟨7805, 7933, 512, 33, 5, 1, false⟩, ⟨7933, 8061, 512, 33, 5, 1, false⟩,
   ⟨8061, 8189, 512, 33, 5, 1, false⟩, ⟨8189, 8317, 512, 33, 5, 1, false⟩,
   ⟨8317, 8573, 512, 32, 9, 1, false⟩, ⟨8573, 8829, 512, 32, 6, 1, false⟩,
   ⟨8829, 9085, 512, 31, 5, 1, false⟩, ⟨9085, 9341, 512, 31, 5, 1, false⟩,
   ⟨9341, 9597, 512, 30, 5, 1, false⟩, ⟨9597, 9853, 512, 30, 5, 1, false⟩,
   ⟨9853, 10109, 512, 29, 5, 1, false⟩, ⟨10109, 10365, 512, 29, 5, 1, false⟩,
   ⟨10365, 10621, 512, 28, 5, 1, false⟩, ⟨10621, 10877, 512, 28, 4, 1, false⟩,
   ⟨10877, 11133, 512, 27, 4, 1, false⟩, ⟨11133, 11645, 512, 27, 6, 1, false⟩,
   ⟨11645, 12157, 512, 26, 5, 1, false⟩, ⟨12157, 12669, 512, 25, 5, 1, false⟩,
   ⟨12669, 13181, 512, 24, 6, 0, false⟩, ⟨13181, 13693, 512, 23, 5, 0, false⟩,
   ⟨13693, 14205, 512, 22, 5, 0, false⟩, ⟨14205, 14717, 512, 21, 5, 0, false⟩,
   ⟨14717, 15229, 512, 20, 4, 0, false⟩, ⟨15229, 15741, 512, 19, 4, 0, false⟩,
   ⟨15741, 16253, 512, 18, 4, 0, false⟩, ⟨16253, 16765, 512, 17, 4, 0, false⟩,
   ⟨16765, 17789, 512, 16, 6, 1, false⟩, ⟨17789, 18813, 512, 14, 6, 0, false⟩,
   ⟨18813, 19837, 512, 12, 5, 0, false⟩, ⟨19837, 20861, 512, 10, 5, 0, false⟩,
   ⟨20861, 21885, 512, 8, 5, 0, false⟩, ⟨21885, 22909, 512, 6, 4, 0, false⟩,
   ⟨45818, 47485, 1024, 4, 3, 0, false⟩, ⟨47485, 49152, 1024, 2, 2, 0, false⟩]
def pcp042_od6_s1_boxes : List OddFastBox :=
  pcp042_od6_s1_boxes_c0 ++ pcp042_od6_s1_boxes_c1
private theorem pcp042_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 6 48 1 49152 1024
      7037 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 6 48 1 49152 1024
      3935 512 (pcp042_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_59 <|
  hr
private theorem pcp042_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 6 48 1 49152 1024
      7037 512 pcp042_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od6_s1_99 <|
  checkOddSegFast_nil (by decide)
theorem pcp042_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 6 48 1 49152 1024
      3935 512 pcp042_od6_s1_boxes = true :=
  pcp042_od6_s1_ok_s0 <|
  pcp042_od6_s1_ok_last

theorem pcp042_od6_s1 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 6
        3935 512 49152 1024) :=
  pcp042_oddSeg 6 3935 512 (by decide) 49152 1024 (by decide)
    pcp042_od6_s1_boxes rfl pcp042_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
