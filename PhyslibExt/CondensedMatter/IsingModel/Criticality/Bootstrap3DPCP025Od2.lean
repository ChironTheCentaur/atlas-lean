/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP025Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[61/50,123/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp025_od2_s0_0 :
    pcp025_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od2_s0_1 :
    pcp025_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od2_s0_2 :
    pcp025_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp025_od2_s0_3 :
    pcp025_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od2_s0_4 :
    pcp025_odBoxOk 2
      ⟨206, 207, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od2_s0_5 :
    pcp025_odBoxOk 2
      ⟨414, 415, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od2_s0_6 :
    pcp025_odBoxOk 2
      ⟨830, 831, 256, 51, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp025_od2_s0_7 :
    pcp025_odBoxOk 2
      ⟨1662, 1663, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp025_od2_s0_8 :
    pcp025_odBoxOk 2
      ⟨3326, 3327, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp025_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 12, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 14, 1, true⟩,
   ⟨414, 415, 128, 45, 16, 1, true⟩, ⟨830, 831, 256, 51, 13, 4, true⟩,
   ⟨1662, 1663, 512, 51, 14, 4, true⟩, ⟨3326, 3327, 1024, 51, 15, 4, true⟩]
theorem pcp025_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 2 48 1 3327 1024 48 16 pcp025_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp025_od2_s0 :
    OnRect 1027 1030 2440 2460 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp025_alpha 48 1 2
        48 16 3327 1024) :=
  pcp025_oddSeg 2 48 16 (by decide) 3327 1024 (by decide)
    pcp025_od2_s0_boxes rfl pcp025_od2_s0_ok

theorem pcp025_od2_s1_0 :
    pcp025_odBoxOk 2
      ⟨4767, 4769, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_1 :
    pcp025_odBoxOk 2
      ⟨4769, 4773, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_2 :
    pcp025_odBoxOk 2
      ⟨4773, 4781, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_3 :
    pcp025_odBoxOk 2
      ⟨4781, 4797, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_4 :
    pcp025_odBoxOk 2
      ⟨4797, 4829, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_5 :
    pcp025_odBoxOk 2
      ⟨4829, 4861, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_6 :
    pcp025_odBoxOk 2
      ⟨4861, 4893, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_7 :
    pcp025_odBoxOk 2
      ⟨4893, 4925, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_8 :
    pcp025_odBoxOk 2
      ⟨4925, 4989, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_9 :
    pcp025_odBoxOk 2
      ⟨4989, 5053, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_10 :
    pcp025_odBoxOk 2
      ⟨5053, 5117, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_11 :
    pcp025_odBoxOk 2
      ⟨5117, 5181, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_12 :
    pcp025_odBoxOk 2
      ⟨5181, 5245, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_13 :
    pcp025_odBoxOk 2
      ⟨5245, 5309, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_14 :
    pcp025_odBoxOk 2
      ⟨5309, 5373, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_15 :
    pcp025_odBoxOk 2
      ⟨5373, 5501, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_16 :
    pcp025_odBoxOk 2
      ⟨5501, 5629, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_17 :
    pcp025_odBoxOk 2
      ⟨5629, 5757, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_18 :
    pcp025_odBoxOk 2
      ⟨5757, 5885, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_19 :
    pcp025_odBoxOk 2
      ⟨5885, 6013, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_20 :
    pcp025_odBoxOk 2
      ⟨6013, 6141, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_21 :
    pcp025_odBoxOk 2
      ⟨6141, 6269, 1024, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_22 :
    pcp025_odBoxOk 2
      ⟨6269, 6397, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_23 :
    pcp025_odBoxOk 2
      ⟨6397, 6525, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_24 :
    pcp025_odBoxOk 2
      ⟨6525, 6781, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_25 :
    pcp025_odBoxOk 2
      ⟨6781, 7037, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_26 :
    pcp025_odBoxOk 2
      ⟨7037, 7293, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_27 :
    pcp025_odBoxOk 2
      ⟨7293, 7549, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_28 :
    pcp025_odBoxOk 2
      ⟨7549, 7805, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_29 :
    pcp025_odBoxOk 2
      ⟨7805, 8061, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_30 :
    pcp025_odBoxOk 2
      ⟨8061, 8317, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_31 :
    pcp025_odBoxOk 2
      ⟨8317, 8573, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_32 :
    pcp025_odBoxOk 2
      ⟨8573, 8829, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_33 :
    pcp025_odBoxOk 2
      ⟨8829, 9085, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_34 :
    pcp025_odBoxOk 2
      ⟨9085, 9341, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_35 :
    pcp025_odBoxOk 2
      ⟨9341, 9597, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_36 :
    pcp025_odBoxOk 2
      ⟨9597, 9853, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_37 :
    pcp025_odBoxOk 2
      ⟨9853, 10365, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_38 :
    pcp025_odBoxOk 2
      ⟨10365, 10877, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_39 :
    pcp025_odBoxOk 2
      ⟨10877, 11389, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_40 :
    pcp025_odBoxOk 2
      ⟨11389, 11901, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_41 :
    pcp025_odBoxOk 2
      ⟨11901, 12413, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_42 :
    pcp025_odBoxOk 2
      ⟨12413, 12925, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_43 :
    pcp025_odBoxOk 2
      ⟨12925, 13437, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_44 :
    pcp025_odBoxOk 2
      ⟨13437, 13949, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_45 :
    pcp025_odBoxOk 2
      ⟨13949, 14461, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_46 :
    pcp025_odBoxOk 2
      ⟨14461, 14973, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_47 :
    pcp025_odBoxOk 2
      ⟨14973, 15485, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_48 :
    pcp025_odBoxOk 2
      ⟨15485, 15997, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_49 :
    pcp025_odBoxOk 2
      ⟨15997, 16509, 1024, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_50 :
    pcp025_odBoxOk 2
      ⟨16509, 17533, 1024, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_51 :
    pcp025_odBoxOk 2
      ⟨17533, 18557, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_52 :
    pcp025_odBoxOk 2
      ⟨18557, 19581, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_53 :
    pcp025_odBoxOk 2
      ⟨19581, 20605, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_54 :
    pcp025_odBoxOk 2
      ⟨20605, 21629, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_55 :
    pcp025_odBoxOk 2
      ⟨21629, 22653, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_56 :
    pcp025_odBoxOk 2
      ⟨22653, 23677, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_57 :
    pcp025_odBoxOk 2
      ⟨23677, 24701, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_58 :
    pcp025_odBoxOk 2
      ⟨24701, 25725, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_59 :
    pcp025_odBoxOk 2
      ⟨25725, 26749, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_60 :
    pcp025_odBoxOk 2
      ⟨26749, 27773, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_61 :
    pcp025_odBoxOk 2
      ⟨27773, 29821, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_62 :
    pcp025_odBoxOk 2
      ⟨29821, 31869, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_63 :
    pcp025_odBoxOk 2
      ⟨31869, 33917, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_64 :
    pcp025_odBoxOk 2
      ⟨33917, 35965, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_65 :
    pcp025_odBoxOk 2
      ⟨35965, 38013, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_66 :
    pcp025_odBoxOk 2
      ⟨38013, 40061, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_67 :
    pcp025_odBoxOk 2
      ⟨40061, 42109, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_68 :
    pcp025_odBoxOk 2
      ⟨42109, 44157, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_69 :
    pcp025_odBoxOk 2
      ⟨44157, 46205, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od2_s1_70 :
    pcp025_odBoxOk 2
      ⟨46205, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp025_od2_s1_boxes : List OddFastBox :=
  [⟨4767, 4769, 1024, 50, 14, 1, false⟩, ⟨4769, 4773, 1024, 50, 14, 1, false⟩,
   ⟨4773, 4781, 1024, 44, 13, 1, false⟩, ⟨4781, 4797, 1024, 44, 13, 1, false⟩,
   ⟨4797, 4829, 1024, 44, 14, 1, false⟩, ⟨4829, 4861, 1024, 44, 12, 1, false⟩,
   ⟨4861, 4893, 1024, 44, 11, 1, false⟩, ⟨4893, 4925, 1024, 44, 11, 1, false⟩,
   ⟨4925, 4989, 1024, 44, 13, 1, false⟩, ⟨4989, 5053, 1024, 44, 11, 1, false⟩,
   ⟨5053, 5117, 1024, 44, 11, 1, false⟩, ⟨5117, 5181, 1024, 44, 10, 1, false⟩,
   ⟨5181, 5245, 1024, 43, 10, 1, false⟩, ⟨5245, 5309, 1024, 43, 9, 1, false⟩,
   ⟨5309, 5373, 1024, 43, 9, 1, false⟩, ⟨5373, 5501, 1024, 43, 11, 1, false⟩,
   ⟨5501, 5629, 1024, 43, 10, 1, false⟩, ⟨5629, 5757, 1024, 43, 9, 1, false⟩,
   ⟨5757, 5885, 1024, 43, 9, 1, false⟩, ⟨5885, 6013, 1024, 43, 8, 1, false⟩,
   ⟨6013, 6141, 1024, 43, 8, 1, false⟩, ⟨6141, 6269, 1024, 43, 7, 1, false⟩,
   ⟨6269, 6397, 1024, 42, 7, 1, false⟩, ⟨6397, 6525, 1024, 42, 7, 1, false⟩,
   ⟨6525, 6781, 1024, 42, 10, 1, false⟩, ⟨6781, 7037, 1024, 42, 8, 1, false⟩,
   ⟨7037, 7293, 1024, 42, 8, 1, false⟩, ⟨7293, 7549, 1024, 41, 7, 1, false⟩,
   ⟨7549, 7805, 1024, 41, 7, 1, false⟩, ⟨7805, 8061, 1024, 41, 7, 1, false⟩,
   ⟨8061, 8317, 1024, 41, 7, 1, false⟩, ⟨8317, 8573, 1024, 40, 6, 1, false⟩,
   ⟨8573, 8829, 1024, 40, 6, 1, false⟩, ⟨8829, 9085, 1024, 40, 6, 1, false⟩,
   ⟨9085, 9341, 1024, 40, 5, 1, false⟩, ⟨9341, 9597, 1024, 39, 5, 1, false⟩,
   ⟨9597, 9853, 1024, 39, 5, 1, false⟩, ⟨9853, 10365, 1024, 39, 9, 1, false⟩,
   ⟨10365, 10877, 1024, 38, 7, 1, false⟩, ⟨10877, 11389, 1024, 38, 7, 1, false⟩,
   ⟨11389, 11901, 1024, 37, 6, 1, false⟩, ⟨11901, 12413, 1024, 37, 6, 1, false⟩,
   ⟨12413, 12925, 1024, 36, 5, 1, false⟩, ⟨12925, 13437, 1024, 36, 5, 1, false⟩,
   ⟨13437, 13949, 1024, 35, 5, 1, false⟩, ⟨13949, 14461, 1024, 35, 5, 1, false⟩,
   ⟨14461, 14973, 1024, 34, 5, 1, false⟩, ⟨14973, 15485, 1024, 34, 5, 1, false⟩,
   ⟨15485, 15997, 1024, 33, 5, 1, false⟩, ⟨15997, 16509, 1024, 33, 4, 1, false⟩,
   ⟨16509, 17533, 1024, 32, 8, 1, false⟩, ⟨17533, 18557, 1024, 31, 6, 1, false⟩,
   ⟨18557, 19581, 1024, 30, 5, 1, false⟩, ⟨19581, 20605, 1024, 29, 5, 1, false⟩,
   ⟨20605, 21629, 1024, 28, 6, 0, false⟩, ⟨21629, 22653, 1024, 27, 5, 0, false⟩,
   ⟨22653, 23677, 1024, 26, 5, 0, false⟩, ⟨23677, 24701, 1024, 25, 5, 0, false⟩,
   ⟨24701, 25725, 1024, 24, 4, 0, false⟩, ⟨25725, 26749, 1024, 23, 4, 0, false⟩,
   ⟨26749, 27773, 1024, 22, 4, 0, false⟩, ⟨27773, 29821, 1024, 21, 7, 1, false⟩,
   ⟨29821, 31869, 1024, 19, 6, 0, false⟩, ⟨31869, 33917, 1024, 17, 5, 0, false⟩,
   ⟨33917, 35965, 1024, 15, 5, 0, false⟩, ⟨35965, 38013, 1024, 13, 5, 0, false⟩,
   ⟨38013, 40061, 1024, 11, 5, 0, false⟩, ⟨40061, 42109, 1024, 9, 4, 0, false⟩,
   ⟨42109, 44157, 1024, 7, 4, 0, false⟩, ⟨44157, 46205, 1024, 5, 4, 0, false⟩,
   ⟨46205, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp025_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 2 48 1 49152 1024 4767 1024 pcp025_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od2_s1_70 <|
  checkOddSegFast_nil (by decide)

theorem pcp025_od2_s1 :
    OnRect 1027 1030 2440 2460 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp025_alpha 48 1 2
        4767 1024 49152 1024) :=
  pcp025_oddSeg 2 4767 1024 (by decide) 49152 1024 (by decide)
    pcp025_od2_s1_boxes rfl pcp025_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
