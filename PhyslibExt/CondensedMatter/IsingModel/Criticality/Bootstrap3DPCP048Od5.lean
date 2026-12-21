/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP048Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[133/100,67/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp048_od5_s0_0 :
    pcp048_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od5_s0_1 :
    pcp048_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od5_s0_2 :
    pcp048_odBoxOk 5
      ⟨196, 197, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od5_s0_3 :
    pcp048_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od5_s0_4 :
    pcp048_odBoxOk 5
      ⟨198, 199, 32, 42, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp048_od5_s0_5 :
    pcp048_odBoxOk 5
      ⟨796, 797, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od5_s0_6 :
    pcp048_odBoxOk 5
      ⟨1594, 1595, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od5_s0_7 :
    pcp048_odBoxOk 5
      ⟨3190, 3191, 512, 48, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp048_od5_s0_8 :
    pcp048_odBoxOk 5
      ⟨6382, 6383, 1024, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp048_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 11, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 16, 5, true⟩,
   ⟨796, 797, 128, 42, 13, 1, true⟩, ⟨1594, 1595, 256, 48, 14, 1, true⟩,
   ⟨3190, 3191, 512, 48, 13, 4, true⟩, ⟨6382, 6383, 1024, 48, 14, 4, true⟩]
theorem pcp048_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 5 48 1 6383 1024 96 16 pcp048_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp048_od5_s0 :
    OnRect 2585 2592 6650 6700 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp048_alpha 48 1 5
        96 16 6383 1024) :=
  pcp048_oddSeg 5 96 16 (by decide) 6383 1024 (by decide)
    pcp048_od5_s0_boxes rfl pcp048_od5_s0_ok

theorem pcp048_od5_s1_0 :
    pcp048_odBoxOk 5
      ⟨7791, 7793, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_1 :
    pcp048_odBoxOk 5
      ⟨7793, 7797, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_2 :
    pcp048_odBoxOk 5
      ⟨7797, 7805, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_3 :
    pcp048_odBoxOk 5
      ⟨7805, 7821, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_4 :
    pcp048_odBoxOk 5
      ⟨7821, 7837, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_5 :
    pcp048_odBoxOk 5
      ⟨7837, 7869, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_6 :
    pcp048_odBoxOk 5
      ⟨7869, 7901, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_7 :
    pcp048_odBoxOk 5
      ⟨7901, 7933, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_8 :
    pcp048_odBoxOk 5
      ⟨7933, 7965, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_9 :
    pcp048_odBoxOk 5
      ⟨7965, 7997, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_10 :
    pcp048_odBoxOk 5
      ⟨7997, 8029, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_11 :
    pcp048_odBoxOk 5
      ⟨8029, 8061, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_12 :
    pcp048_odBoxOk 5
      ⟨8061, 8125, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_13 :
    pcp048_odBoxOk 5
      ⟨8125, 8189, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_14 :
    pcp048_odBoxOk 5
      ⟨8189, 8253, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_15 :
    pcp048_odBoxOk 5
      ⟨8253, 8317, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_16 :
    pcp048_odBoxOk 5
      ⟨8317, 8381, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_17 :
    pcp048_odBoxOk 5
      ⟨8381, 8445, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_18 :
    pcp048_odBoxOk 5
      ⟨8445, 8509, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_19 :
    pcp048_odBoxOk 5
      ⟨8509, 8573, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_20 :
    pcp048_odBoxOk 5
      ⟨8573, 8637, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_21 :
    pcp048_odBoxOk 5
      ⟨8637, 8701, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_22 :
    pcp048_odBoxOk 5
      ⟨8701, 8765, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_23 :
    pcp048_odBoxOk 5
      ⟨8765, 8829, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_24 :
    pcp048_odBoxOk 5
      ⟨8829, 8957, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_25 :
    pcp048_odBoxOk 5
      ⟨8957, 9085, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_26 :
    pcp048_odBoxOk 5
      ⟨9085, 9213, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_27 :
    pcp048_odBoxOk 5
      ⟨9213, 9341, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_28 :
    pcp048_odBoxOk 5
      ⟨9341, 9469, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_29 :
    pcp048_odBoxOk 5
      ⟨9469, 9597, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_30 :
    pcp048_odBoxOk 5
      ⟨9597, 9725, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_31 :
    pcp048_odBoxOk 5
      ⟨9725, 9853, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_32 :
    pcp048_odBoxOk 5
      ⟨9853, 9981, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_33 :
    pcp048_odBoxOk 5
      ⟨9981, 10109, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_34 :
    pcp048_odBoxOk 5
      ⟨10109, 10237, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_35 :
    pcp048_odBoxOk 5
      ⟨10237, 10365, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_36 :
    pcp048_odBoxOk 5
      ⟨10365, 10493, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_37 :
    pcp048_odBoxOk 5
      ⟨10493, 10621, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_38 :
    pcp048_odBoxOk 5
      ⟨10621, 10749, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_39 :
    pcp048_odBoxOk 5
      ⟨10749, 11005, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_40 :
    pcp048_odBoxOk 5
      ⟨11005, 11261, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_41 :
    pcp048_odBoxOk 5
      ⟨11261, 11517, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_42 :
    pcp048_odBoxOk 5
      ⟨11517, 11773, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_43 :
    pcp048_odBoxOk 5
      ⟨11773, 12029, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_44 :
    pcp048_odBoxOk 5
      ⟨12029, 12285, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_45 :
    pcp048_odBoxOk 5
      ⟨12285, 12541, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_46 :
    pcp048_odBoxOk 5
      ⟨12541, 12797, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_47 :
    pcp048_odBoxOk 5
      ⟨12797, 13053, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_48 :
    pcp048_odBoxOk 5
      ⟨13053, 13309, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_49 :
    pcp048_odBoxOk 5
      ⟨13309, 13565, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_50 :
    pcp048_odBoxOk 5
      ⟨13565, 13821, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_51 :
    pcp048_odBoxOk 5
      ⟨13821, 14077, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_52 :
    pcp048_odBoxOk 5
      ⟨14077, 14589, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_53 :
    pcp048_odBoxOk 5
      ⟨14589, 15101, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_54 :
    pcp048_odBoxOk 5
      ⟨15101, 15613, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_55 :
    pcp048_odBoxOk 5
      ⟨15613, 16125, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_56 :
    pcp048_odBoxOk 5
      ⟨16125, 16637, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_57 :
    pcp048_odBoxOk 5
      ⟨16637, 17149, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_58 :
    pcp048_odBoxOk 5
      ⟨17149, 17661, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_59 :
    pcp048_odBoxOk 5
      ⟨17661, 18173, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_60 :
    pcp048_odBoxOk 5
      ⟨18173, 18685, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_61 :
    pcp048_odBoxOk 5
      ⟨18685, 19197, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_62 :
    pcp048_odBoxOk 5
      ⟨19197, 20221, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_63 :
    pcp048_odBoxOk 5
      ⟨20221, 21245, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_64 :
    pcp048_odBoxOk 5
      ⟨21245, 22269, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_65 :
    pcp048_odBoxOk 5
      ⟨22269, 23293, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_66 :
    pcp048_odBoxOk 5
      ⟨23293, 24317, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_67 :
    pcp048_odBoxOk 5
      ⟨24317, 25341, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_68 :
    pcp048_odBoxOk 5
      ⟨25341, 26365, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_69 :
    pcp048_odBoxOk 5
      ⟨26365, 27389, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_70 :
    pcp048_odBoxOk 5
      ⟨27389, 28413, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_71 :
    pcp048_odBoxOk 5
      ⟨28413, 30461, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_72 :
    pcp048_odBoxOk 5
      ⟨30461, 32509, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_73 :
    pcp048_odBoxOk 5
      ⟨32509, 34557, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_74 :
    pcp048_odBoxOk 5
      ⟨34557, 36605, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_75 :
    pcp048_odBoxOk 5
      ⟨36605, 38653, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_76 :
    pcp048_odBoxOk 5
      ⟨38653, 40701, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_77 :
    pcp048_odBoxOk 5
      ⟨40701, 42749, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_78 :
    pcp048_odBoxOk 5
      ⟨42749, 44797, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_79 :
    pcp048_odBoxOk 5
      ⟨44797, 46845, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od5_s1_80 :
    pcp048_odBoxOk 5
      ⟨46845, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp048_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7791, 7793, 1024, 47, 15, 1, false⟩, ⟨7793, 7797, 1024, 47, 14, 1, false⟩,
   ⟨7797, 7805, 1024, 41, 13, 1, false⟩, ⟨7805, 7821, 1024, 41, 13, 1, false⟩,
   ⟨7821, 7837, 1024, 41, 12, 1, false⟩, ⟨7837, 7869, 1024, 41, 14, 1, false⟩,
   ⟨7869, 7901, 1024, 41, 11, 1, false⟩, ⟨7901, 7933, 1024, 41, 11, 1, false⟩,
   ⟨7933, 7965, 1024, 41, 10, 1, false⟩, ⟨7965, 7997, 1024, 41, 10, 1, false⟩,
   ⟨7997, 8029, 1024, 41, 10, 1, false⟩, ⟨8029, 8061, 1024, 41, 10, 1, false⟩,
   ⟨8061, 8125, 1024, 41, 12, 1, false⟩, ⟨8125, 8189, 1024, 41, 10, 1, false⟩,
   ⟨8189, 8253, 1024, 41, 10, 1, false⟩, ⟨8253, 8317, 1024, 40, 9, 1, false⟩,
   ⟨8317, 8381, 1024, 40, 9, 1, false⟩, ⟨8381, 8445, 1024, 40, 9, 1, false⟩,
   ⟨8445, 8509, 1024, 40, 8, 1, false⟩, ⟨8509, 8573, 1024, 40, 8, 1, false⟩,
   ⟨8573, 8637, 1024, 40, 8, 1, false⟩, ⟨8637, 8701, 1024, 40, 8, 1, false⟩,
   ⟨8701, 8765, 1024, 40, 8, 1, false⟩, ⟨8765, 8829, 1024, 40, 8, 1, false⟩,
   ⟨8829, 8957, 1024, 40, 10, 1, false⟩, ⟨8957, 9085, 1024, 40, 9, 1, false⟩,
   ⟨9085, 9213, 1024, 40, 8, 1, false⟩, ⟨9213, 9341, 1024, 40, 8, 1, false⟩,
   ⟨9341, 9469, 1024, 39, 8, 1, false⟩, ⟨9469, 9597, 1024, 39, 8, 1, false⟩,
   ⟨9597, 9725, 1024, 39, 8, 1, false⟩, ⟨9725, 9853, 1024, 39, 7, 1, false⟩,
   ⟨9853, 9981, 1024, 39, 7, 1, false⟩, ⟨9981, 10109, 1024, 39, 7, 1, false⟩,
   ⟨10109, 10237, 1024, 39, 7, 1, false⟩, ⟨10237, 10365, 1024, 39, 7, 1, false⟩,
   ⟨10365, 10493, 1024, 38, 7, 1, false⟩, ⟨10493, 10621, 1024, 38, 6, 1, false⟩,
   ⟨10621, 10749, 1024, 38, 6, 1, false⟩, ⟨10749, 11005, 1024, 38, 9, 1, false⟩,
   ⟨11005, 11261, 1024, 38, 8, 1, false⟩, ⟨11261, 11517, 1024, 38, 7, 1, false⟩,
   ⟨11517, 11773, 1024, 37, 7, 1, false⟩, ⟨11773, 12029, 1024, 37, 7, 1, false⟩,
   ⟨12029, 12285, 1024, 37, 6, 1, false⟩, ⟨12285, 12541, 1024, 37, 6, 1, false⟩,
   ⟨12541, 12797, 1024, 36, 6, 1, false⟩, ⟨12797, 13053, 1024, 36, 6, 1, false⟩,
   ⟨13053, 13309, 1024, 36, 6, 1, false⟩, ⟨13309, 13565, 1024, 36, 6, 1, false⟩,
   ⟨13565, 13821, 1024, 35, 6, 1, false⟩, ⟨13821, 14077, 1024, 35, 5, 1, false⟩,
   ⟨14077, 14589, 1024, 35, 8, 1, false⟩, ⟨14589, 15101, 1024, 34, 7, 1, false⟩,
   ⟨15101, 15613, 1024, 34, 6, 1, false⟩, ⟨15613, 16125, 1024, 33, 6, 1, false⟩,
   ⟨16125, 16637, 1024, 33, 6, 1, false⟩, ⟨16637, 17149, 1024, 32, 5, 1, false⟩,
   ⟨17149, 17661, 1024, 32, 5, 1, false⟩, ⟨17661, 18173, 1024, 31, 5, 1, false⟩]
def pcp048_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨18173, 18685, 1024, 31, 5, 1, false⟩, ⟨18685, 19197, 1024, 30, 5, 1, false⟩,
   ⟨19197, 20221, 1024, 30, 7, 1, false⟩, ⟨20221, 21245, 1024, 29, 6, 1, false⟩,
   ⟨21245, 22269, 1024, 28, 6, 1, false⟩, ⟨22269, 23293, 1024, 27, 6, 0, false⟩,
   ⟨23293, 24317, 1024, 26, 6, 0, false⟩, ⟨24317, 25341, 1024, 25, 5, 0, false⟩,
   ⟨25341, 26365, 1024, 24, 5, 0, false⟩, ⟨26365, 27389, 1024, 23, 5, 0, false⟩,
   ⟨27389, 28413, 1024, 22, 4, 0, false⟩, ⟨28413, 30461, 1024, 21, 7, 1, false⟩,
   ⟨30461, 32509, 1024, 19, 6, 0, false⟩, ⟨32509, 34557, 1024, 17, 6, 0, false⟩,
   ⟨34557, 36605, 1024, 15, 5, 0, false⟩, ⟨36605, 38653, 1024, 13, 5, 0, false⟩,
   ⟨38653, 40701, 1024, 11, 5, 0, false⟩, ⟨40701, 42749, 1024, 9, 4, 0, false⟩,
   ⟨42749, 44797, 1024, 7, 4, 0, false⟩, ⟨44797, 46845, 1024, 5, 4, 0, false⟩,
   ⟨46845, 49152, 1024, 3, 3, 0, false⟩]
def pcp048_od5_s1_boxes : List OddFastBox :=
  pcp048_od5_s1_boxes_c0 ++ pcp048_od5_s1_boxes_c1
private theorem pcp048_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 5 48 1 49152 1024
      18173 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 5 48 1 49152 1024
      7791 1024 (pcp048_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_59 <|
  hr
private theorem pcp048_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 5 48 1 49152 1024
      18173 1024 pcp048_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od5_s1_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp048_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 5 48 1 49152 1024
      7791 1024 pcp048_od5_s1_boxes = true :=
  pcp048_od5_s1_ok_s0 <|
  pcp048_od5_s1_ok_last

theorem pcp048_od5_s1 :
    OnRect 2585 2592 6650 6700 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp048_alpha 48 1 5
        7791 1024 49152 1024) :=
  pcp048_oddSeg 5 7791 1024 (by decide) 49152 1024 (by decide)
    pcp048_od5_s1_boxes rfl pcp048_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
