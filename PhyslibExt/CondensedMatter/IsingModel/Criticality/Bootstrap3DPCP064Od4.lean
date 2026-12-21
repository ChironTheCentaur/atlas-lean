/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP064Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[63/50,127/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp064_od4_s0_0 :
    pcp064_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_1 :
    pcp064_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_2 :
    pcp064_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_3 :
    pcp064_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_4 :
    pcp064_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_5 :
    pcp064_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_6 :
    pcp064_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_7 :
    pcp064_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_8 :
    pcp064_odBoxOk 4
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_9 :
    pcp064_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_10 :
    pcp064_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_11 :
    pcp064_odBoxOk 4
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_12 :
    pcp064_odBoxOk 4
      ⟨180, 181, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_13 :
    pcp064_odBoxOk 4
      ⟨362, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_14 :
    pcp064_odBoxOk 4
      ⟨726, 727, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_15 :
    pcp064_odBoxOk 4
      ⟨1454, 1455, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_16 :
    pcp064_odBoxOk 4
      ⟨2910, 2911, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s0_17 :
    pcp064_odBoxOk 4
      ⟨5822, 5823, 1024, 49, 16, 2, false⟩ = true := by
  decide +kernel
def pcp064_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 11, 1, false⟩,
   ⟨177, 178, 32, 43, 11, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 14, 1, false⟩,
   ⟨362, 363, 64, 43, 13, 1, false⟩, ⟨726, 727, 128, 43, 13, 1, false⟩,
   ⟨1454, 1455, 256, 49, 14, 1, false⟩, ⟨2910, 2911, 512, 49, 15, 1, false⟩,
   ⟨5822, 5823, 1024, 49, 16, 2, false⟩]
theorem pcp064_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 4 48 1 5823 1024 80 16 pcp064_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp064_od4_s0 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 4
        80 16 5823 1024) :=
  pcp064_oddSeg 4 80 16 (by decide) 5823 1024 (by decide)
    pcp064_od4_s0_boxes rfl pcp064_od4_s0_ok

theorem pcp064_od4_s1_0 :
    pcp064_odBoxOk 4
      ⟨6239, 6241, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_1 :
    pcp064_odBoxOk 4
      ⟨6241, 6245, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_2 :
    pcp064_odBoxOk 4
      ⟨6245, 6253, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_3 :
    pcp064_odBoxOk 4
      ⟨6253, 6269, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_4 :
    pcp064_odBoxOk 4
      ⟨6269, 6301, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_5 :
    pcp064_odBoxOk 4
      ⟨6301, 6333, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_6 :
    pcp064_odBoxOk 4
      ⟨6333, 6397, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_7 :
    pcp064_odBoxOk 4
      ⟨6397, 6461, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_8 :
    pcp064_odBoxOk 4
      ⟨6461, 6525, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_9 :
    pcp064_odBoxOk 4
      ⟨6525, 6589, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_10 :
    pcp064_odBoxOk 4
      ⟨6589, 6653, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_11 :
    pcp064_odBoxOk 4
      ⟨6653, 6781, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_12 :
    pcp064_odBoxOk 4
      ⟨6781, 6909, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_13 :
    pcp064_odBoxOk 4
      ⟨6909, 7037, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_14 :
    pcp064_odBoxOk 4
      ⟨7037, 7165, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_15 :
    pcp064_odBoxOk 4
      ⟨7165, 7293, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_16 :
    pcp064_odBoxOk 4
      ⟨7293, 7421, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_17 :
    pcp064_odBoxOk 4
      ⟨7421, 7549, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_18 :
    pcp064_odBoxOk 4
      ⟨7549, 7805, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_19 :
    pcp064_odBoxOk 4
      ⟨7805, 8061, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_20 :
    pcp064_odBoxOk 4
      ⟨8061, 8317, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_21 :
    pcp064_odBoxOk 4
      ⟨8317, 8573, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_22 :
    pcp064_odBoxOk 4
      ⟨8573, 8829, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_23 :
    pcp064_odBoxOk 4
      ⟨8829, 9085, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_24 :
    pcp064_odBoxOk 4
      ⟨9085, 9341, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_25 :
    pcp064_odBoxOk 4
      ⟨9341, 9597, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_26 :
    pcp064_odBoxOk 4
      ⟨9597, 9853, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_27 :
    pcp064_odBoxOk 4
      ⟨9853, 10365, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_28 :
    pcp064_odBoxOk 4
      ⟨10365, 10877, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_29 :
    pcp064_odBoxOk 4
      ⟨10877, 11389, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_30 :
    pcp064_odBoxOk 4
      ⟨11389, 11901, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_31 :
    pcp064_odBoxOk 4
      ⟨11901, 12413, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_32 :
    pcp064_odBoxOk 4
      ⟨12413, 12925, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_33 :
    pcp064_odBoxOk 4
      ⟨12925, 13437, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_34 :
    pcp064_odBoxOk 4
      ⟨13437, 13949, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_35 :
    pcp064_odBoxOk 4
      ⟨13949, 14973, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_36 :
    pcp064_odBoxOk 4
      ⟨14973, 15997, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_37 :
    pcp064_odBoxOk 4
      ⟨15997, 17021, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_38 :
    pcp064_odBoxOk 4
      ⟨17021, 18045, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_39 :
    pcp064_odBoxOk 4
      ⟨18045, 19069, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_40 :
    pcp064_odBoxOk 4
      ⟨19069, 20093, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_41 :
    pcp064_odBoxOk 4
      ⟨20093, 21117, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_42 :
    pcp064_odBoxOk 4
      ⟨21117, 23165, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_43 :
    pcp064_odBoxOk 4
      ⟨23165, 25213, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_44 :
    pcp064_odBoxOk 4
      ⟨25213, 27261, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_45 :
    pcp064_odBoxOk 4
      ⟨27261, 29309, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_46 :
    pcp064_odBoxOk 4
      ⟨29309, 31357, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_47 :
    pcp064_odBoxOk 4
      ⟨31357, 33405, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_48 :
    pcp064_odBoxOk 4
      ⟨33405, 35453, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_49 :
    pcp064_odBoxOk 4
      ⟨35453, 39549, 1024, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_50 :
    pcp064_odBoxOk 4
      ⟨39549, 43645, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_51 :
    pcp064_odBoxOk 4
      ⟨43645, 47741, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od4_s1_52 :
    pcp064_odBoxOk 4
      ⟨47741, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp064_od4_s1_boxes : List OddFastBox :=
  [⟨6239, 6241, 1024, 48, 13, 1, false⟩, ⟨6241, 6245, 1024, 48, 13, 1, false⟩,
   ⟨6245, 6253, 1024, 42, 12, 1, false⟩, ⟨6253, 6269, 1024, 42, 12, 1, false⟩,
   ⟨6269, 6301, 1024, 42, 12, 1, false⟩, ⟨6301, 6333, 1024, 42, 11, 1, false⟩,
   ⟨6333, 6397, 1024, 42, 12, 1, false⟩, ⟨6397, 6461, 1024, 42, 11, 1, false⟩,
   ⟨6461, 6525, 1024, 42, 10, 1, false⟩, ⟨6525, 6589, 1024, 42, 9, 1, false⟩,
   ⟨6589, 6653, 1024, 42, 9, 1, false⟩, ⟨6653, 6781, 1024, 42, 11, 1, false⟩,
   ⟨6781, 6909, 1024, 42, 9, 1, false⟩, ⟨6909, 7037, 1024, 42, 9, 1, false⟩,
   ⟨7037, 7165, 1024, 42, 8, 1, false⟩, ⟨7165, 7293, 1024, 42, 8, 1, false⟩,
   ⟨7293, 7421, 1024, 41, 7, 1, false⟩, ⟨7421, 7549, 1024, 41, 7, 1, false⟩,
   ⟨7549, 7805, 1024, 41, 10, 1, false⟩, ⟨7805, 8061, 1024, 41, 8, 1, false⟩,
   ⟨8061, 8317, 1024, 41, 8, 1, false⟩, ⟨8317, 8573, 1024, 40, 7, 1, false⟩,
   ⟨8573, 8829, 1024, 40, 7, 1, false⟩, ⟨8829, 9085, 1024, 40, 7, 1, false⟩,
   ⟨9085, 9341, 1024, 40, 6, 1, false⟩, ⟨9341, 9597, 1024, 39, 6, 1, false⟩,
   ⟨9597, 9853, 1024, 39, 6, 1, false⟩, ⟨9853, 10365, 1024, 39, 8, 1, false⟩,
   ⟨10365, 10877, 1024, 38, 7, 1, false⟩, ⟨10877, 11389, 1024, 38, 7, 1, false⟩,
   ⟨11389, 11901, 1024, 37, 6, 1, false⟩, ⟨11901, 12413, 1024, 37, 6, 1, false⟩,
   ⟨12413, 12925, 1024, 36, 5, 1, false⟩, ⟨12925, 13437, 1024, 36, 5, 1, false⟩,
   ⟨13437, 13949, 1024, 35, 5, 1, false⟩, ⟨13949, 14973, 1024, 35, 7, 1, false⟩,
   ⟨14973, 15997, 1024, 34, 6, 1, false⟩, ⟨15997, 17021, 1024, 33, 6, 1, false⟩,
   ⟨17021, 18045, 1024, 32, 5, 1, false⟩, ⟨18045, 19069, 1024, 31, 7, 0, false⟩,
   ⟨19069, 20093, 1024, 30, 6, 0, false⟩, ⟨20093, 21117, 1024, 29, 5, 0, false⟩,
   ⟨21117, 23165, 1024, 28, 7, 1, false⟩, ⟨23165, 25213, 1024, 26, 6, 0, false⟩,
   ⟨25213, 27261, 1024, 24, 6, 0, false⟩, ⟨27261, 29309, 1024, 22, 5, 0, false⟩,
   ⟨29309, 31357, 1024, 20, 5, 0, false⟩, ⟨31357, 33405, 1024, 18, 5, 0, false⟩,
   ⟨33405, 35453, 1024, 16, 4, 0, false⟩, ⟨35453, 39549, 1024, 14, 7, 0, false⟩,
   ⟨39549, 43645, 1024, 10, 6, 0, false⟩, ⟨43645, 47741, 1024, 6, 5, 0, false⟩,
   ⟨47741, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp064_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 4 48 1 49152 1024 6239 1024 pcp064_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od4_s1_52 <|
  checkOddSegFast_nil (by decide)

theorem pcp064_od4_s1 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 4
        6239 1024 49152 1024) :=
  pcp064_oddSeg 4 6239 1024 (by decide) 49152 1024 (by decide)
    pcp064_od4_s1_boxes rfl pcp064_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
