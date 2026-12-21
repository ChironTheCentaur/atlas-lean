/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP064Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[63/50,127/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp064_od2_s0_0 :
    pcp064_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od2_s0_1 :
    pcp064_odBoxOk 2
      ⟨49, 50, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od2_s0_2 :
    pcp064_odBoxOk 2
      ⟨100, 101, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od2_s0_3 :
    pcp064_odBoxOk 2
      ⟨202, 203, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od2_s0_4 :
    pcp064_odBoxOk 2
      ⟨812, 813, 256, 51, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp064_od2_s0_5 :
    pcp064_odBoxOk 2
      ⟨1626, 1627, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp064_od2_s0_6 :
    pcp064_odBoxOk 2
      ⟨3254, 3255, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp064_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 12, 1, true⟩, ⟨49, 50, 16, 45, 16, 1, true⟩, ⟨100, 101, 32, 45, 13, 1, true⟩,
   ⟨202, 203, 64, 45, 15, 1, true⟩, ⟨812, 813, 256, 51, 13, 4, true⟩,
   ⟨1626, 1627, 512, 51, 14, 4, true⟩, ⟨3254, 3255, 1024, 51, 17, 4, true⟩]
theorem pcp064_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 2 48 1 3255 1024 48 16 pcp064_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp064_od2_s0 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 2
        48 16 3255 1024) :=
  pcp064_oddSeg 2 48 16 (by decide) 3255 1024 (by decide)
    pcp064_od2_s0_boxes rfl pcp064_od2_s0_ok

theorem pcp064_od2_s1_0 :
    pcp064_odBoxOk 2
      ⟨5335, 5337, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_1 :
    pcp064_odBoxOk 2
      ⟨5337, 5341, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_2 :
    pcp064_odBoxOk 2
      ⟨5341, 5349, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_3 :
    pcp064_odBoxOk 2
      ⟨5349, 5365, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_4 :
    pcp064_odBoxOk 2
      ⟨5365, 5397, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_5 :
    pcp064_odBoxOk 2
      ⟨5397, 5429, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_6 :
    pcp064_odBoxOk 2
      ⟨5429, 5493, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_7 :
    pcp064_odBoxOk 2
      ⟨5493, 5557, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_8 :
    pcp064_odBoxOk 2
      ⟨5557, 5621, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_9 :
    pcp064_odBoxOk 2
      ⟨5621, 5685, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_10 :
    pcp064_odBoxOk 2
      ⟨5685, 5749, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_11 :
    pcp064_odBoxOk 2
      ⟨5749, 5877, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_12 :
    pcp064_odBoxOk 2
      ⟨5877, 6005, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_13 :
    pcp064_odBoxOk 2
      ⟨6005, 6133, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_14 :
    pcp064_odBoxOk 2
      ⟨6133, 6261, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_15 :
    pcp064_odBoxOk 2
      ⟨6261, 6389, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_16 :
    pcp064_odBoxOk 2
      ⟨6389, 6517, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_17 :
    pcp064_odBoxOk 2
      ⟨6517, 6645, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_18 :
    pcp064_odBoxOk 2
      ⟨6645, 6773, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_19 :
    pcp064_odBoxOk 2
      ⟨6773, 7029, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_20 :
    pcp064_odBoxOk 2
      ⟨7029, 7285, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_21 :
    pcp064_odBoxOk 2
      ⟨7285, 7541, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_22 :
    pcp064_odBoxOk 2
      ⟨7541, 7797, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_23 :
    pcp064_odBoxOk 2
      ⟨7797, 8053, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_24 :
    pcp064_odBoxOk 2
      ⟨8053, 8309, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_25 :
    pcp064_odBoxOk 2
      ⟨8309, 8565, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_26 :
    pcp064_odBoxOk 2
      ⟨8565, 8821, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_27 :
    pcp064_odBoxOk 2
      ⟨8821, 9077, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_28 :
    pcp064_odBoxOk 2
      ⟨9077, 9589, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_29 :
    pcp064_odBoxOk 2
      ⟨9589, 10101, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_30 :
    pcp064_odBoxOk 2
      ⟨10101, 10613, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_31 :
    pcp064_odBoxOk 2
      ⟨10613, 11125, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_32 :
    pcp064_odBoxOk 2
      ⟨11125, 11637, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_33 :
    pcp064_odBoxOk 2
      ⟨11637, 12149, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_34 :
    pcp064_odBoxOk 2
      ⟨12149, 12661, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_35 :
    pcp064_odBoxOk 2
      ⟨12661, 13173, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_36 :
    pcp064_odBoxOk 2
      ⟨13173, 14197, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_37 :
    pcp064_odBoxOk 2
      ⟨14197, 15221, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_38 :
    pcp064_odBoxOk 2
      ⟨15221, 16245, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_39 :
    pcp064_odBoxOk 2
      ⟨16245, 17269, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_40 :
    pcp064_odBoxOk 2
      ⟨17269, 18293, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_41 :
    pcp064_odBoxOk 2
      ⟨18293, 19317, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_42 :
    pcp064_odBoxOk 2
      ⟨19317, 20341, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_43 :
    pcp064_odBoxOk 2
      ⟨20341, 22389, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_44 :
    pcp064_odBoxOk 2
      ⟨22389, 24437, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_45 :
    pcp064_odBoxOk 2
      ⟨24437, 26485, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_46 :
    pcp064_odBoxOk 2
      ⟨26485, 28533, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_47 :
    pcp064_odBoxOk 2
      ⟨28533, 30581, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_48 :
    pcp064_odBoxOk 2
      ⟨30581, 32629, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_49 :
    pcp064_odBoxOk 2
      ⟨32629, 34677, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_50 :
    pcp064_odBoxOk 2
      ⟨34677, 36725, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_51 :
    pcp064_odBoxOk 2
      ⟨36725, 40821, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_52 :
    pcp064_odBoxOk 2
      ⟨40821, 44917, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_53 :
    pcp064_odBoxOk 2
      ⟨44917, 49013, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od2_s1_54 :
    pcp064_odBoxOk 2
      ⟨49013, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp064_od2_s1_boxes : List OddFastBox :=
  [⟨5335, 5337, 1024, 49, 15, 1, false⟩, ⟨5337, 5341, 1024, 49, 14, 1, false⟩,
   ⟨5341, 5349, 1024, 43, 13, 1, false⟩, ⟨5349, 5365, 1024, 43, 13, 1, false⟩,
   ⟨5365, 5397, 1024, 43, 12, 1, false⟩, ⟨5397, 5429, 1024, 43, 11, 1, false⟩,
   ⟨5429, 5493, 1024, 43, 12, 1, false⟩, ⟨5493, 5557, 1024, 43, 11, 1, false⟩,
   ⟨5557, 5621, 1024, 43, 10, 1, false⟩, ⟨5621, 5685, 1024, 43, 9, 1, false⟩,
   ⟨5685, 5749, 1024, 43, 9, 1, false⟩, ⟨5749, 5877, 1024, 43, 11, 1, false⟩,
   ⟨5877, 6005, 1024, 43, 10, 1, false⟩, ⟨6005, 6133, 1024, 43, 9, 1, false⟩,
   ⟨6133, 6261, 1024, 43, 9, 1, false⟩, ⟨6261, 6389, 1024, 42, 8, 1, false⟩,
   ⟨6389, 6517, 1024, 42, 8, 1, false⟩, ⟨6517, 6645, 1024, 42, 7, 1, false⟩,
   ⟨6645, 6773, 1024, 42, 7, 1, false⟩, ⟨6773, 7029, 1024, 42, 9, 1, false⟩,
   ⟨7029, 7285, 1024, 42, 8, 1, false⟩, ⟨7285, 7541, 1024, 41, 7, 1, false⟩,
   ⟨7541, 7797, 1024, 41, 7, 1, false⟩, ⟨7797, 8053, 1024, 41, 7, 1, false⟩,
   ⟨8053, 8309, 1024, 41, 7, 1, false⟩, ⟨8309, 8565, 1024, 40, 6, 1, false⟩,
   ⟨8565, 8821, 1024, 40, 6, 1, false⟩, ⟨8821, 9077, 1024, 40, 6, 1, false⟩,
   ⟨9077, 9589, 1024, 40, 8, 1, false⟩, ⟨9589, 10101, 1024, 39, 7, 1, false⟩,
   ⟨10101, 10613, 1024, 39, 6, 1, false⟩, ⟨10613, 11125, 1024, 38, 6, 1, false⟩,
   ⟨11125, 11637, 1024, 38, 6, 1, false⟩, ⟨11637, 12149, 1024, 37, 5, 1, false⟩,
   ⟨12149, 12661, 1024, 37, 5, 1, false⟩, ⟨12661, 13173, 1024, 36, 5, 1, false⟩,
   ⟨13173, 14197, 1024, 36, 8, 1, false⟩, ⟨14197, 15221, 1024, 35, 6, 1, false⟩,
   ⟨15221, 16245, 1024, 34, 6, 1, false⟩, ⟨16245, 17269, 1024, 33, 5, 1, false⟩,
   ⟨17269, 18293, 1024, 32, 7, 0, false⟩, ⟨18293, 19317, 1024, 31, 6, 0, false⟩,
   ⟨19317, 20341, 1024, 30, 5, 0, false⟩, ⟨20341, 22389, 1024, 29, 7, 1, false⟩,
   ⟨22389, 24437, 1024, 27, 7, 0, false⟩, ⟨24437, 26485, 1024, 25, 6, 0, false⟩,
   ⟨26485, 28533, 1024, 23, 5, 0, false⟩, ⟨28533, 30581, 1024, 21, 5, 0, false⟩,
   ⟨30581, 32629, 1024, 19, 5, 0, false⟩, ⟨32629, 34677, 1024, 17, 5, 0, false⟩,
   ⟨34677, 36725, 1024, 15, 4, 0, false⟩, ⟨36725, 40821, 1024, 13, 6, 0, false⟩,
   ⟨40821, 44917, 1024, 9, 6, 0, false⟩, ⟨44917, 49013, 1024, 5, 4, 0, false⟩,
   ⟨49013, 49152, 1024, 1, 1, 0, false⟩]
theorem pcp064_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 2 48 1 49152 1024 5335 1024 pcp064_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od2_s1_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp064_od2_s1 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 2
        5335 1024 49152 1024) :=
  pcp064_oddSeg 2 5335 1024 (by decide) 49152 1024 (by decide)
    pcp064_od2_s1_boxes rfl pcp064_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
