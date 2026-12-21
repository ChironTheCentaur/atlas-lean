/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP056Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[61/50,123/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp056_od2_s0_0 :
    pcp056_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od2_s0_1 :
    pcp056_odBoxOk 2
      ⟨49, 50, 16, 45, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od2_s0_2 :
    pcp056_odBoxOk 2
      ⟨100, 101, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od2_s0_3 :
    pcp056_odBoxOk 2
      ⟨202, 203, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od2_s0_4 :
    pcp056_odBoxOk 2
      ⟨812, 813, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp056_od2_s0_5 :
    pcp056_odBoxOk 2
      ⟨1626, 1627, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp056_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 12, 1, true⟩, ⟨49, 50, 16, 45, 17, 1, true⟩, ⟨100, 101, 32, 45, 13, 1, true⟩,
   ⟨202, 203, 64, 45, 16, 1, true⟩, ⟨812, 813, 256, 51, 14, 4, true⟩,
   ⟨1626, 1627, 512, 51, 15, 4, true⟩]
theorem pcp056_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 2 48 1 1627 512 48 16 pcp056_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp056_od2_s0 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 2
        48 16 1627 512) :=
  pcp056_oddSeg 2 48 16 (by decide) 1627 512 (by decide)
    pcp056_od2_s0_boxes rfl pcp056_od2_s0_ok

theorem pcp056_od2_s1_0 :
    pcp056_odBoxOk 2
      ⟨2563, 2565, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_1 :
    pcp056_odBoxOk 2
      ⟨2565, 2569, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_2 :
    pcp056_odBoxOk 2
      ⟨2569, 2577, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_3 :
    pcp056_odBoxOk 2
      ⟨2577, 2593, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_4 :
    pcp056_odBoxOk 2
      ⟨2593, 2609, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_5 :
    pcp056_odBoxOk 2
      ⟨2609, 2625, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_6 :
    pcp056_odBoxOk 2
      ⟨2625, 2657, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_7 :
    pcp056_odBoxOk 2
      ⟨2657, 2689, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_8 :
    pcp056_odBoxOk 2
      ⟨2689, 2721, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_9 :
    pcp056_odBoxOk 2
      ⟨2721, 2753, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_10 :
    pcp056_odBoxOk 2
      ⟨2753, 2785, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_11 :
    pcp056_odBoxOk 2
      ⟨2785, 2817, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_12 :
    pcp056_odBoxOk 2
      ⟨2817, 2881, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_13 :
    pcp056_odBoxOk 2
      ⟨2881, 2945, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_14 :
    pcp056_odBoxOk 2
      ⟨2945, 3009, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_15 :
    pcp056_odBoxOk 2
      ⟨3009, 3073, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_16 :
    pcp056_odBoxOk 2
      ⟨3073, 3137, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_17 :
    pcp056_odBoxOk 2
      ⟨3137, 3201, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_18 :
    pcp056_odBoxOk 2
      ⟨3201, 3265, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_19 :
    pcp056_odBoxOk 2
      ⟨3265, 3393, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_20 :
    pcp056_odBoxOk 2
      ⟨3393, 3521, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_21 :
    pcp056_odBoxOk 2
      ⟨3521, 3649, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_22 :
    pcp056_odBoxOk 2
      ⟨3649, 3777, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_23 :
    pcp056_odBoxOk 2
      ⟨3777, 3905, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_24 :
    pcp056_odBoxOk 2
      ⟨3905, 4033, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_25 :
    pcp056_odBoxOk 2
      ⟨4033, 4161, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_26 :
    pcp056_odBoxOk 2
      ⟨4161, 4289, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_27 :
    pcp056_odBoxOk 2
      ⟨4289, 4417, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_28 :
    pcp056_odBoxOk 2
      ⟨4417, 4673, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_29 :
    pcp056_odBoxOk 2
      ⟨4673, 4929, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_30 :
    pcp056_odBoxOk 2
      ⟨4929, 5185, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_31 :
    pcp056_odBoxOk 2
      ⟨5185, 5441, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_32 :
    pcp056_odBoxOk 2
      ⟨5441, 5697, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_33 :
    pcp056_odBoxOk 2
      ⟨5697, 5953, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_34 :
    pcp056_odBoxOk 2
      ⟨5953, 6209, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_35 :
    pcp056_odBoxOk 2
      ⟨6209, 6465, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_36 :
    pcp056_odBoxOk 2
      ⟨6465, 6977, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_37 :
    pcp056_odBoxOk 2
      ⟨6977, 7489, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_38 :
    pcp056_odBoxOk 2
      ⟨7489, 8001, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_39 :
    pcp056_odBoxOk 2
      ⟨8001, 8513, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_40 :
    pcp056_odBoxOk 2
      ⟨8513, 9025, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_41 :
    pcp056_odBoxOk 2
      ⟨9025, 9537, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_42 :
    pcp056_odBoxOk 2
      ⟨9537, 10049, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_43 :
    pcp056_odBoxOk 2
      ⟨10049, 10561, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_44 :
    pcp056_odBoxOk 2
      ⟨10561, 11585, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_45 :
    pcp056_odBoxOk 2
      ⟨11585, 12609, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_46 :
    pcp056_odBoxOk 2
      ⟨12609, 13633, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_47 :
    pcp056_odBoxOk 2
      ⟨13633, 14657, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_48 :
    pcp056_odBoxOk 2
      ⟨14657, 15681, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_49 :
    pcp056_odBoxOk 2
      ⟨15681, 16705, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_50 :
    pcp056_odBoxOk 2
      ⟨16705, 17729, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_51 :
    pcp056_odBoxOk 2
      ⟨17729, 19777, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_52 :
    pcp056_odBoxOk 2
      ⟨19777, 21825, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_53 :
    pcp056_odBoxOk 2
      ⟨21825, 23873, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od2_s1_54 :
    pcp056_odBoxOk 2
      ⟨23873, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp056_od2_s1_boxes : List OddFastBox :=
  [⟨2563, 2565, 512, 49, 14, 1, false⟩, ⟨2565, 2569, 512, 43, 13, 1, false⟩,
   ⟨2569, 2577, 512, 43, 13, 1, false⟩, ⟨2577, 2593, 512, 43, 13, 1, false⟩,
   ⟨2593, 2609, 512, 43, 11, 1, false⟩, ⟨2609, 2625, 512, 43, 11, 1, false⟩,
   ⟨2625, 2657, 512, 43, 12, 1, false⟩, ⟨2657, 2689, 512, 43, 11, 1, false⟩,
   ⟨2689, 2721, 512, 43, 10, 1, false⟩, ⟨2721, 2753, 512, 43, 10, 1, false⟩,
   ⟨2753, 2785, 512, 43, 9, 1, false⟩, ⟨2785, 2817, 512, 43, 9, 1, false⟩,
   ⟨2817, 2881, 512, 43, 11, 1, false⟩, ⟨2881, 2945, 512, 43, 9, 1, false⟩,
   ⟨2945, 3009, 512, 43, 9, 1, false⟩, ⟨3009, 3073, 512, 43, 9, 1, false⟩,
   ⟨3073, 3137, 512, 42, 8, 1, false⟩, ⟨3137, 3201, 512, 42, 8, 1, false⟩,
   ⟨3201, 3265, 512, 42, 7, 1, false⟩, ⟨3265, 3393, 512, 42, 10, 1, false⟩,
   ⟨3393, 3521, 512, 42, 8, 1, false⟩, ⟨3521, 3649, 512, 42, 8, 1, false⟩,
   ⟨3649, 3777, 512, 41, 7, 1, false⟩, ⟨3777, 3905, 512, 41, 7, 1, false⟩,
   ⟨3905, 4033, 512, 41, 7, 1, false⟩, ⟨4033, 4161, 512, 41, 6, 1, false⟩,
   ⟨4161, 4289, 512, 40, 6, 1, false⟩, ⟨4289, 4417, 512, 40, 6, 1, false⟩,
   ⟨4417, 4673, 512, 40, 8, 1, false⟩, ⟨4673, 4929, 512, 39, 7, 1, false⟩,
   ⟨4929, 5185, 512, 39, 7, 1, false⟩, ⟨5185, 5441, 512, 38, 6, 1, false⟩,
   ⟨5441, 5697, 512, 38, 6, 1, false⟩, ⟨5697, 5953, 512, 37, 5, 1, false⟩,
   ⟨5953, 6209, 512, 37, 5, 1, false⟩, ⟨6209, 6465, 512, 36, 5, 1, false⟩,
   ⟨6465, 6977, 512, 36, 8, 1, false⟩, ⟨6977, 7489, 512, 35, 6, 1, false⟩,
   ⟨7489, 8001, 512, 34, 6, 1, false⟩, ⟨8001, 8513, 512, 33, 5, 1, false⟩,
   ⟨8513, 9025, 512, 32, 7, 0, false⟩, ⟨9025, 9537, 512, 31, 6, 0, false⟩,
   ⟨9537, 10049, 512, 30, 5, 0, false⟩, ⟨10049, 10561, 512, 29, 5, 0, false⟩,
   ⟨10561, 11585, 512, 28, 6, 1, false⟩, ⟨11585, 12609, 512, 26, 6, 0, false⟩,
   ⟨12609, 13633, 512, 24, 6, 0, false⟩, ⟨13633, 14657, 512, 22, 5, 0, false⟩,
   ⟨14657, 15681, 512, 20, 5, 0, false⟩, ⟨15681, 16705, 512, 18, 5, 0, false⟩,
   ⟨16705, 17729, 512, 16, 4, 0, false⟩, ⟨17729, 19777, 512, 14, 7, 0, false⟩,
   ⟨19777, 21825, 512, 10, 6, 0, false⟩, ⟨21825, 23873, 512, 6, 5, 0, false⟩,
   ⟨23873, 24576, 512, 2, 2, 0, false⟩]
theorem pcp056_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 2 48 1 24576 512 2563 512 pcp056_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od2_s1_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp056_od2_s1 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 2
        2563 512 24576 512) :=
  pcp056_oddSeg 2 2563 512 (by decide) 24576 512 (by decide)
    pcp056_od2_s1_boxes rfl pcp056_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
