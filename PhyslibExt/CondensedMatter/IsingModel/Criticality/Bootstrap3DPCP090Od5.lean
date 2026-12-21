/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_od5_s0_0 :
    pcp090_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_1 :
    pcp090_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_2 :
    pcp090_odBoxOk 5
      ⟨98, 99, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_3 :
    pcp090_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_4 :
    pcp090_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_5 :
    pcp090_odBoxOk 5
      ⟨200, 201, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_6 :
    pcp090_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_7 :
    pcp090_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_8 :
    pcp090_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_9 :
    pcp090_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_10 :
    pcp090_odBoxOk 5
      ⟨812, 813, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_11 :
    pcp090_odBoxOk 5
      ⟨813, 814, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_12 :
    pcp090_odBoxOk 5
      ⟨1628, 1629, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od5_s0_13 :
    pcp090_odBoxOk 5
      ⟨3258, 3259, 512, 48, 19, 5, true⟩ = true := by
  decide +kernel
def pcp090_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 11, 1, true⟩, ⟨98, 99, 16, 42, 14, 1, true⟩,
   ⟨198, 199, 32, 42, 11, 1, true⟩, ⟨199, 200, 32, 42, 12, 1, true⟩,
   ⟨200, 201, 32, 42, 13, 1, true⟩, ⟨402, 403, 64, 42, 12, 1, true⟩,
   ⟨403, 404, 64, 42, 12, 1, true⟩, ⟨404, 405, 64, 42, 13, 1, true⟩,
   ⟨405, 406, 64, 42, 14, 1, true⟩, ⟨812, 813, 128, 42, 14, 1, true⟩,
   ⟨813, 814, 128, 42, 14, 4, true⟩, ⟨1628, 1629, 256, 48, 14, 4, true⟩,
   ⟨3258, 3259, 512, 48, 19, 5, true⟩]
theorem pcp090_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 5 48 1 3259 512 96 16 pcp090_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od5_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 5
        96 16 3259 512) :=
  pcp090_oddSeg 5 96 16 (by decide) 3259 512 (by decide)
    pcp090_od5_s0_boxes rfl pcp090_od5_s0_ok

theorem pcp090_od5_s1_0 :
    pcp090_odBoxOk 5
      ⟨3355, 3357, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_1 :
    pcp090_odBoxOk 5
      ⟨3357, 3361, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_2 :
    pcp090_odBoxOk 5
      ⟨3361, 3365, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_3 :
    pcp090_odBoxOk 5
      ⟨3365, 3369, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_4 :
    pcp090_odBoxOk 5
      ⟨3369, 3373, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_5 :
    pcp090_odBoxOk 5
      ⟨3373, 3377, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_6 :
    pcp090_odBoxOk 5
      ⟨3377, 3381, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_7 :
    pcp090_odBoxOk 5
      ⟨3381, 3385, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_8 :
    pcp090_odBoxOk 5
      ⟨3385, 3389, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_9 :
    pcp090_odBoxOk 5
      ⟨3389, 3393, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_10 :
    pcp090_odBoxOk 5
      ⟨3393, 3397, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_11 :
    pcp090_odBoxOk 5
      ⟨3397, 3405, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_12 :
    pcp090_odBoxOk 5
      ⟨3405, 3413, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_13 :
    pcp090_odBoxOk 5
      ⟨3413, 3421, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_14 :
    pcp090_odBoxOk 5
      ⟨3421, 3429, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_15 :
    pcp090_odBoxOk 5
      ⟨3429, 3437, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_16 :
    pcp090_odBoxOk 5
      ⟨3437, 3441, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_17 :
    pcp090_odBoxOk 5
      ⟨3441, 3445, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_18 :
    pcp090_odBoxOk 5
      ⟨3445, 3449, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_19 :
    pcp090_odBoxOk 5
      ⟨3449, 3453, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_20 :
    pcp090_odBoxOk 5
      ⟨3453, 3457, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_21 :
    pcp090_odBoxOk 5
      ⟨3457, 3461, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_22 :
    pcp090_odBoxOk 5
      ⟨3461, 3465, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_23 :
    pcp090_odBoxOk 5
      ⟨3465, 3469, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_24 :
    pcp090_odBoxOk 5
      ⟨3469, 3473, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_25 :
    pcp090_odBoxOk 5
      ⟨3473, 3477, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_26 :
    pcp090_odBoxOk 5
      ⟨3477, 3481, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_27 :
    pcp090_odBoxOk 5
      ⟨3481, 3483, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_28 :
    pcp090_odBoxOk 5
      ⟨3483, 3485, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_29 :
    pcp090_odBoxOk 5
      ⟨3485, 3487, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s1_30 :
    pcp090_odBoxOk 5
      ⟨3487, 3488, 512, 48, 17, 2, false⟩ = true := by
  decide +kernel
def pcp090_od5_s1_boxes : List OddFastBox :=
  [⟨3355, 3357, 512, 48, 14, 1, false⟩, ⟨3357, 3361, 512, 42, 15, 1, false⟩,
   ⟨3361, 3365, 512, 42, 14, 1, false⟩, ⟨3365, 3369, 512, 42, 14, 1, false⟩,
   ⟨3369, 3373, 512, 42, 14, 1, false⟩, ⟨3373, 3377, 512, 42, 13, 1, false⟩,
   ⟨3377, 3381, 512, 42, 13, 1, false⟩, ⟨3381, 3385, 512, 42, 13, 1, false⟩,
   ⟨3385, 3389, 512, 42, 13, 1, false⟩, ⟨3389, 3393, 512, 42, 13, 1, false⟩,
   ⟨3393, 3397, 512, 42, 13, 1, false⟩, ⟨3397, 3405, 512, 42, 16, 1, false⟩,
   ⟨3405, 3413, 512, 42, 15, 1, false⟩, ⟨3413, 3421, 512, 42, 14, 1, false⟩,
   ⟨3421, 3429, 512, 42, 15, 1, false⟩, ⟨3429, 3437, 512, 42, 15, 1, false⟩,
   ⟨3437, 3441, 512, 42, 13, 1, false⟩, ⟨3441, 3445, 512, 42, 13, 1, false⟩,
   ⟨3445, 3449, 512, 42, 13, 1, false⟩, ⟨3449, 3453, 512, 42, 13, 1, false⟩,
   ⟨3453, 3457, 512, 42, 13, 1, false⟩, ⟨3457, 3461, 512, 42, 13, 1, false⟩,
   ⟨3461, 3465, 512, 42, 13, 1, false⟩, ⟨3465, 3469, 512, 42, 14, 1, false⟩,
   ⟨3469, 3473, 512, 42, 14, 1, false⟩, ⟨3473, 3477, 512, 42, 14, 1, false⟩,
   ⟨3477, 3481, 512, 42, 15, 1, false⟩, ⟨3481, 3483, 512, 48, 14, 1, false⟩,
   ⟨3483, 3485, 512, 48, 15, 1, false⟩, ⟨3485, 3487, 512, 48, 17, 1, false⟩,
   ⟨3487, 3488, 512, 48, 17, 2, false⟩]
theorem pcp090_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 5 48 1 3488 512 3355 512 pcp090_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s1_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od5_s1 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 5
        3355 512 3488 512) :=
  pcp090_oddSeg 5 3355 512 (by decide) 3488 512 (by decide)
    pcp090_od5_s1_boxes rfl pcp090_od5_s1_ok

theorem pcp090_od5_s2_0 :
    pcp090_odBoxOk 5
      ⟨1804, 1805, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_1 :
    pcp090_odBoxOk 5
      ⟨1805, 1807, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_2 :
    pcp090_odBoxOk 5
      ⟨1807, 1809, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_3 :
    pcp090_odBoxOk 5
      ⟨1809, 1813, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_4 :
    pcp090_odBoxOk 5
      ⟨1813, 1817, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_5 :
    pcp090_odBoxOk 5
      ⟨1817, 1821, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_6 :
    pcp090_odBoxOk 5
      ⟨1821, 1825, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_7 :
    pcp090_odBoxOk 5
      ⟨1825, 1829, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_8 :
    pcp090_odBoxOk 5
      ⟨1829, 1833, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_9 :
    pcp090_odBoxOk 5
      ⟨1833, 1841, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_10 :
    pcp090_odBoxOk 5
      ⟨1841, 1849, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_11 :
    pcp090_odBoxOk 5
      ⟨1849, 1857, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_12 :
    pcp090_odBoxOk 5
      ⟨1857, 1865, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_13 :
    pcp090_odBoxOk 5
      ⟨1865, 1873, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_14 :
    pcp090_odBoxOk 5
      ⟨1873, 1881, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_15 :
    pcp090_odBoxOk 5
      ⟨1881, 1889, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_16 :
    pcp090_odBoxOk 5
      ⟨1889, 1897, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_17 :
    pcp090_odBoxOk 5
      ⟨1897, 1913, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_18 :
    pcp090_odBoxOk 5
      ⟨1913, 1929, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_19 :
    pcp090_odBoxOk 5
      ⟨1929, 1945, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_20 :
    pcp090_odBoxOk 5
      ⟨1945, 1961, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_21 :
    pcp090_odBoxOk 5
      ⟨1961, 1977, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_22 :
    pcp090_odBoxOk 5
      ⟨1977, 1993, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_23 :
    pcp090_odBoxOk 5
      ⟨1993, 2009, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_24 :
    pcp090_odBoxOk 5
      ⟨2009, 2025, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_25 :
    pcp090_odBoxOk 5
      ⟨2025, 2041, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_26 :
    pcp090_odBoxOk 5
      ⟨2041, 2073, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_27 :
    pcp090_odBoxOk 5
      ⟨2073, 2105, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_28 :
    pcp090_odBoxOk 5
      ⟨2105, 2137, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_29 :
    pcp090_odBoxOk 5
      ⟨2137, 2169, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_30 :
    pcp090_odBoxOk 5
      ⟨2169, 2201, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_31 :
    pcp090_odBoxOk 5
      ⟨2201, 2233, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_32 :
    pcp090_odBoxOk 5
      ⟨2233, 2265, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_33 :
    pcp090_odBoxOk 5
      ⟨2265, 2297, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_34 :
    pcp090_odBoxOk 5
      ⟨2297, 2329, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_35 :
    pcp090_odBoxOk 5
      ⟨2329, 2361, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_36 :
    pcp090_odBoxOk 5
      ⟨2361, 2393, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_37 :
    pcp090_odBoxOk 5
      ⟨2393, 2425, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_38 :
    pcp090_odBoxOk 5
      ⟨2425, 2489, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_39 :
    pcp090_odBoxOk 5
      ⟨2489, 2553, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_40 :
    pcp090_odBoxOk 5
      ⟨2553, 2617, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_41 :
    pcp090_odBoxOk 5
      ⟨2617, 2681, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_42 :
    pcp090_odBoxOk 5
      ⟨2681, 2745, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_43 :
    pcp090_odBoxOk 5
      ⟨2745, 2809, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_44 :
    pcp090_odBoxOk 5
      ⟨2809, 2873, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_45 :
    pcp090_odBoxOk 5
      ⟨2873, 2937, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_46 :
    pcp090_odBoxOk 5
      ⟨2937, 3001, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_47 :
    pcp090_odBoxOk 5
      ⟨3001, 3065, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_48 :
    pcp090_odBoxOk 5
      ⟨3065, 3129, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_49 :
    pcp090_odBoxOk 5
      ⟨3129, 3193, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_50 :
    pcp090_odBoxOk 5
      ⟨3193, 3257, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_51 :
    pcp090_odBoxOk 5
      ⟨3257, 3321, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_52 :
    pcp090_odBoxOk 5
      ⟨3321, 3385, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_53 :
    pcp090_odBoxOk 5
      ⟨3385, 3449, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_54 :
    pcp090_odBoxOk 5
      ⟨3449, 3513, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_55 :
    pcp090_odBoxOk 5
      ⟨3513, 3577, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_56 :
    pcp090_odBoxOk 5
      ⟨3577, 3641, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_57 :
    pcp090_odBoxOk 5
      ⟨3641, 3769, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_58 :
    pcp090_odBoxOk 5
      ⟨3769, 3897, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_59 :
    pcp090_odBoxOk 5
      ⟨3897, 4025, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_60 :
    pcp090_odBoxOk 5
      ⟨4025, 4153, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_61 :
    pcp090_odBoxOk 5
      ⟨4153, 4281, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_62 :
    pcp090_odBoxOk 5
      ⟨4281, 4409, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_63 :
    pcp090_odBoxOk 5
      ⟨4409, 4537, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_64 :
    pcp090_odBoxOk 5
      ⟨4537, 4665, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_65 :
    pcp090_odBoxOk 5
      ⟨4665, 4793, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_66 :
    pcp090_odBoxOk 5
      ⟨4793, 4921, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_67 :
    pcp090_odBoxOk 5
      ⟨4921, 5049, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_68 :
    pcp090_odBoxOk 5
      ⟨5049, 5177, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_69 :
    pcp090_odBoxOk 5
      ⟨5177, 5305, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_70 :
    pcp090_odBoxOk 5
      ⟨5305, 5433, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_71 :
    pcp090_odBoxOk 5
      ⟨5433, 5561, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_72 :
    pcp090_odBoxOk 5
      ⟨5561, 5689, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_73 :
    pcp090_odBoxOk 5
      ⟨5689, 5817, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_74 :
    pcp090_odBoxOk 5
      ⟨5817, 6073, 256, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_75 :
    pcp090_odBoxOk 5
      ⟨6073, 6329, 256, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_76 :
    pcp090_odBoxOk 5
      ⟨6329, 6585, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_77 :
    pcp090_odBoxOk 5
      ⟨6585, 6841, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_78 :
    pcp090_odBoxOk 5
      ⟨6841, 7097, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_79 :
    pcp090_odBoxOk 5
      ⟨7097, 7353, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_80 :
    pcp090_odBoxOk 5
      ⟨7353, 7609, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_81 :
    pcp090_odBoxOk 5
      ⟨7609, 7865, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_82 :
    pcp090_odBoxOk 5
      ⟨7865, 8121, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_83 :
    pcp090_odBoxOk 5
      ⟨8121, 8377, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_84 :
    pcp090_odBoxOk 5
      ⟨8377, 8633, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_85 :
    pcp090_odBoxOk 5
      ⟨8633, 8889, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_86 :
    pcp090_odBoxOk 5
      ⟨8889, 9145, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_87 :
    pcp090_odBoxOk 5
      ⟨9145, 9657, 256, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_88 :
    pcp090_odBoxOk 5
      ⟨9657, 10169, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_89 :
    pcp090_odBoxOk 5
      ⟨10169, 10681, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_90 :
    pcp090_odBoxOk 5
      ⟨10681, 11193, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_91 :
    pcp090_odBoxOk 5
      ⟨11193, 11705, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od5_s2_92 :
    pcp090_odBoxOk 5
      ⟨11705, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp090_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨1804, 1805, 256, 47, 14, 1, false⟩, ⟨1805, 1807, 256, 41, 14, 1, false⟩,
   ⟨1807, 1809, 256, 41, 13, 1, false⟩, ⟨1809, 1813, 256, 41, 14, 1, false⟩,
   ⟨1813, 1817, 256, 41, 13, 1, false⟩, ⟨1817, 1821, 256, 41, 12, 1, false⟩,
   ⟨1821, 1825, 256, 41, 12, 1, false⟩, ⟨1825, 1829, 256, 41, 11, 1, false⟩,
   ⟨1829, 1833, 256, 41, 11, 1, false⟩, ⟨1833, 1841, 256, 41, 13, 1, false⟩,
   ⟨1841, 1849, 256, 41, 12, 1, false⟩, ⟨1849, 1857, 256, 41, 11, 1, false⟩,
   ⟨1857, 1865, 256, 41, 10, 1, false⟩, ⟨1865, 1873, 256, 41, 10, 1, false⟩,
   ⟨1873, 1881, 256, 41, 10, 1, false⟩, ⟨1881, 1889, 256, 41, 10, 1, false⟩,
   ⟨1889, 1897, 256, 41, 9, 1, false⟩, ⟨1897, 1913, 256, 41, 12, 1, false⟩,
   ⟨1913, 1929, 256, 41, 10, 1, false⟩, ⟨1929, 1945, 256, 41, 9, 1, false⟩,
   ⟨1945, 1961, 256, 41, 9, 1, false⟩, ⟨1961, 1977, 256, 41, 9, 1, false⟩,
   ⟨1977, 1993, 256, 41, 8, 1, false⟩, ⟨1993, 2009, 256, 41, 8, 1, false⟩,
   ⟨2009, 2025, 256, 41, 8, 1, false⟩, ⟨2025, 2041, 256, 41, 8, 1, false⟩,
   ⟨2041, 2073, 256, 41, 10, 1, false⟩, ⟨2073, 2105, 256, 40, 9, 1, false⟩,
   ⟨2105, 2137, 256, 40, 8, 1, false⟩, ⟨2137, 2169, 256, 40, 7, 1, false⟩,
   ⟨2169, 2201, 256, 40, 7, 1, false⟩, ⟨2201, 2233, 256, 40, 7, 1, false⟩,
   ⟨2233, 2265, 256, 40, 7, 1, false⟩, ⟨2265, 2297, 256, 40, 7, 1, false⟩,
   ⟨2297, 2329, 256, 40, 7, 1, false⟩, ⟨2329, 2361, 256, 39, 6, 1, false⟩,
   ⟨2361, 2393, 256, 39, 6, 1, false⟩, ⟨2393, 2425, 256, 39, 6, 1, false⟩,
   ⟨2425, 2489, 256, 39, 8, 1, false⟩, ⟨2489, 2553, 256, 39, 7, 1, false⟩,
   ⟨2553, 2617, 256, 39, 7, 1, false⟩, ⟨2617, 2681, 256, 38, 7, 1, false⟩,
   ⟨2681, 2745, 256, 38, 6, 1, false⟩, ⟨2745, 2809, 256, 38, 6, 1, false⟩,
   ⟨2809, 2873, 256, 38, 6, 1, false⟩, ⟨2873, 2937, 256, 37, 6, 1, false⟩,
   ⟨2937, 3001, 256, 37, 5, 1, false⟩, ⟨3001, 3065, 256, 37, 5, 1, false⟩,
   ⟨3065, 3129, 256, 37, 5, 1, false⟩, ⟨3129, 3193, 256, 36, 5, 1, false⟩,
   ⟨3193, 3257, 256, 36, 5, 1, false⟩, ⟨3257, 3321, 256, 36, 5, 1, false⟩,
   ⟨3321, 3385, 256, 36, 5, 1, false⟩, ⟨3385, 3449, 256, 35, 5, 1, false⟩,
   ⟨3449, 3513, 256, 35, 5, 1, false⟩, ⟨3513, 3577, 256, 35, 5, 1, false⟩,
   ⟨3577, 3641, 256, 35, 5, 1, false⟩, ⟨3641, 3769, 256, 34, 8, 1, false⟩,
   ⟨3769, 3897, 256, 34, 7, 1, false⟩, ⟨3897, 4025, 256, 33, 6, 1, false⟩]
def pcp090_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨4025, 4153, 256, 33, 6, 1, false⟩, ⟨4153, 4281, 256, 32, 5, 1, false⟩,
   ⟨4281, 4409, 256, 32, 5, 1, false⟩, ⟨4409, 4537, 256, 31, 5, 1, false⟩,
   ⟨4537, 4665, 256, 31, 5, 1, false⟩, ⟨4665, 4793, 256, 30, 7, 0, false⟩,
   ⟨4793, 4921, 256, 30, 6, 0, false⟩, ⟨4921, 5049, 256, 29, 5, 0, false⟩,
   ⟨5049, 5177, 256, 29, 5, 0, false⟩, ⟨5177, 5305, 256, 28, 5, 0, false⟩,
   ⟨5305, 5433, 256, 28, 5, 0, false⟩, ⟨5433, 5561, 256, 27, 5, 0, false⟩,
   ⟨5561, 5689, 256, 27, 4, 0, false⟩, ⟨5689, 5817, 256, 26, 4, 0, false⟩,
   ⟨5817, 6073, 256, 26, 7, 1, false⟩, ⟨6073, 6329, 256, 25, 6, 1, false⟩,
   ⟨6329, 6585, 256, 24, 6, 0, false⟩, ⟨6585, 6841, 256, 23, 5, 0, false⟩,
   ⟨6841, 7097, 256, 22, 5, 0, false⟩, ⟨7097, 7353, 256, 21, 5, 0, false⟩,
   ⟨7353, 7609, 256, 20, 5, 0, false⟩, ⟨7609, 7865, 256, 19, 4, 0, false⟩,
   ⟨7865, 8121, 256, 18, 4, 0, false⟩, ⟨8121, 8377, 256, 17, 4, 0, false⟩,
   ⟨8377, 8633, 256, 16, 4, 0, false⟩, ⟨8633, 8889, 256, 15, 4, 0, false⟩,
   ⟨8889, 9145, 256, 14, 4, 0, false⟩, ⟨9145, 9657, 256, 13, 7, 1, false⟩,
   ⟨9657, 10169, 256, 11, 5, 0, false⟩, ⟨10169, 10681, 256, 9, 5, 0, false⟩,
   ⟨10681, 11193, 256, 7, 5, 0, false⟩, ⟨11193, 11705, 256, 5, 4, 0, false⟩,
   ⟨11705, 12288, 256, 3, 3, 0, false⟩]
def pcp090_od5_s2_boxes : List OddFastBox :=
  pcp090_od5_s2_boxes_c0 ++ pcp090_od5_s2_boxes_c1
private theorem pcp090_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 5 48 1 12288 256
      4025 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 5 48 1 12288 256
      1804 256 (pcp090_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_59 <|
  hr
private theorem pcp090_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 5 48 1 12288 256
      4025 256 pcp090_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od5_s2_92 <|
  checkOddSegFast_nil (by decide)
theorem pcp090_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 5 48 1 12288 256
      1804 256 pcp090_od5_s2_boxes = true :=
  pcp090_od5_s2_ok_s0 <|
  pcp090_od5_s2_ok_last

theorem pcp090_od5_s2 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 5
        1804 256 12288 256) :=
  pcp090_oddSeg 5 1804 256 (by decide) 12288 256 (by decide)
    pcp090_od5_s2_boxes rfl pcp090_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
