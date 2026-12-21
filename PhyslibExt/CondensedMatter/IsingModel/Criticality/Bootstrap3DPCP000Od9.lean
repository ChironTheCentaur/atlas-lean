/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 9 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od9_s0_0 :
    pcp000_odBoxOk 9
      ⟨80, 81, 8, 38, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_1 :
    pcp000_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_2 :
    pcp000_odBoxOk 9
      ⟨82, 83, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_3 :
    pcp000_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_4 :
    pcp000_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_5 :
    pcp000_odBoxOk 9
      ⟨168, 169, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_6 :
    pcp000_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_7 :
    pcp000_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_8 :
    pcp000_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_9 :
    pcp000_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_10 :
    pcp000_odBoxOk 9
      ⟨682, 683, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_11 :
    pcp000_odBoxOk 9
      ⟨1366, 1367, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_12 :
    pcp000_odBoxOk 9
      ⟨1367, 1368, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_13 :
    pcp000_odBoxOk 9
      ⟨1368, 1369, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_14 :
    pcp000_odBoxOk 9
      ⟨1369, 1371, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_15 :
    pcp000_odBoxOk 9
      ⟨1371, 1373, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_16 :
    pcp000_odBoxOk 9
      ⟨1373, 1377, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_17 :
    pcp000_odBoxOk 9
      ⟨1377, 1381, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_18 :
    pcp000_odBoxOk 9
      ⟨1381, 1389, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_19 :
    pcp000_odBoxOk 9
      ⟨1389, 1397, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_20 :
    pcp000_odBoxOk 9
      ⟨1397, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_21 :
    pcp000_odBoxOk 9
      ⟨1405, 1421, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_22 :
    pcp000_odBoxOk 9
      ⟨1421, 1437, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_23 :
    pcp000_odBoxOk 9
      ⟨1437, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_24 :
    pcp000_odBoxOk 9
      ⟨1453, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_25 :
    pcp000_odBoxOk 9
      ⟨1469, 1501, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_26 :
    pcp000_odBoxOk 9
      ⟨1501, 1533, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_27 :
    pcp000_odBoxOk 9
      ⟨1533, 1565, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_28 :
    pcp000_odBoxOk 9
      ⟨1565, 1597, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_29 :
    pcp000_odBoxOk 9
      ⟨1597, 1629, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_30 :
    pcp000_odBoxOk 9
      ⟨1629, 1693, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_31 :
    pcp000_odBoxOk 9
      ⟨1693, 1757, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_32 :
    pcp000_odBoxOk 9
      ⟨1757, 1821, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_33 :
    pcp000_odBoxOk 9
      ⟨1821, 1885, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_34 :
    pcp000_odBoxOk 9
      ⟨1885, 1949, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_35 :
    pcp000_odBoxOk 9
      ⟨1949, 2013, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_36 :
    pcp000_odBoxOk 9
      ⟨2013, 2077, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_37 :
    pcp000_odBoxOk 9
      ⟨2077, 2141, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_38 :
    pcp000_odBoxOk 9
      ⟨2141, 2205, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_39 :
    pcp000_odBoxOk 9
      ⟨2205, 2333, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_40 :
    pcp000_odBoxOk 9
      ⟨2333, 2461, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_41 :
    pcp000_odBoxOk 9
      ⟨2461, 2589, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_42 :
    pcp000_odBoxOk 9
      ⟨2589, 2717, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_43 :
    pcp000_odBoxOk 9
      ⟨2717, 2845, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_44 :
    pcp000_odBoxOk 9
      ⟨2845, 2973, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_45 :
    pcp000_odBoxOk 9
      ⟨2973, 3101, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_46 :
    pcp000_odBoxOk 9
      ⟨3101, 3229, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_47 :
    pcp000_odBoxOk 9
      ⟨3229, 3357, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_48 :
    pcp000_odBoxOk 9
      ⟨3357, 3485, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_49 :
    pcp000_odBoxOk 9
      ⟨3485, 3613, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_50 :
    pcp000_odBoxOk 9
      ⟨3613, 3869, 128, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_51 :
    pcp000_odBoxOk 9
      ⟨3869, 4125, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_52 :
    pcp000_odBoxOk 9
      ⟨4125, 4381, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_53 :
    pcp000_odBoxOk 9
      ⟨4381, 4637, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_54 :
    pcp000_odBoxOk 9
      ⟨4637, 4893, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_55 :
    pcp000_odBoxOk 9
      ⟨4893, 5149, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_56 :
    pcp000_odBoxOk 9
      ⟨5149, 5405, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_57 :
    pcp000_odBoxOk 9
      ⟨5405, 5661, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_58 :
    pcp000_odBoxOk 9
      ⟨11322, 11805, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od9_s0_59 :
    pcp000_odBoxOk 9
      ⟨11805, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od9_s0_boxes : List OddFastBox :=
  [⟨80, 81, 8, 38, 10, 4, true⟩, ⟨81, 82, 8, 38, 9, 1, true⟩, ⟨82, 83, 8, 38, 10, 1, true⟩,
   ⟨166, 167, 16, 38, 8, 1, true⟩, ⟨167, 168, 16, 38, 9, 1, true⟩,
   ⟨168, 169, 16, 38, 11, 1, false⟩, ⟨338, 339, 32, 38, 9, 1, false⟩,
   ⟨339, 340, 32, 38, 10, 1, false⟩, ⟨680, 681, 64, 38, 10, 1, false⟩,
   ⟨681, 682, 64, 38, 10, 1, false⟩, ⟨682, 683, 64, 38, 12, 1, false⟩,
   ⟨1366, 1367, 128, 38, 12, 1, false⟩, ⟨1367, 1368, 128, 38, 12, 1, false⟩,
   ⟨1368, 1369, 128, 38, 12, 1, false⟩, ⟨1369, 1371, 128, 38, 14, 1, false⟩,
   ⟨1371, 1373, 128, 38, 11, 1, false⟩, ⟨1373, 1377, 128, 38, 12, 1, false⟩,
   ⟨1377, 1381, 128, 38, 10, 1, false⟩, ⟨1381, 1389, 128, 38, 11, 1, false⟩,
   ⟨1389, 1397, 128, 38, 9, 1, false⟩, ⟨1397, 1405, 128, 38, 8, 1, false⟩,
   ⟨1405, 1421, 128, 38, 9, 1, false⟩, ⟨1421, 1437, 128, 37, 8, 1, false⟩,
   ⟨1437, 1453, 128, 37, 7, 1, false⟩, ⟨1453, 1469, 128, 37, 7, 1, false⟩,
   ⟨1469, 1501, 128, 37, 8, 1, false⟩, ⟨1501, 1533, 128, 37, 7, 1, false⟩,
   ⟨1533, 1565, 128, 37, 6, 1, false⟩, ⟨1565, 1597, 128, 36, 6, 1, false⟩,
   ⟨1597, 1629, 128, 36, 6, 1, false⟩, ⟨1629, 1693, 128, 36, 8, 1, false⟩,
   ⟨1693, 1757, 128, 35, 7, 1, false⟩, ⟨1757, 1821, 128, 35, 6, 1, false⟩,
   ⟨1821, 1885, 128, 34, 6, 1, false⟩, ⟨1885, 1949, 128, 34, 6, 1, false⟩,
   ⟨1949, 2013, 128, 33, 5, 1, false⟩, ⟨2013, 2077, 128, 33, 6, 0, false⟩,
   ⟨2077, 2141, 128, 32, 6, 0, false⟩, ⟨2141, 2205, 128, 32, 5, 0, false⟩,
   ⟨2205, 2333, 128, 31, 7, 1, false⟩, ⟨2333, 2461, 128, 30, 6, 1, false⟩,
   ⟨2461, 2589, 128, 29, 6, 0, false⟩, ⟨2589, 2717, 128, 28, 6, 0, false⟩,
   ⟨2717, 2845, 128, 27, 6, 0, false⟩, ⟨2845, 2973, 128, 26, 5, 0, false⟩,
   ⟨2973, 3101, 128, 25, 5, 0, false⟩, ⟨3101, 3229, 128, 24, 5, 0, false⟩,
   ⟨3229, 3357, 128, 23, 5, 0, false⟩, ⟨3357, 3485, 128, 22, 5, 0, false⟩,
   ⟨3485, 3613, 128, 21, 5, 0, false⟩, ⟨3613, 3869, 128, 20, 8, 1, false⟩,
   ⟨3869, 4125, 128, 18, 6, 0, false⟩, ⟨4125, 4381, 128, 16, 6, 0, false⟩,
   ⟨4381, 4637, 128, 14, 6, 0, false⟩, ⟨4637, 4893, 128, 12, 5, 0, false⟩,
   ⟨4893, 5149, 128, 10, 5, 0, false⟩, ⟨5149, 5405, 128, 8, 5, 0, false⟩,
   ⟨5405, 5661, 128, 6, 5, 0, false⟩, ⟨11322, 11805, 256, 4, 4, 0, false⟩,
   ⟨11805, 12288, 256, 2, 2, 0, false⟩]
theorem pcp000_od9_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 9 48 1 12288 256 80 8 pcp000_od9_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od9_s0_59 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od9_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 9
        80 8 12288 256) :=
  pcp000_oddSeg 9 80 8 (by decide) 12288 256 (by decide)
    pcp000_od9_s0_boxes rfl pcp000_od9_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
