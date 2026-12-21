/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP103Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[219/160,1101/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp103_od4_s0_0 :
    pcp103_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_1 :
    pcp103_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_2 :
    pcp103_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_3 :
    pcp103_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_4 :
    pcp103_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_5 :
    pcp103_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_6 :
    pcp103_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_7 :
    pcp103_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_8 :
    pcp103_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_9 :
    pcp103_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_10 :
    pcp103_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_11 :
    pcp103_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_12 :
    pcp103_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_13 :
    pcp103_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_14 :
    pcp103_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_15 :
    pcp103_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_16 :
    pcp103_odBoxOk 4
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_17 :
    pcp103_odBoxOk 4
      ⟨770, 771, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s0_18 :
    pcp103_odBoxOk 4
      ⟨1542, 1543, 256, 48, 16, 2, false⟩ = true := by
  decide +kernel
def pcp103_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 11, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 384, 64, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 13, 1, false⟩,
   ⟨770, 771, 128, 42, 14, 1, false⟩, ⟨1542, 1543, 256, 48, 16, 2, false⟩]
theorem pcp103_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 4 48 1 1543 256 40 8 pcp103_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od4_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 4
        40 8 1543 256) :=
  pcp103_oddSeg 4 40 8 (by decide) 1543 256 (by decide)
    pcp103_od4_s0_boxes rfl pcp103_od4_s0_ok

theorem pcp103_od4_s1_0 :
    pcp103_odBoxOk 4
      ⟨1583, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_1 :
    pcp103_odBoxOk 4
      ⟨1585, 1589, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_2 :
    pcp103_odBoxOk 4
      ⟨1589, 1597, 256, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_3 :
    pcp103_odBoxOk 4
      ⟨1597, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_4 :
    pcp103_odBoxOk 4
      ⟨1605, 1613, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_5 :
    pcp103_odBoxOk 4
      ⟨1613, 1621, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_6 :
    pcp103_odBoxOk 4
      ⟨1621, 1637, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_7 :
    pcp103_odBoxOk 4
      ⟨1637, 1653, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_8 :
    pcp103_odBoxOk 4
      ⟨1653, 1669, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_9 :
    pcp103_odBoxOk 4
      ⟨1669, 1685, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_10 :
    pcp103_odBoxOk 4
      ⟨1685, 1701, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_11 :
    pcp103_odBoxOk 4
      ⟨1701, 1717, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_12 :
    pcp103_odBoxOk 4
      ⟨1717, 1733, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_13 :
    pcp103_odBoxOk 4
      ⟨1733, 1765, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_14 :
    pcp103_odBoxOk 4
      ⟨1765, 1797, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_15 :
    pcp103_odBoxOk 4
      ⟨1797, 1829, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_16 :
    pcp103_odBoxOk 4
      ⟨1829, 1861, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_17 :
    pcp103_odBoxOk 4
      ⟨1861, 1893, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_18 :
    pcp103_odBoxOk 4
      ⟨1893, 1925, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_19 :
    pcp103_odBoxOk 4
      ⟨1925, 1957, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_20 :
    pcp103_odBoxOk 4
      ⟨1957, 1989, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_21 :
    pcp103_odBoxOk 4
      ⟨1989, 2021, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_22 :
    pcp103_odBoxOk 4
      ⟨2021, 2053, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_23 :
    pcp103_odBoxOk 4
      ⟨2053, 2085, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_24 :
    pcp103_odBoxOk 4
      ⟨2085, 2117, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_25 :
    pcp103_odBoxOk 4
      ⟨2117, 2149, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_26 :
    pcp103_odBoxOk 4
      ⟨2149, 2181, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_27 :
    pcp103_odBoxOk 4
      ⟨2181, 2213, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_28 :
    pcp103_odBoxOk 4
      ⟨2213, 2245, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_29 :
    pcp103_odBoxOk 4
      ⟨2245, 2277, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_30 :
    pcp103_odBoxOk 4
      ⟨2277, 2309, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_31 :
    pcp103_odBoxOk 4
      ⟨2309, 2341, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_32 :
    pcp103_odBoxOk 4
      ⟨2341, 2373, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_33 :
    pcp103_odBoxOk 4
      ⟨2373, 2405, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_34 :
    pcp103_odBoxOk 4
      ⟨2405, 2437, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_35 :
    pcp103_odBoxOk 4
      ⟨2437, 2469, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_36 :
    pcp103_odBoxOk 4
      ⟨2469, 2501, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_37 :
    pcp103_odBoxOk 4
      ⟨2501, 2533, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_38 :
    pcp103_odBoxOk 4
      ⟨2533, 2565, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_39 :
    pcp103_odBoxOk 4
      ⟨2565, 2597, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_40 :
    pcp103_odBoxOk 4
      ⟨2597, 2629, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_41 :
    pcp103_odBoxOk 4
      ⟨2629, 2661, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_42 :
    pcp103_odBoxOk 4
      ⟨2661, 2693, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_43 :
    pcp103_odBoxOk 4
      ⟨2693, 2725, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_44 :
    pcp103_odBoxOk 4
      ⟨2725, 2757, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_45 :
    pcp103_odBoxOk 4
      ⟨2757, 2789, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_46 :
    pcp103_odBoxOk 4
      ⟨2789, 2821, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_47 :
    pcp103_odBoxOk 4
      ⟨2821, 2853, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_48 :
    pcp103_odBoxOk 4
      ⟨2853, 2917, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_49 :
    pcp103_odBoxOk 4
      ⟨2917, 2981, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_50 :
    pcp103_odBoxOk 4
      ⟨2981, 3045, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_51 :
    pcp103_odBoxOk 4
      ⟨3045, 3109, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_52 :
    pcp103_odBoxOk 4
      ⟨3109, 3173, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_53 :
    pcp103_odBoxOk 4
      ⟨3173, 3237, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_54 :
    pcp103_odBoxOk 4
      ⟨3237, 3301, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_55 :
    pcp103_odBoxOk 4
      ⟨3301, 3365, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_56 :
    pcp103_odBoxOk 4
      ⟨3365, 3429, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_57 :
    pcp103_odBoxOk 4
      ⟨3429, 3493, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_58 :
    pcp103_odBoxOk 4
      ⟨3493, 3557, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_59 :
    pcp103_odBoxOk 4
      ⟨3557, 3621, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_60 :
    pcp103_odBoxOk 4
      ⟨3621, 3685, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_61 :
    pcp103_odBoxOk 4
      ⟨3685, 3749, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_62 :
    pcp103_odBoxOk 4
      ⟨3749, 3813, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_63 :
    pcp103_odBoxOk 4
      ⟨3813, 3877, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_64 :
    pcp103_odBoxOk 4
      ⟨3877, 4005, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_65 :
    pcp103_odBoxOk 4
      ⟨4005, 4133, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_66 :
    pcp103_odBoxOk 4
      ⟨4133, 4261, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_67 :
    pcp103_odBoxOk 4
      ⟨4261, 4389, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_68 :
    pcp103_odBoxOk 4
      ⟨4389, 4517, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_69 :
    pcp103_odBoxOk 4
      ⟨4517, 4645, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_70 :
    pcp103_odBoxOk 4
      ⟨4645, 4773, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_71 :
    pcp103_odBoxOk 4
      ⟨4773, 4901, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_72 :
    pcp103_odBoxOk 4
      ⟨4901, 5029, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_73 :
    pcp103_odBoxOk 4
      ⟨5029, 5157, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_74 :
    pcp103_odBoxOk 4
      ⟨5157, 5285, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_75 :
    pcp103_odBoxOk 4
      ⟨5285, 5413, 256, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_76 :
    pcp103_odBoxOk 4
      ⟨5413, 5541, 256, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_77 :
    pcp103_odBoxOk 4
      ⟨5541, 5797, 256, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_78 :
    pcp103_odBoxOk 4
      ⟨5797, 6053, 256, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_79 :
    pcp103_odBoxOk 4
      ⟨6053, 6309, 256, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_80 :
    pcp103_odBoxOk 4
      ⟨6309, 6565, 256, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_81 :
    pcp103_odBoxOk 4
      ⟨6565, 6821, 256, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_82 :
    pcp103_odBoxOk 4
      ⟨6821, 7077, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_83 :
    pcp103_odBoxOk 4
      ⟨7077, 7333, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_84 :
    pcp103_odBoxOk 4
      ⟨7333, 7589, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_85 :
    pcp103_odBoxOk 4
      ⟨7589, 7845, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_86 :
    pcp103_odBoxOk 4
      ⟨7845, 8101, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_87 :
    pcp103_odBoxOk 4
      ⟨8101, 8357, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_88 :
    pcp103_odBoxOk 4
      ⟨8357, 8613, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_89 :
    pcp103_odBoxOk 4
      ⟨8613, 8869, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_90 :
    pcp103_odBoxOk 4
      ⟨8869, 9381, 256, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_91 :
    pcp103_odBoxOk 4
      ⟨9381, 9893, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_92 :
    pcp103_odBoxOk 4
      ⟨9893, 10405, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_93 :
    pcp103_odBoxOk 4
      ⟨10405, 10917, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_94 :
    pcp103_odBoxOk 4
      ⟨10917, 11429, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_95 :
    pcp103_odBoxOk 4
      ⟨22858, 23717, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od4_s1_96 :
    pcp103_odBoxOk 4
      ⟨23717, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨1583, 1585, 256, 42, 13, 1, false⟩, ⟨1585, 1589, 256, 42, 13, 1, false⟩,
   ⟨1589, 1597, 256, 42, 15, 2, false⟩, ⟨1597, 1605, 256, 42, 11, 1, false⟩,
   ⟨1605, 1613, 256, 42, 11, 1, false⟩, ⟨1613, 1621, 256, 42, 10, 1, false⟩,
   ⟨1621, 1637, 256, 42, 13, 1, false⟩, ⟨1637, 1653, 256, 42, 11, 1, false⟩,
   ⟨1653, 1669, 256, 42, 10, 1, false⟩, ⟨1669, 1685, 256, 42, 9, 1, false⟩,
   ⟨1685, 1701, 256, 42, 9, 1, false⟩, ⟨1701, 1717, 256, 42, 9, 1, false⟩,
   ⟨1717, 1733, 256, 42, 8, 1, false⟩, ⟨1733, 1765, 256, 42, 11, 1, false⟩,
   ⟨1765, 1797, 256, 42, 9, 1, false⟩, ⟨1797, 1829, 256, 41, 9, 1, false⟩,
   ⟨1829, 1861, 256, 41, 8, 1, false⟩, ⟨1861, 1893, 256, 41, 8, 1, false⟩,
   ⟨1893, 1925, 256, 41, 7, 1, false⟩, ⟨1925, 1957, 256, 41, 7, 1, false⟩,
   ⟨1957, 1989, 256, 41, 7, 1, false⟩, ⟨1989, 2021, 256, 41, 7, 1, false⟩,
   ⟨2021, 2053, 256, 41, 7, 1, false⟩, ⟨2053, 2085, 256, 40, 7, 1, false⟩,
   ⟨2085, 2117, 256, 40, 7, 1, false⟩, ⟨2117, 2149, 256, 40, 7, 1, false⟩,
   ⟨2149, 2181, 256, 40, 7, 1, false⟩, ⟨2181, 2213, 256, 40, 7, 1, false⟩,
   ⟨2213, 2245, 256, 40, 7, 1, false⟩, ⟨2245, 2277, 256, 40, 7, 1, false⟩,
   ⟨2277, 2309, 256, 40, 7, 1, false⟩, ⟨2309, 2341, 256, 39, 7, 1, false⟩,
   ⟨2341, 2373, 256, 39, 7, 1, false⟩, ⟨2373, 2405, 256, 39, 7, 1, false⟩,
   ⟨2405, 2437, 256, 39, 7, 1, false⟩, ⟨2437, 2469, 256, 39, 7, 1, false⟩,
   ⟨2469, 2501, 256, 39, 7, 1, false⟩, ⟨2501, 2533, 256, 39, 7, 1, false⟩,
   ⟨2533, 2565, 256, 39, 7, 1, false⟩, ⟨2565, 2597, 256, 38, 6, 1, false⟩,
   ⟨2597, 2629, 256, 38, 6, 1, false⟩, ⟨2629, 2661, 256, 38, 6, 1, false⟩,
   ⟨2661, 2693, 256, 38, 6, 1, false⟩, ⟨2693, 2725, 256, 38, 6, 1, false⟩,
   ⟨2725, 2757, 256, 38, 6, 1, false⟩, ⟨2757, 2789, 256, 38, 6, 1, false⟩,
   ⟨2789, 2821, 256, 38, 6, 1, false⟩, ⟨2821, 2853, 256, 37, 6, 1, false⟩,
   ⟨2853, 2917, 256, 37, 10, 1, false⟩, ⟨2917, 2981, 256, 37, 8, 1, false⟩,
   ⟨2981, 3045, 256, 37, 7, 1, false⟩, ⟨3045, 3109, 256, 37, 7, 1, false⟩,
   ⟨3109, 3173, 256, 36, 7, 1, false⟩, ⟨3173, 3237, 256, 36, 7, 1, false⟩,
   ⟨3237, 3301, 256, 36, 6, 1, false⟩, ⟨3301, 3365, 256, 36, 6, 1, false⟩,
   ⟨3365, 3429, 256, 35, 6, 1, false⟩, ⟨3429, 3493, 256, 35, 5, 1, false⟩,
   ⟨3493, 3557, 256, 35, 5, 1, false⟩, ⟨3557, 3621, 256, 35, 5, 1, false⟩]
def pcp103_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨3621, 3685, 256, 34, 5, 1, false⟩, ⟨3685, 3749, 256, 34, 5, 1, false⟩,
   ⟨3749, 3813, 256, 34, 5, 1, false⟩, ⟨3813, 3877, 256, 34, 5, 1, false⟩,
   ⟨3877, 4005, 256, 33, 7, 1, false⟩, ⟨4005, 4133, 256, 33, 6, 1, false⟩,
   ⟨4133, 4261, 256, 32, 6, 1, false⟩, ⟨4261, 4389, 256, 32, 5, 1, false⟩,
   ⟨4389, 4517, 256, 31, 5, 1, false⟩, ⟨4517, 4645, 256, 31, 5, 1, false⟩,
   ⟨4645, 4773, 256, 30, 5, 1, false⟩, ⟨4773, 4901, 256, 30, 5, 1, false⟩,
   ⟨4901, 5029, 256, 29, 5, 1, false⟩, ⟨5029, 5157, 256, 29, 5, 1, false⟩,
   ⟨5157, 5285, 256, 28, 5, 1, false⟩, ⟨5285, 5413, 256, 28, 4, 1, false⟩,
   ⟨5413, 5541, 256, 27, 4, 1, false⟩, ⟨5541, 5797, 256, 27, 7, 1, false⟩,
   ⟨5797, 6053, 256, 26, 6, 1, false⟩, ⟨6053, 6309, 256, 25, 5, 1, false⟩,
   ⟨6309, 6565, 256, 24, 5, 1, false⟩, ⟨6565, 6821, 256, 23, 7, 0, false⟩,
   ⟨6821, 7077, 256, 22, 5, 0, false⟩, ⟨7077, 7333, 256, 21, 5, 0, false⟩,
   ⟨7333, 7589, 256, 20, 5, 0, false⟩, ⟨7589, 7845, 256, 19, 5, 0, false⟩,
   ⟨7845, 8101, 256, 18, 5, 0, false⟩, ⟨8101, 8357, 256, 17, 4, 0, false⟩,
   ⟨8357, 8613, 256, 16, 4, 0, false⟩, ⟨8613, 8869, 256, 15, 4, 0, false⟩,
   ⟨8869, 9381, 256, 14, 6, 1, false⟩, ⟨9381, 9893, 256, 12, 6, 0, false⟩,
   ⟨9893, 10405, 256, 10, 5, 0, false⟩, ⟨10405, 10917, 256, 8, 5, 0, false⟩,
   ⟨10917, 11429, 256, 6, 5, 0, false⟩, ⟨22858, 23717, 512, 4, 4, 0, false⟩,
   ⟨23717, 24576, 512, 2, 2, 0, false⟩]
def pcp103_od4_s1_boxes : List OddFastBox :=
  pcp103_od4_s1_boxes_c0 ++ pcp103_od4_s1_boxes_c1
private theorem pcp103_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 4 48 1 24576 512
      3621 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 4 48 1 24576 512
      1583 256 (pcp103_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_59 <|
  hr
private theorem pcp103_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 4 48 1 24576 512
      3621 256 pcp103_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od4_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp103_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 4 48 1 24576 512
      1583 256 pcp103_od4_s1_boxes = true :=
  pcp103_od4_s1_ok_s0 <|
  pcp103_od4_s1_ok_last

theorem pcp103_od4_s1 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 4
        1583 256 24576 512) :=
  pcp103_oddSeg 4 1583 256 (by decide) 24576 512 (by decide)
    pcp103_od4_s1_boxes rfl pcp103_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
