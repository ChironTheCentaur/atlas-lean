/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05U02Core

/-!
# Mixed Even Chunk 5 for `[0.5165,0.517]x[1.394,1.39425]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m9t05u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05u_02_ev10_0 :
    m9t05u_02_evBoxOk 10 ⟨1408, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_1 :
    m9t05u_02_evBoxOk 10 ⟨1409, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_2 :
    m9t05u_02_evBoxOk 10 ⟨1411, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_3 :
    m9t05u_02_evBoxOk 10 ⟨1415, 1419, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_4 :
    m9t05u_02_evBoxOk 10 ⟨1419, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_5 :
    m9t05u_02_evBoxOk 10 ⟨1423, 1427, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_6 :
    m9t05u_02_evBoxOk 10 ⟨1427, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_7 :
    m9t05u_02_evBoxOk 10 ⟨1431, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_8 :
    m9t05u_02_evBoxOk 10 ⟨1439, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_9 :
    m9t05u_02_evBoxOk 10 ⟨1447, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_10 :
    m9t05u_02_evBoxOk 10 ⟨1455, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_11 :
    m9t05u_02_evBoxOk 10 ⟨1463, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_12 :
    m9t05u_02_evBoxOk 10 ⟨1471, 1479, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_13 :
    m9t05u_02_evBoxOk 10 ⟨1479, 1487, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_14 :
    m9t05u_02_evBoxOk 10 ⟨1487, 1495, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_15 :
    m9t05u_02_evBoxOk 10 ⟨1495, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_16 :
    m9t05u_02_evBoxOk 10 ⟨1503, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_17 :
    m9t05u_02_evBoxOk 10 ⟨1511, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_18 :
    m9t05u_02_evBoxOk 10 ⟨1519, 1527, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_19 :
    m9t05u_02_evBoxOk 10 ⟨1527, 1543, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_20 :
    m9t05u_02_evBoxOk 10 ⟨1543, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_21 :
    m9t05u_02_evBoxOk 10 ⟨1559, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_22 :
    m9t05u_02_evBoxOk 10 ⟨1575, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_23 :
    m9t05u_02_evBoxOk 10 ⟨1591, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_24 :
    m9t05u_02_evBoxOk 10 ⟨1607, 1623, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_25 :
    m9t05u_02_evBoxOk 10 ⟨1623, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_26 :
    m9t05u_02_evBoxOk 10 ⟨1639, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_27 :
    m9t05u_02_evBoxOk 10 ⟨1655, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_28 :
    m9t05u_02_evBoxOk 10 ⟨1671, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_29 :
    m9t05u_02_evBoxOk 10 ⟨1687, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_30 :
    m9t05u_02_evBoxOk 10 ⟨1703, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_31 :
    m9t05u_02_evBoxOk 10 ⟨1719, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_32 :
    m9t05u_02_evBoxOk 10 ⟨1735, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_33 :
    m9t05u_02_evBoxOk 10 ⟨1751, 1767, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_34 :
    m9t05u_02_evBoxOk 10 ⟨1767, 1783, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_35 :
    m9t05u_02_evBoxOk 10 ⟨1783, 1799, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_36 :
    m9t05u_02_evBoxOk 10 ⟨1799, 1815, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_37 :
    m9t05u_02_evBoxOk 10 ⟨1815, 1831, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_38 :
    m9t05u_02_evBoxOk 10 ⟨1831, 1847, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_39 :
    m9t05u_02_evBoxOk 10 ⟨1847, 1863, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_40 :
    m9t05u_02_evBoxOk 10 ⟨1863, 1879, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_41 :
    m9t05u_02_evBoxOk 10 ⟨1879, 1895, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_42 :
    m9t05u_02_evBoxOk 10 ⟨1895, 1911, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_43 :
    m9t05u_02_evBoxOk 10 ⟨1911, 1927, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_44 :
    m9t05u_02_evBoxOk 10 ⟨1927, 1943, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_45 :
    m9t05u_02_evBoxOk 10 ⟨1943, 1959, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_46 :
    m9t05u_02_evBoxOk 10 ⟨1959, 1975, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_47 :
    m9t05u_02_evBoxOk 10 ⟨1975, 1991, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_48 :
    m9t05u_02_evBoxOk 10 ⟨1991, 2007, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_49 :
    m9t05u_02_evBoxOk 10 ⟨2007, 2039, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_50 :
    m9t05u_02_evBoxOk 10 ⟨2039, 2071, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_51 :
    m9t05u_02_evBoxOk 10 ⟨2071, 2103, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_52 :
    m9t05u_02_evBoxOk 10 ⟨2103, 2135, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_53 :
    m9t05u_02_evBoxOk 10 ⟨2135, 2167, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_54 :
    m9t05u_02_evBoxOk 10 ⟨2167, 2199, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_55 :
    m9t05u_02_evBoxOk 10 ⟨2199, 2231, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_56 :
    m9t05u_02_evBoxOk 10 ⟨2231, 2263, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_57 :
    m9t05u_02_evBoxOk 10 ⟨2263, 2295, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_58 :
    m9t05u_02_evBoxOk 10 ⟨2295, 2327, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_59 :
    m9t05u_02_evBoxOk 10 ⟨2327, 2359, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_60 :
    m9t05u_02_evBoxOk 10 ⟨2359, 2391, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_61 :
    m9t05u_02_evBoxOk 10 ⟨2391, 2423, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_62 :
    m9t05u_02_evBoxOk 10 ⟨2423, 2455, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_63 :
    m9t05u_02_evBoxOk 10 ⟨2455, 2487, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_64 :
    m9t05u_02_evBoxOk 10 ⟨2487, 2519, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_65 :
    m9t05u_02_evBoxOk 10 ⟨2519, 2551, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_66 :
    m9t05u_02_evBoxOk 10 ⟨2551, 2615, 128, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_67 :
    m9t05u_02_evBoxOk 10 ⟨2615, 2679, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_68 :
    m9t05u_02_evBoxOk 10 ⟨2679, 2743, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_69 :
    m9t05u_02_evBoxOk 10 ⟨2743, 2807, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_70 :
    m9t05u_02_evBoxOk 10 ⟨2807, 2871, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_71 :
    m9t05u_02_evBoxOk 10 ⟨2871, 2935, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_72 :
    m9t05u_02_evBoxOk 10 ⟨2935, 2999, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_73 :
    m9t05u_02_evBoxOk 10 ⟨2999, 3063, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_74 :
    m9t05u_02_evBoxOk 10 ⟨3063, 3127, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_75 :
    m9t05u_02_evBoxOk 10 ⟨3127, 3191, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_76 :
    m9t05u_02_evBoxOk 10 ⟨3191, 3255, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_77 :
    m9t05u_02_evBoxOk 10 ⟨3255, 3319, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_78 :
    m9t05u_02_evBoxOk 10 ⟨3319, 3383, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_79 :
    m9t05u_02_evBoxOk 10 ⟨3383, 3447, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_80 :
    m9t05u_02_evBoxOk 10 ⟨3447, 3511, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_81 :
    m9t05u_02_evBoxOk 10 ⟨3511, 3575, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_82 :
    m9t05u_02_evBoxOk 10 ⟨3575, 3703, 128, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_83 :
    m9t05u_02_evBoxOk 10 ⟨3703, 3831, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_84 :
    m9t05u_02_evBoxOk 10 ⟨3831, 3959, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_85 :
    m9t05u_02_evBoxOk 10 ⟨3959, 4087, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_86 :
    m9t05u_02_evBoxOk 10 ⟨4087, 4215, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_87 :
    m9t05u_02_evBoxOk 10 ⟨4215, 4343, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_88 :
    m9t05u_02_evBoxOk 10 ⟨4343, 4471, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_89 :
    m9t05u_02_evBoxOk 10 ⟨4471, 4599, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_90 :
    m9t05u_02_evBoxOk 10 ⟨4599, 4727, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_91 :
    m9t05u_02_evBoxOk 10 ⟨4727, 4855, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_92 :
    m9t05u_02_evBoxOk 10 ⟨4855, 4983, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_93 :
    m9t05u_02_evBoxOk 10 ⟨4983, 5111, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_94 :
    m9t05u_02_evBoxOk 10 ⟨5111, 5239, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_95 :
    m9t05u_02_evBoxOk 10 ⟨5239, 5367, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_96 :
    m9t05u_02_evBoxOk 10 ⟨5367, 5495, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_97 :
    m9t05u_02_evBoxOk 10 ⟨5495, 5623, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_98 :
    m9t05u_02_evBoxOk 10 ⟨5623, 5751, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_99 :
    m9t05u_02_evBoxOk 10 ⟨5751, 5879, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_100 :
    m9t05u_02_evBoxOk 10 ⟨5879, 6135, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_101 :
    m9t05u_02_evBoxOk 10 ⟨6135, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      10 48 1
      2359 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      10 48 1
      11 1 (m9t05u_02_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_59 <|
  hr
private theorem m9t05u_02_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      10 48 1
      2359 128 m9t05u_02_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev10_101 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05u_02_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      10 48 1
      11 1 m9t05u_02_ev10_boxes = true :=
  m9t05u_02_ev10_ok_s0 <|
  m9t05u_02_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
