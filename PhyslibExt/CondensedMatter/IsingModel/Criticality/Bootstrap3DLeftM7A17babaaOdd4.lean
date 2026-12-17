/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17babaaCore

/-!
# Mixed Odd Chunk 4 for `[0.512,0.512375]x[1.28875,1.289375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7a_17babaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babaa_od4_0 :
    m7a_17babaa_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_1 :
    m7a_17babaa_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_2 :
    m7a_17babaa_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_3 :
    m7a_17babaa_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_4 :
    m7a_17babaa_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_5 :
    m7a_17babaa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_6 :
    m7a_17babaa_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_7 :
    m7a_17babaa_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_8 :
    m7a_17babaa_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_9 :
    m7a_17babaa_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_10 :
    m7a_17babaa_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_11 :
    m7a_17babaa_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_12 :
    m7a_17babaa_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_13 :
    m7a_17babaa_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_14 :
    m7a_17babaa_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_15 :
    m7a_17babaa_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_16 :
    m7a_17babaa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_17 :
    m7a_17babaa_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_18 :
    m7a_17babaa_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_19 :
    m7a_17babaa_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_20 :
    m7a_17babaa_odBoxOk 4
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_21 :
    m7a_17babaa_odBoxOk 4
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_22 :
    m7a_17babaa_odBoxOk 4
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_23 :
    m7a_17babaa_odBoxOk 4
      ⟨196, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_24 :
    m7a_17babaa_odBoxOk 4
      ⟨197, 199, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_25 :
    m7a_17babaa_odBoxOk 4
      ⟨199, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_26 :
    m7a_17babaa_odBoxOk 4
      ⟨201, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_27 :
    m7a_17babaa_odBoxOk 4
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_28 :
    m7a_17babaa_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_29 :
    m7a_17babaa_odBoxOk 4
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_30 :
    m7a_17babaa_odBoxOk 4
      ⟨209, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_31 :
    m7a_17babaa_odBoxOk 4
      ⟨213, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_32 :
    m7a_17babaa_odBoxOk 4
      ⟨217, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_33 :
    m7a_17babaa_odBoxOk 4
      ⟨221, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_34 :
    m7a_17babaa_odBoxOk 4
      ⟨225, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_35 :
    m7a_17babaa_odBoxOk 4
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_36 :
    m7a_17babaa_odBoxOk 4
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_37 :
    m7a_17babaa_odBoxOk 4
      ⟨237, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_38 :
    m7a_17babaa_odBoxOk 4
      ⟨241, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_39 :
    m7a_17babaa_odBoxOk 4
      ⟨245, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_40 :
    m7a_17babaa_odBoxOk 4
      ⟨253, 261, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_41 :
    m7a_17babaa_odBoxOk 4
      ⟨261, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_42 :
    m7a_17babaa_odBoxOk 4
      ⟨269, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_43 :
    m7a_17babaa_odBoxOk 4
      ⟨277, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_44 :
    m7a_17babaa_odBoxOk 4
      ⟨285, 293, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_45 :
    m7a_17babaa_odBoxOk 4
      ⟨293, 301, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_46 :
    m7a_17babaa_odBoxOk 4
      ⟨301, 309, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_47 :
    m7a_17babaa_odBoxOk 4
      ⟨309, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_48 :
    m7a_17babaa_odBoxOk 4
      ⟨317, 325, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_49 :
    m7a_17babaa_odBoxOk 4
      ⟨325, 333, 32, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_50 :
    m7a_17babaa_odBoxOk 4
      ⟨333, 341, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_51 :
    m7a_17babaa_odBoxOk 4
      ⟨341, 349, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_52 :
    m7a_17babaa_odBoxOk 4
      ⟨349, 357, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_53 :
    m7a_17babaa_odBoxOk 4
      ⟨357, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_54 :
    m7a_17babaa_odBoxOk 4
      ⟨373, 389, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_55 :
    m7a_17babaa_odBoxOk 4
      ⟨389, 405, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_56 :
    m7a_17babaa_odBoxOk 4
      ⟨405, 421, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_57 :
    m7a_17babaa_odBoxOk 4
      ⟨421, 437, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_58 :
    m7a_17babaa_odBoxOk 4
      ⟨437, 453, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_59 :
    m7a_17babaa_odBoxOk 4
      ⟨453, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_60 :
    m7a_17babaa_odBoxOk 4
      ⟨469, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_61 :
    m7a_17babaa_odBoxOk 4
      ⟨485, 501, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_62 :
    m7a_17babaa_odBoxOk 4
      ⟨501, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_63 :
    m7a_17babaa_odBoxOk 4
      ⟨517, 533, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_64 :
    m7a_17babaa_odBoxOk 4
      ⟨533, 549, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_65 :
    m7a_17babaa_odBoxOk 4
      ⟨549, 581, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_66 :
    m7a_17babaa_odBoxOk 4
      ⟨581, 613, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_67 :
    m7a_17babaa_odBoxOk 4
      ⟨613, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_68 :
    m7a_17babaa_odBoxOk 4
      ⟨645, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_69 :
    m7a_17babaa_odBoxOk 4
      ⟨677, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_70 :
    m7a_17babaa_odBoxOk 4
      ⟨709, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_71 :
    m7a_17babaa_odBoxOk 4
      ⟨741, 773, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_72 :
    m7a_17babaa_odBoxOk 4
      ⟨773, 805, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_73 :
    m7a_17babaa_odBoxOk 4
      ⟨805, 837, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_74 :
    m7a_17babaa_odBoxOk 4
      ⟨837, 869, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_75 :
    m7a_17babaa_odBoxOk 4
      ⟨869, 901, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_76 :
    m7a_17babaa_odBoxOk 4
      ⟨901, 965, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_77 :
    m7a_17babaa_odBoxOk 4
      ⟨965, 1029, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_78 :
    m7a_17babaa_odBoxOk 4
      ⟨1029, 1093, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_79 :
    m7a_17babaa_odBoxOk 4
      ⟨1093, 1157, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_80 :
    m7a_17babaa_odBoxOk 4
      ⟨1157, 1221, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_81 :
    m7a_17babaa_odBoxOk 4
      ⟨1221, 1285, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_82 :
    m7a_17babaa_odBoxOk 4
      ⟨1285, 1349, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_83 :
    m7a_17babaa_odBoxOk 4
      ⟨1349, 1413, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_84 :
    m7a_17babaa_odBoxOk 4
      ⟨2826, 2949, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_85 :
    m7a_17babaa_odBoxOk 4
      ⟨2949, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 4
      48 1
      469 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 4
      48 1
      5 1 (m7a_17babaa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_59 <|
  hr
private theorem m7a_17babaa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 4
      48 1
      469 32 m7a_17babaa_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od4_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_17babaa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 4
      48 1
      5 1 m7a_17babaa_od4_boxes = true :=
  m7a_17babaa_od4_ok_s0 <|
  m7a_17babaa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
