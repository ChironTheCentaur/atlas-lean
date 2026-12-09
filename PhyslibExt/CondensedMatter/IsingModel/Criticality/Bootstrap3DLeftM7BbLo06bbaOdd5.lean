/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06bbaCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.336875,1.337813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7bblo_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06bba_od5_0 :
    m7bblo_06bba_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_1 :
    m7bblo_06bba_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_2 :
    m7bblo_06bba_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_3 :
    m7bblo_06bba_odBoxOk 5
      ⟨99, 100, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_4 :
    m7bblo_06bba_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_5 :
    m7bblo_06bba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_6 :
    m7bblo_06bba_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_7 :
    m7bblo_06bba_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_8 :
    m7bblo_06bba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_9 :
    m7bblo_06bba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_10 :
    m7bblo_06bba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_11 :
    m7bblo_06bba_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_12 :
    m7bblo_06bba_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_13 :
    m7bblo_06bba_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_14 :
    m7bblo_06bba_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_15 :
    m7bblo_06bba_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_16 :
    m7bblo_06bba_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_17 :
    m7bblo_06bba_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_18 :
    m7bblo_06bba_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_19 :
    m7bblo_06bba_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_20 :
    m7bblo_06bba_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_21 :
    m7bblo_06bba_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_22 :
    m7bblo_06bba_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_23 :
    m7bblo_06bba_odBoxOk 5
      ⟨423, 425, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_24 :
    m7bblo_06bba_odBoxOk 5
      ⟨425, 427, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_25 :
    m7bblo_06bba_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_26 :
    m7bblo_06bba_odBoxOk 5
      ⟨429, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_27 :
    m7bblo_06bba_odBoxOk 5
      ⟨431, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_28 :
    m7bblo_06bba_odBoxOk 5
      ⟨433, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_29 :
    m7bblo_06bba_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_30 :
    m7bblo_06bba_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_31 :
    m7bblo_06bba_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_32 :
    m7bblo_06bba_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_33 :
    m7bblo_06bba_odBoxOk 5
      ⟨443, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_34 :
    m7bblo_06bba_odBoxOk 5
      ⟨445, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_35 :
    m7bblo_06bba_odBoxOk 5
      ⟨447, 449, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_36 :
    m7bblo_06bba_odBoxOk 5
      ⟨449, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_37 :
    m7bblo_06bba_odBoxOk 5
      ⟨451, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_38 :
    m7bblo_06bba_odBoxOk 5
      ⟨453, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_39 :
    m7bblo_06bba_odBoxOk 5
      ⟨455, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_40 :
    m7bblo_06bba_odBoxOk 5
      ⟨457, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_41 :
    m7bblo_06bba_odBoxOk 5
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_42 :
    m7bblo_06bba_odBoxOk 5
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_43 :
    m7bblo_06bba_odBoxOk 5
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_44 :
    m7bblo_06bba_odBoxOk 5
      ⟨465, 469, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_45 :
    m7bblo_06bba_odBoxOk 5
      ⟨469, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_46 :
    m7bblo_06bba_odBoxOk 5
      ⟨473, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_47 :
    m7bblo_06bba_odBoxOk 5
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_48 :
    m7bblo_06bba_odBoxOk 5
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_49 :
    m7bblo_06bba_odBoxOk 5
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_50 :
    m7bblo_06bba_odBoxOk 5
      ⟨489, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_51 :
    m7bblo_06bba_odBoxOk 5
      ⟨497, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_52 :
    m7bblo_06bba_odBoxOk 5
      ⟨505, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_53 :
    m7bblo_06bba_odBoxOk 5
      ⟨513, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_54 :
    m7bblo_06bba_odBoxOk 5
      ⟨521, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_55 :
    m7bblo_06bba_odBoxOk 5
      ⟨529, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_56 :
    m7bblo_06bba_odBoxOk 5
      ⟨537, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_57 :
    m7bblo_06bba_odBoxOk 5
      ⟨553, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_58 :
    m7bblo_06bba_odBoxOk 5
      ⟨569, 585, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_59 :
    m7bblo_06bba_odBoxOk 5
      ⟨585, 601, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_60 :
    m7bblo_06bba_odBoxOk 5
      ⟨601, 617, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_61 :
    m7bblo_06bba_odBoxOk 5
      ⟨617, 633, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_62 :
    m7bblo_06bba_odBoxOk 5
      ⟨633, 649, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_63 :
    m7bblo_06bba_odBoxOk 5
      ⟨649, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_64 :
    m7bblo_06bba_odBoxOk 5
      ⟨681, 713, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_65 :
    m7bblo_06bba_odBoxOk 5
      ⟨713, 745, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_66 :
    m7bblo_06bba_odBoxOk 5
      ⟨745, 777, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_67 :
    m7bblo_06bba_odBoxOk 5
      ⟨777, 809, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_68 :
    m7bblo_06bba_odBoxOk 5
      ⟨809, 841, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_69 :
    m7bblo_06bba_odBoxOk 5
      ⟨841, 873, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_70 :
    m7bblo_06bba_odBoxOk 5
      ⟨873, 937, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_71 :
    m7bblo_06bba_odBoxOk 5
      ⟨937, 1001, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_72 :
    m7bblo_06bba_odBoxOk 5
      ⟨1001, 1065, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_73 :
    m7bblo_06bba_odBoxOk 5
      ⟨1065, 1129, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_74 :
    m7bblo_06bba_odBoxOk 5
      ⟨1129, 1193, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_75 :
    m7bblo_06bba_odBoxOk 5
      ⟨1193, 1257, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_76 :
    m7bblo_06bba_odBoxOk 5
      ⟨1257, 1321, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_77 :
    m7bblo_06bba_odBoxOk 5
      ⟨1321, 1449, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_78 :
    m7bblo_06bba_odBoxOk 5
      ⟨1449, 1577, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_79 :
    m7bblo_06bba_odBoxOk 5
      ⟨1577, 1705, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_80 :
    m7bblo_06bba_odBoxOk 5
      ⟨1705, 1833, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_81 :
    m7bblo_06bba_odBoxOk 5
      ⟨1833, 1961, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_82 :
    m7bblo_06bba_odBoxOk 5
      ⟨1961, 2089, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_83 :
    m7bblo_06bba_odBoxOk 5
      ⟨2089, 2217, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_84 :
    m7bblo_06bba_odBoxOk 5
      ⟨2217, 2345, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_85 :
    m7bblo_06bba_odBoxOk 5
      ⟨2345, 2601, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_86 :
    m7bblo_06bba_odBoxOk 5
      ⟨2601, 2857, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_87 :
    m7bblo_06bba_odBoxOk 5
      ⟨2857, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 5
      48 1
      601 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 5
      48 1
      6 1 (m7bblo_06bba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_59 <|
  hr
private theorem m7bblo_06bba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 5
      48 1
      601 64 m7bblo_06bba_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od5_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_06bba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 5
      48 1
      6 1 m7bblo_06bba_od5_boxes = true :=
  m7bblo_06bba_od5_ok_s0 <|
  m7bblo_06bba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
