/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10bbaCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.351875,1.352812]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7bblo_10bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_10bba_od5_0 :
    m7bblo_10bba_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_1 :
    m7bblo_10bba_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_2 :
    m7bblo_10bba_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_3 :
    m7bblo_10bba_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_4 :
    m7bblo_10bba_odBoxOk 5
      ⟨100, 101, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_5 :
    m7bblo_10bba_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_6 :
    m7bblo_10bba_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_7 :
    m7bblo_10bba_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_8 :
    m7bblo_10bba_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_9 :
    m7bblo_10bba_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_10 :
    m7bblo_10bba_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_11 :
    m7bblo_10bba_odBoxOk 5
      ⟨208, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_12 :
    m7bblo_10bba_odBoxOk 5
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_13 :
    m7bblo_10bba_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_14 :
    m7bblo_10bba_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_15 :
    m7bblo_10bba_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_16 :
    m7bblo_10bba_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_17 :
    m7bblo_10bba_odBoxOk 5
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_18 :
    m7bblo_10bba_odBoxOk 5
      ⟨215, 216, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_19 :
    m7bblo_10bba_odBoxOk 5
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_20 :
    m7bblo_10bba_odBoxOk 5
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_21 :
    m7bblo_10bba_odBoxOk 5
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_22 :
    m7bblo_10bba_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_23 :
    m7bblo_10bba_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_24 :
    m7bblo_10bba_odBoxOk 5
      ⟨221, 222, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_25 :
    m7bblo_10bba_odBoxOk 5
      ⟨222, 223, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_26 :
    m7bblo_10bba_odBoxOk 5
      ⟨223, 224, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_27 :
    m7bblo_10bba_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_28 :
    m7bblo_10bba_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_29 :
    m7bblo_10bba_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_30 :
    m7bblo_10bba_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_31 :
    m7bblo_10bba_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_32 :
    m7bblo_10bba_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_33 :
    m7bblo_10bba_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_34 :
    m7bblo_10bba_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_35 :
    m7bblo_10bba_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_36 :
    m7bblo_10bba_odBoxOk 5
      ⟨457, 459, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_37 :
    m7bblo_10bba_odBoxOk 5
      ⟨459, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_38 :
    m7bblo_10bba_odBoxOk 5
      ⟨461, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_39 :
    m7bblo_10bba_odBoxOk 5
      ⟨463, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_40 :
    m7bblo_10bba_odBoxOk 5
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_41 :
    m7bblo_10bba_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_42 :
    m7bblo_10bba_odBoxOk 5
      ⟨469, 473, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_43 :
    m7bblo_10bba_odBoxOk 5
      ⟨473, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_44 :
    m7bblo_10bba_odBoxOk 5
      ⟨477, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_45 :
    m7bblo_10bba_odBoxOk 5
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_46 :
    m7bblo_10bba_odBoxOk 5
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_47 :
    m7bblo_10bba_odBoxOk 5
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_48 :
    m7bblo_10bba_odBoxOk 5
      ⟨493, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_49 :
    m7bblo_10bba_odBoxOk 5
      ⟨501, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_50 :
    m7bblo_10bba_odBoxOk 5
      ⟨509, 517, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_51 :
    m7bblo_10bba_odBoxOk 5
      ⟨517, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_52 :
    m7bblo_10bba_odBoxOk 5
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_53 :
    m7bblo_10bba_odBoxOk 5
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_54 :
    m7bblo_10bba_odBoxOk 5
      ⟨541, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_55 :
    m7bblo_10bba_odBoxOk 5
      ⟨557, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_56 :
    m7bblo_10bba_odBoxOk 5
      ⟨573, 589, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_57 :
    m7bblo_10bba_odBoxOk 5
      ⟨589, 605, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_58 :
    m7bblo_10bba_odBoxOk 5
      ⟨605, 621, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_59 :
    m7bblo_10bba_odBoxOk 5
      ⟨621, 637, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_60 :
    m7bblo_10bba_odBoxOk 5
      ⟨637, 669, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_61 :
    m7bblo_10bba_odBoxOk 5
      ⟨669, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_62 :
    m7bblo_10bba_odBoxOk 5
      ⟨701, 733, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_63 :
    m7bblo_10bba_odBoxOk 5
      ⟨733, 765, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_64 :
    m7bblo_10bba_odBoxOk 5
      ⟨765, 797, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_65 :
    m7bblo_10bba_odBoxOk 5
      ⟨797, 829, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_66 :
    m7bblo_10bba_odBoxOk 5
      ⟨829, 861, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_67 :
    m7bblo_10bba_odBoxOk 5
      ⟨861, 925, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_68 :
    m7bblo_10bba_odBoxOk 5
      ⟨925, 989, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_69 :
    m7bblo_10bba_odBoxOk 5
      ⟨989, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_70 :
    m7bblo_10bba_odBoxOk 5
      ⟨1053, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_71 :
    m7bblo_10bba_odBoxOk 5
      ⟨1117, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_72 :
    m7bblo_10bba_odBoxOk 5
      ⟨1181, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_73 :
    m7bblo_10bba_odBoxOk 5
      ⟨1245, 1309, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_74 :
    m7bblo_10bba_odBoxOk 5
      ⟨1309, 1373, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_75 :
    m7bblo_10bba_odBoxOk 5
      ⟨1373, 1501, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_76 :
    m7bblo_10bba_odBoxOk 5
      ⟨1501, 1629, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_77 :
    m7bblo_10bba_odBoxOk 5
      ⟨1629, 1757, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_78 :
    m7bblo_10bba_odBoxOk 5
      ⟨1757, 1885, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_79 :
    m7bblo_10bba_odBoxOk 5
      ⟨1885, 2013, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_80 :
    m7bblo_10bba_odBoxOk 5
      ⟨2013, 2141, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_81 :
    m7bblo_10bba_odBoxOk 5
      ⟨2141, 2269, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_82 :
    m7bblo_10bba_odBoxOk 5
      ⟨2269, 2525, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_83 :
    m7bblo_10bba_odBoxOk 5
      ⟨2525, 2781, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_84 :
    m7bblo_10bba_odBoxOk 5
      ⟨2781, 3037, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_85 :
    m7bblo_10bba_odBoxOk 5
      ⟨3037, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 5
      48 1
      637 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 5
      48 1
      6 1 (m7bblo_10bba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_59 <|
  hr
private theorem m7bblo_10bba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 5
      48 1
      637 64 m7bblo_10bba_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od5_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_10bba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 5
      48 1
      6 1 m7bblo_10bba_od5_boxes = true :=
  m7bblo_10bba_od5_ok_s0 <|
  m7bblo_10bba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
