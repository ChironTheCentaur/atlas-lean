/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaCore

/-!
# Mixed Odd Chunk 7 for `[0.517613,0.5177]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6sh_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bba_od7_0 :
    b6sh_07bba_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_1 :
    b6sh_07bba_odBoxOk 7
      ⟨129, 131, 16, 40, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_2 :
    b6sh_07bba_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_3 :
    b6sh_07bba_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_4 :
    b6sh_07bba_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_5 :
    b6sh_07bba_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_6 :
    b6sh_07bba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_7 :
    b6sh_07bba_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_8 :
    b6sh_07bba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_9 :
    b6sh_07bba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_10 :
    b6sh_07bba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_11 :
    b6sh_07bba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_12 :
    b6sh_07bba_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_13 :
    b6sh_07bba_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_14 :
    b6sh_07bba_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_15 :
    b6sh_07bba_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_16 :
    b6sh_07bba_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_17 :
    b6sh_07bba_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_18 :
    b6sh_07bba_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_19 :
    b6sh_07bba_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_20 :
    b6sh_07bba_odBoxOk 7
      ⟨1130, 1131, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_21 :
    b6sh_07bba_odBoxOk 7
      ⟨1131, 1132, 128, 40, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_22 :
    b6sh_07bba_odBoxOk 7
      ⟨2264, 2265, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_23 :
    b6sh_07bba_odBoxOk 7
      ⟨2265, 2267, 256, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_24 :
    b6sh_07bba_odBoxOk 7
      ⟨2267, 2269, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_25 :
    b6sh_07bba_odBoxOk 7
      ⟨2269, 2271, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_26 :
    b6sh_07bba_odBoxOk 7
      ⟨2271, 2275, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_27 :
    b6sh_07bba_odBoxOk 7
      ⟨2275, 2279, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_28 :
    b6sh_07bba_odBoxOk 7
      ⟨2279, 2283, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_29 :
    b6sh_07bba_odBoxOk 7
      ⟨2283, 2291, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_30 :
    b6sh_07bba_odBoxOk 7
      ⟨2291, 2299, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_31 :
    b6sh_07bba_odBoxOk 7
      ⟨2299, 2307, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_32 :
    b6sh_07bba_odBoxOk 7
      ⟨2307, 2315, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_33 :
    b6sh_07bba_odBoxOk 7
      ⟨2315, 2331, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_34 :
    b6sh_07bba_odBoxOk 7
      ⟨2331, 2347, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_35 :
    b6sh_07bba_odBoxOk 7
      ⟨2347, 2363, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_36 :
    b6sh_07bba_odBoxOk 7
      ⟨2363, 2379, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_37 :
    b6sh_07bba_odBoxOk 7
      ⟨2379, 2395, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_38 :
    b6sh_07bba_odBoxOk 7
      ⟨2395, 2427, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_39 :
    b6sh_07bba_odBoxOk 7
      ⟨2427, 2459, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_40 :
    b6sh_07bba_odBoxOk 7
      ⟨2459, 2491, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_41 :
    b6sh_07bba_odBoxOk 7
      ⟨2491, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_42 :
    b6sh_07bba_odBoxOk 7
      ⟨2523, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_43 :
    b6sh_07bba_odBoxOk 7
      ⟨2555, 2587, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_44 :
    b6sh_07bba_odBoxOk 7
      ⟨2587, 2619, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_45 :
    b6sh_07bba_odBoxOk 7
      ⟨2619, 2651, 256, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_46 :
    b6sh_07bba_odBoxOk 7
      ⟨2651, 2715, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_47 :
    b6sh_07bba_odBoxOk 7
      ⟨2715, 2779, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_48 :
    b6sh_07bba_odBoxOk 7
      ⟨2779, 2843, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_49 :
    b6sh_07bba_odBoxOk 7
      ⟨2843, 2907, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_50 :
    b6sh_07bba_odBoxOk 7
      ⟨2907, 2971, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_51 :
    b6sh_07bba_odBoxOk 7
      ⟨2971, 3035, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_52 :
    b6sh_07bba_odBoxOk 7
      ⟨3035, 3099, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_53 :
    b6sh_07bba_odBoxOk 7
      ⟨3099, 3163, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_54 :
    b6sh_07bba_odBoxOk 7
      ⟨3163, 3227, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_55 :
    b6sh_07bba_odBoxOk 7
      ⟨3227, 3291, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_56 :
    b6sh_07bba_odBoxOk 7
      ⟨3291, 3355, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_57 :
    b6sh_07bba_odBoxOk 7
      ⟨3355, 3419, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_58 :
    b6sh_07bba_odBoxOk 7
      ⟨3419, 3547, 256, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_59 :
    b6sh_07bba_odBoxOk 7
      ⟨3547, 3675, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_60 :
    b6sh_07bba_odBoxOk 7
      ⟨3675, 3803, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_61 :
    b6sh_07bba_odBoxOk 7
      ⟨3803, 3931, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_62 :
    b6sh_07bba_odBoxOk 7
      ⟨3931, 4059, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_63 :
    b6sh_07bba_odBoxOk 7
      ⟨4059, 4187, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_64 :
    b6sh_07bba_odBoxOk 7
      ⟨4187, 4315, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_65 :
    b6sh_07bba_odBoxOk 7
      ⟨4315, 4443, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_66 :
    b6sh_07bba_odBoxOk 7
      ⟨4443, 4571, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_67 :
    b6sh_07bba_odBoxOk 7
      ⟨4571, 4699, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_68 :
    b6sh_07bba_odBoxOk 7
      ⟨4699, 4827, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_69 :
    b6sh_07bba_odBoxOk 7
      ⟨4827, 4955, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_70 :
    b6sh_07bba_odBoxOk 7
      ⟨4955, 5083, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_71 :
    b6sh_07bba_odBoxOk 7
      ⟨5083, 5211, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_72 :
    b6sh_07bba_odBoxOk 7
      ⟨5211, 5339, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_73 :
    b6sh_07bba_odBoxOk 7
      ⟨5339, 5595, 256, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_74 :
    b6sh_07bba_odBoxOk 7
      ⟨5595, 5851, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_75 :
    b6sh_07bba_odBoxOk 7
      ⟨5851, 6107, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_76 :
    b6sh_07bba_odBoxOk 7
      ⟨6107, 6363, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_77 :
    b6sh_07bba_odBoxOk 7
      ⟨6363, 6619, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_78 :
    b6sh_07bba_odBoxOk 7
      ⟨6619, 6875, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_79 :
    b6sh_07bba_odBoxOk 7
      ⟨6875, 7131, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_80 :
    b6sh_07bba_odBoxOk 7
      ⟨7131, 7387, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_81 :
    b6sh_07bba_odBoxOk 7
      ⟨7387, 7643, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_82 :
    b6sh_07bba_odBoxOk 7
      ⟨7643, 7899, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_83 :
    b6sh_07bba_odBoxOk 7
      ⟨7899, 8155, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_84 :
    b6sh_07bba_odBoxOk 7
      ⟨8155, 8411, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_85 :
    b6sh_07bba_odBoxOk 7
      ⟨8411, 8667, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_86 :
    b6sh_07bba_odBoxOk 7
      ⟨8667, 8923, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_87 :
    b6sh_07bba_odBoxOk 7
      ⟨8923, 9179, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_88 :
    b6sh_07bba_odBoxOk 7
      ⟨9179, 9691, 256, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_89 :
    b6sh_07bba_odBoxOk 7
      ⟨9691, 10203, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_90 :
    b6sh_07bba_odBoxOk 7
      ⟨10203, 10715, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_91 :
    b6sh_07bba_odBoxOk 7
      ⟨10715, 11227, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_92 :
    b6sh_07bba_odBoxOk 7
      ⟨11227, 11739, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_93 :
    b6sh_07bba_odBoxOk 7
      ⟨11739, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_pPos b6sh_07bba_pNeg b6sh_07bba_pPosCol b6sh_07bba_pNegCol
      41409 41416 111820 111830 80000 7
      48 1
      3675 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_pPos b6sh_07bba_pNeg b6sh_07bba_pPosCol b6sh_07bba_pNegCol
      41409 41416 111820 111830 80000 7
      48 1
      8 1 (b6sh_07bba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_59 <|
  hr
private theorem b6sh_07bba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_pPos b6sh_07bba_pNeg b6sh_07bba_pPosCol b6sh_07bba_pNegCol
      41409 41416 111820 111830 80000 7
      48 1
      3675 256 b6sh_07bba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_od7_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_pPos b6sh_07bba_pNeg b6sh_07bba_pPosCol b6sh_07bba_pNegCol
      41409 41416 111820 111830 80000 7
      48 1
      8 1 b6sh_07bba_od7_boxes = true :=
  b6sh_07bba_od7_ok_s0 <|
  b6sh_07bba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
