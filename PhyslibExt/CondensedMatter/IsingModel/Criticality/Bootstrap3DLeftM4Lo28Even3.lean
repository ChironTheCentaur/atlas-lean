/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo28Core

/-!
# Mixed Even Chunk 3 for `[0.508,0.509]x[1.15,1.1575]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4lo_28` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_28_ev6_0 :
    m4lo_28_evBoxOk 6 ⟨448, 449, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_1 :
    m4lo_28_evBoxOk 6 ⟨449, 451, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_2 :
    m4lo_28_evBoxOk 6 ⟨451, 455, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_3 :
    m4lo_28_evBoxOk 6 ⟨455, 459, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_4 :
    m4lo_28_evBoxOk 6 ⟨459, 463, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_5 :
    m4lo_28_evBoxOk 6 ⟨463, 467, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_6 :
    m4lo_28_evBoxOk 6 ⟨467, 471, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_7 :
    m4lo_28_evBoxOk 6 ⟨471, 475, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_8 :
    m4lo_28_evBoxOk 6 ⟨475, 479, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_9 :
    m4lo_28_evBoxOk 6 ⟨479, 483, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_10 :
    m4lo_28_evBoxOk 6 ⟨483, 487, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_11 :
    m4lo_28_evBoxOk 6 ⟨487, 491, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_12 :
    m4lo_28_evBoxOk 6 ⟨491, 495, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_13 :
    m4lo_28_evBoxOk 6 ⟨495, 499, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_14 :
    m4lo_28_evBoxOk 6 ⟨499, 503, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_15 :
    m4lo_28_evBoxOk 6 ⟨503, 507, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_16 :
    m4lo_28_evBoxOk 6 ⟨507, 511, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_17 :
    m4lo_28_evBoxOk 6 ⟨511, 519, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_18 :
    m4lo_28_evBoxOk 6 ⟨519, 527, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_19 :
    m4lo_28_evBoxOk 6 ⟨527, 535, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_20 :
    m4lo_28_evBoxOk 6 ⟨535, 543, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_21 :
    m4lo_28_evBoxOk 6 ⟨543, 551, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_22 :
    m4lo_28_evBoxOk 6 ⟨551, 559, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_23 :
    m4lo_28_evBoxOk 6 ⟨559, 567, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_24 :
    m4lo_28_evBoxOk 6 ⟨567, 575, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_25 :
    m4lo_28_evBoxOk 6 ⟨575, 583, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_26 :
    m4lo_28_evBoxOk 6 ⟨583, 591, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_27 :
    m4lo_28_evBoxOk 6 ⟨591, 599, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_28 :
    m4lo_28_evBoxOk 6 ⟨599, 607, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_29 :
    m4lo_28_evBoxOk 6 ⟨607, 615, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_30 :
    m4lo_28_evBoxOk 6 ⟨615, 623, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_31 :
    m4lo_28_evBoxOk 6 ⟨623, 631, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_32 :
    m4lo_28_evBoxOk 6 ⟨631, 647, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_33 :
    m4lo_28_evBoxOk 6 ⟨647, 663, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_34 :
    m4lo_28_evBoxOk 6 ⟨663, 679, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_35 :
    m4lo_28_evBoxOk 6 ⟨679, 695, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_36 :
    m4lo_28_evBoxOk 6 ⟨695, 711, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_37 :
    m4lo_28_evBoxOk 6 ⟨711, 727, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_38 :
    m4lo_28_evBoxOk 6 ⟨727, 743, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_39 :
    m4lo_28_evBoxOk 6 ⟨743, 759, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_40 :
    m4lo_28_evBoxOk 6 ⟨759, 775, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_41 :
    m4lo_28_evBoxOk 6 ⟨775, 791, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_42 :
    m4lo_28_evBoxOk 6 ⟨791, 807, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_43 :
    m4lo_28_evBoxOk 6 ⟨807, 823, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_44 :
    m4lo_28_evBoxOk 6 ⟨823, 839, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_45 :
    m4lo_28_evBoxOk 6 ⟨839, 871, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_46 :
    m4lo_28_evBoxOk 6 ⟨871, 903, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_47 :
    m4lo_28_evBoxOk 6 ⟨903, 935, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_48 :
    m4lo_28_evBoxOk 6 ⟨935, 967, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_49 :
    m4lo_28_evBoxOk 6 ⟨967, 999, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_50 :
    m4lo_28_evBoxOk 6 ⟨999, 1031, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_51 :
    m4lo_28_evBoxOk 6 ⟨1031, 1063, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_52 :
    m4lo_28_evBoxOk 6 ⟨1063, 1095, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_53 :
    m4lo_28_evBoxOk 6 ⟨1095, 1127, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_54 :
    m4lo_28_evBoxOk 6 ⟨1127, 1159, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_55 :
    m4lo_28_evBoxOk 6 ⟨1159, 1191, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_56 :
    m4lo_28_evBoxOk 6 ⟨1191, 1223, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_57 :
    m4lo_28_evBoxOk 6 ⟨1223, 1255, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_58 :
    m4lo_28_evBoxOk 6 ⟨1255, 1287, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_59 :
    m4lo_28_evBoxOk 6 ⟨1287, 1319, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_60 :
    m4lo_28_evBoxOk 6 ⟨1319, 1383, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_61 :
    m4lo_28_evBoxOk 6 ⟨1383, 1447, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_62 :
    m4lo_28_evBoxOk 6 ⟨1447, 1511, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_63 :
    m4lo_28_evBoxOk 6 ⟨1511, 1575, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_64 :
    m4lo_28_evBoxOk 6 ⟨1575, 1639, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_65 :
    m4lo_28_evBoxOk 6 ⟨1639, 1703, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_66 :
    m4lo_28_evBoxOk 6 ⟨1703, 1767, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_67 :
    m4lo_28_evBoxOk 6 ⟨1767, 1831, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_68 :
    m4lo_28_evBoxOk 6 ⟨1831, 1895, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_69 :
    m4lo_28_evBoxOk 6 ⟨1895, 1959, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_70 :
    m4lo_28_evBoxOk 6 ⟨1959, 2023, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_71 :
    m4lo_28_evBoxOk 6 ⟨2023, 2087, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_72 :
    m4lo_28_evBoxOk 6 ⟨2087, 2151, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_73 :
    m4lo_28_evBoxOk 6 ⟨2151, 2215, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_74 :
    m4lo_28_evBoxOk 6 ⟨2215, 2279, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_75 :
    m4lo_28_evBoxOk 6 ⟨2279, 2343, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_76 :
    m4lo_28_evBoxOk 6 ⟨2343, 2407, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_77 :
    m4lo_28_evBoxOk 6 ⟨2407, 2535, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev6_78 :
    m4lo_28_evBoxOk 6 ⟨2535, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4lo_28_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_28_m11 m4lo_28_m12 m4lo_28_m22
      m4lo_28_m11Col m4lo_28_m12Col m4lo_28_m22Col
      m4lo_28_hsI m4lo_28_hσI m4lo_28_heI
      6 40 1 7 1 m4lo_28_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev6_78 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
