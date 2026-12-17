/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbbCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [0.8938, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB13bbb_ev2_0 :
    lm3LoB13bbb_evBoxOk 2 ⟨768, 769, 256, 15, 7, 2⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_1 :
    lm3LoB13bbb_evBoxOk 2 ⟨769, 771, 256, 11, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_2 :
    lm3LoB13bbb_evBoxOk 2 ⟨771, 775, 256, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_3 :
    lm3LoB13bbb_evBoxOk 2 ⟨775, 783, 256, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_4 :
    lm3LoB13bbb_evBoxOk 2 ⟨783, 799, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_5 :
    lm3LoB13bbb_evBoxOk 2 ⟨799, 831, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_6 :
    lm3LoB13bbb_evBoxOk 2 ⟨831, 863, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_7 :
    lm3LoB13bbb_evBoxOk 2 ⟨863, 895, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_8 :
    lm3LoB13bbb_evBoxOk 2 ⟨895, 927, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_9 :
    lm3LoB13bbb_evBoxOk 2 ⟨927, 991, 256, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_10 :
    lm3LoB13bbb_evBoxOk 2 ⟨991, 1055, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_11 :
    lm3LoB13bbb_evBoxOk 2 ⟨1055, 1119, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_12 :
    lm3LoB13bbb_evBoxOk 2 ⟨1119, 1183, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_13 :
    lm3LoB13bbb_evBoxOk 2 ⟨1183, 1215, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_14 :
    lm3LoB13bbb_evBoxOk 2 ⟨1215, 1247, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_15 :
    lm3LoB13bbb_evBoxOk 2 ⟨1247, 1279, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_16 :
    lm3LoB13bbb_evBoxOk 2 ⟨1279, 1311, 256, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_17 :
    lm3LoB13bbb_evBoxOk 2 ⟨1311, 1327, 256, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_18 :
    lm3LoB13bbb_evBoxOk 2 ⟨1327, 1343, 256, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_19 :
    lm3LoB13bbb_evBoxOk 2 ⟨1343, 1351, 256, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_20 :
    lm3LoB13bbb_evBoxOk 2 ⟨1351, 1359, 256, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_21 :
    lm3LoB13bbb_evBoxOk 2 ⟨1359, 1367, 256, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_22 :
    lm3LoB13bbb_evBoxOk 2 ⟨1367, 1383, 256, 10, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_23 :
    lm3LoB13bbb_evBoxOk 2 ⟨1383, 1399, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_24 :
    lm3LoB13bbb_evBoxOk 2 ⟨1399, 1415, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_25 :
    lm3LoB13bbb_evBoxOk 2 ⟨1415, 1447, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_26 :
    lm3LoB13bbb_evBoxOk 2 ⟨1447, 1479, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_27 :
    lm3LoB13bbb_evBoxOk 2 ⟨1479, 1511, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_28 :
    lm3LoB13bbb_evBoxOk 2 ⟨1511, 1575, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_29 :
    lm3LoB13bbb_evBoxOk 2 ⟨1575, 1639, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_30 :
    lm3LoB13bbb_evBoxOk 2 ⟨1639, 1703, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_31 :
    lm3LoB13bbb_evBoxOk 2 ⟨1703, 1767, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_32 :
    lm3LoB13bbb_evBoxOk 2 ⟨1767, 1895, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_33 :
    lm3LoB13bbb_evBoxOk 2 ⟨1895, 2023, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_34 :
    lm3LoB13bbb_evBoxOk 2 ⟨2023, 2151, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_35 :
    lm3LoB13bbb_evBoxOk 2 ⟨2151, 2279, 256, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_36 :
    lm3LoB13bbb_evBoxOk 2 ⟨2279, 2407, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_37 :
    lm3LoB13bbb_evBoxOk 2 ⟨2407, 2535, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_38 :
    lm3LoB13bbb_evBoxOk 2 ⟨2535, 2663, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_39 :
    lm3LoB13bbb_evBoxOk 2 ⟨2663, 2791, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_40 :
    lm3LoB13bbb_evBoxOk 2 ⟨2791, 3047, 256, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_41 :
    lm3LoB13bbb_evBoxOk 2 ⟨3047, 3303, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_42 :
    lm3LoB13bbb_evBoxOk 2 ⟨3303, 3559, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_43 :
    lm3LoB13bbb_evBoxOk 2 ⟨3559, 3815, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_44 :
    lm3LoB13bbb_evBoxOk 2 ⟨3815, 4071, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_45 :
    lm3LoB13bbb_evBoxOk 2 ⟨4071, 4327, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_46 :
    lm3LoB13bbb_evBoxOk 2 ⟨4327, 4583, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_47 :
    lm3LoB13bbb_evBoxOk 2 ⟨4583, 4839, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_48 :
    lm3LoB13bbb_evBoxOk 2 ⟨4839, 5095, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_49 :
    lm3LoB13bbb_evBoxOk 2 ⟨5095, 5351, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_50 :
    lm3LoB13bbb_evBoxOk 2 ⟨5351, 5863, 256, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev2_51 :
    lm3LoB13bbb_evBoxOk 2 ⟨5863, 6144, 256, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_m11 lm3LoB13bbb_m12 lm3LoB13bbb_m22
      lm3LoB13bbb_m11Col lm3LoB13bbb_m12Col lm3LoB13bbb_m22Col
      lm3LoB13bbb_hsI lm3LoB13bbb_hσI lm3LoB13bbb_heI
      2 24 1 3 1 lm3LoB13bbb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev2_51 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
