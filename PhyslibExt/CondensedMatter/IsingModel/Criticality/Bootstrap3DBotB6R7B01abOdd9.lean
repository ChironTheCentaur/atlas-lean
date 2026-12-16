/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01abCore

/-!
# Mixed Odd Chunk 9 for `[0.517787,0.517875]x[1.399915,1.39998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `b6r7b_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_01ab_od9_0 :
    b6r7b_01ab_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_1 :
    b6r7b_01ab_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_2 :
    b6r7b_01ab_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_3 :
    b6r7b_01ab_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_4 :
    b6r7b_01ab_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_5 :
    b6r7b_01ab_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_6 :
    b6r7b_01ab_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_7 :
    b6r7b_01ab_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_8 :
    b6r7b_01ab_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_9 :
    b6r7b_01ab_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_10 :
    b6r7b_01ab_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_11 :
    b6r7b_01ab_odBoxOk 9
      ⟨679, 680, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_12 :
    b6r7b_01ab_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_13 :
    b6r7b_01ab_odBoxOk 9
      ⟨681, 683, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_14 :
    b6r7b_01ab_odBoxOk 9
      ⟨683, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_15 :
    b6r7b_01ab_odBoxOk 9
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_16 :
    b6r7b_01ab_odBoxOk 9
      ⟨687, 691, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_17 :
    b6r7b_01ab_odBoxOk 9
      ⟨691, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_18 :
    b6r7b_01ab_odBoxOk 9
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_19 :
    b6r7b_01ab_odBoxOk 9
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_20 :
    b6r7b_01ab_odBoxOk 9
      ⟨703, 711, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_21 :
    b6r7b_01ab_odBoxOk 9
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_22 :
    b6r7b_01ab_odBoxOk 9
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_23 :
    b6r7b_01ab_odBoxOk 9
      ⟨727, 735, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_24 :
    b6r7b_01ab_odBoxOk 9
      ⟨735, 743, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_25 :
    b6r7b_01ab_odBoxOk 9
      ⟨743, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_26 :
    b6r7b_01ab_odBoxOk 9
      ⟨759, 775, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_27 :
    b6r7b_01ab_odBoxOk 9
      ⟨775, 791, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_28 :
    b6r7b_01ab_odBoxOk 9
      ⟨791, 807, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_29 :
    b6r7b_01ab_odBoxOk 9
      ⟨807, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_30 :
    b6r7b_01ab_odBoxOk 9
      ⟨823, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_31 :
    b6r7b_01ab_odBoxOk 9
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_32 :
    b6r7b_01ab_odBoxOk 9
      ⟨855, 887, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_33 :
    b6r7b_01ab_odBoxOk 9
      ⟨887, 919, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_34 :
    b6r7b_01ab_odBoxOk 9
      ⟨919, 951, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_35 :
    b6r7b_01ab_odBoxOk 9
      ⟨951, 983, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_36 :
    b6r7b_01ab_odBoxOk 9
      ⟨983, 1015, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_37 :
    b6r7b_01ab_odBoxOk 9
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_38 :
    b6r7b_01ab_odBoxOk 9
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_39 :
    b6r7b_01ab_odBoxOk 9
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_40 :
    b6r7b_01ab_odBoxOk 9
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_41 :
    b6r7b_01ab_odBoxOk 9
      ⟨1143, 1175, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_42 :
    b6r7b_01ab_odBoxOk 9
      ⟨1175, 1207, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_43 :
    b6r7b_01ab_odBoxOk 9
      ⟨1207, 1239, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_44 :
    b6r7b_01ab_odBoxOk 9
      ⟨1239, 1271, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_45 :
    b6r7b_01ab_odBoxOk 9
      ⟨1271, 1335, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_46 :
    b6r7b_01ab_odBoxOk 9
      ⟨1335, 1399, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_47 :
    b6r7b_01ab_odBoxOk 9
      ⟨1399, 1463, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_48 :
    b6r7b_01ab_odBoxOk 9
      ⟨1463, 1527, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_49 :
    b6r7b_01ab_odBoxOk 9
      ⟨1527, 1591, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_50 :
    b6r7b_01ab_odBoxOk 9
      ⟨1591, 1655, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_51 :
    b6r7b_01ab_odBoxOk 9
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_52 :
    b6r7b_01ab_odBoxOk 9
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_53 :
    b6r7b_01ab_odBoxOk 9
      ⟨1783, 1847, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_54 :
    b6r7b_01ab_odBoxOk 9
      ⟨1847, 1911, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_55 :
    b6r7b_01ab_odBoxOk 9
      ⟨1911, 1975, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_56 :
    b6r7b_01ab_odBoxOk 9
      ⟨1975, 2039, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_57 :
    b6r7b_01ab_odBoxOk 9
      ⟨2039, 2103, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_58 :
    b6r7b_01ab_odBoxOk 9
      ⟨2103, 2231, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_59 :
    b6r7b_01ab_odBoxOk 9
      ⟨2231, 2359, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_60 :
    b6r7b_01ab_odBoxOk 9
      ⟨2359, 2487, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_61 :
    b6r7b_01ab_odBoxOk 9
      ⟨2487, 2615, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_62 :
    b6r7b_01ab_odBoxOk 9
      ⟨2615, 2743, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_63 :
    b6r7b_01ab_odBoxOk 9
      ⟨2743, 2871, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od9_64 :
    b6r7b_01ab_odBoxOk 9
      ⟨2871, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 9
      48 1 10 1 b6r7b_01ab_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01ab_od10_0 :
    b6r7b_01ab_odBoxOk 10
      ⟨44, 45, 4, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_1 :
    b6r7b_01ab_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_2 :
    b6r7b_01ab_odBoxOk 10
      ⟨91, 92, 8, 37, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_3 :
    b6r7b_01ab_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_4 :
    b6r7b_01ab_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_5 :
    b6r7b_01ab_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_6 :
    b6r7b_01ab_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_7 :
    b6r7b_01ab_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_8 :
    b6r7b_01ab_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_9 :
    b6r7b_01ab_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_10 :
    b6r7b_01ab_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_11 :
    b6r7b_01ab_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_12 :
    b6r7b_01ab_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_13 :
    b6r7b_01ab_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_14 :
    b6r7b_01ab_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_15 :
    b6r7b_01ab_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_16 :
    b6r7b_01ab_odBoxOk 10
      ⟨105, 106, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_17 :
    b6r7b_01ab_odBoxOk 10
      ⟨53, 54, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_18 :
    b6r7b_01ab_odBoxOk 10
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_19 :
    b6r7b_01ab_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_20 :
    b6r7b_01ab_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_21 :
    b6r7b_01ab_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_22 :
    b6r7b_01ab_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_23 :
    b6r7b_01ab_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_24 :
    b6r7b_01ab_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_25 :
    b6r7b_01ab_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_26 :
    b6r7b_01ab_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_27 :
    b6r7b_01ab_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_28 :
    b6r7b_01ab_odBoxOk 10
      ⟨32, 33, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_29 :
    b6r7b_01ab_odBoxOk 10
      ⟨33, 34, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_30 :
    b6r7b_01ab_odBoxOk 10
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_31 :
    b6r7b_01ab_odBoxOk 10
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_32 :
    b6r7b_01ab_odBoxOk 10
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_33 :
    b6r7b_01ab_odBoxOk 10
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_34 :
    b6r7b_01ab_odBoxOk 10
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_35 :
    b6r7b_01ab_odBoxOk 10
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_36 :
    b6r7b_01ab_odBoxOk 10
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_37 :
    b6r7b_01ab_odBoxOk 10
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_38 :
    b6r7b_01ab_odBoxOk 10
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_39 :
    b6r7b_01ab_odBoxOk 10
      ⟨43, 45, 2, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_40 :
    b6r7b_01ab_odBoxOk 10
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_41 :
    b6r7b_01ab_odBoxOk 10
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_42 :
    b6r7b_01ab_odBoxOk 10
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_43 :
    b6r7b_01ab_odBoxOk 10
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_44 :
    b6r7b_01ab_odBoxOk 10
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_45 :
    b6r7b_01ab_odBoxOk 10
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_46 :
    b6r7b_01ab_odBoxOk 10
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_47 :
    b6r7b_01ab_odBoxOk 10
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_48 :
    b6r7b_01ab_odBoxOk 10
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_49 :
    b6r7b_01ab_odBoxOk 10
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_50 :
    b6r7b_01ab_odBoxOk 10
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_51 :
    b6r7b_01ab_odBoxOk 10
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_52 :
    b6r7b_01ab_odBoxOk 10
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_53 :
    b6r7b_01ab_odBoxOk 10
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_54 :
    b6r7b_01ab_odBoxOk 10
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_55 :
    b6r7b_01ab_odBoxOk 10
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_56 :
    b6r7b_01ab_odBoxOk 10
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_57 :
    b6r7b_01ab_odBoxOk 10
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od10_58 :
    b6r7b_01ab_odBoxOk 10
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 10
      48 1 11 1 b6r7b_01ab_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od10_58 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
