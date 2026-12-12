/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17babaaCore

/-!
# Mixed Odd Chunk 9 for `[0.512,0.512375]x[1.28875,1.289375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `m7a_17babaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babaa_od9_0 :
    m7a_17babaa_odBoxOk 9
      ⟨80, 81, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_1 :
    m7a_17babaa_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_2 :
    m7a_17babaa_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_3 :
    m7a_17babaa_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_4 :
    m7a_17babaa_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_5 :
    m7a_17babaa_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_6 :
    m7a_17babaa_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_7 :
    m7a_17babaa_odBoxOk 9
      ⟨168, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_8 :
    m7a_17babaa_odBoxOk 9
      ⟨169, 170, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_9 :
    m7a_17babaa_odBoxOk 9
      ⟨170, 171, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_10 :
    m7a_17babaa_odBoxOk 9
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_11 :
    m7a_17babaa_odBoxOk 9
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_12 :
    m7a_17babaa_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_13 :
    m7a_17babaa_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_14 :
    m7a_17babaa_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_15 :
    m7a_17babaa_odBoxOk 9
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_16 :
    m7a_17babaa_odBoxOk 9
      ⟨177, 179, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_17 :
    m7a_17babaa_odBoxOk 9
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_18 :
    m7a_17babaa_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_19 :
    m7a_17babaa_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_20 :
    m7a_17babaa_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_21 :
    m7a_17babaa_odBoxOk 9
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_22 :
    m7a_17babaa_odBoxOk 9
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_23 :
    m7a_17babaa_odBoxOk 9
      ⟨191, 195, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_24 :
    m7a_17babaa_odBoxOk 9
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_25 :
    m7a_17babaa_odBoxOk 9
      ⟨199, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_26 :
    m7a_17babaa_odBoxOk 9
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_27 :
    m7a_17babaa_odBoxOk 9
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_28 :
    m7a_17babaa_odBoxOk 9
      ⟨211, 215, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_29 :
    m7a_17babaa_odBoxOk 9
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_30 :
    m7a_17babaa_odBoxOk 9
      ⟨219, 223, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_31 :
    m7a_17babaa_odBoxOk 9
      ⟨223, 227, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_32 :
    m7a_17babaa_odBoxOk 9
      ⟨227, 231, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_33 :
    m7a_17babaa_odBoxOk 9
      ⟨231, 239, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_34 :
    m7a_17babaa_odBoxOk 9
      ⟨239, 247, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_35 :
    m7a_17babaa_odBoxOk 9
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_36 :
    m7a_17babaa_odBoxOk 9
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_37 :
    m7a_17babaa_odBoxOk 9
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_38 :
    m7a_17babaa_odBoxOk 9
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_39 :
    m7a_17babaa_odBoxOk 9
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_40 :
    m7a_17babaa_odBoxOk 9
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_41 :
    m7a_17babaa_odBoxOk 9
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_42 :
    m7a_17babaa_odBoxOk 9
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_43 :
    m7a_17babaa_odBoxOk 9
      ⟨311, 319, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_44 :
    m7a_17babaa_odBoxOk 9
      ⟨319, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_45 :
    m7a_17babaa_odBoxOk 9
      ⟨327, 343, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_46 :
    m7a_17babaa_odBoxOk 9
      ⟨343, 359, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_47 :
    m7a_17babaa_odBoxOk 9
      ⟨359, 375, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_48 :
    m7a_17babaa_odBoxOk 9
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_49 :
    m7a_17babaa_odBoxOk 9
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_50 :
    m7a_17babaa_odBoxOk 9
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_51 :
    m7a_17babaa_odBoxOk 9
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_52 :
    m7a_17babaa_odBoxOk 9
      ⟨439, 455, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_53 :
    m7a_17babaa_odBoxOk 9
      ⟨455, 471, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_54 :
    m7a_17babaa_odBoxOk 9
      ⟨471, 487, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_55 :
    m7a_17babaa_odBoxOk 9
      ⟨487, 503, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_56 :
    m7a_17babaa_odBoxOk 9
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_57 :
    m7a_17babaa_odBoxOk 9
      ⟨519, 551, 16, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_58 :
    m7a_17babaa_odBoxOk 9
      ⟨551, 583, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_59 :
    m7a_17babaa_odBoxOk 9
      ⟨583, 615, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_60 :
    m7a_17babaa_odBoxOk 9
      ⟨615, 647, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_61 :
    m7a_17babaa_odBoxOk 9
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_62 :
    m7a_17babaa_odBoxOk 9
      ⟨679, 711, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_63 :
    m7a_17babaa_odBoxOk 9
      ⟨1422, 1479, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od9_64 :
    m7a_17babaa_odBoxOk 9
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 9
      48 1 10 1 m7a_17babaa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od10_0 :
    m7a_17babaa_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_1 :
    m7a_17babaa_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_2 :
    m7a_17babaa_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_3 :
    m7a_17babaa_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_4 :
    m7a_17babaa_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_5 :
    m7a_17babaa_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_6 :
    m7a_17babaa_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_7 :
    m7a_17babaa_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_8 :
    m7a_17babaa_odBoxOk 10
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_9 :
    m7a_17babaa_odBoxOk 10
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_10 :
    m7a_17babaa_odBoxOk 10
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_11 :
    m7a_17babaa_odBoxOk 10
      ⟨99, 101, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_12 :
    m7a_17babaa_odBoxOk 10
      ⟨101, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_13 :
    m7a_17babaa_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_14 :
    m7a_17babaa_odBoxOk 10
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_15 :
    m7a_17babaa_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_16 :
    m7a_17babaa_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_17 :
    m7a_17babaa_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_18 :
    m7a_17babaa_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_19 :
    m7a_17babaa_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_20 :
    m7a_17babaa_odBoxOk 10
      ⟨117, 119, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_21 :
    m7a_17babaa_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_22 :
    m7a_17babaa_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_23 :
    m7a_17babaa_odBoxOk 10
      ⟨123, 127, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_24 :
    m7a_17babaa_odBoxOk 10
      ⟨127, 131, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_25 :
    m7a_17babaa_odBoxOk 10
      ⟨131, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_26 :
    m7a_17babaa_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_27 :
    m7a_17babaa_odBoxOk 10
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_28 :
    m7a_17babaa_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_29 :
    m7a_17babaa_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_30 :
    m7a_17babaa_odBoxOk 10
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_31 :
    m7a_17babaa_odBoxOk 10
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_32 :
    m7a_17babaa_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_33 :
    m7a_17babaa_odBoxOk 10
      ⟨163, 171, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_34 :
    m7a_17babaa_odBoxOk 10
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_35 :
    m7a_17babaa_odBoxOk 10
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_36 :
    m7a_17babaa_odBoxOk 10
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_37 :
    m7a_17babaa_odBoxOk 10
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_38 :
    m7a_17babaa_odBoxOk 10
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_39 :
    m7a_17babaa_odBoxOk 10
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_40 :
    m7a_17babaa_odBoxOk 10
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_41 :
    m7a_17babaa_odBoxOk 10
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_42 :
    m7a_17babaa_odBoxOk 10
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_43 :
    m7a_17babaa_odBoxOk 10
      ⟨243, 259, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_44 :
    m7a_17babaa_odBoxOk 10
      ⟨259, 275, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_45 :
    m7a_17babaa_odBoxOk 10
      ⟨275, 291, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_46 :
    m7a_17babaa_odBoxOk 10
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_47 :
    m7a_17babaa_odBoxOk 10
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_48 :
    m7a_17babaa_odBoxOk 10
      ⟨323, 339, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_49 :
    m7a_17babaa_odBoxOk 10
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_50 :
    m7a_17babaa_odBoxOk 10
      ⟨710, 739, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od10_51 :
    m7a_17babaa_odBoxOk 10
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 10
      48 1 11 1 m7a_17babaa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od10_51 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
