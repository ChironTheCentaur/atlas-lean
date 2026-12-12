/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabaCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t07p_02bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbaba_od6_0 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_1 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨113, 115, 16, 41, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_2 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨115, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_3 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_4 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_5 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_6 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_7 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_8 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_9 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_10 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_11 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_12 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_13 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_14 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨251, 252, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_15 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_16 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_17 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_18 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_19 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_20 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨1016, 1017, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_21 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨2034, 2035, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_22 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨2035, 2036, 256, 47, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_23 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4072, 4073, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_24 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4073, 4075, 512, 47, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_25 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4075, 4077, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_26 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4077, 4079, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_27 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4079, 4083, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_28 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4083, 4087, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_29 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4087, 4095, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_30 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4095, 4103, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_31 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4103, 4111, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_32 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4111, 4119, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_33 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4119, 4135, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_34 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4135, 4151, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_35 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4151, 4167, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_36 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4167, 4183, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_37 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4183, 4199, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_38 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4199, 4231, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_39 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4231, 4263, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_40 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4263, 4295, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_41 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4295, 4327, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_42 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4327, 4359, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_43 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4359, 4391, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_44 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4391, 4423, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_45 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4423, 4455, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_46 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4455, 4487, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_47 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4487, 4551, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_48 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4551, 4615, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_49 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4615, 4679, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_50 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4679, 4743, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_51 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4743, 4807, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_52 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4807, 4871, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_53 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4871, 4935, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_54 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4935, 4999, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_55 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨4999, 5063, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_56 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5063, 5127, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_57 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5127, 5191, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_58 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5191, 5255, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_59 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5255, 5319, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_60 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5319, 5383, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_61 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5383, 5447, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_62 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5447, 5511, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_63 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5511, 5575, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_64 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5575, 5639, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_65 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5639, 5671, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_66 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5671, 5703, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_67 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5703, 5735, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_68 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5735, 5767, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_69 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5767, 5799, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_70 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5799, 5831, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_71 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5831, 5863, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_72 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5863, 5895, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_73 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5895, 5927, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_74 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5927, 5959, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_75 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5959, 5975, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_76 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5975, 5991, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_77 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨5991, 6007, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_78 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6007, 6023, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_79 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6023, 6039, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_80 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6039, 6055, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_81 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6055, 6071, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_82 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6071, 6087, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_83 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6087, 6103, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_84 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6103, 6119, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_85 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6119, 6135, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_86 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6135, 6151, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_87 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6151, 6167, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_88 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6167, 6183, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_89 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6183, 6199, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_90 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6199, 6215, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_91 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6215, 6247, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_92 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6247, 6279, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_93 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6279, 6311, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_94 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6311, 6343, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_95 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6343, 6375, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_96 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6375, 6407, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_97 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6407, 6439, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_98 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6439, 6471, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_99 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6471, 6535, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_100 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6535, 6599, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_101 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6599, 6663, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_102 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6663, 6727, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_103 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6727, 6791, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_104 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6791, 6855, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_105 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6855, 6919, 512, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_106 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6919, 6983, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_107 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨6983, 7047, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_108 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨7047, 7175, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_109 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨7175, 7303, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_110 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨7303, 7431, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_111 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨7431, 7559, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_112 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨7559, 7687, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_113 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨7687, 7815, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_114 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨7815, 7943, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_115 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨7943, 8071, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_116 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨8071, 8199, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_117 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨8199, 8327, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_118 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨8327, 8455, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_119 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨8455, 8711, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_120 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨8711, 8967, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_121 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨8967, 9223, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_122 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨9223, 9479, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_123 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨9479, 9735, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_124 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨9735, 9991, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_125 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨9991, 10247, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_126 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨10247, 10503, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_127 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨10503, 10759, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_128 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨10759, 11015, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_129 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨11015, 11271, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_130 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨11271, 11527, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_131 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨11527, 12039, 512, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_132 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨12039, 12551, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_133 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨12551, 13063, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_134 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨13063, 13575, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_135 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨13575, 14087, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_136 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨14087, 14599, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_137 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨14599, 15111, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_138 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨15111, 15623, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_139 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨15623, 16135, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_140 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨16135, 16647, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_141 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨16647, 17159, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_142 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨17159, 17671, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_143 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨17671, 18183, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_144 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨18183, 18695, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_145 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨18695, 19719, 512, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_146 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨19719, 20743, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_147 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨20743, 21767, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_148 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨21767, 22791, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_149 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨45582, 47367, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_150 :
    m9t07p_02bbaba_odBoxOk 6
      ⟨47367, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 6
      48 1
      5319 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 6
      48 1
      7 1 (m9t07p_02bbaba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_59 <|
  hr
private theorem m9t07p_02bbaba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 6
      48 1
      8711 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 6
      48 1
      5319 512 (m9t07p_02bbaba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_119 <|
  hr
private theorem m9t07p_02bbaba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 6
      48 1
      8711 512 m9t07p_02bbaba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od6_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02bbaba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 6
      48 1
      7 1 m9t07p_02bbaba_od6_boxes = true :=
  m9t07p_02bbaba_od6_ok_s0 <|
  m9t07p_02bbaba_od6_ok_s1 <|
  m9t07p_02bbaba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
