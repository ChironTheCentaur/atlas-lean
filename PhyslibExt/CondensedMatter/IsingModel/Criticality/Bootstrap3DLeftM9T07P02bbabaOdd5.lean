/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabaCore

/-!
# Mixed Odd Chunk 5 for `[0.516875,0.517]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t07p_02bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbaba_od5_0 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_1 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_2 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_3 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_4 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_5 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_6 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_7 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_8 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_9 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_10 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_11 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_12 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_13 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_14 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_15 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨414, 415, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_16 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨830, 831, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_17 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_18 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨832, 833, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_19 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨833, 834, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_20 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1668, 1669, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_21 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1669, 1670, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_22 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1670, 1671, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_23 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1671, 1672, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_24 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1672, 1673, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_25 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1673, 1674, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_26 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1674, 1675, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_27 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1675, 1676, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_28 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1676, 1677, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_29 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1677, 1678, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_30 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1678, 1679, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_31 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨1679, 1680, 256, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_32 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3360, 3361, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_33 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3361, 3362, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_34 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3362, 3363, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_35 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3363, 3364, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_36 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3364, 3365, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_37 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3365, 3366, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_38 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3366, 3367, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_39 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3367, 3368, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_40 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3368, 3369, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_41 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3369, 3371, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_42 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3371, 3373, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_43 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3373, 3375, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_44 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3375, 3377, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_45 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3377, 3379, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_46 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3379, 3381, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_47 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3381, 3383, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_48 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3383, 3385, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_49 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3385, 3387, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_50 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3387, 3389, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_51 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3389, 3391, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_52 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3391, 3393, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_53 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3393, 3395, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_54 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3395, 3397, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_55 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3397, 3399, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_56 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3399, 3403, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_57 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3403, 3407, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_58 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3407, 3411, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_59 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3411, 3415, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_60 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3415, 3419, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_61 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3419, 3423, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_62 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3423, 3427, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_63 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3427, 3431, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_64 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3431, 3435, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_65 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3435, 3439, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_66 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3439, 3443, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_67 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3443, 3447, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_68 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3447, 3451, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_69 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3451, 3455, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_70 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3455, 3459, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_71 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3459, 3463, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_72 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3463, 3467, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_73 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3467, 3471, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_74 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3471, 3475, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_75 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3475, 3479, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_76 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3479, 3483, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_77 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3483, 3487, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_78 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3487, 3491, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_79 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3491, 3495, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_80 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3495, 3499, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_81 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3499, 3503, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_82 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3503, 3507, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_83 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3507, 3511, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_84 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3511, 3515, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_85 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3515, 3519, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_86 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3519, 3523, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_87 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3523, 3525, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_88 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3525, 3527, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_89 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3527, 3529, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_90 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3529, 3531, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_91 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3531, 3533, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_92 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3533, 3535, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_93 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3535, 3537, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_94 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3537, 3539, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_95 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3539, 3541, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_96 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3541, 3543, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_97 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3543, 3545, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_98 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3545, 3547, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_99 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3547, 3549, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_100 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3549, 3551, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_101 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3551, 3553, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_102 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3553, 3555, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_103 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3555, 3557, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_104 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3557, 3559, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_105 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3559, 3561, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_106 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3561, 3563, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_107 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3563, 3565, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_108 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3565, 3567, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_109 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3567, 3569, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_110 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3569, 3573, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_111 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3573, 3577, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_112 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3577, 3581, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_113 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3581, 3585, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_114 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3585, 3589, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_115 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3589, 3593, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_116 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3593, 3597, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_117 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3597, 3601, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_118 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3601, 3605, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_119 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3605, 3609, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_120 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3609, 3617, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_121 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3617, 3625, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_122 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3625, 3633, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_123 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3633, 3641, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_124 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3641, 3649, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_125 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3649, 3657, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_126 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3657, 3665, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_127 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3665, 3673, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_128 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3673, 3681, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_129 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3681, 3689, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_130 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3689, 3705, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_131 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3705, 3721, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_132 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3721, 3737, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_133 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3737, 3753, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_134 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3753, 3769, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_135 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3769, 3785, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_136 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3785, 3801, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_137 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3801, 3817, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_138 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3817, 3833, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_139 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3833, 3849, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_140 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3849, 3881, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_141 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3881, 3913, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_142 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3913, 3945, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_143 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3945, 3977, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_144 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨3977, 4009, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_145 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4009, 4041, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_146 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4041, 4073, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_147 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4073, 4105, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_148 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4105, 4137, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_149 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4137, 4169, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_150 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4169, 4233, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_151 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4233, 4297, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_152 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4297, 4361, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_153 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4361, 4425, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_154 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4425, 4489, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_155 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4489, 4553, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_156 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4553, 4617, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_157 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4617, 4681, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_158 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4681, 4745, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_159 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4745, 4809, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_160 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4809, 4873, 512, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_161 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4873, 4937, 512, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_162 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨4937, 5065, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_163 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨5065, 5193, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_164 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨5193, 5321, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_165 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨5321, 5449, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_166 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨5449, 5577, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_167 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨5577, 5705, 512, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_168 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨5705, 5833, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_169 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨5833, 5961, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_170 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨5961, 6089, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_171 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨6089, 6217, 512, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_172 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨6217, 6345, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_173 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨6345, 6473, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_174 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨6473, 6601, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_175 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨6601, 6729, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_176 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨6729, 6857, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_177 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨6857, 7113, 512, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_178 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨7113, 7369, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_179 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨7369, 7625, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_180 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨7625, 7881, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_181 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨7881, 8137, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_182 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨8137, 8393, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_183 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨8393, 8649, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_184 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨8649, 8905, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_185 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨8905, 9161, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_186 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨9161, 9417, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_187 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨9417, 9673, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_188 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨9673, 9929, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_189 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨9929, 10185, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_190 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨10185, 10441, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_191 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨10441, 10697, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_192 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨10697, 11209, 512, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_193 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨11209, 11721, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_194 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨11721, 12233, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_195 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨12233, 12745, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_196 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨12745, 13257, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_197 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨13257, 13769, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_198 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨13769, 14281, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_199 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨14281, 14793, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_200 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨14793, 15305, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_201 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨15305, 15817, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_202 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨15817, 16329, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_203 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨16329, 16841, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_204 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨16841, 17353, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_205 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨17353, 17865, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_206 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨17865, 18889, 512, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_207 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨18889, 19913, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_208 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨19913, 20937, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_209 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨20937, 21961, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_210 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨21961, 22985, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_211 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨45970, 47561, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_212 :
    m9t07p_02bbaba_odBoxOk 5
      ⟨47561, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 5
      48 1
      3415 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 5
      48 1
      6 1 (m9t07p_02bbaba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_59 <|
  hr
private theorem m9t07p_02bbaba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 5
      48 1
      3609 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 5
      48 1
      3415 512 (m9t07p_02bbaba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_119 <|
  hr
private theorem m9t07p_02bbaba_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 5
      48 1
      7625 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 5
      48 1
      3609 512 (m9t07p_02bbaba_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_179 <|
  hr
private theorem m9t07p_02bbaba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 5
      48 1
      7625 512 m9t07p_02bbaba_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od5_212 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02bbaba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 5
      48 1
      6 1 m9t07p_02bbaba_od5_boxes = true :=
  m9t07p_02bbaba_od5_ok_s0 <|
  m9t07p_02bbaba_od5_ok_s1 <|
  m9t07p_02bbaba_od5_ok_s2 <|
  m9t07p_02bbaba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
