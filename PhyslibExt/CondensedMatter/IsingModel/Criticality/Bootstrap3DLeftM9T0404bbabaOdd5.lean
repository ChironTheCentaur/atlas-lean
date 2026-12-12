/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbabaCore

/-!
# Mixed Odd Chunk 5 for `[0.516875,0.517]x[1.39,1.390125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t04_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbaba_od5_0 :
    m9t04_04bbaba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_1 :
    m9t04_04bbaba_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_2 :
    m9t04_04bbaba_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_3 :
    m9t04_04bbaba_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_4 :
    m9t04_04bbaba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_5 :
    m9t04_04bbaba_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_6 :
    m9t04_04bbaba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_7 :
    m9t04_04bbaba_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_8 :
    m9t04_04bbaba_odBoxOk 5
      ⟨203, 204, 32, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_9 :
    m9t04_04bbaba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_10 :
    m9t04_04bbaba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_11 :
    m9t04_04bbaba_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_12 :
    m9t04_04bbaba_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_13 :
    m9t04_04bbaba_odBoxOk 5
      ⟨824, 825, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_14 :
    m9t04_04bbaba_odBoxOk 5
      ⟨825, 826, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_15 :
    m9t04_04bbaba_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_16 :
    m9t04_04bbaba_odBoxOk 5
      ⟨827, 828, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_17 :
    m9t04_04bbaba_odBoxOk 5
      ⟨828, 829, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_18 :
    m9t04_04bbaba_odBoxOk 5
      ⟨1658, 1659, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_19 :
    m9t04_04bbaba_odBoxOk 5
      ⟨1659, 1660, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_20 :
    m9t04_04bbaba_odBoxOk 5
      ⟨1660, 1661, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_21 :
    m9t04_04bbaba_odBoxOk 5
      ⟨1661, 1662, 256, 48, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_22 :
    m9t04_04bbaba_odBoxOk 5
      ⟨1662, 1663, 256, 48, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_23 :
    m9t04_04bbaba_odBoxOk 5
      ⟨1663, 1664, 256, 48, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_24 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3328, 3329, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_25 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3329, 3330, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_26 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3330, 3331, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_27 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3331, 3332, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_28 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3332, 3333, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_29 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3333, 3334, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_30 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3334, 3335, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_31 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3335, 3337, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_32 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3337, 3339, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_33 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3339, 3341, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_34 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3341, 3343, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_35 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3343, 3345, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_36 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3345, 3347, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_37 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3347, 3349, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_38 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3349, 3351, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_39 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3351, 3355, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_40 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3355, 3359, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_41 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3359, 3363, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_42 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3363, 3367, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_43 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3367, 3371, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_44 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3371, 3375, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_45 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3375, 3379, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_46 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3379, 3383, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_47 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3383, 3387, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_48 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3387, 3391, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_49 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3391, 3395, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_50 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3395, 3399, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_51 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3399, 3403, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_52 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3403, 3411, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_53 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3411, 3419, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_54 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3419, 3427, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_55 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3427, 3435, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_56 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3435, 3443, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_57 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3443, 3451, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_58 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3451, 3459, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_59 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3459, 3467, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_60 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3467, 3475, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_61 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3475, 3483, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_62 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3483, 3487, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_63 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3487, 3491, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_64 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3491, 3495, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_65 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3495, 3499, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_66 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3499, 3503, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_67 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3503, 3507, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_68 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3507, 3511, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_69 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3511, 3515, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_70 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3515, 3519, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_71 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3519, 3523, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_72 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3523, 3527, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_73 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3527, 3531, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_74 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3531, 3535, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_75 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3535, 3537, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_76 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3537, 3539, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_77 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3539, 3541, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_78 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3541, 3543, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_79 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3543, 3545, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_80 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3545, 3547, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_81 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3547, 3549, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_82 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3549, 3551, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_83 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3551, 3553, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_84 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3553, 3555, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_85 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3555, 3557, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_86 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3557, 3559, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_87 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3559, 3561, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_88 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3561, 3563, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_89 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3563, 3565, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_90 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3565, 3567, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_91 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3567, 3569, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_92 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3569, 3571, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_93 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3571, 3575, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_94 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3575, 3579, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_95 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3579, 3583, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_96 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3583, 3587, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_97 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3587, 3591, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_98 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3591, 3595, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_99 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3595, 3599, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_100 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3599, 3607, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_101 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3607, 3615, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_102 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3615, 3623, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_103 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3623, 3631, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_104 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3631, 3639, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_105 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3639, 3647, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_106 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3647, 3655, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_107 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3655, 3671, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_108 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3671, 3687, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_109 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3687, 3703, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_110 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3703, 3719, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_111 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3719, 3735, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_112 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3735, 3751, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_113 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3751, 3767, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_114 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3767, 3783, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_115 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3783, 3815, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_116 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3815, 3847, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_117 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3847, 3879, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_118 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3879, 3911, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_119 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3911, 3943, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_120 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3943, 3975, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_121 :
    m9t04_04bbaba_odBoxOk 5
      ⟨3975, 4007, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_122 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4007, 4039, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_123 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4039, 4103, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_124 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4103, 4167, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_125 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4167, 4231, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_126 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4231, 4295, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_127 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4295, 4359, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_128 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4359, 4423, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_129 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4423, 4487, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_130 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4487, 4551, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_131 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4551, 4615, 512, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_132 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4615, 4743, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_133 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4743, 4871, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_134 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4871, 4999, 512, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_135 :
    m9t04_04bbaba_odBoxOk 5
      ⟨4999, 5127, 512, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_136 :
    m9t04_04bbaba_odBoxOk 5
      ⟨5127, 5255, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_137 :
    m9t04_04bbaba_odBoxOk 5
      ⟨5255, 5383, 512, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_138 :
    m9t04_04bbaba_odBoxOk 5
      ⟨5383, 5511, 512, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_139 :
    m9t04_04bbaba_odBoxOk 5
      ⟨5511, 5639, 512, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_140 :
    m9t04_04bbaba_odBoxOk 5
      ⟨5639, 5767, 512, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_141 :
    m9t04_04bbaba_odBoxOk 5
      ⟨5767, 5895, 512, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_142 :
    m9t04_04bbaba_odBoxOk 5
      ⟨5895, 6023, 512, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_143 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6023, 6151, 512, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_144 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6151, 6407, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_145 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6407, 6663, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_146 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6663, 6919, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_147 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6919, 7175, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_148 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7175, 7431, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_149 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7431, 7687, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_150 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7687, 7943, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_151 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7943, 8199, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_152 :
    m9t04_04bbaba_odBoxOk 5
      ⟨8199, 8455, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_153 :
    m9t04_04bbaba_odBoxOk 5
      ⟨8455, 8711, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_154 :
    m9t04_04bbaba_odBoxOk 5
      ⟨8711, 8967, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_155 :
    m9t04_04bbaba_odBoxOk 5
      ⟨8967, 9223, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_156 :
    m9t04_04bbaba_odBoxOk 5
      ⟨9223, 9479, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_157 :
    m9t04_04bbaba_odBoxOk 5
      ⟨9479, 9735, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_158 :
    m9t04_04bbaba_odBoxOk 5
      ⟨9735, 9991, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_159 :
    m9t04_04bbaba_odBoxOk 5
      ⟨9991, 10247, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_160 :
    m9t04_04bbaba_odBoxOk 5
      ⟨10247, 10759, 512, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_161 :
    m9t04_04bbaba_odBoxOk 5
      ⟨10759, 11271, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_162 :
    m9t04_04bbaba_odBoxOk 5
      ⟨11271, 11783, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_163 :
    m9t04_04bbaba_odBoxOk 5
      ⟨11783, 12295, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_164 :
    m9t04_04bbaba_odBoxOk 5
      ⟨12295, 12807, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_165 :
    m9t04_04bbaba_odBoxOk 5
      ⟨12807, 13319, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_166 :
    m9t04_04bbaba_odBoxOk 5
      ⟨13319, 13831, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_167 :
    m9t04_04bbaba_odBoxOk 5
      ⟨13831, 14343, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_168 :
    m9t04_04bbaba_odBoxOk 5
      ⟨14343, 14855, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_169 :
    m9t04_04bbaba_odBoxOk 5
      ⟨14855, 15367, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_170 :
    m9t04_04bbaba_odBoxOk 5
      ⟨15367, 15879, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_171 :
    m9t04_04bbaba_odBoxOk 5
      ⟨15879, 16391, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_172 :
    m9t04_04bbaba_odBoxOk 5
      ⟨16391, 16903, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_173 :
    m9t04_04bbaba_odBoxOk 5
      ⟨16903, 17415, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_174 :
    m9t04_04bbaba_odBoxOk 5
      ⟨17415, 18439, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_175 :
    m9t04_04bbaba_odBoxOk 5
      ⟨18439, 19463, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_176 :
    m9t04_04bbaba_odBoxOk 5
      ⟨19463, 20487, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_177 :
    m9t04_04bbaba_odBoxOk 5
      ⟨20487, 21511, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_178 :
    m9t04_04bbaba_odBoxOk 5
      ⟨21511, 22535, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_179 :
    m9t04_04bbaba_odBoxOk 5
      ⟨45070, 47111, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_180 :
    m9t04_04bbaba_odBoxOk 5
      ⟨47111, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5
      48 1
      3467 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5
      48 1
      6 1 (m9t04_04bbaba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_59 <|
  hr
private theorem m9t04_04bbaba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5
      48 1
      3943 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5
      48 1
      3467 512 (m9t04_04bbaba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_119 <|
  hr
private theorem m9t04_04bbaba_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5
      48 1
      47111 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5
      48 1
      3943 512 (m9t04_04bbaba_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_179 <|
  hr
private theorem m9t04_04bbaba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5
      48 1
      47111 1024 m9t04_04bbaba_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od5_180 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04bbaba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5
      48 1
      6 1 m9t04_04bbaba_od5_boxes = true :=
  m9t04_04bbaba_od5_ok_s0 <|
  m9t04_04bbaba_od5_ok_s1 <|
  m9t04_04bbaba_od5_ok_s2 <|
  m9t04_04bbaba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
