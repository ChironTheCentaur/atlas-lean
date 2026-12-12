/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.39725,1.397375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t07p_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbba_od6_0 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_1 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨113, 115, 16, 41, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_2 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨115, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_3 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_4 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_5 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_6 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_7 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_8 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_9 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_10 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_11 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_12 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_13 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_14 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨251, 252, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_15 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_16 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_17 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_18 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_19 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_20 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨1016, 1017, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_21 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2034, 2035, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_22 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2035, 2036, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_23 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2036, 2037, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_24 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2037, 2039, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_25 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2039, 2041, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_26 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2041, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_27 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2043, 2047, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_28 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2047, 2051, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_29 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2051, 2055, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_30 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2055, 2059, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_31 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2059, 2067, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_32 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2067, 2075, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_33 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2075, 2083, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_34 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2083, 2091, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_35 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2091, 2099, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_36 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2099, 2115, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_37 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2115, 2131, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_38 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2131, 2147, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_39 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2147, 2163, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_40 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2163, 2179, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_41 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2179, 2195, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_42 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2195, 2211, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_43 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2211, 2227, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_44 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2227, 2243, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_45 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2243, 2275, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_46 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2275, 2307, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_47 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2307, 2339, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_48 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2339, 2371, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_49 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2371, 2403, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_50 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2403, 2435, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_51 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2435, 2467, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_52 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2467, 2499, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_53 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2499, 2531, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_54 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2531, 2563, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_55 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2563, 2595, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_56 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2595, 2627, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_57 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2627, 2659, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_58 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2659, 2691, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_59 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2691, 2723, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_60 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2723, 2755, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_61 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2755, 2787, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_62 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2787, 2819, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_63 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2819, 2835, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_64 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2835, 2851, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_65 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2851, 2867, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_66 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2867, 2883, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_67 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2883, 2899, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_68 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2899, 2915, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_69 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2915, 2931, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_70 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2931, 2947, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_71 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2947, 2963, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_72 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2963, 2979, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_73 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2979, 2987, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_74 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2987, 2995, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_75 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨2995, 3003, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_76 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3003, 3011, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_77 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3011, 3019, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_78 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3019, 3027, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_79 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3027, 3035, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_80 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3035, 3043, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_81 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3043, 3051, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_82 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3051, 3059, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_83 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3059, 3067, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_84 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3067, 3075, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_85 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3075, 3083, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_86 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3083, 3091, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_87 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3091, 3099, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_88 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3099, 3107, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_89 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3107, 3123, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_90 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3123, 3139, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_91 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3139, 3155, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_92 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3155, 3171, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_93 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3171, 3187, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_94 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3187, 3203, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_95 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3203, 3219, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_96 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3219, 3235, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_97 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3235, 3267, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_98 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3267, 3299, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_99 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3299, 3331, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_100 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3331, 3363, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_101 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3363, 3395, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_102 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3395, 3427, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_103 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3427, 3459, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_104 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3459, 3491, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_105 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3491, 3523, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_106 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3523, 3587, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_107 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3587, 3651, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_108 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3651, 3715, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_109 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3715, 3779, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_110 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3779, 3843, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_111 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3843, 3907, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_112 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3907, 3971, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_113 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨3971, 4035, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_114 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4035, 4099, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_115 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4099, 4163, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_116 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4163, 4227, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_117 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4227, 4355, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_118 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4355, 4483, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_119 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4483, 4611, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_120 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4611, 4739, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_121 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4739, 4867, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_122 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4867, 4995, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_123 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨4995, 5123, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_124 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨5123, 5251, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_125 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨5251, 5379, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_126 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨5379, 5507, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_127 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨5507, 5635, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_128 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨5635, 5763, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_129 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨5763, 6019, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_130 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨6019, 6275, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_131 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨6275, 6531, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_132 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨6531, 6787, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_133 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨6787, 7043, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_134 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨7043, 7299, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_135 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨7299, 7555, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_136 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨7555, 7811, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_137 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨7811, 8067, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_138 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨8067, 8323, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_139 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨8323, 8579, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_140 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨8579, 8835, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_141 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨8835, 9091, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_142 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨9091, 9347, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_143 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨9347, 9859, 256, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_144 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨9859, 10371, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_145 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨10371, 10883, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_146 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨10883, 11395, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_147 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨22790, 23683, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_148 :
    m9t07p_03bbbba_odBoxOk 6
      ⟨23683, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 6
      48 1
      2723 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 6
      48 1
      7 1 (m9t07p_03bbbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_59 <|
  hr
private theorem m9t07p_03bbbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 6
      48 1
      4611 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 6
      48 1
      2723 256 (m9t07p_03bbbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_119 <|
  hr
private theorem m9t07p_03bbbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 6
      48 1
      4611 256 m9t07p_03bbbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od6_148 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_03bbbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 6
      48 1
      7 1 m9t07p_03bbbba_od6_boxes = true :=
  m9t07p_03bbbba_od6_ok_s0 <|
  m9t07p_03bbbba_od6_ok_s1 <|
  m9t07p_03bbbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
