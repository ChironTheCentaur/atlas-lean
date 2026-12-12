/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbbCore

/-!
# Mixed Odd Chunk 4 for `[0.516875,0.517]x[1.397375,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t07p_03bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbbb_od4_0 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_1 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_2 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_3 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_4 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_5 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_6 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨88, 89, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_7 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_8 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_9 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_10 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_11 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_12 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_13 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_14 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_15 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_16 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_17 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_18 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_19 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_20 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_21 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_22 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_23 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_24 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_25 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨780, 781, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_26 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_27 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨1563, 1564, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_28 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨3128, 3129, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_29 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨3129, 3130, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_30 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨3130, 3131, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_31 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6262, 6263, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_32 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6263, 6264, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_33 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6264, 6265, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_34 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6265, 6267, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_35 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6267, 6269, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_36 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6269, 6273, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_37 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6273, 6277, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_38 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6277, 6285, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_39 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6285, 6293, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_40 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6293, 6301, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_41 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6301, 6317, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_42 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6317, 6333, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_43 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6333, 6349, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_44 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6349, 6365, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_45 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6365, 6397, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_46 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6397, 6429, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_47 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6429, 6461, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_48 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6461, 6493, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_49 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6493, 6525, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_50 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6525, 6557, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_51 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6557, 6621, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_52 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6621, 6685, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_53 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6685, 6749, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_54 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6749, 6813, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_55 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6813, 6877, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_56 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6877, 6941, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_57 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨6941, 7005, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_58 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7005, 7069, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_59 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7069, 7133, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_60 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7133, 7261, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_61 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7261, 7389, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_62 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7389, 7517, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_63 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7517, 7645, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_64 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7645, 7773, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_65 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7773, 7901, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_66 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨7901, 8029, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_67 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨8029, 8157, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_68 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨8157, 8285, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_69 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨8285, 8413, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_70 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨8413, 8541, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_71 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨8541, 8669, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_72 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨8669, 8797, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_73 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨8797, 8925, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_74 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨8925, 9053, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_75 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨9053, 9181, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_76 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨9181, 9309, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_77 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨9309, 9437, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_78 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨9437, 9565, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_79 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨9565, 9693, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_80 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨9693, 9821, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_81 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨9821, 9949, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_82 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨9949, 10013, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_83 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10013, 10077, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_84 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10077, 10141, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_85 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10141, 10205, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_86 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10205, 10269, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_87 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10269, 10333, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_88 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10333, 10397, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_89 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10397, 10461, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_90 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10461, 10525, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_91 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10525, 10589, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_92 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10589, 10653, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_93 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10653, 10717, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_94 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10717, 10749, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_95 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10749, 10781, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_96 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10781, 10813, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_97 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10813, 10845, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_98 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10845, 10877, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_99 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10877, 10909, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_100 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10909, 10941, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_101 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10941, 10973, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_102 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨10973, 11005, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_103 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11005, 11037, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_104 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11037, 11069, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_105 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11069, 11101, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_106 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11101, 11133, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_107 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11133, 11165, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_108 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11165, 11229, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_109 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11229, 11293, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_110 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11293, 11357, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_111 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11357, 11421, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_112 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11421, 11485, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_113 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11485, 11549, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_114 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11549, 11613, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_115 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11613, 11677, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_116 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11677, 11741, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_117 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11741, 11869, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_118 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11869, 11997, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_119 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨11997, 12125, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_120 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨12125, 12253, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_121 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨12253, 12381, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_122 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨12381, 12509, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_123 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨12509, 12637, 1024, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_124 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨12637, 12765, 1024, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_125 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨12765, 12893, 1024, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_126 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨12893, 13021, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_127 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨13021, 13277, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_128 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨13277, 13533, 1024, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_129 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨13533, 13789, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_130 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨13789, 14045, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_131 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨14045, 14301, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_132 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨14301, 14557, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_133 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨14557, 14813, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_134 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨14813, 15069, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_135 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨15069, 15325, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_136 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨15325, 15581, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_137 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨15581, 15837, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_138 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨15837, 16349, 1024, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_139 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨16349, 16861, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_140 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨16861, 17373, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_141 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨17373, 17885, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_142 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨17885, 18397, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_143 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨18397, 18909, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_144 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨18909, 19421, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_145 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨19421, 19933, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_146 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨19933, 20445, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_147 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨20445, 20957, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_148 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨20957, 21469, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_149 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨21469, 21981, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_150 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨21981, 22493, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_151 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨22493, 23517, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_152 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨23517, 24541, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_153 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨24541, 25565, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_154 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨25565, 26589, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_155 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨26589, 27613, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_156 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨27613, 28637, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_157 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨28637, 29661, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_158 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨29661, 30685, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_159 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨30685, 31709, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_160 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨31709, 32733, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_161 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨32733, 33757, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_162 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨33757, 34781, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_163 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨34781, 35805, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_164 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨35805, 36829, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_165 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨36829, 38877, 1024, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_166 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨38877, 40925, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_167 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨40925, 42973, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_168 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨42973, 45021, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_169 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨45021, 47069, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_170 :
    m9t07p_03bbbbb_odBoxOk 4
      ⟨47069, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 4
      48 1
      7133 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 4
      48 1
      5 1 (m9t07p_03bbbbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_59 <|
  hr
private theorem m9t07p_03bbbbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 4
      48 1
      12125 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 4
      48 1
      7133 1024 (m9t07p_03bbbbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_119 <|
  hr
private theorem m9t07p_03bbbbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 4
      48 1
      12125 1024 m9t07p_03bbbbb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od4_170 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_03bbbbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 4
      48 1
      5 1 m9t07p_03bbbbb_od4_boxes = true :=
  m9t07p_03bbbbb_od4_ok_s0 <|
  m9t07p_03bbbbb_od4_ok_s1 <|
  m9t07p_03bbbbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
