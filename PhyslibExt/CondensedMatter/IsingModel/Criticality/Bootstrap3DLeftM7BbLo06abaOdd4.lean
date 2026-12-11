/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abaCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.335,1.335938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7bblo_06aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06aba_od4_0 :
    m7bblo_06aba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_1 :
    m7bblo_06aba_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_2 :
    m7bblo_06aba_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_3 :
    m7bblo_06aba_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_4 :
    m7bblo_06aba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_5 :
    m7bblo_06aba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_6 :
    m7bblo_06aba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_7 :
    m7bblo_06aba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_8 :
    m7bblo_06aba_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_9 :
    m7bblo_06aba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_10 :
    m7bblo_06aba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_11 :
    m7bblo_06aba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_12 :
    m7bblo_06aba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_13 :
    m7bblo_06aba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_14 :
    m7bblo_06aba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_15 :
    m7bblo_06aba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_16 :
    m7bblo_06aba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_17 :
    m7bblo_06aba_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_18 :
    m7bblo_06aba_odBoxOk 4
      ⟨774, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_19 :
    m7bblo_06aba_odBoxOk 4
      ⟨775, 776, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_20 :
    m7bblo_06aba_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_21 :
    m7bblo_06aba_odBoxOk 4
      ⟨777, 778, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_22 :
    m7bblo_06aba_odBoxOk 4
      ⟨1556, 1557, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_23 :
    m7bblo_06aba_odBoxOk 4
      ⟨3114, 3115, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_24 :
    m7bblo_06aba_odBoxOk 4
      ⟨3115, 3116, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_25 :
    m7bblo_06aba_odBoxOk 4
      ⟨6232, 6233, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_26 :
    m7bblo_06aba_odBoxOk 4
      ⟨6233, 6234, 1024, 48, 19, 2, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_27 :
    m7bblo_06aba_odBoxOk 4
      ⟨6234, 6235, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_28 :
    m7bblo_06aba_odBoxOk 4
      ⟨6235, 6237, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_29 :
    m7bblo_06aba_odBoxOk 4
      ⟨6237, 6241, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_30 :
    m7bblo_06aba_odBoxOk 4
      ⟨6241, 6245, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_31 :
    m7bblo_06aba_odBoxOk 4
      ⟨6245, 6253, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_32 :
    m7bblo_06aba_odBoxOk 4
      ⟨6253, 6261, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_33 :
    m7bblo_06aba_odBoxOk 4
      ⟨6261, 6277, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_34 :
    m7bblo_06aba_odBoxOk 4
      ⟨6277, 6293, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_35 :
    m7bblo_06aba_odBoxOk 4
      ⟨6293, 6309, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_36 :
    m7bblo_06aba_odBoxOk 4
      ⟨6309, 6341, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_37 :
    m7bblo_06aba_odBoxOk 4
      ⟨6341, 6373, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_38 :
    m7bblo_06aba_odBoxOk 4
      ⟨6373, 6405, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_39 :
    m7bblo_06aba_odBoxOk 4
      ⟨6405, 6437, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_40 :
    m7bblo_06aba_odBoxOk 4
      ⟨6437, 6469, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_41 :
    m7bblo_06aba_odBoxOk 4
      ⟨6469, 6533, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_42 :
    m7bblo_06aba_odBoxOk 4
      ⟨6533, 6597, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_43 :
    m7bblo_06aba_odBoxOk 4
      ⟨6597, 6661, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_44 :
    m7bblo_06aba_odBoxOk 4
      ⟨6661, 6725, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_45 :
    m7bblo_06aba_odBoxOk 4
      ⟨6725, 6789, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_46 :
    m7bblo_06aba_odBoxOk 4
      ⟨6789, 6853, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_47 :
    m7bblo_06aba_odBoxOk 4
      ⟨6853, 6917, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_48 :
    m7bblo_06aba_odBoxOk 4
      ⟨6917, 7045, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_49 :
    m7bblo_06aba_odBoxOk 4
      ⟨7045, 7173, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_50 :
    m7bblo_06aba_odBoxOk 4
      ⟨7173, 7301, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_51 :
    m7bblo_06aba_odBoxOk 4
      ⟨7301, 7429, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_52 :
    m7bblo_06aba_odBoxOk 4
      ⟨7429, 7557, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_53 :
    m7bblo_06aba_odBoxOk 4
      ⟨7557, 7685, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_54 :
    m7bblo_06aba_odBoxOk 4
      ⟨7685, 7813, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_55 :
    m7bblo_06aba_odBoxOk 4
      ⟨7813, 7941, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_56 :
    m7bblo_06aba_odBoxOk 4
      ⟨7941, 8069, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_57 :
    m7bblo_06aba_odBoxOk 4
      ⟨8069, 8197, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_58 :
    m7bblo_06aba_odBoxOk 4
      ⟨8197, 8325, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_59 :
    m7bblo_06aba_odBoxOk 4
      ⟨8325, 8453, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_60 :
    m7bblo_06aba_odBoxOk 4
      ⟨8453, 8581, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_61 :
    m7bblo_06aba_odBoxOk 4
      ⟨8581, 8709, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_62 :
    m7bblo_06aba_odBoxOk 4
      ⟨8709, 8837, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_63 :
    m7bblo_06aba_odBoxOk 4
      ⟨8837, 8965, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_64 :
    m7bblo_06aba_odBoxOk 4
      ⟨8965, 9093, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_65 :
    m7bblo_06aba_odBoxOk 4
      ⟨9093, 9221, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_66 :
    m7bblo_06aba_odBoxOk 4
      ⟨9221, 9349, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_67 :
    m7bblo_06aba_odBoxOk 4
      ⟨9349, 9477, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_68 :
    m7bblo_06aba_odBoxOk 4
      ⟨9477, 9605, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_69 :
    m7bblo_06aba_odBoxOk 4
      ⟨9605, 9733, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_70 :
    m7bblo_06aba_odBoxOk 4
      ⟨9733, 9861, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_71 :
    m7bblo_06aba_odBoxOk 4
      ⟨9861, 9989, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_72 :
    m7bblo_06aba_odBoxOk 4
      ⟨9989, 10117, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_73 :
    m7bblo_06aba_odBoxOk 4
      ⟨10117, 10245, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_74 :
    m7bblo_06aba_odBoxOk 4
      ⟨10245, 10373, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_75 :
    m7bblo_06aba_odBoxOk 4
      ⟨10373, 10501, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_76 :
    m7bblo_06aba_odBoxOk 4
      ⟨10501, 10629, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_77 :
    m7bblo_06aba_odBoxOk 4
      ⟨10629, 10757, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_78 :
    m7bblo_06aba_odBoxOk 4
      ⟨10757, 10885, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_79 :
    m7bblo_06aba_odBoxOk 4
      ⟨10885, 11013, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_80 :
    m7bblo_06aba_odBoxOk 4
      ⟨11013, 11141, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_81 :
    m7bblo_06aba_odBoxOk 4
      ⟨11141, 11269, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_82 :
    m7bblo_06aba_odBoxOk 4
      ⟨11269, 11397, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_83 :
    m7bblo_06aba_odBoxOk 4
      ⟨11397, 11525, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_84 :
    m7bblo_06aba_odBoxOk 4
      ⟨11525, 11653, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_85 :
    m7bblo_06aba_odBoxOk 4
      ⟨11653, 11781, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_86 :
    m7bblo_06aba_odBoxOk 4
      ⟨11781, 11909, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_87 :
    m7bblo_06aba_odBoxOk 4
      ⟨11909, 12165, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_88 :
    m7bblo_06aba_odBoxOk 4
      ⟨12165, 12421, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_89 :
    m7bblo_06aba_odBoxOk 4
      ⟨12421, 12677, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_90 :
    m7bblo_06aba_odBoxOk 4
      ⟨12677, 12933, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_91 :
    m7bblo_06aba_odBoxOk 4
      ⟨12933, 13189, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_92 :
    m7bblo_06aba_odBoxOk 4
      ⟨13189, 13445, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_93 :
    m7bblo_06aba_odBoxOk 4
      ⟨13445, 13701, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_94 :
    m7bblo_06aba_odBoxOk 4
      ⟨13701, 13957, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_95 :
    m7bblo_06aba_odBoxOk 4
      ⟨13957, 14213, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_96 :
    m7bblo_06aba_odBoxOk 4
      ⟨14213, 14469, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_97 :
    m7bblo_06aba_odBoxOk 4
      ⟨14469, 14725, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_98 :
    m7bblo_06aba_odBoxOk 4
      ⟨14725, 14981, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_99 :
    m7bblo_06aba_odBoxOk 4
      ⟨14981, 15237, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_100 :
    m7bblo_06aba_odBoxOk 4
      ⟨15237, 15749, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_101 :
    m7bblo_06aba_odBoxOk 4
      ⟨15749, 16261, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_102 :
    m7bblo_06aba_odBoxOk 4
      ⟨16261, 16773, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_103 :
    m7bblo_06aba_odBoxOk 4
      ⟨16773, 17285, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_104 :
    m7bblo_06aba_odBoxOk 4
      ⟨17285, 17797, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_105 :
    m7bblo_06aba_odBoxOk 4
      ⟨17797, 18309, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_106 :
    m7bblo_06aba_odBoxOk 4
      ⟨18309, 18821, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_107 :
    m7bblo_06aba_odBoxOk 4
      ⟨18821, 19333, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_108 :
    m7bblo_06aba_odBoxOk 4
      ⟨19333, 19845, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_109 :
    m7bblo_06aba_odBoxOk 4
      ⟨19845, 20357, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_110 :
    m7bblo_06aba_odBoxOk 4
      ⟨20357, 20869, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_111 :
    m7bblo_06aba_odBoxOk 4
      ⟨20869, 21893, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_112 :
    m7bblo_06aba_odBoxOk 4
      ⟨21893, 22917, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_113 :
    m7bblo_06aba_odBoxOk 4
      ⟨22917, 23941, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_114 :
    m7bblo_06aba_odBoxOk 4
      ⟨23941, 24965, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_115 :
    m7bblo_06aba_odBoxOk 4
      ⟨24965, 25989, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_116 :
    m7bblo_06aba_odBoxOk 4
      ⟨25989, 27013, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_117 :
    m7bblo_06aba_odBoxOk 4
      ⟨27013, 28037, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_118 :
    m7bblo_06aba_odBoxOk 4
      ⟨28037, 29061, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_119 :
    m7bblo_06aba_odBoxOk 4
      ⟨29061, 30085, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_120 :
    m7bblo_06aba_odBoxOk 4
      ⟨30085, 31109, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_121 :
    m7bblo_06aba_odBoxOk 4
      ⟨31109, 32133, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_122 :
    m7bblo_06aba_odBoxOk 4
      ⟨32133, 34181, 1024, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_123 :
    m7bblo_06aba_odBoxOk 4
      ⟨34181, 36229, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_124 :
    m7bblo_06aba_odBoxOk 4
      ⟨36229, 38277, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_125 :
    m7bblo_06aba_odBoxOk 4
      ⟨38277, 40325, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_126 :
    m7bblo_06aba_odBoxOk 4
      ⟨40325, 42373, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_127 :
    m7bblo_06aba_odBoxOk 4
      ⟨42373, 44421, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_128 :
    m7bblo_06aba_odBoxOk 4
      ⟨44421, 46469, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_129 :
    m7bblo_06aba_odBoxOk 4
      ⟨46469, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 4
      48 1
      8453 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 4
      48 1
      5 1 (m7bblo_06aba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_59 <|
  hr
private theorem m7bblo_06aba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 4
      48 1
      30085 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 4
      48 1
      8453 1024 (m7bblo_06aba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_119 <|
  hr
private theorem m7bblo_06aba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 4
      48 1
      30085 1024 m7bblo_06aba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od4_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_06aba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 4
      48 1
      5 1 m7bblo_06aba_od4_boxes = true :=
  m7bblo_06aba_od4_ok_s0 <|
  m7bblo_06aba_od4_ok_s1 <|
  m7bblo_06aba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
