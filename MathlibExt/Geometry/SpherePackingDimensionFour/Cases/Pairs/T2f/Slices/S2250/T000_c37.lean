/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCutPath
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Q
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_K85

/-!
# Piece-split canonical chart `c37` (`F = ['0', '0', '0']`, `J = []`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.25-2.275.json`
sha256: `dc559c7aa16cc1bbcd052689da9d8752f635bc0cbb0a3599436d1a9a521052a5`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 15x15x15, 22421 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2250.T000_c37

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCutPath D4Packing.CasePairs.T2f.S2250 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hn_165 : check cfg tn_165 xp_165 yp_165 = true :=
  check_fillS sn_165 xp_165 yp_165 hs_165
    (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro
    (And.intro trivial trivial) trivial) trivial)) trivial) (And.intro hn_166 (And.intro
    (And.intro (And.intro (And.intro trivial trivial) (And.intro trivial trivial)) (And.intro
    hn_167 hn_168)) hn_169))) hn_170) (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro trivial (And.intro trivial trivial)) (And.intro (And.intro trivial trivial)
    (And.intro trivial trivial))) trivial) (And.intro (And.intro (And.intro (And.intro trivial
    trivial) (And.intro trivial trivial)) (And.intro (And.intro trivial trivial) trivial))
    hn_171)) (And.intro hn_172 hn_173)) hn_174))

theorem hn_157 : check cfg tn_157 xp_157 yp_157 = true :=
  check_fillS sn_157 xp_157 yp_157 hs_157
    (And.intro hn_158 (And.intro (And.intro hn_159 (And.intro trivial (And.intro (And.intro hn_160
    (And.intro (And.intro trivial trivial) (And.intro trivial (And.intro hn_161 hn_162))))
    hn_163))) hn_164))

theorem hn_150 : check cfg tn_150 xp_150 yp_150 = true :=
  check_fillS sn_150 xp_150 yp_150 hs_150
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial
    trivial) trivial) trivial)) (And.intro (And.intro hn_151 (And.intro (And.intro (And.intro
    trivial trivial) trivial) (And.intro (And.intro trivial trivial) (And.intro hn_152 hn_153))))
    (And.intro trivial (And.intro trivial (And.intro (And.intro (And.intro trivial (And.intro
    trivial trivial)) (And.intro trivial (And.intro trivial trivial))) trivial))))) (And.intro
    hn_154 (And.intro (And.intro (And.intro (And.intro trivial trivial) (And.intro trivial
    trivial)) trivial) hn_155))) hn_156)

theorem hn_143 : check cfg tn_143 xp_143 yp_143 = true :=
  check_fillS sn_143 xp_143 yp_143 hs_143
    (And.intro (And.intro hn_144 (And.intro hn_145 (And.intro (And.intro trivial (And.intro hn_146
    hn_147)) hn_148))) hn_149)

theorem hn_127 : check cfg tn_127 xp_127 yp_127 = true :=
  check_fillS sn_127 xp_127 yp_127 hs_127
    (And.intro hn_128 (And.intro (And.intro (And.intro (And.intro hn_129 (And.intro (And.intro
    hn_130 (And.intro hn_131 hn_132)) trivial)) hn_133) trivial) (And.intro (And.intro (And.intro
    (And.intro (And.intro hn_134 (And.intro hn_135 hn_136)) trivial) hn_137) hn_138) trivial)))

theorem hn_113 : check cfg tn_113 xp_113 yp_113 = true :=
  check_fillS sn_113 xp_113 yp_113 hs_113
    (And.intro hn_114 (And.intro (And.intro (And.intro trivial (And.intro trivial trivial))
    (And.intro (And.intro (And.intro (And.intro (And.intro trivial trivial) trivial) (And.intro
    (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial trivial)
    (And.intro (And.intro (And.intro (And.intro hn_115 (And.intro (And.intro (And.intro (And.intro
    (And.intro hn_116 hn_117) trivial) hn_118) (And.intro (And.intro (And.intro (And.intro hn_119
    hn_120) hn_121) trivial) hn_122)) trivial)) hn_123) trivial) hn_124)) trivial)) (And.intro
    trivial (And.intro (And.intro (And.intro trivial trivial) trivial) trivial))) trivial)
    (And.intro (And.intro trivial trivial) trivial))) trivial) hn_125)) (And.intro trivial
    trivial)))

theorem hn_110 : check cfg tn_110 xp_110 yp_110 = true :=
  check_fillS sn_110 xp_110 yp_110 hs_110
    (And.intro trivial (And.intro hn_111 hn_112))

theorem hn_99 : check cfg tn_99 xp_99 yp_99 = true :=
  check_fillS sn_99 xp_99 yp_99 hs_99
    (And.intro (And.intro trivial (And.intro hn_100 (And.intro (And.intro hn_101 (And.intro hn_102
    hn_103)) (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) trivial)
    (And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial))) trivial))))))
    (And.intro (And.intro hn_104 (And.intro hn_105 (And.intro (And.intro (And.intro (And.intro
    (And.intro trivial (And.intro (And.intro trivial (And.intro hn_106 hn_107)) trivial))
    (And.intro trivial (And.intro trivial (And.intro trivial trivial)))) trivial) hn_108)
    (And.intro (And.intro trivial trivial) (And.intro trivial (And.intro (And.intro trivial
    (And.intro trivial trivial)) trivial)))))) hn_109))

theorem hn_84 : check cfg tn_84 xp_84 yp_84 = true :=
  check_fillS sn_84 xp_84 yp_84 hs_84
    (And.intro (And.intro hn_85 (And.intro (And.intro hn_86 (And.intro trivial (And.intro
    (And.intro (And.intro trivial trivial) (And.intro trivial trivial)) (And.intro hn_87 hn_88))))
    hn_89)) (And.intro (And.intro (And.intro trivial (And.intro hn_90 (And.intro (And.intro
    (And.intro trivial trivial) (And.intro trivial trivial)) (And.intro trivial (And.intro hn_91
    hn_92))))) hn_93) (And.intro hn_94 (And.intro hn_95 (And.intro hn_96 hn_97)))))

theorem hn_73 : check cfg tn_73 xp_73 yp_73 = true :=
  check_fillS sn_73 xp_73 yp_73 hs_73
    (And.intro hn_74 (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_75
    hn_76) hn_77) trivial) hn_78) hn_79) trivial))

theorem hn_66 : check cfg tn_66 xp_66 yp_66 = true :=
  check_fillS sn_66 xp_66 yp_66 hs_66
    (And.intro hn_67 (And.intro (And.intro hn_68 (And.intro (And.intro (And.intro hn_69 (And.intro
    hn_70 hn_71)) trivial) hn_72)) trivial))

theorem hn_56 : check cfg tn_56 xp_56 yp_56 = true :=
  check_fillS sn_56 xp_56 yp_56 hs_56
    (And.intro (And.intro hn_57 (And.intro hn_58 (And.intro (And.intro (And.intro (And.intro
    (And.intro (And.intro trivial (And.intro trivial (And.intro (And.intro hn_59 hn_60) trivial)))
    trivial) (And.intro (And.intro trivial trivial) (And.intro trivial (And.intro trivial
    trivial)))) hn_61) (And.intro trivial (And.intro trivial (And.intro (And.intro trivial
    trivial) (And.intro trivial trivial))))) (And.intro (And.intro trivial trivial) (And.intro
    trivial (And.intro (And.intro trivial trivial) trivial)))))) hn_62)

theorem hn_41 : check cfg tn_41 xp_41 yp_41 = true :=
  check_fillS sn_41 xp_41 yp_41 hs_41
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial (And.intro trivial
    (And.intro (And.intro trivial trivial) trivial))) (And.intro hn_42 hn_43)) hn_44)) (And.intro
    (And.intro hn_45 (And.intro trivial (And.intro (And.intro hn_46 (And.intro trivial (And.intro
    hn_47 trivial))) trivial))) (And.intro (And.intro hn_48 (And.intro (And.intro trivial trivial)
    (And.intro (And.intro (And.intro (And.intro trivial trivial) (And.intro (And.intro (And.intro
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) trivial)
    (And.intro (And.intro (And.intro (And.intro (And.intro hn_49 (And.intro hn_50 hn_51)) trivial)
    hn_52) hn_53) trivial))) trivial) (And.intro (And.intro trivial (And.intro (And.intro
    (And.intro trivial trivial) trivial) trivial)) trivial)) (And.intro trivial trivial))
    trivial)) hn_54) trivial))) hn_55)))

theorem hn_20 : check cfg tn_20 xp_20 yp_20 = true :=
  check_fillS sn_20 xp_20 yp_20 hs_20
    (And.intro (And.intro hn_21 (And.intro (And.intro (And.intro (And.intro trivial (And.intro
    trivial trivial)) (And.intro trivial trivial)) (And.intro hn_22 (And.intro trivial (And.intro
    trivial (And.intro (And.intro trivial trivial) (And.intro trivial (And.intro trivial
    trivial))))))) hn_23)) (And.intro hn_24 (And.intro (And.intro hn_25 (And.intro hn_26
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    trivial (And.intro trivial (And.intro (And.intro trivial trivial) trivial))) trivial)
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro hn_27 (And.intro hn_28 (And.intro (And.intro hn_29 hn_30) trivial))) trivial)
    (And.intro (And.intro hn_31 (And.intro (And.intro (And.intro (And.intro hn_32 hn_33) hn_34)
    trivial) hn_35)) trivial)) hn_36) trivial) hn_37)) trivial)) trivial) trivial) (And.intro
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial
    trivial) trivial) trivial)) trivial) trivial) trivial) trivial)) hn_38) trivial))) hn_39)))

theorem hn_5 : check cfg tn_5 xp_5 yp_5 = true :=
  check_fillS sn_5 xp_5 yp_5 hs_5
    (And.intro (And.intro trivial (And.intro hn_6 hn_7)) (And.intro (And.intro (And.intro hn_8
    hn_9) hn_10) (And.intro (And.intro hn_11 (And.intro hn_12 (And.intro (And.intro hn_13
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial
    (And.intro (And.intro trivial (And.intro trivial trivial)) trivial)) (And.intro trivial
    (And.intro (And.intro (And.intro (And.intro (And.intro hn_14 hn_15) trivial) hn_16) hn_17)
    trivial))) trivial) trivial) (And.intro (And.intro (And.intro (And.intro trivial (And.intro
    (And.intro (And.intro trivial trivial) trivial) trivial)) trivial) trivial) trivial)) trivial)
    hn_18)) trivial))) hn_19)))

theorem hn_1 : check cfg tn_1 xp_1 yp_1 = true :=
  check_fillS sn_1 xp_1 yp_1 hs_1
    (And.intro hn_2 (And.intro hn_3 hn_4))

theorem hn_0 : check cfg tn_0 x_tot y_tot = true :=
  check_fillS sn_0 x_tot y_tot hs_0
    (And.intro (And.intro (And.intro hn_1 (And.intro hn_5 (And.intro hn_20 hn_40))) (And.intro
    (And.intro hn_41 (And.intro hn_56 (And.intro (And.intro hn_63 (And.intro hn_64 (And.intro
    (And.intro hn_65 (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    trivial (And.intro (And.intro trivial (And.intro trivial trivial)) trivial)) (And.intro
    trivial (And.intro (And.intro (And.intro (And.intro (And.intro hn_66 hn_73) trivial) hn_80)
    hn_81) trivial))) trivial) trivial) (And.intro (And.intro (And.intro (And.intro trivial
    (And.intro (And.intro (And.intro trivial trivial) trivial) trivial)) trivial) trivial)
    trivial)) trivial) hn_82)) trivial))) hn_83))) (And.intro hn_84 hn_98))) (And.intro (And.intro
    (And.intro hn_99 (And.intro (And.intro hn_110 hn_113) (And.intro (And.intro hn_126 (And.intro
    (And.intro (And.intro trivial (And.intro (And.intro trivial trivial) (And.intro trivial
    trivial))) trivial) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial
    (And.intro trivial trivial)) trivial) trivial) (And.intro (And.intro (And.intro (And.intro
    (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) trivial) (And.intro
    (And.intro (And.intro (And.intro hn_127 trivial) hn_139) hn_140) trivial))) trivial)
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) trivial)
    trivial)) trivial)) (And.intro trivial trivial)) trivial)) hn_141) trivial))) hn_142)))
    (And.intro hn_143 hn_150)) (And.intro (And.intro hn_157 hn_165) hn_175)))

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2250.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2250.kap Tab.t000 F_ch := by
  rfl

theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 159 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp_0
  · exact hp_1
  · exact hp_2
  · exact hp_3
  · exact hp_4
  · exact hp_5
  · exact hp_6

theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqB_0
  · exact hqB_1
  · exact hqB_2
  · exact hqB_3
  · exact hqB_4
  · exact hqB_5
  · exact hqB_6

theorem c37 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2250.sys (D4Packing.CasePairs.T2f.S2250.tab.fd.G3 D4Packing.CasePairs.T2f.S2250.sys) (mdK D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.kap) Tab.t000)
  ![some false, some false, some false] ∅ :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2250.kap D4Packing.CasePairs.T2f.S2250.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    tn_0 hn_0

end D4Packing.CasePairs.T2f.S2250.T000_c37
