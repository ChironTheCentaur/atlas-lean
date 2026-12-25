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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Q
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_K102

/-!
# Piece-split canonical chart `c12` (`F = ['n', '0', '0']`, `J = [2]`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.25-2.275.json`
sha256: `dc559c7aa16cc1bbcd052689da9d8752f635bc0cbb0a3599436d1a9a521052a5`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 30x15x15, 25699 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2250.T000_c12

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCutPath D4Packing.CasePairs.T2f.S2250 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hn_158 : check cfg tn_158 xp_158 yp_158 = true :=
  check_fillS sn_158 xp_158 yp_158 hs_158
    (And.intro trivial (And.intro (And.intro (And.intro (And.intro hn_159 hn_160) trivial) hn_161)
    (And.intro (And.intro (And.intro hn_162 (And.intro hn_163 hn_164)) trivial) hn_165)))

theorem hn_152 : check cfg tn_152 xp_152 yp_152 = true :=
  check_fillS sn_152 xp_152 yp_152 hs_152
    (And.intro (And.intro trivial (And.intro (And.intro hn_153 hn_154) (And.intro hn_155 hn_156)))
    hn_157)

theorem hn_146 : check cfg tn_146 xp_146 yp_146 = true :=
  check_fillS sn_146 xp_146 yp_146 hs_146
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial
    trivial)) (And.intro trivial (And.intro trivial trivial))) trivial) (And.intro hn_147 hn_148))
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro
    trivial (And.intro trivial trivial))) trivial) (And.intro hn_149 (And.intro hn_150 hn_151))))
    trivial)

theorem hn_141 : check cfg tn_141 xp_141 yp_141 = true :=
  check_fillS sn_141 xp_141 yp_141 hs_141
    (And.intro (And.intro trivial (And.intro hn_142 hn_143)) hn_144)

theorem hn_137 : check cfg tn_137 xp_137 yp_137 = true :=
  check_fillS sn_137 xp_137 yp_137 hs_137
    (And.intro (And.intro trivial (And.intro hn_138 hn_139)) hn_140)

theorem hn_134 : check cfg tn_134 xp_134 yp_134 = true :=
  check_fillS sn_134 xp_134 yp_134 hs_134
    (And.intro (And.intro hn_135 hn_136) trivial)

theorem hn_125 : check cfg tn_125 xp_125 yp_125 = true :=
  check_fillS sn_125 xp_125 yp_125 hs_125
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_126 hn_127)) hn_128)
    (And.intro (And.intro trivial (And.intro hn_129 hn_130)) hn_131)) (And.intro (And.intro
    trivial trivial) (And.intro trivial (And.intro (And.intro (And.intro trivial trivial)
    (And.intro trivial trivial)) trivial))))

theorem hn_117 : check cfg tn_117 xp_117 yp_117 = true :=
  check_fillS sn_117 xp_117 yp_117 hs_117
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_118 hn_119)) hn_120)
    (And.intro (And.intro trivial (And.intro hn_121 hn_122)) hn_123)) trivial)

theorem hn_104 : check cfg tn_104 xp_104 yp_104 = true :=
  check_fillS sn_104 xp_104 yp_104 hs_104
    (And.intro trivial (And.intro (And.intro (And.intro (And.intro hn_105 hn_106) hn_107)
    (And.intro (And.intro (And.intro hn_108 hn_109) hn_110) hn_111)) hn_112))

theorem hn_100 : check cfg tn_100 xp_100 yp_100 = true :=
  check_fillS sn_100 xp_100 yp_100 hs_100
    (And.intro trivial (And.intro (And.intro hn_101 hn_102) hn_103))

theorem hn_95 : check cfg tn_95 xp_95 yp_95 = true :=
  check_fillS sn_95 xp_95 yp_95 hs_95
    (And.intro hn_96 (And.intro hn_97 (And.intro trivial (And.intro hn_98 hn_99))))

theorem hn_87 : check cfg tn_87 xp_87 yp_87 = true :=
  check_fillS sn_87 xp_87 yp_87 hs_87
    (And.intro (And.intro trivial (And.intro (And.intro hn_88 hn_89) hn_90)) (And.intro trivial
    (And.intro (And.intro hn_91 hn_92) hn_93)))

theorem hn_84 : check cfg tn_84 xp_84 yp_84 = true :=
  check_fillS sn_84 xp_84 yp_84 hs_84
    (And.intro hn_85 hn_86)

theorem hn_75 : check cfg tn_75 xp_75 yp_75 = true :=
  check_fillS sn_75 xp_75 yp_75 hs_75
    (And.intro (And.intro hn_76 (And.intro (And.intro trivial (And.intro hn_77 hn_78)) (And.intro
    trivial (And.intro hn_79 hn_80)))) hn_81)

theorem hn_69 : check cfg tn_69 xp_69 yp_69 = true :=
  check_fillS sn_69 xp_69 yp_69 hs_69
    (And.intro (And.intro hn_70 (And.intro (And.intro trivial (And.intro hn_71 hn_72)) (And.intro
    trivial (And.intro hn_73 hn_74)))) (And.intro trivial trivial))

theorem hn_65 : check cfg tn_65 xp_65 yp_65 = true :=
  check_fillS sn_65 xp_65 yp_65 hs_65
    (And.intro hn_66 (And.intro (And.intro (And.intro hn_67 hn_68) (And.intro (And.intro trivial
    trivial) (And.intro trivial (And.intro trivial trivial)))) (And.intro (And.intro (And.intro
    trivial (And.intro trivial trivial)) (And.intro (And.intro trivial trivial) (And.intro trivial
    trivial))) trivial)))

theorem hn_57 : check cfg tn_57 xp_57 yp_57 = true :=
  check_fillS sn_57 xp_57 yp_57 hs_57
    (And.intro hn_58 (And.intro (And.intro (And.intro hn_59 hn_60) (And.intro hn_61 hn_62))
    trivial))

theorem hn_51 : check cfg tn_51 xp_51 yp_51 = true :=
  check_fillS sn_51 xp_51 yp_51 hs_51
    (And.intro hn_52 (And.intro (And.intro (And.intro hn_53 hn_54) (And.intro hn_55 hn_56))
    trivial))

theorem hn_44 : check cfg tn_44 xp_44 yp_44 = true :=
  check_fillS sn_44 xp_44 yp_44 hs_44
    (And.intro hn_45 (And.intro (And.intro (And.intro hn_46 hn_47) (And.intro hn_48 hn_49))
    trivial))

theorem hn_37 : check cfg tn_37 xp_37 yp_37 = true :=
  check_fillS sn_37 xp_37 yp_37 hs_37
    (And.intro (And.intro (And.intro hn_38 (And.intro trivial (And.intro hn_39 hn_40))) (And.intro
    hn_41 hn_42)) hn_43)

theorem hn_28 : check cfg tn_28 xp_28 yp_28 = true :=
  check_fillS sn_28 xp_28 yp_28 hs_28
    (And.intro (And.intro hn_29 (And.intro (And.intro trivial (And.intro hn_30 hn_31)) (And.intro
    trivial (And.intro hn_32 hn_33)))) (And.intro trivial trivial))

theorem hn_22 : check cfg tn_22 xp_22 yp_22 = true :=
  check_fillS sn_22 xp_22 yp_22 hs_22
    (And.intro (And.intro hn_23 (And.intro (And.intro trivial (And.intro hn_24 hn_25)) (And.intro
    trivial (And.intro hn_26 hn_27)))) trivial)

theorem hn_14 : check cfg tn_14 xp_14 yp_14 = true :=
  check_fillS sn_14 xp_14 yp_14 hs_14
    (And.intro (And.intro hn_15 (And.intro (And.intro trivial (And.intro hn_16 hn_17)) (And.intro
    trivial (And.intro hn_18 hn_19)))) trivial)

theorem hn_6 : check cfg tn_6 xp_6 yp_6 = true :=
  check_fillS sn_6 xp_6 yp_6 hs_6
    (And.intro (And.intro hn_7 (And.intro (And.intro trivial (And.intro hn_8 (And.intro hn_9
    hn_10))) (And.intro trivial (And.intro hn_11 hn_12)))) hn_13)

theorem hn_1 : check cfg tn_1 xp_1 yp_1 = true :=
  check_fillS sn_1 xp_1 yp_1 hs_1
    (And.intro (And.intro (And.intro hn_2 hn_3) hn_4) hn_5)

theorem hn_0 : check cfg tn_0 x_tot y_tot = true :=
  check_fillS sn_0 x_tot y_tot hs_0
    (And.intro (And.intro (And.intro hn_1 (And.intro (And.intro (And.intro (And.intro hn_6 hn_14)
    hn_20) hn_21) (And.intro (And.intro (And.intro hn_22 hn_28) hn_34) hn_35))) (And.intro
    (And.intro (And.intro (And.intro (And.intro (And.intro hn_36 hn_37) hn_44) (And.intro
    (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) trivial) trivial))
    (And.intro trivial trivial))) hn_50) (And.intro (And.intro (And.intro hn_51 hn_57) (And.intro
    (And.intro (And.intro trivial trivial) trivial) (And.intro (And.intro trivial (And.intro
    (And.intro trivial trivial) (And.intro trivial trivial))) trivial))) hn_63)) hn_64))
    (And.intro (And.intro hn_65 (And.intro (And.intro (And.intro (And.intro hn_69 hn_75) hn_82)
    hn_83) (And.intro (And.intro (And.intro (And.intro (And.intro hn_84 hn_87) hn_94) (And.intro
    (And.intro hn_95 (And.intro hn_100 hn_104)) hn_113)) hn_114) hn_115))) (And.intro (And.intro
    (And.intro (And.intro (And.intro (And.intro hn_116 hn_117) (And.intro hn_124 hn_125)) hn_132)
    hn_133) (And.intro (And.intro (And.intro (And.intro hn_134 (And.intro (And.intro hn_137
    hn_141) hn_145)) (And.intro hn_146 (And.intro (And.intro hn_152 (And.intro hn_158 hn_166))
    hn_167))) hn_168) hn_169)) hn_170)))

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2250.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2250.kap Tab.t000 F_ch := by
  rfl

theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 148 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp_0
  · exact hp_1
  · exact hp_2
  · exact hp_3
  · exact hp_4
  · exact hp_5
  · exact hp_6
  · exact hp_7

theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqB_0
  · exact hqB_1
  · exact hqB_2
  · exact hqB_3
  · exact hqB_4
  · exact hqB_5
  · exact hqB_6
  · exact hqB_7

theorem c12 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2250.sys (D4Packing.CasePairs.T2f.S2250.tab.fd.G3 D4Packing.CasePairs.T2f.S2250.sys) (mdK D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.kap) Tab.t000)
  ![none, some false, some false] {2} :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2250.kap D4Packing.CasePairs.T2f.S2250.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    tn_0 hn_0

end D4Packing.CasePairs.T2f.S2250.T000_c12
