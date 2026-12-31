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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCutPath
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_Q
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c03_K116

/-!
# Piece-split canonical chart `c03` (`F = ['n', 'n', '0']`, `J = [1, 2]`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.115246-2.25.json`
sha256: `77c0600007ac82b1707ed0cdbdef222746443bd3e18a19c9e7319dea5cebed09`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 30x30x15, 7249 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2115.T000_c03

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCutPath D4Packing.CasePairs.T2f.S2115 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hn_127 : check cfg tn_127 xp_127 yp_127 = true :=
  check_fillS sn_127 xp_127 yp_127 hs_127
    (And.intro trivial (And.intro (And.intro hn_128 (And.intro trivial (And.intro hn_129 hn_130)))
    (And.intro (And.intro trivial (And.intro hn_131 hn_132)) (And.intro trivial (And.intro hn_133
    hn_134)))))

theorem hn_120 : check cfg tn_120 xp_120 yp_120 = true :=
  check_fillS sn_120 xp_120 yp_120 hs_120
    (And.intro trivial (And.intro (And.intro hn_121 hn_122) (And.intro (And.intro trivial
    (And.intro hn_123 hn_124)) (And.intro trivial (And.intro hn_125 hn_126)))))

theorem hn_110 : check cfg tn_110 xp_110 yp_110 = true :=
  check_fillS sn_110 xp_110 yp_110 hs_110
    (And.intro (And.intro trivial (And.intro hn_111 (And.intro hn_112 hn_113))) (And.intro trivial
    (And.intro (And.intro hn_114 (And.intro trivial (And.intro hn_115 hn_116))) (And.intro hn_117
    (And.intro trivial (And.intro hn_118 hn_119))))))

theorem hn_96 : check cfg tn_96 xp_96 yp_96 = true :=
  check_fillS sn_96 xp_96 yp_96 hs_96
    (And.intro (And.intro hn_97 hn_98) (And.intro (And.intro trivial (And.intro hn_99 (And.intro
    (And.intro trivial (And.intro hn_100 hn_101)) (And.intro trivial (And.intro hn_102 hn_103)))))
    (And.intro trivial (And.intro (And.intro hn_104 hn_105) (And.intro (And.intro trivial
    (And.intro hn_106 hn_107)) (And.intro trivial (And.intro hn_108 hn_109)))))))

theorem hn_88 : check cfg tn_88 xp_88 yp_88 = true :=
  check_fillS sn_88 xp_88 yp_88 hs_88
    (And.intro hn_89 (And.intro trivial (And.intro (And.intro hn_90 (And.intro trivial (And.intro
    hn_91 hn_92))) (And.intro hn_93 (And.intro trivial (And.intro hn_94 hn_95))))))

theorem hn_80 : check cfg tn_80 xp_80 yp_80 = true :=
  check_fillS sn_80 xp_80 yp_80 hs_80
    (And.intro hn_81 (And.intro trivial (And.intro (And.intro hn_82 (And.intro trivial (And.intro
    hn_83 hn_84))) (And.intro hn_85 (And.intro trivial (And.intro hn_86 hn_87))))))

theorem hn_76 : check cfg tn_76 xp_76 yp_76 = true :=
  check_fillS sn_76 xp_76 yp_76 hs_76
    (And.intro (And.intro hn_77 (And.intro hn_78 hn_79)) trivial)

theorem hn_66 : check cfg tn_66 xp_66 yp_66 = true :=
  check_fillS sn_66 xp_66 yp_66 hs_66
    (And.intro (And.intro (And.intro hn_67 hn_68) (And.intro (And.intro trivial (And.intro hn_69
    (And.intro hn_70 hn_71))) (And.intro trivial (And.intro hn_72 (And.intro hn_73 (And.intro
    trivial (And.intro hn_74 hn_75))))))) trivial)

theorem hn_58 : check cfg tn_58 xp_58 yp_58 = true :=
  check_fillS sn_58 xp_58 yp_58 hs_58
    (And.intro (And.intro hn_59 (And.intro (And.intro trivial (And.intro hn_60 (And.intro hn_61
    hn_62))) (And.intro trivial (And.intro hn_63 (And.intro hn_64 hn_65))))) trivial)

theorem hn_55 : check cfg tn_55 xp_55 yp_55 = true :=
  check_fillS sn_55 xp_55 yp_55 hs_55
    (And.intro hn_56 hn_57)

theorem hn_45 : check cfg tn_45 xp_45 yp_45 = true :=
  check_fillS sn_45 xp_45 yp_45 hs_45
    (And.intro hn_46 (And.intro (And.intro (And.intro hn_47 (And.intro trivial (And.intro hn_48
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) (And.intro
    trivial trivial)) (And.intro (And.intro trivial trivial) (And.intro trivial trivial))))
    hn_49)))) (And.intro hn_50 (And.intro trivial (And.intro (And.intro (And.intro trivial
    (And.intro (And.intro (And.intro trivial trivial) (And.intro trivial trivial)) (And.intro
    (And.intro trivial trivial) (And.intro trivial trivial)))) hn_51) (And.intro hn_52 (And.intro
    trivial (And.intro hn_53 hn_54))))))) trivial))

theorem hn_37 : check cfg tn_37 xp_37 yp_37 = true :=
  check_fillS sn_37 xp_37 yp_37 hs_37
    (And.intro hn_38 (And.intro (And.intro (And.intro hn_39 (And.intro trivial (And.intro hn_40
    hn_41))) (And.intro hn_42 (And.intro trivial (And.intro hn_43 hn_44)))) trivial))

theorem hn_20 : check cfg tn_20 xp_20 yp_20 = true :=
  check_fillS sn_20 xp_20 yp_20 hs_20
    (And.intro hn_21 (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial
    (And.intro (And.intro (And.intro trivial trivial) trivial) trivial)) (And.intro trivial
    trivial)) (And.intro hn_22 (And.intro (And.intro (And.intro trivial (And.intro trivial
    trivial)) (And.intro hn_23 hn_24)) trivial)))) (And.intro trivial (And.intro hn_25 (And.intro
    (And.intro (And.intro hn_26 (And.intro hn_27 (And.intro trivial (And.intro (And.intro
    (And.intro trivial trivial) (And.intro trivial (And.intro trivial trivial))) hn_28))))
    trivial) (And.intro (And.intro hn_29 (And.intro (And.intro trivial (And.intro hn_30 hn_31))
    (And.intro trivial (And.intro hn_32 (And.intro hn_33 hn_34))))) trivial))))))

theorem hn_11 : check cfg tn_11 xp_11 yp_11 = true :=
  check_fillS sn_11 xp_11 yp_11 hs_11
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) (And.intro
    trivial trivial)) (And.intro (And.intro trivial trivial) (And.intro trivial trivial))))
    (And.intro trivial (And.intro (And.intro (And.intro (And.intro trivial trivial) trivial)
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro trivial
    trivial))) hn_12) (And.intro (And.intro trivial (And.intro (And.intro trivial (And.intro
    trivial trivial)) (And.intro trivial (And.intro trivial trivial)))) (And.intro trivial
    (And.intro hn_13 hn_14)))) trivial)) (And.intro (And.intro (And.intro (And.intro trivial
    (And.intro trivial trivial)) (And.intro trivial (And.intro trivial (And.intro trivial
    (And.intro trivial trivial))))) trivial) (And.intro (And.intro (And.intro (And.intro trivial
    (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro (And.intro trivial
    trivial) (And.intro trivial trivial)))) (And.intro trivial (And.intro hn_15 hn_16)))
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) (And.intro
    trivial trivial)) (And.intro (And.intro trivial trivial) (And.intro trivial trivial))))
    (And.intro trivial (And.intro hn_17 hn_18)))) trivial)))))

theorem hn_6 : check cfg tn_6 xp_6 yp_6 = true :=
  check_fillS sn_6 xp_6 yp_6 hs_6
    (And.intro hn_7 (And.intro trivial (And.intro hn_8 (And.intro (And.intro trivial trivial)
    (And.intro (And.intro hn_9 hn_10) trivial)))))

theorem hn_1 : check cfg tn_1 xp_1 yp_1 = true :=
  check_fillS sn_1 xp_1 yp_1 hs_1
    (And.intro (And.intro hn_2 hn_3) (And.intro hn_4 hn_5))

theorem hn_0 : check cfg tn_0 x_tot y_tot = true :=
  check_fillS sn_0 x_tot y_tot hs_0
    (And.intro (And.intro hn_1 (And.intro (And.intro hn_6 hn_11) hn_19)) (And.intro (And.intro
    hn_20 hn_35) (And.intro (And.intro (And.intro hn_36 (And.intro trivial (And.intro hn_37
    hn_45))) (And.intro (And.intro trivial (And.intro hn_55 (And.intro hn_58 hn_66))) (And.intro
    trivial (And.intro (And.intro hn_76 (And.intro (And.intro hn_80 hn_88) trivial)) (And.intro
    (And.intro hn_96 trivial) (And.intro (And.intro hn_110 (And.intro hn_120 hn_127))
    trivial)))))) (And.intro (And.intro (And.intro trivial trivial) (And.intro trivial trivial))
    (And.intro (And.intro trivial trivial) trivial)))))

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2115.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2115.kap Tab.t000 F_ch := by
  rfl

theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 167 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp_0
  · exact hp_1
  · exact hp_2
  · exact hp_3
  · exact hp_4
  · exact hp_5
  · exact hp_6
  · exact hp_7
  · exact hp_8

theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqB_0
  · exact hqB_1
  · exact hqB_2
  · exact hqB_3
  · exact hqB_4
  · exact hqB_5
  · exact hqB_6
  · exact hqB_7
  · exact hqB_8

theorem c03 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2115.sys (D4Packing.CasePairs.T2f.S2115.tab.fd.G3 D4Packing.CasePairs.T2f.S2115.sys) (mdK D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.kap) Tab.t000)
  ![none, none, some false] {1, 2} :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2115.kap D4Packing.CasePairs.T2f.S2115.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    tn_0 hn_0

end D4Packing.CasePairs.T2f.S2115.T000_c03
