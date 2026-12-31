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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Q
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K119
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K123
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K125
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K132
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K133
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K134
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K138
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K139
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K146
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K150
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K151
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K154
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K155
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K168
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K178
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K182
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K183
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K184
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K185
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K186
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K187
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K188
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K189
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K190
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K191
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K192
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K193
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K194
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K195
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K196
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K197
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K198
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K199
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K200
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K201
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K202
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K203
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K204
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K205
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K206
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K207
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K208
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K209
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K210
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K211
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K212
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K213
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K214
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_K215

/-!
# Piece-split canonical chart `c12` (`F = ['n', '0', '0']`, `J = [2]`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.115246-2.25.json`
sha256: `77c0600007ac82b1707ed0cdbdef222746443bd3e18a19c9e7319dea5cebed09`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 30x15x15, 53521 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2115.T000_c12

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCutPath D4Packing.CasePairs.T2f.S2115 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hn_335 : check cfg tn_335 xp_335 yp_335 = true :=
  check_fillS sn_335 xp_335 yp_335 hs_335
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro
    (And.intro hn_336 hn_337) trivial) hn_338) (And.intro (And.intro (And.intro hn_339 hn_340)
    trivial) hn_341))) hn_342) (And.intro (And.intro trivial (And.intro (And.intro (And.intro
    (And.intro hn_343 hn_344) trivial) hn_345) (And.intro (And.intro (And.intro hn_346 (And.intro
    hn_347 hn_348)) trivial) hn_349))) hn_350)) (And.intro (And.intro trivial (And.intro trivial
    trivial)) (And.intro trivial (And.intro trivial trivial))))

theorem hn_325 : check cfg tn_325 xp_325 yp_325 = true :=
  check_fillS sn_325 xp_325 yp_325 hs_325
    (And.intro (And.intro (And.intro hn_326 (And.intro hn_327 (And.intro hn_328 hn_329)))
    (And.intro hn_330 (And.intro hn_331 (And.intro hn_332 (And.intro trivial (And.intro (And.intro
    hn_333 hn_334) trivial)))))) (And.intro (And.intro (And.intro trivial trivial) trivial)
    (And.intro (And.intro trivial trivial) trivial)))

theorem hn_310 : check cfg tn_310 xp_310 yp_310 = true :=
  check_fillS sn_310 xp_310 yp_310 hs_310
    (And.intro (And.intro (And.intro hn_311 (And.intro hn_312 (And.intro hn_313 hn_314)))
    (And.intro (And.intro trivial trivial) (And.intro (And.intro trivial trivial) trivial)))
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro hn_315 hn_316)
    (And.intro hn_317 hn_318))) hn_319) (And.intro (And.intro trivial (And.intro (And.intro hn_320
    hn_321) (And.intro hn_322 hn_323))) hn_324)) trivial))

theorem hn_298 : check cfg tn_298 xp_298 yp_298 = true :=
  check_fillS sn_298 xp_298 yp_298 hs_298
    (And.intro (And.intro (And.intro hn_299 hn_300) (And.intro (And.intro trivial trivial)
    (And.intro trivial trivial))) (And.intro (And.intro (And.intro (And.intro trivial (And.intro
    hn_301 hn_302)) hn_303) (And.intro (And.intro trivial (And.intro hn_304 (And.intro hn_305
    hn_306))) hn_307)) trivial))

theorem hn_289 : check cfg tn_289 xp_289 yp_289 = true :=
  check_fillS sn_289 xp_289 yp_289 hs_289
    (And.intro (And.intro (And.intro hn_290 hn_291) (And.intro trivial (And.intro trivial
    trivial))) (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_292 hn_293))
    hn_294) (And.intro (And.intro trivial (And.intro hn_295 hn_296)) hn_297)) trivial))

theorem hn_270 : check cfg tn_270 xp_270 yp_270 = true :=
  check_fillS sn_270 xp_270 yp_270 hs_270
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro hn_271 hn_272) (And.intro
    (And.intro hn_273 hn_274) hn_275)) hn_276)) (And.intro trivial (And.intro (And.intro
    (And.intro (And.intro (And.intro hn_277 hn_278) hn_279) hn_280) (And.intro (And.intro
    (And.intro hn_281 hn_282) hn_283) hn_284)) hn_285)))

theorem hn_264 : check cfg tn_264 xp_264 yp_264 = true :=
  check_fillS sn_264 xp_264 yp_264 hs_264
    (And.intro (And.intro hn_265 hn_266) (And.intro hn_267 (And.intro trivial (And.intro hn_268
    hn_269))))

theorem hn_254 : check cfg tn_254 xp_254 yp_254 = true :=
  check_fillS sn_254 xp_254 yp_254 hs_254
    (And.intro (And.intro (And.intro hn_255 (And.intro hn_256 hn_257)) (And.intro (And.intro
    trivial (And.intro (And.intro hn_258 hn_259) hn_260)) (And.intro trivial (And.intro (And.intro
    hn_261 hn_262) hn_263)))) (And.intro (And.intro (And.intro trivial trivial) (And.intro trivial
    trivial)) trivial))

theorem hn_236 : check cfg tn_236 xp_236 yp_236 = true :=
  check_fillS sn_236 xp_236 yp_236 hs_236
    (And.intro (And.intro (And.intro hn_237 (And.intro (And.intro trivial (And.intro (And.intro
    hn_238 hn_239) hn_240)) (And.intro trivial (And.intro (And.intro hn_241 hn_242) hn_243))))
    (And.intro (And.intro trivial (And.intro trivial trivial)) trivial)) (And.intro (And.intro
    (And.intro hn_244 hn_245) (And.intro (And.intro trivial (And.intro (And.intro hn_246 hn_247)
    hn_248)) (And.intro trivial (And.intro (And.intro hn_249 hn_250) hn_251)))) (And.intro
    (And.intro (And.intro trivial trivial) (And.intro trivial trivial)) trivial)))

theorem hn_225 : check cfg tn_225 xp_225 yp_225 = true :=
  check_fillS sn_225 xp_225 yp_225 hs_225
    (And.intro (And.intro (And.intro (And.intro hn_226 (And.intro (And.intro hn_227 hn_228)
    hn_229)) (And.intro hn_230 (And.intro (And.intro hn_231 hn_232) hn_233))) trivial) hn_234)

theorem hn_215 : check cfg tn_215 xp_215 yp_215 = true :=
  check_fillS sn_215 xp_215 yp_215 hs_215
    (And.intro (And.intro (And.intro (And.intro hn_216 (And.intro (And.intro hn_217 hn_218)
    hn_219)) (And.intro hn_220 (And.intro (And.intro hn_221 hn_222) hn_223))) trivial) hn_224)

theorem hn_201 : check cfg tn_201 xp_201 yp_201 = true :=
  check_fillS sn_201 xp_201 yp_201 hs_201
    (And.intro hn_202 (And.intro (And.intro (And.intro (And.intro (And.intro hn_203 hn_204)
    (And.intro hn_205 hn_206)) hn_207) (And.intro trivial trivial)) (And.intro (And.intro
    (And.intro (And.intro (And.intro trivial (And.intro hn_208 hn_209)) hn_210) (And.intro
    (And.intro trivial (And.intro hn_211 hn_212)) hn_213)) hn_214) (And.intro trivial trivial))))

theorem hn_190 : check cfg tn_190 xp_190 yp_190 = true :=
  check_fillS sn_190 xp_190 yp_190 hs_190
    (And.intro (And.intro (And.intro (And.intro hn_191 (And.intro (And.intro hn_192 hn_193)
    hn_194)) (And.intro hn_195 (And.intro (And.intro hn_196 hn_197) hn_198))) trivial) hn_199)

theorem hn_180 : check cfg tn_180 xp_180 yp_180 = true :=
  check_fillS sn_180 xp_180 yp_180 hs_180
    (And.intro (And.intro (And.intro (And.intro hn_181 (And.intro (And.intro hn_182 hn_183)
    hn_184)) (And.intro hn_185 (And.intro (And.intro hn_186 hn_187) hn_188))) trivial) hn_189)

theorem hn_168 : check cfg tn_168 xp_168 yp_168 = true :=
  check_fillS sn_168 xp_168 yp_168 hs_168
    (And.intro hn_169 (And.intro (And.intro (And.intro (And.intro (And.intro hn_170 hn_171)
    (And.intro hn_172 hn_173)) hn_174) (And.intro trivial trivial)) (And.intro (And.intro
    (And.intro (And.intro hn_175 hn_176) (And.intro hn_177 hn_178)) hn_179) (And.intro trivial
    trivial))))

theorem hn_152 : check cfg tn_152 xp_152 yp_152 = true :=
  check_fillS sn_152 xp_152 yp_152 hs_152
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_153 (And.intro hn_154
    hn_155)) (And.intro hn_156 (And.intro hn_157 hn_158))) trivial) hn_159) (And.intro (And.intro
    (And.intro (And.intro hn_160 (And.intro hn_161 hn_162)) (And.intro hn_163 (And.intro hn_164
    hn_165))) trivial) hn_166)) hn_167)

theorem hn_140 : check cfg tn_140 xp_140 yp_140 = true :=
  check_fillS sn_140 xp_140 yp_140 hs_140
    (And.intro hn_141 (And.intro (And.intro (And.intro (And.intro (And.intro hn_142 hn_143)
    (And.intro hn_144 hn_145)) hn_146) (And.intro trivial trivial)) (And.intro (And.intro
    (And.intro (And.intro hn_147 hn_148) (And.intro hn_149 hn_150)) hn_151) (And.intro trivial
    trivial))))

theorem hn_124 : check cfg tn_124 xp_124 yp_124 = true :=
  check_fillS sn_124 xp_124 yp_124 hs_124
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_125 (And.intro hn_126
    hn_127)) (And.intro hn_128 (And.intro hn_129 hn_130))) trivial) hn_131) (And.intro (And.intro
    (And.intro (And.intro hn_132 (And.intro hn_133 hn_134)) (And.intro hn_135 (And.intro hn_136
    hn_137))) trivial) hn_138)) hn_139)

theorem hn_116 : check cfg tn_116 xp_116 yp_116 = true :=
  check_fillS sn_116 xp_116 yp_116 hs_116
    (And.intro (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro trivial
    (And.intro trivial trivial))) (And.intro (And.intro (And.intro (And.intro hn_117 hn_118)
    hn_119) (And.intro trivial trivial)) (And.intro (And.intro (And.intro hn_120 (And.intro hn_121
    hn_122)) hn_123) (And.intro trivial trivial))))

theorem hn_105 : check cfg tn_105 xp_105 yp_105 = true :=
  check_fillS sn_105 xp_105 yp_105 hs_105
    (And.intro hn_106 (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_107
    hn_108)) hn_109) (And.intro (And.intro trivial (And.intro hn_110 hn_111)) hn_112)) trivial))

theorem hn_97 : check cfg tn_97 xp_97 yp_97 = true :=
  check_fillS sn_97 xp_97 yp_97 hs_97
    (And.intro hn_98 (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_99 hn_100))
    hn_101) (And.intro (And.intro trivial (And.intro hn_102 hn_103)) hn_104)) trivial))

theorem hn_88 : check cfg tn_88 xp_88 yp_88 = true :=
  check_fillS sn_88 xp_88 yp_88 hs_88
    (And.intro hn_89 (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_90 hn_91))
    hn_92) (And.intro (And.intro trivial (And.intro hn_93 hn_94)) hn_95)) (And.intro (And.intro
    trivial (And.intro trivial trivial)) trivial)))

theorem hn_79 : check cfg tn_79 xp_79 yp_79 = true :=
  check_fillS sn_79 xp_79 yp_79 hs_79
    (And.intro hn_80 (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_81 hn_82))
    hn_83) (And.intro (And.intro trivial (And.intro hn_84 hn_85)) hn_86)) hn_87))

theorem hn_62 : check cfg tn_62 xp_62 yp_62 = true :=
  check_fillS sn_62 xp_62 yp_62 hs_62
    (And.intro (And.intro (And.intro (And.intro (And.intro hn_63 (And.intro (And.intro trivial
    (And.intro (And.intro hn_64 hn_65) hn_66)) (And.intro trivial (And.intro (And.intro hn_67
    hn_68) hn_69)))) (And.intro trivial trivial)) (And.intro (And.intro hn_70 (And.intro
    (And.intro trivial (And.intro (And.intro hn_71 hn_72) hn_73)) (And.intro trivial (And.intro
    (And.intro hn_74 hn_75) hn_76)))) (And.intro trivial trivial))) hn_77) hn_78)

theorem hn_44 : check cfg tn_44 xp_44 yp_44 = true :=
  check_fillS sn_44 xp_44 yp_44 hs_44
    (And.intro (And.intro (And.intro (And.intro (And.intro hn_45 (And.intro (And.intro trivial
    (And.intro (And.intro hn_46 hn_47) hn_48)) (And.intro trivial (And.intro (And.intro hn_49
    hn_50) hn_51)))) hn_52) (And.intro (And.intro hn_53 (And.intro (And.intro trivial (And.intro
    (And.intro hn_54 hn_55) hn_56)) (And.intro trivial (And.intro (And.intro hn_57 hn_58)
    hn_59)))) (And.intro trivial (And.intro (And.intro trivial trivial) trivial)))) hn_60) hn_61)

theorem hn_29 : check cfg tn_29 xp_29 yp_29 = true :=
  check_fillS sn_29 xp_29 yp_29 hs_29
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro
    trivial (And.intro trivial trivial))) (And.intro (And.intro (And.intro (And.intro hn_30 hn_31)
    hn_32) (And.intro trivial trivial)) (And.intro (And.intro (And.intro hn_33 hn_34) hn_35)
    (And.intro trivial trivial)))) (And.intro (And.intro (And.intro (And.intro (And.intro hn_36
    hn_37) trivial) hn_38) (And.intro (And.intro (And.intro hn_39 (And.intro hn_40 hn_41))
    trivial) hn_42)) hn_43))

theorem hn_17 : check cfg tn_17 xp_17 yp_17 = true :=
  check_fillS sn_17 xp_17 yp_17 hs_17
    (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial)))
    (And.intro (And.intro (And.intro hn_18 hn_19) trivial) (And.intro (And.intro (And.intro hn_20
    hn_21) hn_22) trivial))) (And.intro (And.intro (And.intro (And.intro (And.intro hn_23 hn_24)
    trivial) hn_25) (And.intro (And.intro (And.intro hn_26 hn_27) trivial) hn_28)) (And.intro
    (And.intro (And.intro trivial trivial) trivial) (And.intro (And.intro (And.intro (And.intro
    trivial trivial) (And.intro trivial trivial)) trivial) trivial))))

theorem hn_1 : check cfg tn_1 xp_1 yp_1 = true :=
  check_fillS sn_1 xp_1 yp_1 hs_1
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial
    (And.intro trivial (And.intro (And.intro trivial trivial) trivial))) trivial) (And.intro hn_2
    hn_3)) (And.intro (And.intro hn_4 (And.intro hn_5 hn_6)) (And.intro trivial (And.intro trivial
    trivial)))) (And.intro (And.intro trivial (And.intro hn_7 (And.intro (And.intro hn_8 hn_9)
    trivial))) (And.intro (And.intro (And.intro (And.intro (And.intro hn_10 hn_11) trivial) hn_12)
    (And.intro (And.intro (And.intro hn_13 hn_14) trivial) hn_15)) (And.intro (And.intro
    (And.intro trivial trivial) trivial) (And.intro (And.intro trivial trivial) trivial)))))
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial trivial) trivial)
    trivial) trivial) (And.intro trivial trivial)) (And.intro trivial trivial))) hn_16)

theorem hn_0 : check cfg tn_0 x_tot y_tot = true :=
  check_fillS sn_0 x_tot y_tot hs_0
    (And.intro (And.intro (And.intro (And.intro hn_1 (And.intro (And.intro (And.intro hn_17 hn_29)
    (And.intro (And.intro trivial trivial) (And.intro trivial trivial))) (And.intro (And.intro
    (And.intro trivial (And.intro trivial trivial)) (And.intro trivial (And.intro trivial
    trivial))) trivial))) (And.intro hn_44 hn_62)) (And.intro (And.intro (And.intro (And.intro
    (And.intro hn_79 hn_88) (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial
    trivial) trivial) trivial)) (And.intro (And.intro trivial trivial) (And.intro trivial
    trivial)))) hn_96) (And.intro (And.intro (And.intro hn_97 hn_105) hn_113) hn_114)) hn_115))
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_116 hn_124)
    (And.intro hn_140 hn_152)) (And.intro (And.intro trivial trivial) (And.intro trivial
    trivial))) (And.intro (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro
    trivial (And.intro trivial trivial))) trivial)) (And.intro (And.intro (And.intro (And.intro
    hn_168 (And.intro (And.intro hn_180 hn_190) hn_200)) (And.intro hn_201 (And.intro (And.intro
    hn_215 hn_225) hn_235))) (And.intro (And.intro trivial trivial) (And.intro trivial trivial)))
    (And.intro (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro trivial
    (And.intro trivial trivial))) trivial))) (And.intro (And.intro (And.intro hn_236 hn_252)
    hn_253) (And.intro (And.intro (And.intro hn_254 (And.intro (And.intro hn_264 hn_270) hn_286))
    hn_287) hn_288))) (And.intro (And.intro (And.intro (And.intro (And.intro hn_289 hn_298)
    hn_308) hn_309) (And.intro (And.intro (And.intro hn_310 (And.intro hn_325 hn_335)) hn_351)
    hn_352)) hn_353)))

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2115.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2115.kap Tab.t000 F_ch := by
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
  ![(D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2115.sys (D4Packing.CasePairs.T2f.S2115.tab.fd.G3 D4Packing.CasePairs.T2f.S2115.sys) (mdK D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.kap) Tab.t000)
  ![none, some false, some false] {2} :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2115.kap D4Packing.CasePairs.T2f.S2115.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    tn_0 hn_0

end D4Packing.CasePairs.T2f.S2115.T000_c12
