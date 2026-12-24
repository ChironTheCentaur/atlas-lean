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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Q
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K119
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K123
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K125
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K132
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K133
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K134
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K138
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K139
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K146
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K150
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K151
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K154
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K155
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K168
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K178
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K182
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K183
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K184
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K185
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K186
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K187
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K188
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K189
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K190
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K191
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K192
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K193
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K194
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K195
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K196
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K197
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K198
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K199
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K200
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K201
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K202
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K203
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K204
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K205
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K206
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K207
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K208
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K209
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K210
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K211
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K212
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K213
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K214
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K215
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K216
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K217
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K218
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K219
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K220
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K221
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K222
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K223
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K224
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K225
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K226
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K227
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K228
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K229
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K230
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K231
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K232
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K233
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K234
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K235
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K236
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K237
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K238
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K239
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K240
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K241
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K242
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K243
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K244
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K245
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K246
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K247
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K248
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K249
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K250
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K251
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K252
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K253
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K254
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K255
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K256
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K257
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K258
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K259
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K260
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_K261

/-!
# Piece-split canonical chart `c37` (`F = ['0', '0', '0']`, `J = []`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.115246-2.25.json`
sha256: `77c0600007ac82b1707ed0cdbdef222746443bd3e18a19c9e7319dea5cebed09`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 15x15x15, 63553 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2115.T000_c37

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCutPath D4Packing.CasePairs.T2f.S2115 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hn_413 : check cfg tn_413 xp_413 yp_413 = true :=
  check_fillS sn_413 xp_413 yp_413 hs_413
    (And.intro (And.intro (And.intro hn_414 (And.intro (And.intro hn_415 (And.intro (And.intro
    (And.intro trivial (And.intro trivial (And.intro trivial trivial))) trivial) (And.intro
    (And.intro (And.intro (And.intro trivial trivial) (And.intro trivial (And.intro hn_416
    (And.intro trivial (And.intro hn_417 hn_418))))) hn_419) hn_420))) hn_421)) (And.intro
    (And.intro (And.intro (And.intro (And.intro trivial trivial) (And.intro (And.intro trivial
    (And.intro trivial (And.intro trivial trivial))) trivial)) (And.intro hn_422 (And.intro
    (And.intro (And.intro (And.intro trivial trivial) (And.intro trivial trivial)) (And.intro
    (And.intro trivial (And.intro trivial (And.intro hn_423 hn_424))) hn_425)) hn_426))) hn_427)
    (And.intro hn_428 hn_429))) hn_430)

theorem hn_400 : check cfg tn_400 xp_400 yp_400 = true :=
  check_fillS sn_400 xp_400 yp_400 hs_400
    (And.intro (And.intro (And.intro hn_401 (And.intro hn_402 (And.intro (And.intro (And.intro
    trivial (And.intro (And.intro trivial trivial) trivial)) (And.intro (And.intro (And.intro
    trivial trivial) (And.intro trivial (And.intro hn_403 hn_404))) hn_405)) hn_406))) hn_407)
    (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro
    (And.intro trivial trivial) trivial))) trivial) (And.intro (And.intro hn_408 (And.intro
    (And.intro (And.intro trivial trivial) trivial) (And.intro (And.intro trivial trivial)
    (And.intro hn_409 hn_410)))) (And.intro trivial (And.intro trivial (And.intro (And.intro
    (And.intro trivial (And.intro trivial trivial)) (And.intro trivial (And.intro trivial
    trivial))) trivial))))) hn_411) hn_412))

theorem hn_396 : check cfg tn_396 xp_396 yp_396 = true :=
  check_fillS sn_396 xp_396 yp_396 hs_396
    (And.intro (And.intro hn_397 hn_398) hn_399)

theorem hn_392 : check cfg tn_392 xp_392 yp_392 = true :=
  check_fillS sn_392 xp_392 yp_392 hs_392
    (And.intro (And.intro trivial (And.intro hn_393 hn_394)) trivial)

theorem hn_374 : check cfg tn_374 xp_374 yp_374 = true :=
  check_fillS sn_374 xp_374 yp_374 hs_374
    (And.intro (And.intro (And.intro hn_375 hn_376) trivial) trivial)

theorem hn_366 : check cfg tn_366 xp_366 yp_366 = true :=
  check_fillS sn_366 xp_366 yp_366 hs_366
    (And.intro (And.intro trivial (And.intro hn_367 (And.intro (And.intro hn_368 (And.intro
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro trivial (And.intro
    trivial (And.intro trivial trivial))) trivial)) (And.intro trivial (And.intro (And.intro
    hn_369 (And.intro trivial (And.intro (And.intro hn_370 (And.intro hn_371 (And.intro (And.intro
    hn_372 hn_373) (And.intro hn_374 hn_377)))) trivial))) trivial))) trivial) (And.intro
    (And.intro trivial (And.intro trivial (And.intro trivial trivial))) trivial)) hn_378))
    hn_379))) (And.intro (And.intro hn_380 (And.intro hn_381 (And.intro (And.intro (And.intro
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro trivial
    trivial))) trivial) (And.intro (And.intro trivial (And.intro hn_382 (And.intro (And.intro
    trivial (And.intro hn_383 (And.intro (And.intro trivial (And.intro hn_384 (And.intro hn_385
    (And.intro (And.intro hn_386 hn_387) trivial)))) (And.intro hn_388 (And.intro (And.intro
    (And.intro (And.intro hn_389 hn_390) trivial) trivial) hn_391))))) trivial))) trivial))
    (And.intro trivial (And.intro trivial (And.intro trivial trivial)))) (And.intro trivial
    trivial)) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_392
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro trivial trivial) trivial) trivial) trivial) trivial) trivial)) trivial))) trivial)
    (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) trivial)
    trivial)) trivial)) trivial) (And.intro trivial (And.intro (And.intro trivial trivial)
    trivial)))) (And.intro (And.intro trivial trivial) (And.intro trivial (And.intro (And.intro
    trivial (And.intro trivial (And.intro trivial trivial))) trivial)))))) hn_395))

theorem hn_355 : check cfg tn_355 xp_355 yp_355 = true :=
  check_fillS sn_355 xp_355 yp_355 hs_355
    (And.intro (And.intro (And.intro hn_356 (And.intro (And.intro hn_357 (And.intro (And.intro
    (And.intro trivial (And.intro trivial trivial)) trivial) (And.intro (And.intro (And.intro
    trivial trivial) (And.intro trivial trivial)) (And.intro hn_358 hn_359)))) (And.intro trivial
    (And.intro trivial (And.intro (And.intro (And.intro trivial (And.intro trivial trivial))
    (And.intro trivial (And.intro trivial trivial))) trivial))))) (And.intro (And.intro (And.intro
    (And.intro trivial (And.intro (And.intro trivial (And.intro trivial trivial)) trivial))
    (And.intro hn_360 (And.intro (And.intro (And.intro trivial trivial) (And.intro trivial
    trivial)) (And.intro trivial (And.intro hn_361 hn_362))))) (And.intro trivial (And.intro
    trivial (And.intro (And.intro trivial (And.intro (And.intro trivial trivial) (And.intro
    trivial trivial))) trivial)))) hn_363)) (And.intro hn_364 hn_365))

theorem hn_350 : check cfg tn_350 xp_350 yp_350 = true :=
  check_fillS sn_350 xp_350 yp_350 hs_350
    (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial (And.intro
    hn_351 hn_352)) (And.intro trivial (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro trivial trivial) trivial) trivial) trivial) trivial) trivial))) trivial))
    (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) trivial) trivial)))
    trivial)

theorem hn_345 : check cfg tn_345 xp_345 yp_345 = true :=
  check_fillS sn_345 xp_345 yp_345 hs_345
    (And.intro hn_346 hn_347)

theorem hn_340 : check cfg tn_340 xp_340 yp_340 = true :=
  check_fillS sn_340 xp_340 yp_340 hs_340
    (And.intro hn_341 hn_342)

theorem hn_320 : check cfg tn_320 xp_320 yp_320 = true :=
  check_fillS sn_320 xp_320 yp_320 hs_320
    (And.intro (And.intro (And.intro trivial (And.intro (And.intro hn_321 (And.intro hn_322
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial
    (And.intro trivial (And.intro trivial trivial))) trivial) (And.intro (And.intro trivial
    (And.intro hn_323 (And.intro (And.intro hn_324 (And.intro hn_325 (And.intro (And.intro
    (And.intro hn_326 hn_327) trivial) (And.intro (And.intro hn_328 hn_329) trivial)))) trivial)))
    trivial))) trivial) hn_330) (And.intro (And.intro (And.intro trivial (And.intro trivial
    (And.intro trivial trivial))) trivial) (And.intro trivial (And.intro trivial (And.intro
    trivial trivial))))))) hn_331)) (And.intro hn_332 hn_333)) (And.intro (And.intro (And.intro
    hn_334 (And.intro hn_335 (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro trivial (And.intro trivial trivial)) (And.intro trivial (And.intro (And.intro
    hn_336 (And.intro trivial (And.intro (And.intro hn_337 (And.intro trivial (And.intro hn_338
    (And.intro hn_339 (And.intro hn_340 trivial))))) (And.intro hn_343 (And.intro hn_344
    (And.intro (And.intro (And.intro (And.intro hn_345 hn_348) trivial) hn_349) trivial))))))
    trivial))) trivial) (And.intro trivial (And.intro trivial (And.intro trivial trivial))))
    (And.intro hn_350 trivial)) (And.intro (And.intro trivial trivial) (And.intro trivial
    (And.intro trivial (And.intro trivial trivial))))) (And.intro (And.intro trivial trivial)
    (And.intro trivial (And.intro (And.intro trivial (And.intro trivial (And.intro trivial
    trivial))) trivial)))))) hn_353) hn_354))

theorem hn_290 : check cfg tn_290 xp_290 yp_290 = true :=
  check_fillS sn_290 xp_290 yp_290 hs_290
    (And.intro (And.intro hn_291 (And.intro (And.intro (And.intro hn_292 (And.intro hn_293
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial
    (And.intro trivial trivial)) (And.intro trivial (And.intro (And.intro hn_294 (And.intro hn_295
    (And.intro (And.intro hn_296 (And.intro (And.intro (And.intro trivial (And.intro trivial
    (And.intro (And.intro trivial trivial) (And.intro (And.intro trivial trivial) trivial))))
    (And.intro hn_297 hn_298)) trivial)) (And.intro hn_299 (And.intro (And.intro (And.intro hn_300
    hn_301) trivial) trivial))))) trivial))) trivial)) hn_302) trivial) (And.intro (And.intro
    (And.intro trivial (And.intro trivial (And.intro trivial trivial))) trivial) (And.intro
    trivial (And.intro trivial (And.intro trivial trivial))))))) hn_303) hn_304)) (And.intro
    (And.intro (And.intro hn_305 (And.intro (And.intro hn_306 (And.intro (And.intro (And.intro
    (And.intro (And.intro trivial (And.intro (And.intro trivial trivial) (And.intro (And.intro
    trivial (And.intro hn_307 (And.intro (And.intro trivial (And.intro hn_308 (And.intro hn_309
    (And.intro (And.intro hn_310 hn_311) trivial)))) (And.intro hn_312 (And.intro hn_313
    (And.intro (And.intro (And.intro hn_314 hn_315) trivial) trivial)))))) trivial))) trivial)
    hn_316) (And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial)))
    trivial)) (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
    trivial)))))) hn_317)) hn_318) hn_319))

theorem hn_286 : check cfg tn_286 xp_286 yp_286 = true :=
  check_fillS sn_286 xp_286 yp_286 hs_286
    (And.intro (And.intro hn_287 hn_288) hn_289)

theorem hn_275 : check cfg tn_275 xp_275 yp_275 = true :=
  check_fillS sn_275 xp_275 yp_275 hs_275
    (And.intro (And.intro (And.intro (And.intro hn_276 (And.intro (And.intro hn_277 hn_278)
    (And.intro (And.intro (And.intro hn_279 hn_280) hn_281) hn_282))) (And.intro (And.intro
    trivial trivial) (And.intro (And.intro (And.intro trivial (And.intro trivial trivial))
    trivial) trivial))) (And.intro (And.intro trivial trivial) trivial)) (And.intro (And.intro
    (And.intro (And.intro (And.intro (And.intro hn_283 hn_284) hn_285) trivial) (And.intro trivial
    trivial)) (And.intro (And.intro trivial trivial) trivial)) trivial))

theorem hn_265 : check cfg tn_265 xp_265 yp_265 = true :=
  check_fillS sn_265 xp_265 yp_265 hs_265
    (And.intro (And.intro hn_266 (And.intro (And.intro (And.intro hn_267 (And.intro hn_268
    hn_269)) (And.intro (And.intro (And.intro (And.intro hn_270 hn_271) hn_272) hn_273) hn_274))
    (And.intro (And.intro trivial (And.intro (And.intro trivial trivial) trivial)) trivial)))
    (And.intro trivial trivial))

theorem hn_236 : check cfg tn_236 xp_236 yp_236 = true :=
  check_fillS sn_236 xp_236 yp_236 hs_236
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_237
    (And.intro hn_238 (And.intro trivial (And.intro hn_239 hn_240)))) (And.intro (And.intro
    (And.intro hn_241 hn_242) (And.intro (And.intro hn_243 hn_244) hn_245)) (And.intro (And.intro
    (And.intro hn_246 hn_247) hn_248) hn_249))) (And.intro (And.intro (And.intro hn_250 hn_251)
    (And.intro (And.intro hn_252 hn_253) hn_254)) hn_255)) (And.intro (And.intro (And.intro
    (And.intro hn_256 (And.intro hn_257 hn_258)) (And.intro hn_259 hn_260)) hn_261) hn_262))
    trivial) hn_263) hn_264) trivial)

theorem hn_228 : check cfg tn_228 xp_228 yp_228 = true :=
  check_fillS sn_228 xp_228 yp_228 hs_228
    (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro trivial (And.intro
    trivial (And.intro hn_229 (And.intro hn_230 hn_231)))) (And.intro (And.intro trivial trivial)
    (And.intro hn_232 hn_233))) hn_234)) hn_235) trivial)

theorem hn_219 : check cfg tn_219 xp_219 yp_219 = true :=
  check_fillS sn_219 xp_219 yp_219 hs_219
    (And.intro hn_220 (And.intro (And.intro (And.intro trivial trivial) (And.intro (And.intro
    (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro (And.intro trivial
    (And.intro hn_221 (And.intro hn_222 hn_223))) (And.intro hn_224 hn_225))) hn_226) hn_227))
    trivial))

theorem hn_205 : check cfg tn_205 xp_205 yp_205 = true :=
  check_fillS sn_205 xp_205 yp_205 hs_205
    (And.intro (And.intro hn_206 (And.intro (And.intro (And.intro trivial (And.intro hn_207
    hn_208)) (And.intro hn_209 hn_210)) (And.intro hn_211 hn_212))) (And.intro (And.intro hn_213
    (And.intro hn_214 hn_215)) (And.intro (And.intro (And.intro hn_216 trivial) hn_217) hn_218)))

theorem hn_191 : check cfg tn_191 xp_191 yp_191 = true :=
  check_fillS sn_191 xp_191 yp_191 hs_191
    (And.intro (And.intro trivial (And.intro hn_192 (And.intro hn_193 (And.intro trivial
    (And.intro (And.intro hn_194 hn_195) (And.intro hn_196 hn_197)))))) (And.intro hn_198
    (And.intro (And.intro (And.intro trivial (And.intro hn_199 hn_200)) hn_201) (And.intro
    (And.intro hn_202 hn_203) hn_204))))

theorem hn_177 : check cfg tn_177 xp_177 yp_177 = true :=
  check_fillS sn_177 xp_177 yp_177 hs_177
    (And.intro (And.intro (And.intro (And.intro (And.intro trivial hn_178) (And.intro hn_179
    (And.intro (And.intro (And.intro hn_180 hn_181) hn_182) hn_183))) (And.intro (And.intro
    trivial (And.intro (And.intro trivial trivial) trivial)) (And.intro trivial trivial)))
    (And.intro (And.intro (And.intro (And.intro hn_184 hn_185) trivial) trivial) (And.intro
    trivial trivial))) (And.intro (And.intro (And.intro (And.intro trivial trivial) trivial)
    trivial) trivial))

theorem hn_148 : check cfg tn_148 xp_148 yp_148 = true :=
  check_fillS sn_148 xp_148 yp_148 hs_148
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_149 (And.intro
    trivial (And.intro hn_150 (And.intro hn_151 hn_152)))) (And.intro (And.intro hn_153 (And.intro
    hn_154 hn_155)) (And.intro (And.intro hn_156 hn_157) hn_158))) (And.intro (And.intro
    (And.intro (And.intro hn_159 (And.intro hn_160 hn_161)) hn_162) (And.intro (And.intro
    (And.intro hn_163 hn_164) hn_165) hn_166)) hn_167)) (And.intro (And.intro (And.intro
    (And.intro hn_168 (And.intro hn_169 hn_170)) (And.intro hn_171 hn_172)) hn_173) hn_174))
    hn_175) trivial) hn_176)

theorem hn_141 : check cfg tn_141 xp_141 yp_141 = true :=
  check_fillS sn_141 xp_141 yp_141 hs_141
    (And.intro (And.intro (And.intro trivial (And.intro (And.intro trivial (And.intro trivial
    (And.intro hn_142 hn_143))) (And.intro hn_144 hn_145))) hn_146) hn_147)

theorem hn_132 : check cfg tn_132 xp_132 yp_132 = true :=
  check_fillS sn_132 xp_132 yp_132 hs_132
    (And.intro (And.intro hn_133 (And.intro (And.intro trivial trivial) (And.intro (And.intro
    (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro hn_134 (And.intro
    (And.intro hn_135 (And.intro hn_136 hn_137)) hn_138))) hn_139) hn_140))) (And.intro (And.intro
    (And.intro (And.intro trivial trivial) (And.intro trivial trivial)) (And.intro (And.intro
    trivial trivial) trivial)) trivial))

theorem hn_124 : check cfg tn_124 xp_124 yp_124 = true :=
  check_fillS sn_124 xp_124 yp_124 hs_124
    (And.intro hn_125 (And.intro (And.intro (And.intro hn_126 hn_127) (And.intro trivial
    (And.intro trivial trivial))) (And.intro (And.intro (And.intro (And.intro hn_128 hn_129)
    hn_130) hn_131) trivial)))

theorem hn_111 : check cfg tn_111 xp_111 yp_111 = true :=
  check_fillS sn_111 xp_111 yp_111 hs_111
    (And.intro (And.intro hn_112 (And.intro hn_113 (And.intro hn_114 hn_115))) (And.intro
    (And.intro (And.intro hn_116 (And.intro (And.intro hn_117 hn_118) hn_119)) (And.intro hn_120
    hn_121)) (And.intro hn_122 hn_123)))

theorem hn_97 : check cfg tn_97 xp_97 yp_97 = true :=
  check_fillS sn_97 xp_97 yp_97 hs_97
    (And.intro hn_98 (And.intro (And.intro hn_99 (And.intro trivial (And.intro hn_100 (And.intro
    hn_101 (And.intro hn_102 hn_103))))) (And.intro (And.intro hn_104 (And.intro (And.intro hn_105
    hn_106) hn_107)) (And.intro (And.intro hn_108 hn_109) hn_110))))

theorem hn_64 : check cfg tn_64 xp_64 yp_64 = true :=
  check_fillS sn_64 xp_64 yp_64 hs_64
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial
    (And.intro hn_65 (And.intro hn_66 hn_67))) (And.intro (And.intro hn_68 (And.intro hn_69
    hn_70)) (And.intro (And.intro hn_71 hn_72) hn_73))) (And.intro (And.intro (And.intro hn_74
    hn_75) (And.intro (And.intro hn_76 hn_77) hn_78)) hn_79)) (And.intro (And.intro (And.intro
    (And.intro (And.intro hn_80 (And.intro hn_81 hn_82)) (And.intro (And.intro hn_83 hn_84)
    hn_85)) hn_86) hn_87) hn_88)) hn_89) hn_90) trivial)

theorem hn_56 : check cfg tn_56 xp_56 yp_56 = true :=
  check_fillS sn_56 xp_56 yp_56 hs_56
    (And.intro (And.intro (And.intro trivial (And.intro hn_57 (And.intro (And.intro trivial
    (And.intro hn_58 (And.intro hn_59 hn_60))) hn_61))) hn_62) hn_63)

theorem hn_47 : check cfg tn_47 xp_47 yp_47 = true :=
  check_fillS sn_47 xp_47 yp_47 hs_47
    (And.intro hn_48 (And.intro (And.intro trivial (And.intro (And.intro hn_49 (And.intro
    (And.intro trivial trivial) (And.intro (And.intro hn_50 (And.intro hn_51 hn_52)) hn_53)))
    hn_54)) hn_55))

theorem hn_38 : check cfg tn_38 xp_38 yp_38 = true :=
  check_fillS sn_38 xp_38 yp_38 hs_38
    (And.intro (And.intro hn_39 (And.intro (And.intro hn_40 (And.intro (And.intro (And.intro hn_41
    hn_42) hn_43) hn_44)) (And.intro trivial trivial))) (And.intro (And.intro (And.intro
    (And.intro hn_45 hn_46) trivial) trivial) trivial))

theorem hn_31 : check cfg tn_31 xp_31 yp_31 = true :=
  check_fillS sn_31 xp_31 yp_31 hs_31
    (And.intro (And.intro trivial (And.intro (And.intro hn_32 hn_33) (And.intro trivial trivial)))
    (And.intro hn_34 (And.intro (And.intro (And.intro hn_35 hn_36) hn_37) trivial)))

theorem hn_4 : check cfg tn_4 xp_4 yp_4 = true :=
  check_fillS sn_4 xp_4 yp_4 hs_4
    (And.intro trivial (And.intro hn_5 (And.intro hn_6 (And.intro (And.intro hn_7 (And.intro hn_8
    (And.intro hn_9 (And.intro hn_10 hn_11)))) (And.intro (And.intro (And.intro trivial (And.intro
    hn_12 (And.intro hn_13 (And.intro hn_14 (And.intro hn_15 hn_16))))) (And.intro (And.intro
    hn_17 (And.intro hn_18 hn_19)) (And.intro (And.intro (And.intro hn_20 hn_21) hn_22) hn_23)))
    (And.intro (And.intro (And.intro hn_24 hn_25) (And.intro (And.intro (And.intro hn_26 hn_27)
    hn_28) hn_29)) hn_30))))))

theorem hn_0 : check cfg tn_0 x_tot y_tot = true :=
  check_fillS sn_0 x_tot y_tot hs_0
    (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro
    hn_1 (And.intro hn_2 (And.intro hn_3 (And.intro (And.intro (And.intro hn_4 hn_31) hn_38)
    (And.intro (And.intro (And.intro (And.intro hn_47 (And.intro hn_56 hn_64)) hn_91) (And.intro
    (And.intro trivial trivial) trivial)) (And.intro (And.intro (And.intro (And.intro trivial
    trivial) trivial) trivial) trivial)))))))) (And.intro (And.intro trivial (And.intro hn_92
    (And.intro hn_93 (And.intro hn_94 (And.intro (And.intro (And.intro (And.intro hn_95 (And.intro
    trivial (And.intro hn_96 (And.intro hn_97 hn_111)))) hn_124) (And.intro (And.intro hn_132
    (And.intro (And.intro hn_141 hn_148) (And.intro trivial trivial))) (And.intro trivial
    trivial))) hn_177))))) (And.intro (And.intro hn_186 (And.intro hn_187 (And.intro hn_188
    (And.intro (And.intro (And.intro (And.intro hn_189 (And.intro hn_190 (And.intro trivial
    (And.intro hn_191 hn_205)))) (And.intro hn_219 (And.intro hn_228 hn_236))) hn_265) hn_275))))
    hn_286))) hn_290) (And.intro hn_320 hn_355)) (And.intro (And.intro (And.intro hn_366 hn_396)
    hn_400) hn_413))

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2115.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2115.kap Tab.t000 F_ch := by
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
  ![(D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2115.sys (D4Packing.CasePairs.T2f.S2115.tab.fd.G3 D4Packing.CasePairs.T2f.S2115.sys) (mdK D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.kap) Tab.t000)
  ![some false, some false, some false] ∅ :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2115.kap D4Packing.CasePairs.T2f.S2115.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    tn_0 hn_0

end D4Packing.CasePairs.T2f.S2115.T000_c37
