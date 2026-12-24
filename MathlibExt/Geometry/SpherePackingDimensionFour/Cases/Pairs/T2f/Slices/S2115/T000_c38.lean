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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Q
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K119
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K123
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K125
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K132
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K133
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K134
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K138
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K139
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K146
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K150
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K151
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K154
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K155
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K168
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K178
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K182
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K183
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K184
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K185
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K186
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K187
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K188
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K189
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K190
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K191
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K192
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K193
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K194
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K195
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K196
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K197
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K198
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K199
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K200
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K201
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K202
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K203
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K204
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K205
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K206
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K207
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K208
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K209
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K210
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K211
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K212
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K213
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K214
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K215
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K216
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K217
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K218
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K219
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K220
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K221
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K222
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K223
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K224
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K225
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K226
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K227
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K228
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K229
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K230
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K231
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K232
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K233
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K234
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K235
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K236
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K237
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K238
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K239
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K240
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K241
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K242
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K243
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K244
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K245
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K246
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K247
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K248
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K249
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K250
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K251
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K252
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K253
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K254
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K255
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K256
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K257
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K258
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K259
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K260
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K261
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K262
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K263
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K264
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K265
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K266
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K267
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K268
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K269
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K270
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K271
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K272
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K273
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K274
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K275
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K276
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K277
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K278
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K279
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K280
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K281
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K282
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K283
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K284
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K285
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K286
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K287
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K288
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K289
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K290
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K291
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K292
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K293
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K294
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K295
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K296
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K297
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K298
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K299
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K300
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K301
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K302
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K303
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K304
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K305
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K306
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K307
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K308
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K309
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K310
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K311
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K312
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K313
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K314
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K315
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K316
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K317
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K318
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K319
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K320
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K321
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K322
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K323
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K324
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K325
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K326
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K327
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K328
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K329
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K330
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K331
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K332
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K333
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K334
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K335
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K336
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K337
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K338
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K339
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K340
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K341
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K342
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K343
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K344
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K345
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K346
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K347
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K348
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K349
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K350
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K351
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K352
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K353
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K354
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K355
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K356
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K357
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K358
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K359
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K360
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K361
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K362
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K363
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K364
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K365
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K366
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K367
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K368
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K369
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K370
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K371
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K372
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K373
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K374
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K375
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K376
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K377
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K378
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K379
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K380
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K381
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K382
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K383
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K384
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K385
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K386
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K387
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K388
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K389
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K390
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K391
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K392
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K393
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K394
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K395
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K396
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K397
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K398
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K399
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K400
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K401
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K402
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K403
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K404
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K405
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K406
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K407
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K408
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K409
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K410
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K411
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K412
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K413
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K414
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K415
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K416
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K417
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K418
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K419
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K420
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K421
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K422
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K423
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K424
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K425
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K426
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K427
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K428
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K429
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K430
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K431
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K432
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K433
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K434
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K435
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K436
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K437
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K438
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K439
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K440
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K441
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K442
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K443
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K444
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K445
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K446
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K447
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K448
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K449
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K450
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K451
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K452
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K453
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K454
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K455
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K456
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K457
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K458
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K459
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K460
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K461
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K462
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K463
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K464
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K465
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K466
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K467
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K468
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K469
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K470
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K471
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K472
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K473
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K474
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K475
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K476
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K477
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K478
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K479
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K480
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K481
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K482
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K483
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K484
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K485
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K486
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K487
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K488
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K489
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K490
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K491
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K492
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K493
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K494
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K495
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K496
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K497
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K498
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K499
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K500
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K501
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K502
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K503
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K504
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K505
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K506
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K507
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K508
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K509
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K510
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K511
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K512
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K513
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K514
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K515
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K516
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K517
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K518
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K519
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K520
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K521
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K522
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K523
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K524
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K525
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K526
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K527
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K528
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K529
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K530
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K531
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K532
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K533
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K534
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K535
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K536
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K537
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K538
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K539
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K540
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K541
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K542
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K543
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K544
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K545
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K546
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K547
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K548
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K549
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K550
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K551
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K552
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K553
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K554
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K555
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K556
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K557
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K558
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K559
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K560
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K561
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K562
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K563
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K564
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K565
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K566
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K567
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K568
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K569
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K570
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K571
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K572
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K573
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K574
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K575
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K576
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K577
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K578
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K579
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K580
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_K581

/-!
# Piece-split canonical chart `c38` (`F = ['0', '0', '1']`, `J = []`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.115246-2.25.json`
sha256: `77c0600007ac82b1707ed0cdbdef222746443bd3e18a19c9e7319dea5cebed09`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 15x15x15, 134563 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2115.T000_c38

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCutPath D4Packing.CasePairs.T2f.S2115 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hn_918 : check cfg tn_918 xp_918 yp_918 = true :=
  check_fillS sn_918 xp_918 yp_918 hs_918
    (And.intro trivial (And.intro (And.intro trivial (And.intro trivial (And.intro hn_919
    hn_920))) hn_921))

theorem hn_913 : check cfg tn_913 xp_913 yp_913 = true :=
  check_fillS sn_913 xp_913 yp_913 hs_913
    (And.intro (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro (And.intro
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
    (And.intro trivial trivial)))))) trivial) (And.intro hn_914 (And.intro trivial (And.intro
    trivial (And.intro (And.intro trivial (And.intro hn_915 (And.intro (And.intro trivial
    (And.intro hn_916 hn_917)) trivial))) trivial)))))) (And.intro trivial (And.intro (And.intro
    trivial trivial) trivial)))

theorem hn_903 : check cfg tn_903 xp_903 yp_903 = true :=
  check_fillS sn_903 xp_903 yp_903 hs_903
    (And.intro hn_904 hn_905)

theorem hn_900 : check cfg tn_900 xp_900 yp_900 = true :=
  check_fillS sn_900 xp_900 yp_900 hs_900
    (And.intro (And.intro trivial (And.intro trivial (And.intro (And.intro trivial hn_901)
    hn_902))) trivial)

theorem hn_895 : check cfg tn_895 xp_895 yp_895 = true :=
  check_fillS sn_895 xp_895 yp_895 hs_895
    (And.intro (And.intro trivial trivial) (And.intro hn_896 (And.intro trivial (And.intro trivial
    (And.intro (And.intro trivial (And.intro trivial (And.intro (And.intro hn_897 (And.intro
    trivial (And.intro hn_898 hn_899))) trivial))) trivial)))))

theorem hn_891 : check cfg tn_891 xp_891 yp_891 = true :=
  check_fillS sn_891 xp_891 yp_891 hs_891
    (And.intro (And.intro (And.intro hn_892 hn_893) (And.intro (And.intro trivial trivial)
    (And.intro trivial trivial))) (And.intro (And.intro (And.intro trivial (And.intro trivial
    trivial)) (And.intro trivial (And.intro trivial trivial))) trivial))

theorem hn_882 : check cfg tn_882 xp_882 yp_882 = true :=
  check_fillS sn_882 xp_882 yp_882 hs_882
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_883 (And.intro hn_884
    hn_885)) hn_886) trivial) hn_887) trivial) trivial)

theorem hn_873 : check cfg tn_873 xp_873 yp_873 = true :=
  check_fillS sn_873 xp_873 yp_873 hs_873
    (And.intro (And.intro trivial (And.intro trivial (And.intro (And.intro hn_874 (And.intro
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro
    (And.intro trivial (And.intro trivial (And.intro (And.intro trivial trivial) trivial)))
    trivial)) trivial) trivial) (And.intro (And.intro (And.intro (And.intro (And.intro hn_875
    hn_876) hn_877) hn_878) trivial) trivial)) trivial) trivial) trivial)) (And.intro trivial
    trivial)))) (And.intro (And.intro trivial (And.intro (And.intro trivial trivial) (And.intro
    trivial trivial))) trivial))

theorem hn_872 : check cfg tn_872 xp_872 yp_872 = true :=
  check_fillS sn_872 xp_872 yp_872 hs_872
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro
    (And.intro trivial trivial) trivial)) (And.intro (And.intro (And.intro trivial hn_873)
    trivial) hn_879)) (And.intro (And.intro (And.intro trivial (And.intro (And.intro (And.intro
    trivial (And.intro trivial (And.intro (And.intro (And.intro hn_880 (And.intro (And.intro
    hn_881 hn_882) trivial)) (And.intro trivial trivial)) (And.intro trivial trivial)))) hn_888)
    trivial)) hn_889) hn_890)) hn_891) (And.intro hn_894 (And.intro (And.intro (And.intro
    (And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial))) trivial)
    (And.intro (And.intro hn_895 (And.intro (And.intro (And.intro trivial trivial) trivial)
    (And.intro (And.intro trivial trivial) (And.intro (And.intro trivial (And.intro (And.intro
    (And.intro trivial (And.intro hn_900 hn_903)) hn_906) hn_907)) hn_908)))) hn_909)) hn_910)
    hn_911))) (And.intro (And.intro hn_912 (And.intro (And.intro (And.intro (And.intro (And.intro
    trivial trivial) (And.intro (And.intro trivial (And.intro trivial trivial)) trivial))
    (And.intro hn_913 (And.intro (And.intro (And.intro (And.intro trivial trivial) (And.intro
    trivial trivial)) (And.intro (And.intro trivial (And.intro trivial (And.intro (And.intro
    (And.intro trivial (And.intro (And.intro hn_918 hn_922) hn_923)) trivial) hn_924))) hn_925))
    hn_926))) hn_927) hn_928)) hn_929))

theorem hn_865 : check cfg tn_865 xp_865 yp_865 = true :=
  check_fillS sn_865 xp_865 yp_865 hs_865
    (And.intro (And.intro (And.intro hn_866 hn_867) hn_868) (And.intro (And.intro hn_869 hn_870)
    hn_871))

theorem hn_861 : check cfg tn_861 xp_861 yp_861 = true :=
  check_fillS sn_861 xp_861 yp_861 hs_861
    (And.intro (And.intro hn_862 hn_863) hn_864)

theorem hn_857 : check cfg tn_857 xp_857 yp_857 = true :=
  check_fillS sn_857 xp_857 yp_857 hs_857
    (And.intro (And.intro hn_858 hn_859) trivial)

theorem hn_854 : check cfg tn_854 xp_854 yp_854 = true :=
  check_fillS sn_854 xp_854 yp_854 hs_854
    (And.intro hn_855 hn_856)

theorem hn_806 : check cfg tn_806 xp_806 yp_806 = true :=
  check_fillS sn_806 xp_806 yp_806 hs_806
    (And.intro (And.intro trivial (And.intro (And.intro hn_807 (And.intro hn_808 (And.intro
    (And.intro hn_809 (And.intro hn_810 hn_811)) (And.intro hn_812 (And.intro (And.intro hn_813
    hn_814) hn_815))))) (And.intro hn_816 hn_817))) (And.intro (And.intro (And.intro hn_818
    (And.intro hn_819 (And.intro (And.intro hn_820 hn_821) (And.intro (And.intro hn_822 (And.intro
    hn_823 hn_824)) hn_825)))) (And.intro hn_826 (And.intro hn_827 hn_828))) (And.intro (And.intro
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_829 hn_830)) (And.intro
    (And.intro hn_831 hn_832) (And.intro hn_833 hn_834))) (And.intro (And.intro hn_835 (And.intro
    (And.intro hn_836 hn_837) hn_838)) (And.intro (And.intro (And.intro hn_839 hn_840) hn_841)
    hn_842))) (And.intro (And.intro (And.intro (And.intro hn_843 hn_844) hn_845) hn_846) hn_847))
    (And.intro (And.intro (And.intro (And.intro (And.intro hn_848 hn_849) hn_850) hn_851) hn_852)
    trivial)) hn_853)))

theorem hn_790 : check cfg tn_790 xp_790 yp_790 = true :=
  check_fillS sn_790 xp_790 yp_790 hs_790
    (And.intro hn_791 (And.intro hn_792 (And.intro (And.intro hn_793 (And.intro hn_794 (And.intro
    hn_795 hn_796))) (And.intro (And.intro hn_797 (And.intro hn_798 (And.intro hn_799 hn_800)))
    (And.intro (And.intro hn_801 (And.intro (And.intro hn_802 hn_803) hn_804)) hn_805)))))

theorem hn_786 : check cfg tn_786 xp_786 yp_786 = true :=
  check_fillS sn_786 xp_786 yp_786 hs_786
    (And.intro hn_787 hn_788)

theorem hn_782 : check cfg tn_782 xp_782 yp_782 = true :=
  check_fillS sn_782 xp_782 yp_782 hs_782
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro trivial (And.intro
    trivial (And.intro (And.intro trivial trivial) trivial))) trivial)) hn_783) hn_784) trivial)

theorem hn_777 : check cfg tn_777 xp_777 yp_777 = true :=
  check_fillS sn_777 xp_777 yp_777 hs_777
    (And.intro hn_778 hn_779)

theorem hn_772 : check cfg tn_772 xp_772 yp_772 = true :=
  check_fillS sn_772 xp_772 yp_772 hs_772
    (And.intro (And.intro hn_773 hn_774) trivial)

theorem hn_768 : check cfg tn_768 xp_768 yp_768 = true :=
  check_fillS sn_768 xp_768 yp_768 hs_768
    (And.intro hn_769 hn_770)

theorem hn_763 : check cfg tn_763 xp_763 yp_763 = true :=
  check_fillS sn_763 xp_763 yp_763 hs_763
    (And.intro hn_764 hn_765)

theorem hn_756 : check cfg tn_756 xp_756 yp_756 = true :=
  check_fillS sn_756 xp_756 yp_756 hs_756
    (And.intro hn_757 hn_758)

theorem hn_746 : check cfg tn_746 xp_746 yp_746 = true :=
  check_fillS sn_746 xp_746 yp_746 hs_746
    (And.intro trivial (And.intro hn_747 hn_748))

theorem hn_743 : check cfg tn_743 xp_743 yp_743 = true :=
  check_fillS sn_743 xp_743 yp_743 hs_743
    (And.intro hn_744 hn_745)

theorem hn_740 : check cfg tn_740 xp_740 yp_740 = true :=
  check_fillS sn_740 xp_740 yp_740 hs_740
    (And.intro (And.intro (And.intro hn_741 hn_742) trivial) trivial)

theorem hn_734 : check cfg tn_734 xp_734 yp_734 = true :=
  check_fillS sn_734 xp_734 yp_734 hs_734
    (And.intro (And.intro hn_735 hn_736) hn_737)

theorem hn_730 : check cfg tn_730 xp_730 yp_730 = true :=
  check_fillS sn_730 xp_730 yp_730 hs_730
    (And.intro hn_731 hn_732)

theorem hn_725 : check cfg tn_725 xp_725 yp_725 = true :=
  check_fillS sn_725 xp_725 yp_725 hs_725
    (And.intro (And.intro trivial (And.intro (And.intro trivial (And.intro trivial (And.intro
    trivial (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial (And.intro
    trivial trivial)))))))) (And.intro hn_726 hn_727))) hn_728)

theorem hn_722 : check cfg tn_722 xp_722 yp_722 = true :=
  check_fillS sn_722 xp_722 yp_722 hs_722
    (And.intro hn_723 (And.intro (And.intro trivial (And.intro hn_724 (And.intro trivial
    (And.intro hn_725 (And.intro (And.intro hn_729 (And.intro (And.intro (And.intro trivial
    (And.intro hn_730 (And.intro hn_733 hn_734))) (And.intro hn_738 (And.intro hn_739 hn_740)))
    (And.intro hn_743 (And.intro (And.intro (And.intro (And.intro trivial (And.intro (And.intro
    hn_746 hn_749) (And.intro (And.intro hn_750 hn_751) (And.intro (And.intro hn_752 hn_753)
    trivial)))) hn_754) (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial
    (And.intro hn_755 hn_756))) (And.intro hn_759 (And.intro hn_760 (And.intro (And.intro hn_761
    hn_762) hn_763)))) (And.intro (And.intro (And.intro (And.intro hn_766 hn_767) trivial)
    (And.intro hn_768 trivial)) hn_771)) hn_772)) hn_775)))) hn_776))))) (And.intro (And.intro
    (And.intro hn_777 hn_780) hn_781) (And.intro hn_782 (And.intro (And.intro (And.intro
    (And.intro (And.intro hn_785 hn_786) trivial) trivial) hn_789) trivial)))))

theorem hn_715 : check cfg tn_715 xp_715 yp_715 = true :=
  check_fillS sn_715 xp_715 yp_715 hs_715
    (And.intro hn_716 hn_717)

theorem hn_705 : check cfg tn_705 xp_705 yp_705 = true :=
  check_fillS sn_705 xp_705 yp_705 hs_705
    (And.intro hn_706 hn_707)

theorem hn_702 : check cfg tn_702 xp_702 yp_702 = true :=
  check_fillS sn_702 xp_702 yp_702 hs_702
    (And.intro hn_703 hn_704)

theorem hn_699 : check cfg tn_699 xp_699 yp_699 = true :=
  check_fillS sn_699 xp_699 yp_699 hs_699
    (And.intro hn_700 hn_701)

theorem hn_677 : check cfg tn_677 xp_677 yp_677 = true :=
  check_fillS sn_677 xp_677 yp_677 hs_677
    (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro trivial (And.intro
    (And.intro trivial (And.intro trivial (And.intro trivial trivial))) (And.intro trivial
    trivial))))) hn_678) hn_679)

theorem hn_674 : check cfg tn_674 xp_674 yp_674 = true :=
  check_fillS sn_674 xp_674 yp_674 hs_674
    (And.intro hn_675 hn_676)

theorem hn_669 : check cfg tn_669 xp_669 yp_669 = true :=
  check_fillS sn_669 xp_669 yp_669 hs_669
    (And.intro trivial (And.intro hn_670 hn_671))

theorem hn_666 : check cfg tn_666 xp_666 yp_666 = true :=
  check_fillS sn_666 xp_666 yp_666 hs_666
    (And.intro trivial (And.intro hn_667 (And.intro (And.intro trivial (And.intro trivial
    (And.intro trivial (And.intro hn_668 (And.intro hn_669 (And.intro hn_672 (And.intro (And.intro
    (And.intro hn_673 (And.intro (And.intro hn_674 hn_677) (And.intro hn_680 hn_681))) (And.intro
    (And.intro hn_682 (And.intro (And.intro hn_683 (And.intro (And.intro (And.intro hn_684
    (And.intro hn_685 hn_686)) (And.intro (And.intro hn_687 (And.intro hn_688 hn_689)) hn_690))
    hn_691)) (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro
    hn_692 hn_693))) (And.intro hn_694 (And.intro hn_695 (And.intro (And.intro hn_696 hn_697)
    hn_698)))) hn_699) (And.intro (And.intro (And.intro (And.intro hn_702 hn_705) trivial) hn_708)
    trivial)))) hn_709)) hn_710))))))) (And.intro hn_711 (And.intro (And.intro (And.intro hn_712
    hn_713) hn_714) (And.intro (And.intro hn_715 (And.intro (And.intro (And.intro (And.intro
    hn_718 hn_719) trivial) trivial) hn_720)) trivial))))))

theorem hn_659 : check cfg tn_659 xp_659 yp_659 = true :=
  check_fillS sn_659 xp_659 yp_659 hs_659
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_660 hn_661)
    hn_662) hn_663) hn_664) hn_665) trivial) trivial) trivial) trivial) trivial) trivial) trivial)
    trivial) trivial) trivial)

theorem hn_652 : check cfg tn_652 xp_652 yp_652 = true :=
  check_fillS sn_652 xp_652 yp_652 hs_652
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_653 hn_654) hn_655)
    hn_656) hn_657) hn_658) trivial) trivial) trivial) trivial) trivial) trivial) trivial)
    trivial) trivial)

theorem hn_634 : check cfg tn_634 xp_634 yp_634 = true :=
  check_fillS sn_634 xp_634 yp_634 hs_634
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_635 (And.intro
    hn_636 (And.intro hn_637 hn_638))) (And.intro hn_639 hn_640)) (And.intro (And.intro (And.intro
    (And.intro hn_641 hn_642) hn_643) hn_644) hn_645)) (And.intro (And.intro (And.intro (And.intro
    (And.intro hn_646 hn_647) hn_648) hn_649) hn_650) trivial)) hn_651) trivial) trivial)

theorem hn_629 : check cfg tn_629 xp_629 yp_629 = true :=
  check_fillS sn_629 xp_629 yp_629 hs_629
    (And.intro (And.intro (And.intro hn_630 hn_631) trivial) trivial)

theorem hn_599 : check cfg tn_599 xp_599 yp_599 = true :=
  check_fillS sn_599 xp_599 yp_599 hs_599
    (And.intro hn_600 hn_601)

theorem hn_581 : check cfg tn_581 xp_581 yp_581 = true :=
  check_fillS sn_581 xp_581 yp_581 hs_581
    (And.intro (And.intro (And.intro (And.intro (And.intro hn_582 (And.intro hn_583 (And.intro
    (And.intro hn_584 (And.intro hn_585 (And.intro hn_586 hn_587))) (And.intro hn_588 hn_589))))
    (And.intro hn_590 hn_591)) (And.intro (And.intro (And.intro (And.intro hn_592 (And.intro
    hn_593 hn_594)) (And.intro (And.intro (And.intro hn_595 (And.intro hn_596 hn_597)) (And.intro
    (And.intro (And.intro hn_598 hn_599) hn_602) (And.intro (And.intro (And.intro hn_603 hn_604)
    hn_605) trivial))) hn_606)) (And.intro (And.intro (And.intro (And.intro hn_607 (And.intro
    (And.intro hn_608 hn_609) hn_610)) (And.intro (And.intro (And.intro hn_611 hn_612) hn_613)
    hn_614)) hn_615) hn_616)) hn_617)) (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro hn_618 (And.intro hn_619 (And.intro hn_620 hn_621))) (And.intro (And.intro hn_622
    hn_623) hn_624)) (And.intro (And.intro (And.intro (And.intro hn_625 hn_626) hn_627) hn_628)
    trivial)) hn_629) trivial) hn_632)) hn_633)

theorem hn_535 : check cfg tn_535 xp_535 yp_535 = true :=
  check_fillS sn_535 xp_535 yp_535 hs_535
    (And.intro (And.intro (And.intro (And.intro hn_536 (And.intro (And.intro trivial (And.intro
    hn_537 (And.intro hn_538 (And.intro hn_539 hn_540)))) (And.intro hn_541 (And.intro hn_542
    hn_543)))) (And.intro (And.intro (And.intro hn_544 (And.intro (And.intro hn_545 hn_546)
    (And.intro (And.intro (And.intro hn_547 hn_548) (And.intro (And.intro hn_549 hn_550) hn_551))
    hn_552))) (And.intro (And.intro hn_553 hn_554) hn_555)) (And.intro (And.intro (And.intro
    (And.intro (And.intro hn_556 (And.intro hn_557 hn_558)) hn_559) (And.intro (And.intro
    (And.intro hn_560 hn_561) hn_562) hn_563)) hn_564) hn_565))) (And.intro (And.intro hn_566
    hn_567) hn_568)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_569
    (And.intro hn_570 hn_571)) (And.intro (And.intro (And.intro hn_572 hn_573) hn_574) hn_575))
    (And.intro (And.intro (And.intro hn_576 hn_577) hn_578) trivial)) (And.intro (And.intro hn_579
    trivial) trivial)) hn_580) trivial))

theorem hn_497 : check cfg tn_497 xp_497 yp_497 = true :=
  check_fillS sn_497 xp_497 yp_497 hs_497
    (And.intro (And.intro trivial (And.intro trivial (And.intro hn_498 (And.intro hn_499
    (And.intro hn_500 hn_501))))) (And.intro (And.intro hn_502 (And.intro (And.intro hn_503
    (And.intro hn_504 (And.intro hn_505 (And.intro hn_506 hn_507)))) (And.intro (And.intro hn_508
    (And.intro hn_509 (And.intro hn_510 hn_511))) (And.intro (And.intro hn_512 (And.intro hn_513
    hn_514)) hn_515)))) (And.intro (And.intro (And.intro hn_516 (And.intro hn_517 (And.intro
    hn_518 (And.intro hn_519 hn_520)))) (And.intro (And.intro hn_521 (And.intro hn_522 (And.intro
    hn_523 hn_524))) (And.intro (And.intro hn_525 (And.intro hn_526 hn_527)) hn_528))) (And.intro
    (And.intro (And.intro (And.intro hn_529 (And.intro hn_530 hn_531)) hn_532) hn_533) hn_534))))

theorem hn_460 : check cfg tn_460 xp_460 yp_460 = true :=
  check_fillS sn_460 xp_460 yp_460 hs_460
    (And.intro (And.intro hn_461 (And.intro (And.intro (And.intro (And.intro hn_462 (And.intro
    (And.intro hn_463 (And.intro hn_464 hn_465)) hn_466)) (And.intro (And.intro (And.intro
    (And.intro hn_467 (And.intro (And.intro hn_468 (And.intro hn_469 hn_470)) hn_471)) (And.intro
    (And.intro (And.intro hn_472 (And.intro hn_473 (And.intro (And.intro hn_474 (And.intro hn_475
    hn_476)) hn_477))) hn_478) (And.intro (And.intro (And.intro (And.intro (And.intro hn_479
    hn_480) hn_481) (And.intro (And.intro hn_482 hn_483) trivial)) hn_484) trivial))) hn_485)
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_486 hn_487) (And.intro
    (And.intro (And.intro hn_488 hn_489) hn_490) hn_491)) hn_492) hn_493) hn_494) trivial)))
    hn_495) hn_496)) trivial)

theorem hn_414 : check cfg tn_414 xp_414 yp_414 = true :=
  check_fillS sn_414 xp_414 yp_414 hs_414
    (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro trivial (And.intro
    trivial (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
    trivial)))))))) (And.intro (And.intro trivial (And.intro hn_415 (And.intro hn_416 hn_417)))
    (And.intro (And.intro hn_418 (And.intro hn_419 (And.intro hn_420 hn_421))) hn_422)))
    (And.intro hn_423 (And.intro (And.intro (And.intro (And.intro (And.intro hn_424 (And.intro
    hn_425 (And.intro (And.intro hn_426 hn_427) hn_428))) hn_429) (And.intro (And.intro (And.intro
    (And.intro (And.intro trivial (And.intro hn_430 (And.intro hn_431 hn_432))) hn_433) (And.intro
    (And.intro (And.intro hn_434 (And.intro (And.intro hn_435 (And.intro hn_436 (And.intro
    (And.intro hn_437 hn_438) hn_439))) hn_440)) (And.intro (And.intro (And.intro (And.intro
    hn_441 hn_442) (And.intro hn_443 hn_444)) hn_445) hn_446)) hn_447)) (And.intro (And.intro
    (And.intro (And.intro (And.intro hn_448 hn_449) (And.intro (And.intro (And.intro hn_450
    hn_451) hn_452) hn_453)) hn_454) hn_455) hn_456)) hn_457)) hn_458) hn_459)))

theorem hn_410 : check cfg tn_410 xp_410 yp_410 = true :=
  check_fillS sn_410 xp_410 yp_410 hs_410
    (And.intro (And.intro hn_411 (And.intro (And.intro (And.intro (And.intro hn_412 hn_413)
    trivial) trivial) trivial)) trivial)

theorem hn_402 : check cfg tn_402 xp_402 yp_402 = true :=
  check_fillS sn_402 xp_402 yp_402 hs_402
    (And.intro hn_403 hn_404)

theorem hn_399 : check cfg tn_399 xp_399 yp_399 = true :=
  check_fillS sn_399 xp_399 yp_399 hs_399
    (And.intro hn_400 hn_401)

theorem hn_389 : check cfg tn_389 xp_389 yp_389 = true :=
  check_fillS sn_389 xp_389 yp_389 hs_389
    (And.intro hn_390 hn_391)

theorem hn_382 : check cfg tn_382 xp_382 yp_382 = true :=
  check_fillS sn_382 xp_382 yp_382 hs_382
    (And.intro hn_383 hn_384)

theorem hn_371 : check cfg tn_371 xp_371 yp_371 = true :=
  check_fillS sn_371 xp_371 yp_371 hs_371
    (And.intro hn_372 hn_373)

theorem hn_368 : check cfg tn_368 xp_368 yp_368 = true :=
  check_fillS sn_368 xp_368 yp_368 hs_368
    (And.intro hn_369 hn_370)

theorem hn_361 : check cfg tn_361 xp_361 yp_361 = true :=
  check_fillS sn_361 xp_361 yp_361 hs_361
    (And.intro hn_362 hn_363)

theorem hn_352 : check cfg tn_352 xp_352 yp_352 = true :=
  check_fillS sn_352 xp_352 yp_352 hs_352
    (And.intro hn_353 hn_354)

theorem hn_347 : check cfg tn_347 xp_347 yp_347 = true :=
  check_fillS sn_347 xp_347 yp_347 hs_347
    (And.intro (And.intro hn_348 (And.intro (And.intro (And.intro trivial (And.intro hn_349
    (And.intro hn_350 (And.intro hn_351 hn_352)))) (And.intro (And.intro hn_355 (And.intro hn_356
    (And.intro hn_357 (And.intro hn_358 hn_359)))) (And.intro (And.intro (And.intro hn_360 hn_361)
    (And.intro (And.intro hn_364 (And.intro hn_365 hn_366)) hn_367)) (And.intro (And.intro
    (And.intro hn_368 hn_371) hn_374) hn_375)))) (And.intro (And.intro (And.intro hn_376
    (And.intro hn_377 (And.intro hn_378 hn_379))) (And.intro (And.intro (And.intro hn_380 hn_381)
    (And.intro (And.intro hn_382 hn_385) hn_386)) hn_387)) (And.intro (And.intro (And.intro
    (And.intro hn_388 (And.intro hn_389 hn_392)) hn_393) hn_394) hn_395)))) (And.intro hn_396
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_397 (And.intro hn_398
    hn_399)) hn_402) hn_405) (And.intro (And.intro (And.intro (And.intro (And.intro hn_406 hn_407)
    hn_408) trivial) trivial) trivial)) hn_409) trivial)))

theorem hn_340 : check cfg tn_340 xp_340 yp_340 = true :=
  check_fillS sn_340 xp_340 yp_340 hs_340
    (And.intro (And.intro trivial (And.intro (And.intro hn_341 (And.intro (And.intro trivial
    (And.intro trivial (And.intro trivial (And.intro trivial trivial)))) (And.intro (And.intro
    hn_342 hn_343) hn_344))) hn_345)) hn_346)

theorem hn_333 : check cfg tn_333 xp_333 yp_333 = true :=
  check_fillS sn_333 xp_333 yp_333 hs_333
    (And.intro hn_334 hn_335)

theorem hn_328 : check cfg tn_328 xp_328 yp_328 = true :=
  check_fillS sn_328 xp_328 yp_328 hs_328
    (And.intro hn_329 hn_330)

theorem hn_322 : check cfg tn_322 xp_322 yp_322 = true :=
  check_fillS sn_322 xp_322 yp_322 hs_322
    (And.intro hn_323 hn_324)

theorem hn_312 : check cfg tn_312 xp_312 yp_312 = true :=
  check_fillS sn_312 xp_312 yp_312 hs_312
    (And.intro hn_313 hn_314)

theorem hn_306 : check cfg tn_306 xp_306 yp_306 = true :=
  check_fillS sn_306 xp_306 yp_306 hs_306
    (And.intro (And.intro hn_307 hn_308) hn_309)

theorem hn_300 : check cfg tn_300 xp_300 yp_300 = true :=
  check_fillS sn_300 xp_300 yp_300 hs_300
    (And.intro hn_301 (And.intro hn_302 hn_303))

theorem hn_295 : check cfg tn_295 xp_295 yp_295 = true :=
  check_fillS sn_295 xp_295 yp_295 hs_295
    (And.intro hn_296 hn_297)

theorem hn_289 : check cfg tn_289 xp_289 yp_289 = true :=
  check_fillS sn_289 xp_289 yp_289 hs_289
    (And.intro hn_290 hn_291)

theorem hn_282 : check cfg tn_282 xp_282 yp_282 = true :=
  check_fillS sn_282 xp_282 yp_282 hs_282
    (And.intro hn_283 hn_284)

theorem hn_277 : check cfg tn_277 xp_277 yp_277 = true :=
  check_fillS sn_277 xp_277 yp_277 hs_277
    (And.intro trivial (And.intro (And.intro trivial (And.intro trivial (And.intro (And.intro
    trivial (And.intro trivial (And.intro trivial (And.intro hn_278 (And.intro hn_279 (And.intro
    hn_280 (And.intro hn_281 (And.intro hn_282 hn_285)))))))) (And.intro (And.intro trivial
    (And.intro hn_286 (And.intro hn_287 (And.intro hn_288 (And.intro hn_289 hn_292))))) (And.intro
    hn_293 (And.intro (And.intro (And.intro hn_294 (And.intro hn_295 (And.intro hn_298 hn_299)))
    (And.intro (And.intro hn_300 (And.intro hn_304 hn_305)) (And.intro (And.intro hn_306 hn_310)
    hn_311))) (And.intro (And.intro (And.intro hn_312 hn_315) hn_316) hn_317))))))) (And.intro
    (And.intro trivial (And.intro (And.intro hn_318 (And.intro hn_319 (And.intro hn_320 (And.intro
    hn_321 hn_322)))) (And.intro (And.intro hn_325 (And.intro hn_326 hn_327)) hn_328))) (And.intro
    trivial (And.intro (And.intro (And.intro hn_331 (And.intro (And.intro (And.intro hn_332
    hn_333) hn_336) hn_337)) hn_338) hn_339)))))

theorem hn_261 : check cfg tn_261 xp_261 yp_261 = true :=
  check_fillS sn_261 xp_261 yp_261 hs_261
    (And.intro trivial (And.intro hn_262 (And.intro hn_263 hn_264)))

theorem hn_254 : check cfg tn_254 xp_254 yp_254 = true :=
  check_fillS sn_254 xp_254 yp_254 hs_254
    (And.intro hn_255 hn_256)

theorem hn_248 : check cfg tn_248 xp_248 yp_248 = true :=
  check_fillS sn_248 xp_248 yp_248 hs_248
    (And.intro (And.intro hn_249 (And.intro hn_250 hn_251)) hn_252)

theorem hn_245 : check cfg tn_245 xp_245 yp_245 = true :=
  check_fillS sn_245 xp_245 yp_245 hs_245
    (And.intro hn_246 hn_247)

theorem hn_238 : check cfg tn_238 xp_238 yp_238 = true :=
  check_fillS sn_238 xp_238 yp_238 hs_238
    (And.intro hn_239 hn_240)

theorem hn_234 : check cfg tn_234 xp_234 yp_234 = true :=
  check_fillS sn_234 xp_234 yp_234 hs_234
    (And.intro hn_235 (And.intro hn_236 hn_237))

theorem hn_231 : check cfg tn_231 xp_231 yp_231 = true :=
  check_fillS sn_231 xp_231 yp_231 hs_231
    (And.intro hn_232 hn_233)

theorem hn_226 : check cfg tn_226 xp_226 yp_226 = true :=
  check_fillS sn_226 xp_226 yp_226 hs_226
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro hn_227 hn_228))))

theorem hn_222 : check cfg tn_222 xp_222 yp_222 = true :=
  check_fillS sn_222 xp_222 yp_222 hs_222
    (And.intro hn_223 hn_224)

theorem hn_217 : check cfg tn_217 xp_217 yp_217 = true :=
  check_fillS sn_217 xp_217 yp_217 hs_217
    (And.intro hn_218 (And.intro hn_219 hn_220))

theorem hn_211 : check cfg tn_211 xp_211 yp_211 = true :=
  check_fillS sn_211 xp_211 yp_211 hs_211
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro (And.intro trivial
    (And.intro hn_212 (And.intro (And.intro trivial (And.intro trivial (And.intro hn_213
    (And.intro (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
    (And.intro trivial trivial))))) (And.intro (And.intro hn_214 (And.intro hn_215 (And.intro
    hn_216 (And.intro hn_217 (And.intro (And.intro hn_221 hn_222) hn_225))))) (And.intro
    (And.intro hn_226 (And.intro (And.intro hn_229 (And.intro hn_230 hn_231)) (And.intro
    (And.intro hn_234 hn_238) (And.intro (And.intro (And.intro hn_241 hn_242) hn_243) hn_244))))
    (And.intro (And.intro hn_245 hn_248) (And.intro (And.intro (And.intro (And.intro hn_253
    hn_254) hn_257) hn_258) hn_259)))))))) (And.intro trivial (And.intro (And.intro (And.intro
    trivial (And.intro hn_260 (And.intro hn_261 (And.intro hn_265 (And.intro hn_266 hn_267)))))
    hn_268) (And.intro (And.intro trivial (And.intro (And.intro (And.intro hn_269 (And.intro
    (And.intro (And.intro hn_270 hn_271) hn_272) hn_273)) hn_274) hn_275)) trivial))))))
    (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) trivial) (And.intro
    (And.intro trivial trivial) trivial)))))))

theorem hn_207 : check cfg tn_207 xp_207 yp_207 = true :=
  check_fillS sn_207 xp_207 yp_207 hs_207
    (And.intro hn_208 (And.intro (And.intro (And.intro (And.intro (And.intro hn_209 hn_210)
    trivial) trivial) trivial) trivial))

theorem hn_198 : check cfg tn_198 xp_198 yp_198 = true :=
  check_fillS sn_198 xp_198 yp_198 hs_198
    (And.intro hn_199 hn_200)

theorem hn_191 : check cfg tn_191 xp_191 yp_191 = true :=
  check_fillS sn_191 xp_191 yp_191 hs_191
    (And.intro hn_192 hn_193)

theorem hn_187 : check cfg tn_187 xp_187 yp_187 = true :=
  check_fillS sn_187 xp_187 yp_187 hs_187
    (And.intro hn_188 hn_189)

theorem hn_180 : check cfg tn_180 xp_180 yp_180 = true :=
  check_fillS sn_180 xp_180 yp_180 hs_180
    (And.intro hn_181 hn_182)

theorem hn_170 : check cfg tn_170 xp_170 yp_170 = true :=
  check_fillS sn_170 xp_170 yp_170 hs_170
    (And.intro hn_171 hn_172)

theorem hn_167 : check cfg tn_167 xp_167 yp_167 = true :=
  check_fillS sn_167 xp_167 yp_167 hs_167
    (And.intro hn_168 hn_169)

theorem hn_163 : check cfg tn_163 xp_163 yp_163 = true :=
  check_fillS sn_163 xp_163 yp_163 hs_163
    (And.intro hn_164 hn_165)

theorem hn_147 : check cfg tn_147 xp_147 yp_147 = true :=
  check_fillS sn_147 xp_147 yp_147 hs_147
    (And.intro hn_148 (And.intro (And.intro (And.intro (And.intro trivial (And.intro hn_149
    (And.intro hn_150 (And.intro hn_151 (And.intro hn_152 hn_153))))) (And.intro (And.intro hn_154
    (And.intro hn_155 (And.intro hn_156 (And.intro hn_157 hn_158)))) (And.intro (And.intro
    (And.intro hn_159 (And.intro hn_160 (And.intro hn_161 hn_162))) (And.intro hn_163 hn_166))
    (And.intro (And.intro (And.intro hn_167 hn_170) hn_173) hn_174)))) (And.intro (And.intro
    (And.intro hn_175 (And.intro hn_176 (And.intro hn_177 hn_178))) (And.intro (And.intro hn_179
    (And.intro (And.intro hn_180 hn_183) hn_184)) hn_185)) (And.intro (And.intro (And.intro
    (And.intro hn_186 (And.intro hn_187 hn_190)) hn_191) hn_194) hn_195))) (And.intro (And.intro
    (And.intro (And.intro (And.intro hn_196 (And.intro (And.intro hn_197 hn_198) hn_201)) hn_202)
    hn_203) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_204 hn_205)
    hn_206) trivial) trivial) trivial) trivial)) trivial)))

theorem hn_139 : check cfg tn_139 xp_139 yp_139 = true :=
  check_fillS sn_139 xp_139 yp_139 hs_139
    (And.intro trivial (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial
    (And.intro trivial (And.intro trivial (And.intro trivial trivial))))) (And.intro hn_140
    (And.intro (And.intro hn_141 (And.intro hn_142 hn_143)) hn_144))) hn_145) hn_146))

theorem hn_132 : check cfg tn_132 xp_132 yp_132 = true :=
  check_fillS sn_132 xp_132 yp_132 hs_132
    (And.intro (And.intro hn_133 hn_134) hn_135)

theorem hn_127 : check cfg tn_127 xp_127 yp_127 = true :=
  check_fillS sn_127 xp_127 yp_127 hs_127
    (And.intro hn_128 hn_129)

theorem hn_111 : check cfg tn_111 xp_111 yp_111 = true :=
  check_fillS sn_111 xp_111 yp_111 hs_111
    (And.intro hn_112 hn_113)

theorem hn_105 : check cfg tn_105 xp_105 yp_105 = true :=
  check_fillS sn_105 xp_105 yp_105 hs_105
    (And.intro hn_106 hn_107)

theorem hn_101 : check cfg tn_101 xp_101 yp_101 = true :=
  check_fillS sn_101 xp_101 yp_101 hs_101
    (And.intro hn_102 hn_103)

theorem hn_98 : check cfg tn_98 xp_98 yp_98 = true :=
  check_fillS sn_98 xp_98 yp_98 hs_98
    (And.intro hn_99 hn_100)

theorem hn_92 : check cfg tn_92 xp_92 yp_92 = true :=
  check_fillS sn_92 xp_92 yp_92 hs_92
    (And.intro hn_93 (And.intro hn_94 hn_95))

theorem hn_78 : check cfg tn_78 xp_78 yp_78 = true :=
  check_fillS sn_78 xp_78 yp_78 hs_78
    (And.intro hn_79 (And.intro hn_80 hn_81))

theorem hn_74 : check cfg tn_74 xp_74 yp_74 = true :=
  check_fillS sn_74 xp_74 yp_74 hs_74
    (And.intro (And.intro trivial (And.intro trivial (And.intro (And.intro trivial (And.intro
    trivial (And.intro trivial (And.intro hn_75 (And.intro hn_76 (And.intro hn_77 (And.intro hn_78
    (And.intro hn_82 hn_83)))))))) (And.intro hn_84 (And.intro (And.intro hn_85 (And.intro hn_86
    (And.intro hn_87 (And.intro (And.intro hn_88 hn_89) hn_90)))) (And.intro (And.intro (And.intro
    hn_91 (And.intro hn_92 (And.intro hn_96 hn_97))) (And.intro (And.intro hn_98 (And.intro hn_101
    hn_104)) (And.intro (And.intro (And.intro hn_105 hn_108) hn_109) hn_110))) (And.intro
    (And.intro (And.intro hn_111 hn_114) hn_115) hn_116))))))) (And.intro (And.intro trivial
    trivial) (And.intro (And.intro (And.intro hn_117 (And.intro hn_118 (And.intro hn_119
    (And.intro hn_120 (And.intro hn_121 hn_122))))) (And.intro hn_123 (And.intro (And.intro hn_124
    hn_125) hn_126))) (And.intro (And.intro hn_127 (And.intro (And.intro (And.intro (And.intro
    hn_130 hn_131) hn_132) hn_136) hn_137)) hn_138))))

theorem hn_67 : check cfg tn_67 xp_67 yp_67 = true :=
  check_fillS sn_67 xp_67 yp_67 hs_67
    (And.intro hn_68 hn_69)

theorem hn_64 : check cfg tn_64 xp_64 yp_64 = true :=
  check_fillS sn_64 xp_64 yp_64 hs_64
    (And.intro hn_65 hn_66)

theorem hn_61 : check cfg tn_61 xp_61 yp_61 = true :=
  check_fillS sn_61 xp_61 yp_61 hs_61
    (And.intro hn_62 hn_63)

theorem hn_54 : check cfg tn_54 xp_54 yp_54 = true :=
  check_fillS sn_54 xp_54 yp_54 hs_54
    (And.intro hn_55 (And.intro hn_56 hn_57))

theorem hn_46 : check cfg tn_46 xp_46 yp_46 = true :=
  check_fillS sn_46 xp_46 yp_46 hs_46
    (And.intro hn_47 hn_48)

theorem hn_41 : check cfg tn_41 xp_41 yp_41 = true :=
  check_fillS sn_41 xp_41 yp_41 hs_41
    (And.intro hn_42 hn_43)

theorem hn_34 : check cfg tn_34 xp_34 yp_34 = true :=
  check_fillS sn_34 xp_34 yp_34 hs_34
    (And.intro hn_35 (And.intro hn_36 hn_37))

theorem hn_31 : check cfg tn_31 xp_31 yp_31 = true :=
  check_fillS sn_31 xp_31 yp_31 hs_31
    (And.intro hn_32 hn_33)

theorem hn_25 : check cfg tn_25 xp_25 yp_25 = true :=
  check_fillS sn_25 xp_25 yp_25 hs_25
    (And.intro (And.intro hn_26 hn_27) hn_28)

theorem hn_20 : check cfg tn_20 xp_20 yp_20 = true :=
  check_fillS sn_20 xp_20 yp_20 hs_20
    (And.intro hn_21 (And.intro hn_22 hn_23))

theorem hn_17 : check cfg tn_17 xp_17 yp_17 = true :=
  check_fillS sn_17 xp_17 yp_17 hs_17
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro hn_18 hn_19))))

theorem hn_13 : check cfg tn_13 xp_13 yp_13 = true :=
  check_fillS sn_13 xp_13 yp_13 hs_13
    (And.intro hn_14 hn_15)

theorem hn_10 : check cfg tn_10 xp_10 yp_10 = true :=
  check_fillS sn_10 xp_10 yp_10 hs_10
    (And.intro hn_11 hn_12)

theorem hn_2 : check cfg tn_2 xp_2 yp_2 = true :=
  check_fillS sn_2 xp_2 yp_2 hs_2
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial (And.intro
    (And.intro hn_3 (And.intro trivial (And.intro (And.intro trivial (And.intro (And.intro trivial
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
    (And.intro trivial trivial))))))) (And.intro hn_4 (And.intro (And.intro hn_5 (And.intro hn_6
    (And.intro hn_7 (And.intro (And.intro hn_8 (And.intro hn_9 hn_10)) (And.intro hn_13 hn_16)))))
    (And.intro (And.intro hn_17 (And.intro hn_20 (And.intro hn_24 hn_25))) (And.intro (And.intro
    (And.intro hn_29 (And.intro hn_30 hn_31)) (And.intro (And.intro hn_34 (And.intro (And.intro
    hn_38 hn_39) hn_40)) (And.intro hn_41 hn_44))) (And.intro (And.intro (And.intro (And.intro
    hn_45 hn_46) hn_49) hn_50) hn_51))))))) (And.intro (And.intro trivial (And.intro (And.intro
    hn_52 (And.intro hn_53 (And.intro hn_54 (And.intro hn_58 hn_59)))) hn_60)) (And.intro trivial
    (And.intro (And.intro (And.intro hn_61 (And.intro (And.intro (And.intro hn_64 hn_67) hn_70)
    hn_71)) hn_72) trivial)))))) (And.intro (And.intro trivial trivial) (And.intro trivial
    trivial)))))))

theorem hn_0 : check cfg tn_0 x_tot y_tot = true :=
  check_fillS sn_0 x_tot y_tot hs_0
    (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro (And.intro trivial
    trivial) (And.intro trivial trivial))))) (And.intro (And.intro hn_1 (And.intro hn_2 (And.intro
    trivial (And.intro (And.intro (And.intro trivial (And.intro hn_73 hn_74)) hn_139) (And.intro
    (And.intro trivial (And.intro (And.intro (And.intro trivial (And.intro (And.intro hn_147
    hn_207) trivial)) (And.intro trivial trivial)) trivial)) (And.intro trivial trivial))))))
    (And.intro (And.intro hn_211 (And.intro (And.intro trivial (And.intro (And.intro hn_276
    hn_277) hn_340)) (And.intro trivial (And.intro (And.intro (And.intro trivial (And.intro
    (And.intro (And.intro trivial (And.intro hn_347 hn_410)) (And.intro trivial trivial))
    (And.intro (And.intro trivial trivial) trivial))) (And.intro trivial trivial)) (And.intro
    (And.intro trivial trivial) trivial))))) (And.intro (And.intro hn_414 hn_460) (And.intro
    (And.intro (And.intro (And.intro (And.intro hn_497 hn_535) hn_581) hn_634) hn_652)
    hn_659))))))) (And.intro hn_666 (And.intro (And.intro hn_721 hn_722) (And.intro (And.intro
    (And.intro (And.intro hn_790 hn_806) hn_854) hn_857) hn_860)))) hn_861) hn_865) hn_872)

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

theorem c38 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2115.sys (D4Packing.CasePairs.T2f.S2115.tab.fd.G3 D4Packing.CasePairs.T2f.S2115.sys) (mdK D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.kap) Tab.t000)
  ![some false, some false, some true] ∅ :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2115.kap D4Packing.CasePairs.T2f.S2115.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    tn_0 hn_0

end D4Packing.CasePairs.T2f.S2115.T000_c38
