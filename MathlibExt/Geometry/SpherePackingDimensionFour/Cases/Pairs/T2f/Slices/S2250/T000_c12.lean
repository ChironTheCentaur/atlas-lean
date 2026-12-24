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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S119
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S123
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S125
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S132
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S133
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S134
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S138
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S139
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S146
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S150
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S151
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S154
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S155
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S168
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S178
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S182
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S183
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S184
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S185
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S186
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S187
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S188
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S189
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S190
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S191
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S192
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S193
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S194
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S195
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S196
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S197
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S198
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S199
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S200
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S201
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S202
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S203
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S204
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S205
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S206
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S207
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S208
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S209
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S210
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S211
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S212
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S213
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S214
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S215
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S216
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S217
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S218
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S219
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S220
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S221
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S222
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S223
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S224
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S225
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S226
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S227
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S228
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S229
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S230
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S231
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S232
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S233
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S234
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S235
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S236
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S237
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S238
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S239
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S240
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S241
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_S242
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_QhFEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_QhkOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhelev
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhy
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_QhGOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_QhG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_QhbG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c12_Qhcut_tr_ch_38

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
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCut D4Packing.CasePairs.T2f.S2250 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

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

theorem hS_cons {c : Cfg} {a : Tree} {x y : ℕ} {l : List (Tree × ℕ × ℕ)}
    (h : check c a x y = true) (hl : ∀ p ∈ l, check c p.1 p.2.1 p.2.2 = true) :
    ∀ p ∈ (a, x, y) :: l, check c p.1 p.2.1 p.2.2 = true := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  exacts [h, hl p hp]

set_option maxHeartbeats 0 in

theorem hS_tr_ch_0 : ∀ p ∈ HS_tr_ch_0, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_0_0
    (hS_cons hsub_tr_ch_0_1
    (hS_cons hsub_tr_ch_0_2
    (hS_cons hsub_tr_ch_0_3
    (hS_cons hsub_tr_ch_0_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_1 : ∀ p ∈ HS_tr_ch_1, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_1_0
    (hS_cons hsub_tr_ch_1_1
    (hS_cons hsub_tr_ch_1_2
    (hS_cons hsub_tr_ch_1_3
    (hS_cons hsub_tr_ch_1_4
    (hS_cons hsub_tr_ch_1_5
    (hS_cons hsub_tr_ch_1_6
    (hS_cons hsub_tr_ch_1_7
    (hS_cons hsub_tr_ch_1_8
    (hS_cons hsub_tr_ch_1_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_2 : ∀ p ∈ HS_tr_ch_2, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_2_0
    (hS_cons hsub_tr_ch_2_1
    (hS_cons hsub_tr_ch_2_2
    (hS_cons hsub_tr_ch_2_3
    (hS_cons hsub_tr_ch_2_4
    (hS_cons hsub_tr_ch_2_5
    (hS_cons hsub_tr_ch_2_6
    (hS_cons hsub_tr_ch_2_7
    (hS_cons hsub_tr_ch_2_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_5 : ∀ p ∈ HS_tr_ch_5, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_5_0
    (hS_cons hsub_tr_ch_5_1
    (hS_cons hsub_tr_ch_5_2
    (hS_cons hsub_tr_ch_5_3
    (hS_cons hsub_tr_ch_5_4
    (hS_cons hsub_tr_ch_5_5
    (hS_cons hsub_tr_ch_5_6
    (hS_cons hsub_tr_ch_5_7
    (hS_cons hsub_tr_ch_5_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_6 : ∀ p ∈ HS_tr_ch_6, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_6_0
    (hS_cons hsub_tr_ch_6_1
    (hS_cons hsub_tr_ch_6_2
    (hS_cons hsub_tr_ch_6_3
    (hS_cons hsub_tr_ch_6_4
    (hS_cons hsub_tr_ch_6_5
    (hS_cons hsub_tr_ch_6_6
    (hS_cons hsub_tr_ch_6_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_9 : ∀ p ∈ HS_tr_ch_9, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_9_0
    (hS_cons hsub_tr_ch_9_1
    (hS_cons hsub_tr_ch_9_2
    (hS_cons hsub_tr_ch_9_3
    (hS_cons hsub_tr_ch_9_4
    (hS_cons hsub_tr_ch_9_5
    (hS_cons hsub_tr_ch_9_6
    (hS_cons hsub_tr_ch_9_7
    (hS_cons hsub_tr_ch_9_8
    (hS_cons hsub_tr_ch_9_9
    (hS_cons hsub_tr_ch_9_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_10 : ∀ p ∈ HS_tr_ch_10, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_10_0
    (hS_cons hsub_tr_ch_10_1
    (hS_cons hsub_tr_ch_10_2
    (hS_cons hsub_tr_ch_10_3
    (hS_cons hsub_tr_ch_10_4
    (hS_cons hsub_tr_ch_10_5
    (hS_cons hsub_tr_ch_10_6
    (hS_cons hsub_tr_ch_10_7
    (hS_cons hsub_tr_ch_10_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_11 : ∀ p ∈ HS_tr_ch_11, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_11_0
    (hS_cons hsub_tr_ch_11_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_12 : ∀ p ∈ HS_tr_ch_12, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_12_0
    (hS_cons hsub_tr_ch_12_1
    (hS_cons hsub_tr_ch_12_2
    (hS_cons hsub_tr_ch_12_3
    (hS_cons hsub_tr_ch_12_4
    (hS_cons hsub_tr_ch_12_5
    (hS_cons hsub_tr_ch_12_6
    (hS_cons hsub_tr_ch_12_7
    (hS_cons hsub_tr_ch_12_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_13 : ∀ p ∈ HS_tr_ch_13, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_13_0
    (hS_cons hsub_tr_ch_13_1
    (hS_cons hsub_tr_ch_13_2
    (hS_cons hsub_tr_ch_13_3
    (hS_cons hsub_tr_ch_13_4
    (hS_cons hsub_tr_ch_13_5
    (hS_cons hsub_tr_ch_13_6
    (hS_cons hsub_tr_ch_13_7
    (hS_cons hsub_tr_ch_13_8
    (hS_cons hsub_tr_ch_13_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_16 : ∀ p ∈ HS_tr_ch_16, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_16_0
    (hS_cons hsub_tr_ch_16_1
    (hS_cons hsub_tr_ch_16_2
    (hS_cons hsub_tr_ch_16_3
    (hS_cons hsub_tr_ch_16_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_17 : ∀ p ∈ HS_tr_ch_17, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_17_0
    (hS_cons hsub_tr_ch_17_1
    (hS_cons hsub_tr_ch_17_2
    (hS_cons hsub_tr_ch_17_3
    (hS_cons hsub_tr_ch_17_4
    (hS_cons hsub_tr_ch_17_5
    (hS_cons hsub_tr_ch_17_6
    (hS_cons hsub_tr_ch_17_7
    (hS_cons hsub_tr_ch_17_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_18 : ∀ p ∈ HS_tr_ch_18, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_18_0
    (hS_cons hsub_tr_ch_18_1
    (hS_cons hsub_tr_ch_18_2
    (hS_cons hsub_tr_ch_18_3
    (hS_cons hsub_tr_ch_18_4
    (hS_cons hsub_tr_ch_18_5
    (hS_cons hsub_tr_ch_18_6
    (hS_cons hsub_tr_ch_18_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_21 : ∀ p ∈ HS_tr_ch_21, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_21_0
    (hS_cons hsub_tr_ch_21_1
    (hS_cons hsub_tr_ch_21_2
    (hS_cons hsub_tr_ch_21_3
    (hS_cons hsub_tr_ch_21_4
    (hS_cons hsub_tr_ch_21_5
    (hS_cons hsub_tr_ch_21_6
    (hS_cons hsub_tr_ch_21_7
    (hS_cons hsub_tr_ch_21_8
    (hS_cons hsub_tr_ch_21_9
    (hS_cons hsub_tr_ch_21_10
    (hS_cons hsub_tr_ch_21_11
    (hS_cons hsub_tr_ch_21_12
    (hS_cons hsub_tr_ch_21_13
    (hS_cons hsub_tr_ch_21_14
    (hS_cons hsub_tr_ch_21_15
    (hS_cons hsub_tr_ch_21_16
    (fun _ h => nomatch h)))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_22 : ∀ p ∈ HS_tr_ch_22, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_22_0
    (hS_cons hsub_tr_ch_22_1
    (hS_cons hsub_tr_ch_22_2
    (hS_cons hsub_tr_ch_22_3
    (hS_cons hsub_tr_ch_22_4
    (hS_cons hsub_tr_ch_22_5
    (hS_cons hsub_tr_ch_22_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_23 : ∀ p ∈ HS_tr_ch_23, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_23_0
    (hS_cons hsub_tr_ch_23_1
    (hS_cons hsub_tr_ch_23_2
    (hS_cons hsub_tr_ch_23_3
    (hS_cons hsub_tr_ch_23_4
    (hS_cons hsub_tr_ch_23_5
    (hS_cons hsub_tr_ch_23_6
    (hS_cons hsub_tr_ch_23_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_24 : ∀ p ∈ HS_tr_ch_24, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_24_0
    (hS_cons hsub_tr_ch_24_1
    (hS_cons hsub_tr_ch_24_2
    (hS_cons hsub_tr_ch_24_3
    (hS_cons hsub_tr_ch_24_4
    (hS_cons hsub_tr_ch_24_5
    (hS_cons hsub_tr_ch_24_6
    (hS_cons hsub_tr_ch_24_7
    (hS_cons hsub_tr_ch_24_8
    (hS_cons hsub_tr_ch_24_9
    (hS_cons hsub_tr_ch_24_10
    (hS_cons hsub_tr_ch_24_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_25 : ∀ p ∈ HS_tr_ch_25, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_25_0
    (hS_cons hsub_tr_ch_25_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_26 : ∀ p ∈ HS_tr_ch_26, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_26_0
    (hS_cons hsub_tr_ch_26_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_28 : ∀ p ∈ HS_tr_ch_28, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_28_0
    (hS_cons hsub_tr_ch_28_1
    (hS_cons hsub_tr_ch_28_2
    (hS_cons hsub_tr_ch_28_3
    (hS_cons hsub_tr_ch_28_4
    (hS_cons hsub_tr_ch_28_5
    (hS_cons hsub_tr_ch_28_6
    (hS_cons hsub_tr_ch_28_7
    (hS_cons hsub_tr_ch_28_8
    (hS_cons hsub_tr_ch_28_9
    (hS_cons hsub_tr_ch_28_10
    (hS_cons hsub_tr_ch_28_11
    (hS_cons hsub_tr_ch_28_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_29 : ∀ p ∈ HS_tr_ch_29, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_29_0
    (hS_cons hsub_tr_ch_29_1
    (hS_cons hsub_tr_ch_29_2
    (hS_cons hsub_tr_ch_29_3
    (hS_cons hsub_tr_ch_29_4
    (hS_cons hsub_tr_ch_29_5
    (hS_cons hsub_tr_ch_29_6
    (hS_cons hsub_tr_ch_29_7
    (hS_cons hsub_tr_ch_29_8
    (hS_cons hsub_tr_ch_29_9
    (hS_cons hsub_tr_ch_29_10
    (hS_cons hsub_tr_ch_29_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_31 : ∀ p ∈ HS_tr_ch_31, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_31_0
    (hS_cons hsub_tr_ch_31_1
    (hS_cons hsub_tr_ch_31_2
    (hS_cons hsub_tr_ch_31_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_32 : ∀ p ∈ HS_tr_ch_32, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_32_0
    (hS_cons hsub_tr_ch_32_1
    (hS_cons hsub_tr_ch_32_2
    (hS_cons hsub_tr_ch_32_3
    (hS_cons hsub_tr_ch_32_4
    (hS_cons hsub_tr_ch_32_5
    (hS_cons hsub_tr_ch_32_6
    (hS_cons hsub_tr_ch_32_7
    (hS_cons hsub_tr_ch_32_8
    (hS_cons hsub_tr_ch_32_9
    (hS_cons hsub_tr_ch_32_10
    (hS_cons hsub_tr_ch_32_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_33 : ∀ p ∈ HS_tr_ch_33, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_33_0
    (hS_cons hsub_tr_ch_33_1
    (hS_cons hsub_tr_ch_33_2
    (hS_cons hsub_tr_ch_33_3
    (hS_cons hsub_tr_ch_33_4
    (hS_cons hsub_tr_ch_33_5
    (hS_cons hsub_tr_ch_33_6
    (hS_cons hsub_tr_ch_33_7
    (hS_cons hsub_tr_ch_33_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_34 : ∀ p ∈ HS_tr_ch_34, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_34_0
    (hS_cons hsub_tr_ch_34_1
    (hS_cons hsub_tr_ch_34_2
    (hS_cons hsub_tr_ch_34_3
    (hS_cons hsub_tr_ch_34_4
    (hS_cons hsub_tr_ch_34_5
    (hS_cons hsub_tr_ch_34_6
    (hS_cons hsub_tr_ch_34_7
    (hS_cons hsub_tr_ch_34_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_35 : ∀ p ∈ HS_tr_ch_35, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_35_0
    (hS_cons hsub_tr_ch_35_1
    (hS_cons hsub_tr_ch_35_2
    (hS_cons hsub_tr_ch_35_3
    (hS_cons hsub_tr_ch_35_4
    (hS_cons hsub_tr_ch_35_5
    (hS_cons hsub_tr_ch_35_6
    (hS_cons hsub_tr_ch_35_7
    (hS_cons hsub_tr_ch_35_8
    (hS_cons hsub_tr_ch_35_9
    (hS_cons hsub_tr_ch_35_10
    (hS_cons hsub_tr_ch_35_11
    (hS_cons hsub_tr_ch_35_12
    (hS_cons hsub_tr_ch_35_13
    (hS_cons hsub_tr_ch_35_14
    (hS_cons hsub_tr_ch_35_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_36 : ∀ p ∈ HS_tr_ch_36, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_36_0
    (hS_cons hsub_tr_ch_36_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_38 : ∀ p ∈ HS_tr_ch_38, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_38_0
    (hS_cons hsub_tr_ch_38_1
    (fun _ h => nomatch h))

theorem hsub_tr_ch_0 : check cfg (fillT HS_tr_ch_0 stub_tr_ch_0) hx_tr_ch_0 hy_tr_ch_0 = true :=
  check_fill hS_tr_ch_0 stub_tr_ch_0 hx_tr_ch_0 hy_tr_ch_0 hcut_tr_ch_0

theorem hsub_tr_ch_1 : check cfg (fillT HS_tr_ch_1 stub_tr_ch_1) hx_tr_ch_1 hy_tr_ch_1 = true :=
  check_fill hS_tr_ch_1 stub_tr_ch_1 hx_tr_ch_1 hy_tr_ch_1 hcut_tr_ch_1

theorem hsub_tr_ch_2 : check cfg (fillT HS_tr_ch_2 stub_tr_ch_2) hx_tr_ch_2 hy_tr_ch_2 = true :=
  check_fill hS_tr_ch_2 stub_tr_ch_2 hx_tr_ch_2 hy_tr_ch_2 hcut_tr_ch_2

theorem hsub_tr_ch_5 : check cfg (fillT HS_tr_ch_5 stub_tr_ch_5) hx_tr_ch_5 hy_tr_ch_5 = true :=
  check_fill hS_tr_ch_5 stub_tr_ch_5 hx_tr_ch_5 hy_tr_ch_5 hcut_tr_ch_5

theorem hsub_tr_ch_6 : check cfg (fillT HS_tr_ch_6 stub_tr_ch_6) hx_tr_ch_6 hy_tr_ch_6 = true :=
  check_fill hS_tr_ch_6 stub_tr_ch_6 hx_tr_ch_6 hy_tr_ch_6 hcut_tr_ch_6

theorem hsub_tr_ch_9 : check cfg (fillT HS_tr_ch_9 stub_tr_ch_9) hx_tr_ch_9 hy_tr_ch_9 = true :=
  check_fill hS_tr_ch_9 stub_tr_ch_9 hx_tr_ch_9 hy_tr_ch_9 hcut_tr_ch_9

theorem hsub_tr_ch_10 : check cfg (fillT HS_tr_ch_10 stub_tr_ch_10) hx_tr_ch_10 hy_tr_ch_10 = true :=
  check_fill hS_tr_ch_10 stub_tr_ch_10 hx_tr_ch_10 hy_tr_ch_10 hcut_tr_ch_10

theorem hsub_tr_ch_11 : check cfg (fillT HS_tr_ch_11 stub_tr_ch_11) hx_tr_ch_11 hy_tr_ch_11 = true :=
  check_fill hS_tr_ch_11 stub_tr_ch_11 hx_tr_ch_11 hy_tr_ch_11 hcut_tr_ch_11

theorem hsub_tr_ch_12 : check cfg (fillT HS_tr_ch_12 stub_tr_ch_12) hx_tr_ch_12 hy_tr_ch_12 = true :=
  check_fill hS_tr_ch_12 stub_tr_ch_12 hx_tr_ch_12 hy_tr_ch_12 hcut_tr_ch_12

theorem hsub_tr_ch_13 : check cfg (fillT HS_tr_ch_13 stub_tr_ch_13) hx_tr_ch_13 hy_tr_ch_13 = true :=
  check_fill hS_tr_ch_13 stub_tr_ch_13 hx_tr_ch_13 hy_tr_ch_13 hcut_tr_ch_13

theorem hsub_tr_ch_16 : check cfg (fillT HS_tr_ch_16 stub_tr_ch_16) hx_tr_ch_16 hy_tr_ch_16 = true :=
  check_fill hS_tr_ch_16 stub_tr_ch_16 hx_tr_ch_16 hy_tr_ch_16 hcut_tr_ch_16

theorem hsub_tr_ch_17 : check cfg (fillT HS_tr_ch_17 stub_tr_ch_17) hx_tr_ch_17 hy_tr_ch_17 = true :=
  check_fill hS_tr_ch_17 stub_tr_ch_17 hx_tr_ch_17 hy_tr_ch_17 hcut_tr_ch_17

theorem hsub_tr_ch_18 : check cfg (fillT HS_tr_ch_18 stub_tr_ch_18) hx_tr_ch_18 hy_tr_ch_18 = true :=
  check_fill hS_tr_ch_18 stub_tr_ch_18 hx_tr_ch_18 hy_tr_ch_18 hcut_tr_ch_18

theorem hsub_tr_ch_21 : check cfg (fillT HS_tr_ch_21 stub_tr_ch_21) hx_tr_ch_21 hy_tr_ch_21 = true :=
  check_fill hS_tr_ch_21 stub_tr_ch_21 hx_tr_ch_21 hy_tr_ch_21 hcut_tr_ch_21

theorem hsub_tr_ch_22 : check cfg (fillT HS_tr_ch_22 stub_tr_ch_22) hx_tr_ch_22 hy_tr_ch_22 = true :=
  check_fill hS_tr_ch_22 stub_tr_ch_22 hx_tr_ch_22 hy_tr_ch_22 hcut_tr_ch_22

theorem hsub_tr_ch_23 : check cfg (fillT HS_tr_ch_23 stub_tr_ch_23) hx_tr_ch_23 hy_tr_ch_23 = true :=
  check_fill hS_tr_ch_23 stub_tr_ch_23 hx_tr_ch_23 hy_tr_ch_23 hcut_tr_ch_23

theorem hsub_tr_ch_24 : check cfg (fillT HS_tr_ch_24 stub_tr_ch_24) hx_tr_ch_24 hy_tr_ch_24 = true :=
  check_fill hS_tr_ch_24 stub_tr_ch_24 hx_tr_ch_24 hy_tr_ch_24 hcut_tr_ch_24

theorem hsub_tr_ch_25 : check cfg (fillT HS_tr_ch_25 stub_tr_ch_25) hx_tr_ch_25 hy_tr_ch_25 = true :=
  check_fill hS_tr_ch_25 stub_tr_ch_25 hx_tr_ch_25 hy_tr_ch_25 hcut_tr_ch_25

theorem hsub_tr_ch_26 : check cfg (fillT HS_tr_ch_26 stub_tr_ch_26) hx_tr_ch_26 hy_tr_ch_26 = true :=
  check_fill hS_tr_ch_26 stub_tr_ch_26 hx_tr_ch_26 hy_tr_ch_26 hcut_tr_ch_26

theorem hsub_tr_ch_28 : check cfg (fillT HS_tr_ch_28 stub_tr_ch_28) hx_tr_ch_28 hy_tr_ch_28 = true :=
  check_fill hS_tr_ch_28 stub_tr_ch_28 hx_tr_ch_28 hy_tr_ch_28 hcut_tr_ch_28

theorem hsub_tr_ch_29 : check cfg (fillT HS_tr_ch_29 stub_tr_ch_29) hx_tr_ch_29 hy_tr_ch_29 = true :=
  check_fill hS_tr_ch_29 stub_tr_ch_29 hx_tr_ch_29 hy_tr_ch_29 hcut_tr_ch_29

theorem hsub_tr_ch_31 : check cfg (fillT HS_tr_ch_31 stub_tr_ch_31) hx_tr_ch_31 hy_tr_ch_31 = true :=
  check_fill hS_tr_ch_31 stub_tr_ch_31 hx_tr_ch_31 hy_tr_ch_31 hcut_tr_ch_31

theorem hsub_tr_ch_32 : check cfg (fillT HS_tr_ch_32 stub_tr_ch_32) hx_tr_ch_32 hy_tr_ch_32 = true :=
  check_fill hS_tr_ch_32 stub_tr_ch_32 hx_tr_ch_32 hy_tr_ch_32 hcut_tr_ch_32

theorem hsub_tr_ch_33 : check cfg (fillT HS_tr_ch_33 stub_tr_ch_33) hx_tr_ch_33 hy_tr_ch_33 = true :=
  check_fill hS_tr_ch_33 stub_tr_ch_33 hx_tr_ch_33 hy_tr_ch_33 hcut_tr_ch_33

theorem hsub_tr_ch_34 : check cfg (fillT HS_tr_ch_34 stub_tr_ch_34) hx_tr_ch_34 hy_tr_ch_34 = true :=
  check_fill hS_tr_ch_34 stub_tr_ch_34 hx_tr_ch_34 hy_tr_ch_34 hcut_tr_ch_34

theorem hsub_tr_ch_35 : check cfg (fillT HS_tr_ch_35 stub_tr_ch_35) hx_tr_ch_35 hy_tr_ch_35 = true :=
  check_fill hS_tr_ch_35 stub_tr_ch_35 hx_tr_ch_35 hy_tr_ch_35 hcut_tr_ch_35

theorem hsub_tr_ch_36 : check cfg (fillT HS_tr_ch_36 stub_tr_ch_36) hx_tr_ch_36 hy_tr_ch_36 = true :=
  check_fill hS_tr_ch_36 stub_tr_ch_36 hx_tr_ch_36 hy_tr_ch_36 hcut_tr_ch_36

theorem hsub_tr_ch_38 : check cfg (fillT HS_tr_ch_38 stub_tr_ch_38) hx_tr_ch_38 hy_tr_ch_38 = true :=
  check_fill hS_tr_ch_38 stub_tr_ch_38 hx_tr_ch_38 hy_tr_ch_38 hcut_tr_ch_38

set_option maxHeartbeats 0 in

theorem hS_tr_ch : ∀ p ∈ HS_tr_ch, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_0
    (hS_cons hsub_tr_ch_1
    (hS_cons hsub_tr_ch_2
    (hS_cons hsub_tr_ch_3
    (hS_cons hsub_tr_ch_4
    (hS_cons hsub_tr_ch_5
    (hS_cons hsub_tr_ch_6
    (hS_cons hsub_tr_ch_7
    (hS_cons hsub_tr_ch_8
    (hS_cons hsub_tr_ch_9
    (hS_cons hsub_tr_ch_10
    (hS_cons hsub_tr_ch_11
    (hS_cons hsub_tr_ch_12
    (hS_cons hsub_tr_ch_13
    (hS_cons hsub_tr_ch_14
    (hS_cons hsub_tr_ch_15
    (hS_cons hsub_tr_ch_16
    (hS_cons hsub_tr_ch_17
    (hS_cons hsub_tr_ch_18
    (hS_cons hsub_tr_ch_19
    (hS_cons hsub_tr_ch_20
    (hS_cons hsub_tr_ch_21
    (hS_cons hsub_tr_ch_22
    (hS_cons hsub_tr_ch_23
    (hS_cons hsub_tr_ch_24
    (hS_cons hsub_tr_ch_25
    (hS_cons hsub_tr_ch_26
    (hS_cons hsub_tr_ch_27
    (hS_cons hsub_tr_ch_28
    (hS_cons hsub_tr_ch_29
    (hS_cons hsub_tr_ch_30
    (hS_cons hsub_tr_ch_31
    (hS_cons hsub_tr_ch_32
    (hS_cons hsub_tr_ch_33
    (hS_cons hsub_tr_ch_34
    (hS_cons hsub_tr_ch_35
    (hS_cons hsub_tr_ch_36
    (hS_cons hsub_tr_ch_37
    (hS_cons hsub_tr_ch_38
    (hS_cons hsub_tr_ch_39
    (fun _ h => nomatch h))))))))))))))))))))))))))))))))))))))))

theorem hchk : check cfg (fillT HS_tr_ch stub_tr_ch) x_tot y_tot = true :=
  check_fill hS_tr_ch stub_tr_ch x_tot y_tot hcut_tr_ch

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
    (fillT HS_tr_ch stub_tr_ch) hchk

end D4Packing.CasePairs.T2f.S2250.T000_c12
