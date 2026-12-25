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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c1nn_j01_S72

/-!
# Piece-split canonical chart `c1nn_j01` (`F = ['1', 'n', 'n']`, `J = [0, 1]`) of triple `t000`

Deposit file: `pairs/25-24/ball_2.06.json`
sha256: `4c590b721bf93748fc2a8c473fd788e9ee034adadf848d4214bfed50d2a3548e`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 30x30x15, 9829 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D4Packing.CasePairs.T2d.Triples.B2_06F.T000_c1nn_j01

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge D4Packing.CasePairs.T2a.FastCut D4Packing.CasePairs.T2d.Triples.B2_06F

noncomputable def HS_tr_ch : List (Tree × ℕ × ℕ) :=
  [(sub_tr_ch_0, hx_tr_ch_0, hy_tr_ch_0), (sub_tr_ch_1, hx_tr_ch_1, hy_tr_ch_1), (sub_tr_ch_2, hx_tr_ch_2, hy_tr_ch_2), (sub_tr_ch_3, hx_tr_ch_3, hy_tr_ch_3), (sub_tr_ch_4, hx_tr_ch_4, hy_tr_ch_4), (sub_tr_ch_5, hx_tr_ch_5, hy_tr_ch_5), (sub_tr_ch_6, hx_tr_ch_6, hy_tr_ch_6), (sub_tr_ch_7, hx_tr_ch_7, hy_tr_ch_7), (sub_tr_ch_8, hx_tr_ch_8, hy_tr_ch_8), (sub_tr_ch_9, hx_tr_ch_9, hy_tr_ch_9), (sub_tr_ch_10, hx_tr_ch_10, hy_tr_ch_10), (sub_tr_ch_11, hx_tr_ch_11, hy_tr_ch_11), (sub_tr_ch_12, hx_tr_ch_12, hy_tr_ch_12), (sub_tr_ch_13, hx_tr_ch_13, hy_tr_ch_13), (sub_tr_ch_14, hx_tr_ch_14, hy_tr_ch_14), (sub_tr_ch_15, hx_tr_ch_15, hy_tr_ch_15), (sub_tr_ch_16, hx_tr_ch_16, hy_tr_ch_16), (sub_tr_ch_17, hx_tr_ch_17, hy_tr_ch_17), (sub_tr_ch_18, hx_tr_ch_18, hy_tr_ch_18), (sub_tr_ch_19, hx_tr_ch_19, hy_tr_ch_19), (sub_tr_ch_20, hx_tr_ch_20, hy_tr_ch_20), (sub_tr_ch_21, hx_tr_ch_21, hy_tr_ch_21), (sub_tr_ch_22, hx_tr_ch_22, hy_tr_ch_22), (sub_tr_ch_23, hx_tr_ch_23, hy_tr_ch_23), (sub_tr_ch_24, hx_tr_ch_24, hy_tr_ch_24), (sub_tr_ch_25, hx_tr_ch_25, hy_tr_ch_25), (sub_tr_ch_26, hx_tr_ch_26, hy_tr_ch_26), (sub_tr_ch_27, hx_tr_ch_27, hy_tr_ch_27), (sub_tr_ch_28, hx_tr_ch_28, hy_tr_ch_28), (sub_tr_ch_29, hx_tr_ch_29, hy_tr_ch_29), (sub_tr_ch_30, hx_tr_ch_30, hy_tr_ch_30), (sub_tr_ch_31, hx_tr_ch_31, hy_tr_ch_31), (sub_tr_ch_32, hx_tr_ch_32, hy_tr_ch_32), (sub_tr_ch_33, hx_tr_ch_33, hy_tr_ch_33), (sub_tr_ch_34, hx_tr_ch_34, hy_tr_ch_34), (sub_tr_ch_35, hx_tr_ch_35, hy_tr_ch_35), (sub_tr_ch_36, hx_tr_ch_36, hy_tr_ch_36), (sub_tr_ch_37, hx_tr_ch_37, hy_tr_ch_37), (sub_tr_ch_38, hx_tr_ch_38, hy_tr_ch_38), (sub_tr_ch_39, hx_tr_ch_39, hy_tr_ch_39), (sub_tr_ch_40, hx_tr_ch_40, hy_tr_ch_40), (sub_tr_ch_41, hx_tr_ch_41, hy_tr_ch_41), (sub_tr_ch_42, hx_tr_ch_42, hy_tr_ch_42), (sub_tr_ch_43, hx_tr_ch_43, hy_tr_ch_43), (sub_tr_ch_44, hx_tr_ch_44, hy_tr_ch_44), (sub_tr_ch_45, hx_tr_ch_45, hy_tr_ch_45), (sub_tr_ch_46, hx_tr_ch_46, hy_tr_ch_46), (sub_tr_ch_47, hx_tr_ch_47, hy_tr_ch_47), (sub_tr_ch_48, hx_tr_ch_48, hy_tr_ch_48), (sub_tr_ch_49, hx_tr_ch_49, hy_tr_ch_49), (sub_tr_ch_50, hx_tr_ch_50, hy_tr_ch_50), (sub_tr_ch_51, hx_tr_ch_51, hy_tr_ch_51), (sub_tr_ch_52, hx_tr_ch_52, hy_tr_ch_52), (sub_tr_ch_53, hx_tr_ch_53, hy_tr_ch_53), (sub_tr_ch_54, hx_tr_ch_54, hy_tr_ch_54), (sub_tr_ch_55, hx_tr_ch_55, hy_tr_ch_55), (sub_tr_ch_56, hx_tr_ch_56, hy_tr_ch_56), (sub_tr_ch_57, hx_tr_ch_57, hy_tr_ch_57), (sub_tr_ch_58, hx_tr_ch_58, hy_tr_ch_58), (sub_tr_ch_59, hx_tr_ch_59, hy_tr_ch_59), (sub_tr_ch_60, hx_tr_ch_60, hy_tr_ch_60), (sub_tr_ch_61, hx_tr_ch_61, hy_tr_ch_61), (sub_tr_ch_62, hx_tr_ch_62, hy_tr_ch_62), (sub_tr_ch_63, hx_tr_ch_63, hy_tr_ch_63), (sub_tr_ch_64, hx_tr_ch_64, hy_tr_ch_64), (sub_tr_ch_65, hx_tr_ch_65, hy_tr_ch_65), (sub_tr_ch_66, hx_tr_ch_66, hy_tr_ch_66), (sub_tr_ch_67, hx_tr_ch_67, hy_tr_ch_67), (sub_tr_ch_68, hx_tr_ch_68, hy_tr_ch_68), (sub_tr_ch_69, hx_tr_ch_69, hy_tr_ch_69), (sub_tr_ch_70, hx_tr_ch_70, hy_tr_ch_70), (sub_tr_ch_71, hx_tr_ch_71, hy_tr_ch_71), (sub_tr_ch_72, hx_tr_ch_72, hy_tr_ch_72)]

theorem hcut_tr_ch : checkCut cfg HS_tr_ch stub_tr_ch x_tot y_tot = true := by
  decide +kernel

end D4Packing.CasePairs.T2d.Triples.B2_06F.T000_c1nn_j01
