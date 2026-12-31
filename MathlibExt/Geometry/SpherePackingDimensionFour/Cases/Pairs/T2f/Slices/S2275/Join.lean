module
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2275.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2275.Pieces.T000_b0_k000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2275.Pieces.T001_b0_k000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2275.Pieces.T001_b1_k000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2275.Pieces.T011_b0_k000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2275.Pieces.T011_b1_k000
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace D4Packing.CasePairs.T2f.S2275.Join
open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Kappa
open D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.Ordinary D4Packing.CasePairsData D4Packing.CasePairs D4Packing.PackingBounds D4Packing.CasePairs.T2f.S2275
open D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairsData D4Packing.CasePairs D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Counts
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2f.Prices D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.S2275 D4Packing.CasePairs.T2f.Asm
open D4Packing.CasePairs.T2d D4Packing.Cases D4Packing.CasePairs.Ordinary
theorem h000_0000 : TriplePiece ((markBranches ![(0 : Fin 2), 0, 0] H l0 l).getD 0 [] ++ ((capParts H B W G 0 0 (0 : Fin 3) 1).getD 0 ([], (0, 0))).1 ++ ((capParts H B W G 0 0 (0 : Fin 3) 2).getD 0 ([], (0, 0))).1 ++
    ((capParts H B W G 0 0 (1 : Fin 3) 2).getD 0 ([], (0, 0))).1) ((capParts H B W G 0 0 (0 : Fin 3) 1).getD 0 ([], (0, 0))).2 ((capParts H B W G 0 0 (0 : Fin 3) 2).getD 0 ([], (0, 0))).2 ((capParts H B W G 0 0 (1 : Fin 3) 2).getD 0 ([], (0, 0))).2 (CellTab.L ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2) : ℝ) (trow sys (tab.fd.G3 sys) (mdK tab kap) ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2)) :=
  Pieces.T000_b0_k000.dep
theorem h001_0000 : TriplePiece ((markBranches ![(0 : Fin 2), 0, 1] H l0 l).getD 0 [] ++ ((capParts H B W G 0 0 (0 : Fin 3) 1).getD 0 ([], (0, 0))).1 ++ ((capParts H B W G 0 1 (0 : Fin 3) 2).getD 0 ([], (0, 0))).1 ++
    ((capParts H B W G 0 1 (1 : Fin 3) 2).getD 0 ([], (0, 0))).1) ((capParts H B W G 0 0 (0 : Fin 3) 1).getD 0 ([], (0, 0))).2 ((capParts H B W G 0 1 (0 : Fin 3) 2).getD 0 ([], (0, 0))).2 ((capParts H B W G 0 1 (1 : Fin 3) 2).getD 0 ([], (0, 0))).2 (CellTab.L ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2) : ℝ) (trow sys (tab.fd.G3 sys) (mdK tab kap) ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2)) :=
  Pieces.T001_b0_k000.dep
theorem h001_1000 : TriplePiece ((markBranches ![(0 : Fin 2), 0, 1] H l0 l).getD 1 [] ++ ((capParts H B W G 0 0 (0 : Fin 3) 1).getD 0 ([], (0, 0))).1 ++ ((capParts H B W G 0 1 (0 : Fin 3) 2).getD 0 ([], (0, 0))).1 ++
    ((capParts H B W G 0 1 (1 : Fin 3) 2).getD 0 ([], (0, 0))).1) ((capParts H B W G 0 0 (0 : Fin 3) 1).getD 0 ([], (0, 0))).2 ((capParts H B W G 0 1 (0 : Fin 3) 2).getD 0 ([], (0, 0))).2 ((capParts H B W G 0 1 (1 : Fin 3) 2).getD 0 ([], (0, 0))).2 (CellTab.L ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2) : ℝ) (trow sys (tab.fd.G3 sys) (mdK tab kap) ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2)) :=
  Pieces.T001_b1_k000.dep
theorem h011_0000 : TriplePiece ((markBranches ![(0 : Fin 2), 1, 1] H l0 l).getD 0 [] ++ ((capParts H B W G 0 1 (0 : Fin 3) 1).getD 0 ([], (0, 0))).1 ++ ((capParts H B W G 0 1 (0 : Fin 3) 2).getD 0 ([], (0, 0))).1 ++
    ((capParts H B W G 1 1 (1 : Fin 3) 2).getD 0 ([], (0, 0))).1) ((capParts H B W G 0 1 (0 : Fin 3) 1).getD 0 ([], (0, 0))).2 ((capParts H B W G 0 1 (0 : Fin 3) 2).getD 0 ([], (0, 0))).2 ((capParts H B W G 1 1 (1 : Fin 3) 2).getD 0 ([], (0, 0))).2 (CellTab.L ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2) : ℝ) (trow sys (tab.fd.G3 sys) (mdK tab kap) ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2)) :=
  Pieces.T011_b0_k000.dep
theorem h011_1000 : TriplePiece ((markBranches ![(0 : Fin 2), 1, 1] H l0 l).getD 1 [] ++ ((capParts H B W G 0 1 (0 : Fin 3) 1).getD 0 ([], (0, 0))).1 ++ ((capParts H B W G 0 1 (0 : Fin 3) 2).getD 0 ([], (0, 0))).1 ++
    ((capParts H B W G 1 1 (1 : Fin 3) 2).getD 0 ([], (0, 0))).1) ((capParts H B W G 0 1 (0 : Fin 3) 1).getD 0 ([], (0, 0))).2 ((capParts H B W G 0 1 (0 : Fin 3) 2).getD 0 ([], (0, 0))).2 ((capParts H B W G 1 1 (1 : Fin 3) 2).getD 0 ([], (0, 0))).2 (CellTab.L ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2) : ℝ) (trow sys (tab.fd.G3 sys) (mdK tab kap) ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2)) :=
  Pieces.T011_b1_k000.dep
/-- `Open` of the slice from the sweep's pieces. -/
theorem open_of_pieces : Assembly.Open := by
  constructor
  · intro i hi j hj k hk m hm
    replace hi : i < 1 := hi
    replace hj : j < 1 := hj.trans_eq (length_capParts_flat H B W S2275.G 0 0 _ _ (by norm_num [S2275.G]))
    replace hk : k < 1 := hk.trans_eq (length_capParts_flat H B W S2275.G 0 0 _ _ (by norm_num [S2275.G]))
    replace hm : m < 1 := hm.trans_eq (length_capParts_flat H B W S2275.G 0 0 _ _ (by norm_num [S2275.G]))
    interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases m
    exacts [h000_0000]
  · intro i hi j hj k hk m hm
    replace hi : i < 2 := hi
    replace hj : j < 1 := hj.trans_eq (length_capParts_flat H B W S2275.G 0 0 _ _ (by norm_num [S2275.G]))
    replace hk : k < 1 := hk.trans_eq (length_capParts_flat H B W S2275.G 0 1 _ _ (by norm_num [S2275.G]))
    replace hm : m < 1 := hm.trans_eq (length_capParts_flat H B W S2275.G 0 1 _ _ (by norm_num [S2275.G]))
    interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases m
    exacts [h001_0000, h001_1000]
  · intro i hi j hj k hk m hm
    replace hi : i < 2 := hi
    replace hj : j < 1 := hj.trans_eq (length_capParts_flat H B W S2275.G 0 1 _ _ (by norm_num [S2275.G]))
    replace hk : k < 1 := hk.trans_eq (length_capParts_flat H B W S2275.G 0 1 _ _ (by norm_num [S2275.G]))
    replace hm : m < 1 := hm.trans_eq (length_capParts_flat H B W S2275.G 1 1 _ _ (by norm_num [S2275.G]))
    interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases m
    exacts [h011_0000, h011_1000]
/-- **The row of `Cert2624F2` for the slice**, with nothing left open. -/
theorem row :
    BentCertF2 aSl (vSl (23/10 : ℝ)) (dSl PackingBounds.G 0 (23/10 : ℝ)) 0 (258321/1000000 : ℝ) :=
  Assembly.cert open_of_pieces
end D4Packing.CasePairs.T2f.S2275.Join
