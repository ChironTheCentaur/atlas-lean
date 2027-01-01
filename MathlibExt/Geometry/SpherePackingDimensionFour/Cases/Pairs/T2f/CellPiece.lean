/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.CellCharts

/-!
# Triple pieces from cell tables (BB7-T2f G4b)

`CellCharts.vertexCharts_of_cells` gives the vertex charts of a rational piece (rows `rowsQ`,
caps `capQ b w`) from a checked table of cells. Here the other two inputs of G3c's
`triplePiece_of_row` are made decidable for such a piece: the box normals (`boxOKQ`) and the
check `QuadOK` of the row's quadratic form `Qt (κR κ) t` on the constraint normals (`quadOKQ`).
With them, `triplePiece_of_cells` turns a cell table into the `TriplePiece` of a triple row with
product transfers. `TriplePiece.of_caps` and `cellsOf` carry it to the deposit's pieces and
split the cell bounds by cell.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.CellCharts

open Finset PackedBernstein PackedBernstein.Hom
open D4Packing.Marked D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FExCut
open D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

/-! ### Rational cross products and quadratic forms -/

/-- The cross product over `ℚ` (as `cross`). -/
def crossQ (a b : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The quadratic form over `ℚ` (as `qf`). -/
def qfQ (Q : Fin 3 → Fin 3 → ℚ) (d : Fin 3 → ℚ) : ℚ := ∑ i, ∑ j, Q i j * d i * d j

theorem cross_cast (a b : Fin 3 → ℚ) :
    cross (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) = fun i => (crossQ a b i : ℝ) := by
  funext i; fin_cases i <;> simp [cross, crossQ]

theorem qf_cast (Q : Fin 3 → Fin 3 → ℚ) (d : Fin 3 → ℚ) :
    qf (fun i j => (Q i j : ℝ)) (fun i => (d i : ℝ)) = (qfQ Q d : ℝ) := by
  simp [qf, qfQ]

/-- **`QuadOK` as a check**: `dᵀ Q d ≥ 0` for the cross product of any two constraint normals. -/
def quadOKQ (rowsQ : List Con) (w : Fin 3 → Fin 3 → ℚ) (Q : Fin 3 → Fin 3 → ℚ) : Bool :=
  (List.range (rowsQ.length + 3)).all fun p => (List.range (rowsQ.length + 3)).all fun q =>
    !decide (p < q) || decide (0 ≤ qfQ Q (crossQ (nrmQ rowsQ w p) (nrmQ rowsQ w q)))

theorem quadOK_of_Q (rowsQ : List Con) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (Q : Fin 3 → Fin 3 → ℚ) (h : quadOKQ rowsQ w Q = true) :
    QuadOK (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) (fun i j => (Q i j : ℝ)) := by
  intro p q hpq
  rw [nrm_eq, nrm_eq, cross_cast, qf_cast]
  have hp : p.val < rowsQ.length + 3 := by simpa using p.isLt
  have hq : q.val < rowsQ.length + 3 := by simpa using q.isLt
  simp only [quadOKQ, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h p.val hp q.val hq with h | h
  · exact absurd (Fin.lt_def.1 hpq) h
  · exact_mod_cast h

/-- The row normal `e_a` (`c = 1`) or `−e_a` (`c = −1`) over `ℚ`. -/
def eQ (a : Fin 3) (c : ℚ) : Fin 3 → ℚ := fun b => if b = a then c else 0

/-- **The box normals as a check**: every `±e_a` is the normal of a row. -/
def boxOKQ (rowsQ : List Con) : Bool :=
  (List.finRange 3).all fun a =>
    rowsQ.any (fun k => decide (k.1 = eQ a 1)) && rowsQ.any (fun k => decide (k.1 = eQ a (-1)))

theorem conR_eV {k : Con} {a : Fin 3} {c : ℚ} (h : k.1 = eQ a c) :
    (conR k).1 = eV a (c : ℝ) := by
  funext b
  simp only [conR, h, eQ, eV]
  split_ifs <;> simp

theorem hasBoxNormals_of_Q (rowsQ : List Con) (h : boxOKQ rowsQ = true) :
    HasBoxNormals (rowsQ.map conR) := by
  intro a
  simp only [boxOKQ, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨k, hk, hk1⟩, ⟨k', hk', hk2⟩⟩ := h a
  refine ⟨⟨conR k, List.mem_map_of_mem hk, ?_⟩, ⟨conR k', List.mem_map_of_mem hk', ?_⟩⟩
  · simpa using conR_eV hk1
  · simpa using conR_eV hk2

/-! ### The row's quadratic form over `ℚ` -/

/-- `Qt (κR κ) t` over `ℚ`. -/
def QtQ {c : ℕ} (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (t : Fin c × Fin c × Fin c) :
    Fin 3 → Fin 3 → ℚ :=
  ![![0, -(κ t (sideT t 0) / cntSQ t (sideT t 0)), -(κ t (sideT t 1) / cntSQ t (sideT t 1))],
    ![0, 0, -(κ t (sideT t 2) / cntSQ t (sideT t 2))],
    ![0, 0, 0]]

theorem Qt_eq {c : ℕ} (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (t : Fin c × Fin c × Fin c) : Qt (κR κ) t = fun i j => (QtQ κ t i j : ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Qt, QtQ, κR, cntS_eq]

/-! ### The triple piece of a cell table -/

/-- **A triple piece from a cell table.** A rational piece with the box normals and `QuadOK`
for the row's form, and a checked cell table on which every cell bounds the row: the row is at
most `L` on the piece. -/
theorem triplePiece_of_cells {c : ℕ} {ι : Type} [Fintype ι] (S : System (Fin c) ι) (T : FileTab c)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (t : Fin c × Fin c × Fin c)
    (rowsQ : List Con) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (L : ℝ) (tab : List CEntry)
    (hbox : boxOKQ rowsQ = true) (hquad : quadOKQ rowsQ w (QtQ κ t) = true)
    (hcomp : compOK rowsQ w tab = true)
    (hcov : ∀ q ∈ tab, q.tree.ok q.cells (tightBase rowsQ (q.rowsT rowsQ.length)) = true)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.cells, cl.fits (q.capJ rowsQ.length) = true)
    (H : ∀ q ∈ tab, ∀ cl ∈ q.cells, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w (q.capJ rowsQ.length) cl e).ev z) →
        trow S (T.fd.G3 S) (mdK T κ) t ((chartXC b w (q.capJ rowsQ.length) cl 0).ev z)
          ((chartXC b w (q.capJ rowsQ.length) cl 1).ev z)
          ((chartXC b w (q.capJ rowsQ.length) cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z)
          (cl.u2.ev z) ≤ L) :
    TriplePiece (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) L
      (trow S (T.fd.G3 S) (mdK T κ) t) :=
  triplePiece_of_row S (rootAff_G3 S T.fd) (flowBilin_mdK T κ) t (hasBoxNormals_of_Q rowsQ hbox)
    (by rw [Qt_eq]; exact quadOK_of_Q rowsQ b w _ hquad)
    (vertexCharts_of_cells rowsQ b w L _ tab hcomp hcov hfit H)

/-- A triple piece with the same caps (pointwise). -/
theorem TriplePiece.of_caps {rows : List (Row 3)} {c01 c02 c12 d01 d02 d12 : Cap 3} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hT : TriplePiece rows d01 d02 d12 L R)
    (h01 : ∀ u, c01.val u ≤ d01.val u) (h02 : ∀ u, c02.val u ≤ d02.val u)
    (h12 : ∀ u, c12.val u ≤ d12.val u) : TriplePiece rows c01 c02 c12 L R :=
  fun X Y Z u hr hX0 hX hY0 hY hZ0 hZ hg =>
    hT X Y Z u hr hX0 (hX.trans (h01 u)) hY0 (hY.trans (h02 u)) hZ0 (hZ.trans (h12 u)) hg

/-- The cells of a table with their tight caps, in order. -/
def cellsOf (n : ℕ) (tab : List CEntry) : List (Finset (Fin 4) × Cell) :=
  tab.flatMap fun q => q.cells.map fun cl => (q.capJ n, cl)

theorem forall_cells_of {n : ℕ} {tab : List CEntry} (P : Finset (Fin 4) → Cell → Prop)
    (h : ∀ p ∈ cellsOf n tab, P p.1 p.2) : ∀ q ∈ tab, ∀ cl ∈ q.cells, P (q.capJ n) cl := by
  intro q hq cl hcl
  exact h (q.capJ n, cl) (List.mem_flatMap.2 ⟨q, hq, List.mem_map_of_mem hcl⟩)

end D4Packing.CasePairs.T2f.CellCharts
