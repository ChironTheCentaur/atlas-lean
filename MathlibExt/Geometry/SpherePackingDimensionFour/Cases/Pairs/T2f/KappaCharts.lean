/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.RowShape
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExBridge

/-!
# c2624 slices: box charts of the triple rows with product transfers (BB7-T2f G4a)

The triple rows of a c2624 slice are the rows of T2a's `FileTab` plus the product transfers
(`angles`): the flow of the triple type `t` to its side type `p` gains `κ_{t,p} a b`
(`mdK`). Such a row is the T2a row plus the constant quadratic form `Qt κ t` of G3c/G3d
(`trow_mdK`), so

* each box chart `(F, J)` of it is closed by T2a's `FastFEx` pieces for the T2a row plus three
  more pieces `κ_e/m_e · u_i u_j` (`kapPieces`, `chartOK_of_FEx_piecesK`), and
* on a box piece (the six box rows, `boxRows3`) G3c's `VertexCharts` follow from the box charts
  (`vertexCharts_box`), hence a `TriplePiece` (`triplePiece_box`).

Every Lean chart of a box piece is a deposit chart (face of the box, as many tight caps as free
marks); the charts with dependent caps, which the deposit skips, are asked for too.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.Kappa

open Finset PackedBernstein PackedBernstein.Hom
open D4Packing.Marked D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2a.FastFExPieces
open D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Quad

variable {c : ℕ} {ι : Type} [Fintype ι]

/-! ### The moved terms with the product transfers -/

/-- The moved-term data of a file with `κ_{t,p} a b` added to every flow. -/
noncomputable def mdK (T : FileTab c) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) :
    MoveData (Fin c) :=
  { T.md with flow := fun t p y a b => T.md.flow t p y a b + (κ t p : ℝ) * a * b }

/-- `κ` as real numbers. -/
noncomputable def κR (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) :
    Fin c × Fin c × Fin c → Fin c × Fin c → ℝ := fun t p => (κ t p : ℝ)

theorem flowBilin_mdK (T : FileTab c) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) :
    FlowBilin (mdK T κ) (κR κ) :=
  ⟨fun t p y => QPoly.ev (T.flowOf t p).1 y, fun t p y => QPoly.ev (T.flowOf t p).2.1 y,
    fun t p y => QPoly.ev (T.flowOf t p).2.2 y, fun t p y a b => by
      simp only [mdK, FileTab.md, κR]; ring⟩

/-- **The triple row with product transfers** is the T2a row plus `qf (Qt κ t)`. -/
theorem trow_mdK (S : System (Fin c) ι) (T : FileTab c)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (t : Fin c × Fin c × Fin c)
    (X Y Z A B D : ℝ) :
    trow S (T.fd.G3 S) (mdK T κ) t X Y Z A B D =
      rowT S T.fd T.md t X Y Z A B D + qf (Qt (κR κ) t) ![A, B, D] := by
  rw [qf_Qt]
  simp only [trow, rowT, MoveData.movT, MoveData.sideTerm, mdK, κR]
  ring

/-! ### The product-transfer pieces of a box chart -/

/-- The mark `a` of a box chart as `FEx`: `0`, `h_a`, or `h_a z`. -/
def markFEx (P : List ℕ) (hA : Fin 3 → ℚ) (F : Fin 3 → Option Bool) (a : Fin 3) : FEx :=
  match F a with
  | some false => .c 0 []
  | some true => qFEx P (hA a)
  | none => .mul (qFEx P (hA a)) (.v (fidx F a))

/-- The coefficient `κ_{t,p}/m_{t,p}` of `u_i u_j` on the side `e`. -/
def kapCoef (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (t : Fin c × Fin c × Fin c)
    (e : Fin 3) : ℚ :=
  κ t (sideT t e) / cntSQ t (sideT t e)

/-- The three pieces `(κ_e/m_e) u_i u_j` of `−qf (Qt κ t)` on a box chart. -/
def kapPieces (P : List ℕ) (hA : Fin 3 → ℚ) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (t : Fin c × Fin c × Fin c) (F : Fin 3 → Option Bool) : List FEx :=
  [0, 1, 2].map fun e : Fin 3 =>
    .mul (qFEx P (kapCoef κ t e)) (.mul (markFEx P hA F (ends e).1) (markFEx P hA F (ends e).2))

/-- Every constant of `kapPieces` encodes along `P`. -/
def kapOK (P : List ℕ) (hA : Fin 3 → ℚ) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (t : Fin c × Fin c × Fin c) : Bool :=
  ((List.finRange 3).all fun a => qokF P (hA a)) &&
    (List.finRange 3).all fun e => qokF P (kapCoef κ t e)

theorem ev_markFEx (P : List ℕ) (i2 : ℕ) (hA : Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (z : Fin 3 → ℝ) (a : Fin 3) (hOK : qokF P (hA a) = true) :
    ((markFEx P hA F a).toEx P i2).ev P z = (chartU hA F a).ev z := by
  unfold markFEx
  rw [ev_chartU]
  cases hFa : F a with
  | none =>
    simp only [FEx.toEx, Ex.ev, ev_qFEx_i2 P i2 z _ hOK, TripleEx.QE.ev_v]
  | some b =>
    cases b
    · simp only [FEx.toEx, ev_c_nil, Int.cast_zero]
    · simp only [ev_qFEx_i2 P i2 z _ hOK]

theorem ev_kapPieces (P : List ℕ) (i2 : ℕ) (hA : Fin 3 → ℚ)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (t : Fin c × Fin c × Fin c)
    (F : Fin 3 → Option Bool) (hOK : kapOK P hA κ t = true) (z : Fin 3 → ℝ) :
    ((kapPieces P hA κ t F).map fun e => (e.toEx P i2).ev P z).sum =
      -qf (Qt (κR κ) t) ![(chartU hA F 0).ev z, (chartU hA F 1).ev z, (chartU hA F 2).ev z] := by
  simp only [kapOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hOK
  obtain ⟨hh, hk⟩ := hOK
  rw [qf_Qt]
  have hq : ∀ e : Fin 3, ((qFEx P (kapCoef κ t e)).toEx P i2).ev P z = (kapCoef κ t e : ℝ) :=
    fun e => ev_qFEx_i2 P i2 z _ (hk e)
  have hm : ∀ a : Fin 3, ((markFEx P hA F a).toEx P i2).ev P z = (chartU hA F a).ev z :=
    fun a => ev_markFEx P i2 hA F z a (hh a)
  simp only [kapPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [FEx.toEx, Ex.ev, hq, hm]
  simp only [kapCoef, κR, ends, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, cntS_eq]
  push_cast
  ring

/-- **A box chart of a triple row with product transfers** from `FastFEx` pieces: T2a's pieces
`chartFExPieces` followed by `kapPieces`, certified piece by piece as in
`chartOK_of_FEx_pieces`. -/
theorem chartOK_of_FEx_piecesK
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (S : System (Fin c) ι) (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (hJ : J.card = Charts.nfree F)
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ} (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (hFExOK : chartFExOK P FT t L F J = true)
    (hkOK : kapOK P (fun k => ubar (![t.1, t.2.1, t.2.2] k)) κ t = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = chartFExPieces P FT t L F J ++
      kapPieces P (fun k => ubar (![t.1, t.2.1, t.2.2] k)) κ t F)
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (helev : elevSumOK cfg extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term}
    (hGOK : let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
            gramTermsOK (fun k => ubar (vt k)) (fun k => bQ (vt (ends k).1) (vt (ends k).2))
              (wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
                (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)) F J E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ChartOK ![(ubar t.1 : ℝ), (ubar t.2.1 : ℝ), (ubar t.2.2 : ℝ)]
      ![(bQ t.1 t.2.1 : ℝ), (bQ t.1 t.2.2 : ℝ), (bQ t.2.1 t.2.2 : ℝ)]
      (triW (wQ t.1 t.2.1 : ℝ) (wQ t.2.1 t.1 : ℝ) (wQ t.1 t.2.2 : ℝ) (wQ t.2.2 t.1 : ℝ)
        (wQ t.2.1 t.2.2 : ℝ) (wQ t.2.2 t.2.1 : ℝ))
      (L : ℝ) (trow S (T.fd.G3 S) (mdK T κ) t) F J := by
  set vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  set hA : Fin 3 → ℚ := fun k => ubar (vt k)
  set b : Fin 3 → ℚ := fun k => bQ (vt (ends k).1) (vt (ends k).2)
  set w : Fin 3 → Fin 3 → ℚ :=
    wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
      (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)
  have key := chartOK_of_cube hA b w (L : ℝ) (trow S (T.fd.G3 S) (mdK T κ) t) F J hJ
    fun z hz hg => by
    have hGz := gram_nonneg_of_OK hA b w F J E_G G hGOK z hg
    have hpos := sound_FEx_elev_pieces hc hP ps hp hqB helev hx hy hG hbG tr hchk z hz hGz
    have heq : (ps.map fun q => (q.1.toEx P i2).ev P z).sum =
        ((chartFExPieces P FT t L F J).map fun e => (e.toEx P i2).ev P z).sum +
          ((kapPieces P hA κ t F).map fun e => (e.toEx P i2).ev P z).sum := by
      rw [← List.sum_append, ← List.map_append, ← hps, List.map_map]; rfl
    rw [heq,
      ev_chartFExPieces P i2 hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F J hFExOK z,
      ev_kapPieces P i2 hA κ t F hkOK z] at hpos
    rw [trow_mdK]
    linarith
  simpa only [hA, b, w, vt, ends, wrow, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using key

/-! ### Box pieces: the vertex charts are box charts -/

/-- The six box rows `−u_a ≤ 0`, `u_a ≤ h_a` of a triple, in the order of `boxRows`. -/
def boxRows3 (h : Fin 3 → ℝ) : List (Row 3) :=
  [(eV 0 (-1), 0), (eV 0 1, h 0), (eV 1 (-1), 0), (eV 1 1, h 1), (eV 2 (-1), 0), (eV 2 1, h 2)]

/-- The cap of the side `e` with the constant `b e` and the slopes `W e`. -/
def capOf (b : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ) (e : Fin 3) : Cap 3 := (b e, W e)

theorem capOf_val (b : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ) (e : Fin 3) (u : Fin 3 → ℝ) :
    (capOf b W e).val u = Charts.cap b W u e := rfl

theorem length_boxRows3 (h : Fin 3 → ℝ) : (boxRows3 h).length = 6 := rfl

theorem hasBoxNormals_boxRows3 (h : Fin 3 → ℝ) : HasBoxNormals (boxRows3 h) := by
  intro a
  fin_cases a <;> simp [boxRows3]

/-- The constraint indices of a box piece: `lo a`, `hi a` (box rows), `cp e` (caps). -/
def lo9 (a : Fin 3) : Fin 9 := ⟨2 * a.val, by omega⟩
def hi9 (a : Fin 3) : Fin 9 := ⟨2 * a.val + 1, by omega⟩
def cp9 (e : Fin 3) : Fin 9 := ⟨6 + e.val, by omega⟩

/-- The face and the tight caps of three constraints. -/
def faceOf (s : Finset (Fin 9)) : Fin 3 → Option Bool := fun a =>
  if lo9 a ∈ s then some false else if hi9 a ∈ s then some true else none

def capsOf (s : Finset (Fin 9)) : Finset (Fin 3) := univ.filter fun e => cp9 e ∈ s

theorem card_capsOf : ∀ i j k : Fin 9, i < j → j < k →
    (∀ a : Fin 3, ¬(lo9 a ∈ ({i, j, k} : Finset (Fin 9)) ∧ hi9 a ∈ ({i, j, k} : Finset (Fin 9)))) →
    (capsOf {i, j, k}).card = Charts.nfree (faceOf {i, j, k}) := by
  decide

section box

variable {h b : Fin 3 → ℝ} {W : Fin 3 → Fin 3 → ℝ} {x u : Fin 3 → ℝ}

theorem box_of_rows (hr : ∀ ρ ∈ boxRows3 h, ρ.ok u) (a : Fin 3) : 0 ≤ u a ∧ u a ≤ h a := by
  fin_cases a
  · have h1 := hr _ (by simp [boxRows3] : (eV 0 (-1), (0 : ℝ)) ∈ boxRows3 h)
    have h2 := hr _ (by simp [boxRows3] : (eV 0 1, h 0) ∈ boxRows3 h)
    simp only [Row.ok, sum_eV] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  · have h1 := hr _ (by simp [boxRows3] : (eV 1 (-1), (0 : ℝ)) ∈ boxRows3 h)
    have h2 := hr _ (by simp [boxRows3] : (eV 1 1, h 1) ∈ boxRows3 h)
    simp only [Row.ok, sum_eV] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  · have h1 := hr _ (by simp [boxRows3] : (eV 2 (-1), (0 : ℝ)) ∈ boxRows3 h)
    have h2 := hr _ (by simp [boxRows3] : (eV 2 1, h 2) ∈ boxRows3 h)
    simp only [Row.ok, sum_eV] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩

theorem tight_lo (a : Fin 3)
    (ht : PTight (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) x (lo9 a) u) :
    u a = 0 := by
  have := (pTight_row (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) x
    ⟨2 * a.val, by rw [length_boxRows3]; omega⟩ u).1 ht
  fin_cases a <;> simpa [boxRows3, sum_eV] using this

theorem tight_hi (a : Fin 3)
    (ht : PTight (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) x (hi9 a) u) :
    u a = h a := by
  have := (pTight_row (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) x
    ⟨2 * a.val + 1, by rw [length_boxRows3]; omega⟩ u).1 ht
  fin_cases a <;> simpa [boxRows3, sum_eV] using this

theorem tight_cp (e : Fin 3)
    (ht : PTight (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) x (cp9 e) u) :
    x e = Charts.cap b W u e := by
  have := (pTight_cap (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) x e u).1 ht
  fin_cases e <;> simpa [capOf_val] using this

end box

/-- **The vertex charts of a box piece from its box charts.** -/
theorem vertexCharts_box (h b : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hpos : ∀ a, 0 < h a)
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = Charts.nfree F →
      ChartOK h b W L R F J) :
    VertexCharts (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) L R := by
  intro i j k hij hjk _ X Y Z u hr hX0 hX hY0 hY hZ0 hZ hg hi hj hk
  set s : Finset (Fin 9) := {i, j, k} with hs
  have ht : ∀ p : Fin 9, p ∈ s →
      PTight (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) ![X, Y, Z] p u := by
    intro p hp
    rcases Finset.mem_insert.1 hp with e | hp
    · rw [e]; exact hi
    rcases Finset.mem_insert.1 hp with e | hp
    · rw [e]; exact hj
    rw [Finset.mem_singleton.1 hp]; exact hk
  have hbox := box_of_rows hr
  have hnd : ∀ a : Fin 3, ¬(lo9 a ∈ s ∧ hi9 a ∈ s) := by
    rintro a ⟨h1, h2⟩
    have e1 := tight_lo a (ht _ h1)
    have e2 := tight_hi a (ht _ h2)
    linarith [hpos a]
  have hcard := card_capsOf i j k hij hjk hnd
  refine H (faceOf s) (capsOf s) hcard (![X, Y, Z], u) ⟨⟨hbox, fun e => ?_⟩, ?_, ?_, ?_⟩ ?_
  · fin_cases e
    · exact ⟨hX0, by simpa [capOf_val] using hX⟩
    · exact ⟨hY0, by simpa [capOf_val] using hY⟩
    · exact ⟨hZ0, by simpa [capOf_val] using hZ⟩
  · intro a ha
    by_cases h1 : lo9 a ∈ s
    · exact tight_lo a (ht _ h1)
    · by_cases h2 : hi9 a ∈ s <;> simp [faceOf, h1, h2] at ha
  · intro a ha
    by_cases h1 : lo9 a ∈ s
    · simp [faceOf, h1] at ha
    · by_cases h2 : hi9 a ∈ s
      · exact tight_hi a (ht _ h2)
      · simp [faceOf, h1, h2] at ha
  · intro e he
    simp only [capsOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact tight_cp e (ht _ he)
  · simpa [Charts.gram] using hg

/-- **A box piece of a triple row with product transfers** from its box charts and `QuadOK`. -/
theorem triplePiece_box (S : System (Fin c) ι) (T : FileTab c)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (t : Fin c × Fin c × Fin c)
    (h b : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ) (L : ℝ) (hpos : ∀ a, 0 < h a)
    (hQ : QuadOK (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) (Qt (κR κ) t))
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = Charts.nfree F →
      ChartOK h b W L (trow S (T.fd.G3 S) (mdK T κ) t) F J) :
    TriplePiece (boxRows3 h) (capOf b W 0) (capOf b W 1) (capOf b W 2) L
      (trow S (T.fd.G3 S) (mdK T κ) t) :=
  triplePiece_of_row S (rootAff_G3 S T.fd) (flowBilin_mdK T κ) t (hasBoxNormals_boxRows3 h) hQ
    (vertexCharts_box h b W L _ hpos H)

/-- A piece with more rows: a `TriplePiece` on fewer rows holds on more. -/
theorem TriplePiece.mono {rows rows' : List (Row 3)} {c01 c02 c12 : Cap 3} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hT : TriplePiece rows c01 c02 c12 L R)
    (hsub : ∀ u : Fin 3 → ℝ, (∀ ρ ∈ rows', ρ.ok u) → ∀ ρ ∈ rows, ρ.ok u) :
    TriplePiece rows' c01 c02 c12 L R :=
  fun X Y Z u hr => hT X Y Z u (hsub u hr)

end D4Packing.CasePairs.T2f.Kappa
