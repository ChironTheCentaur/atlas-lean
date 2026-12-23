/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Bridge for the slices of the pair (26,24), targeting M. Jaswal, "The sphere packing problem in
dimension 4" (2026), certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.KappaCharts
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExCut

/-!
# c2624 slices: vertex charts of polytope pieces from cells (BB7-T2f G4b)

G3c (`triplePiece_of_vertexCharts`) reduces a triple piece to its vertex charts: for three
constraints `i < j < k` (piece rows, then the caps) with independent normals, the row is at most
`L` on the part of the piece where the three are tight. On a box piece (G4a) those sets are box
faces. On the floored, cut and bent pieces of the slices 2.275-2.445 they are faces of a polytope
that are not boxes (floors `ℓ ≤ u_a`, sums `Σ u ≤ c`, bend rows `w u_i + w' u_j ≤ t`).

Here such a set is covered by the **cells** of `Ordinary/TripleCut` (each mark between two affine
bounds in the earlier marks, its point polynomial in three variables in `[0, 1]`), and each cell is
closed by the cut engine of `T2a/FExCut` plus the product transfers (`kapPiecesC`).

The cover itself is **checked, not proved per chart**: a `CTree` splits the marks by hyperplanes
and, at each leaf, either names a cell and gives for each of its six bounds a Farkas certificate
(nonnegative multipliers of the constraints at that leaf: piece rows, the tight rows both ways, the
splits taken), or certifies that the leaf is empty. `CTree.ok` is a `Bool` (`decide +kernel`), and
`CTree.cover` is its soundness.

* `Con`, `comb`, `implB`, `holds_of_implB`: rational linear constraints and Farkas implication.
* `CTree`, `CTree.ok`, `CTree.cover`: the checked cover by cells.
* `cell_point`: a point of a cell is the image of a point of the unit cube (marks and cosines).
* `vertexCharts_of_cells`: `VertexCharts` of a rational piece from a table of charts (one per
  triple of constraints with nonzero determinant, completeness `compOK` checked), each with
  checked cells and the row bound on every cell.
* `kapPiecesC`, `cellOK_of_cutPiecesK`: the row bound on a cell for the triple rows with product
  transfers, through the `FastFEx` engine.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.CellCharts

open Finset PackedBernstein PackedBernstein.Hom
open D4Packing.Marked D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FastFExPieces
open D4Packing.CasePairs.T2a.FExBridge D4Packing.CasePairs.T2a.FExCut
open D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

/-! ### Rational constraints and Farkas implication -/

/-- A linear constraint `a · u ≤ c` with rational data. -/
abbrev Con := (Fin 3 → ℚ) × ℚ

/-- The constraint holds at the marks `u`. -/
def Con.holds (k : Con) (u : Fin 3 → ℝ) : Prop := ∑ i, (k.1 i : ℝ) * u i ≤ k.2

/-- The trivial constraint `0 ≤ 0`. -/
def con0 : Con := (fun _ => 0, 0)

theorem con0_holds (u : Fin 3 → ℝ) : con0.holds u := by simp [Con.holds, con0]

/-- The opposite constraint `−a · u ≤ −c`. -/
def negCon (k : Con) : Con := (fun i => -k.1 i, -k.2)

/-- The combination `Σ y_p · base[i_p]` of the constraints of `base` (a missing index reads the
trivial constraint). -/
def comb (base : List Con) : List (ℕ × ℚ) → Con
  | [] => con0
  | p :: y => (fun i => p.2 * (base.getD p.1 con0).1 i + (comb base y).1 i,
      p.2 * (base.getD p.1 con0).2 + (comb base y).2)

theorem getD_holds {base : List Con} {u : Fin 3 → ℝ} (hb : ∀ k ∈ base, k.holds u) (n : ℕ) :
    (base.getD n con0).holds u := by
  rw [List.getD_eq_getElem?_getD]
  cases h : base[n]? with
  | none => exact con0_holds u
  | some k => exact hb k (List.mem_of_getElem? h)

theorem comb_holds {base : List Con} {u : Fin 3 → ℝ} (hb : ∀ k ∈ base, k.holds u) :
    ∀ y : List (ℕ × ℚ), (∀ p ∈ y, 0 ≤ p.2) → (comb base y).holds u
  | [], _ => con0_holds u
  | p :: y, hy => by
    have hk := getD_holds hb p.1
    have ih := comb_holds hb y fun q hq => hy q (List.mem_cons_of_mem _ hq)
    have hp : (0 : ℝ) ≤ p.2 := by exact_mod_cast hy p List.mem_cons_self
    unfold Con.holds at hk ih ⊢
    simp only [comb]
    push_cast
    have e : ∑ i, ((p.2 : ℝ) * ((base.getD p.1 con0).1 i : ℝ) + ((comb base y).1 i : ℝ)) * u i =
        (p.2 : ℝ) * ∑ i, ((base.getD p.1 con0).1 i : ℝ) * u i +
          ∑ i, ((comb base y).1 i : ℝ) * u i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hk hp) ih

/-- **Farkas implication**: nonnegative multipliers `y` whose combination of `base` has the
normal of `k` and a constant at most `k`'s. -/
def implB (base : List Con) (y : List (ℕ × ℚ)) (k : Con) : Bool :=
  y.all (fun p => decide (0 ≤ p.2)) && decide ((comb base y).1 0 = k.1 0) &&
    decide ((comb base y).1 1 = k.1 1) && decide ((comb base y).1 2 = k.1 2) &&
    decide ((comb base y).2 ≤ k.2)

theorem holds_of_implB {base : List Con} {y : List (ℕ × ℚ)} {k : Con} (h : implB base y k = true)
    {u : Fin 3 → ℝ} (hb : ∀ k ∈ base, k.holds u) : k.holds u := by
  simp only [implB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hy, h0⟩, h1⟩, h2⟩, hc⟩ := h
  have hcb := comb_holds hb y hy
  have he : (comb base y).1 = k.1 := by
    funext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  unfold Con.holds at hcb ⊢
  rw [he] at hcb
  exact hcb.trans (by exact_mod_cast hc)

/-! ### The six bounds of a cell -/

/-- The bounds of a cell as six constraints, in the order of `InCell`. -/
def cellCons (cl : Cell) : List Con :=
  [(![-1, 0, 0], -(cl.lo 0).c), (![1, 0, 0], (cl.hi 0).c),
    (![(cl.lo 1).a0, -1, 0], -(cl.lo 1).c), (![-(cl.hi 1).a0, 1, 0], (cl.hi 1).c),
    (![(cl.lo 2).a0, (cl.lo 2).a1, -1], -(cl.lo 2).c),
    (![-(cl.hi 2).a0, -(cl.hi 2).a1, 1], (cl.hi 2).c)]

theorem inCell_of_cons (cl : Cell) (u : Fin 3 → ℝ) (h : ∀ k ∈ cellCons cl, k.holds u) :
    InCell cl u := by
  simp only [cellCons, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  simp only [Con.holds, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3 h4 h5
  push_cast at h0 h1 h2 h3 h4 h5
  unfold InCell Aff.ev
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-! ### The checked cover -/

/-- A cover of a polytope by cells: split by a hyperplane (`a · u ≤ c` left, `≥ c` right); at a
leaf, a cell and the six Farkas certificates of its bounds; or a certificate that the leaf is
empty. -/
inductive CTree where
  | leaf (k : ℕ) (certs : List (List (ℕ × ℚ)))
  | empty (cert : List (ℕ × ℚ))
  | node (a : Fin 3 → ℚ) (c : ℚ) (l r : CTree)

/-- Each constraint of `ks` follows from `base` by its certificate. -/
def consOK (base : List Con) : List Con → List (List (ℕ × ℚ)) → Bool
  | [], [] => true
  | k :: ks, y :: ys => implB base y k && consOK base ks ys
  | _, _ => false

theorem consOK_sound {base : List Con} {u : Fin 3 → ℝ} (hb : ∀ k ∈ base, k.holds u) :
    ∀ (ks : List Con) (ys : List (List (ℕ × ℚ))), consOK base ks ys = true → ∀ k ∈ ks, k.holds u
  | [], [], _ => by simp
  | k :: ks, y :: ys, h => by
    simp only [consOK, Bool.and_eq_true] at h
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact holds_of_implB h.1 hb
    · exact consOK_sound hb ks ys h.2 k' hk'
  | [], _ :: _, h => by simp [consOK] at h
  | _ :: _, [], h => by simp [consOK] at h

/-- The check of a cover tree with the cells `cs`, from the constraints `base`. -/
def CTree.ok (cs : List Cell) : List Con → CTree → Bool
  | base, .leaf k certs =>
    match cs[k]? with
    | some cl => consOK base (cellCons cl) certs
    | none => false
  | base, .empty y => implB base y (fun _ => 0, -1)
  | base, .node a c l r =>
    CTree.ok cs (base ++ [(a, c)]) l && CTree.ok cs (base ++ [negCon (a, c)]) r

/-- **The checked cover is a cover.** -/
theorem CTree.cover (cs : List Cell) :
    ∀ (t : CTree) (base : List Con), t.ok cs base = true →
      ∀ u : Fin 3 → ℝ, (∀ k ∈ base, k.holds u) → ∃ cl ∈ cs, InCell cl u
  | .leaf k certs, base, h, u, hb => by
    simp only [CTree.ok] at h
    cases hk : cs[k]? with
    | none => rw [hk] at h; simp at h
    | some cl =>
      rw [hk] at h
      exact ⟨cl, List.mem_of_getElem? hk, inCell_of_cons cl u (consOK_sound hb _ _ h)⟩
  | .empty y, base, h, u, hb => by
    have := holds_of_implB h hb
    simp [Con.holds] at this
    linarith
  | .node a c l r, base, h, u, hb => by
    simp only [CTree.ok, Bool.and_eq_true] at h
    by_cases hle : Con.holds (a, c) u
    · refine CTree.cover cs l _ h.1 u fun k hk => ?_
      rcases List.mem_append.1 hk with hk | hk
      · exact hb k hk
      · rw [List.mem_singleton.1 hk]; exact hle
    · refine CTree.cover cs r _ h.2 u fun k hk => ?_
      rcases List.mem_append.1 hk with hk | hk
      · exact hb k hk
      · rw [List.mem_singleton.1 hk]
        unfold Con.holds at hle ⊢
        simp only [negCon]
        push_cast
        simp only [neg_mul, sum_neg_distrib]
        linarith

/-! ### Rational pieces -/

/-- A rational constraint as a row of `BentPieces`. -/
noncomputable def conR (k : Con) : Row 3 := (fun a => (k.1 a : ℝ), (k.2 : ℝ))

theorem conR_ok (k : Con) (u : Fin 3 → ℝ) : (conR k).ok u ↔ k.holds u := Iff.rfl

/-- The slopes of the cap of the side `e`: `w e i` at its two marks, `0` at the third. -/
def capSl (w : Fin 3 → Fin 3 → ℚ) (e : Fin 3) : Fin 3 → ℚ := fun a =>
  if a = (ends e).1 then w e (ends e).1 else if a = (ends e).2 then w e (ends e).2 else 0

/-- The cap of the side `e` with the constant `b e` and the slopes `w e`. -/
noncomputable def capQ (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (e : Fin 3) : Cap 3 :=
  ((b e : ℝ), fun a => (capSl w e a : ℝ))

theorem capQ_val (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (e : Fin 3) (u : Fin 3 → ℝ) :
    (capQ b w e).val u =
      b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2 := by
  fin_cases e <;> simp [capQ, Cap.val, capSl, ends, Fin.sum_univ_three] <;> ring

/-- The normal of the constraint `m` of a rational piece (rows, then the caps `01`, `02`, `12`). -/
def nrmQ (rowsQ : List Con) (w : Fin 3 → Fin 3 → ℚ) (m : ℕ) : Fin 3 → ℚ :=
  if m < rowsQ.length then (rowsQ.getD m con0).1
  else fun a => -capSl w ⟨(m - rowsQ.length) % 3, Nat.mod_lt _ (by norm_num)⟩ a

/-- The determinant of three rational vectors (as `det3`). -/
def det3Q (a b c : Fin 3 → ℚ) : ℚ :=
  c 0 * (a 1 * b 2 - a 2 * b 1) + c 1 * (a 2 * b 0 - a 0 * b 2) + c 2 * (a 0 * b 1 - a 1 * b 0)

theorem nrm_eq (rowsQ : List Con) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (p : Fin ((rowsQ.map conR).length + 3)) :
    nrm (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) p =
      fun a => (nrmQ rowsQ w p.val a : ℝ) := by
  refine Fin.addCases (fun i => ?_) (fun e => ?_) p
  · have hi : i.val < rowsQ.length := by simpa using i.isLt
    funext a
    simp [nrm, nrmQ, hi, conR]
  · funext a
    have hv : (Fin.natAdd (rowsQ.map conR).length e).val = rowsQ.length + e.val := by simp
    rw [hv]
    simp only [nrm, Fin.append_right]
    have hlt : ¬ (rowsQ.length + e.val < rowsQ.length) := by omega
    have he : (rowsQ.length + e.val - rowsQ.length) % 3 = e.val := by
      rw [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt e.isLt
    simp only [nrmQ, hlt, ↓reduceIte, he, Rat.cast_neg, Fin.eta]
    fin_cases e <;> simp [capQ]

theorem det3_eq_cast (a b c : Fin 3 → ℚ) :
    det3 (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) = (det3Q a b c : ℝ) := by
  rw [det3_eq]; simp [det3Q]

/-- A chart of a piece: the constraint indices `i < j < k` (rows `< n`, cap `e` at `n + e`), the
cells of the set where the three are tight, and the cover tree. -/
structure CEntry where
  /-- first constraint -/
  i : ℕ
  /-- second constraint -/
  j : ℕ
  /-- third constraint -/
  k : ℕ
  /-- the cells -/
  cells : List Cell
  /-- the cover tree -/
  tree : CTree

instance : Inhabited Cell := ⟨⟨fun _ => ⟨0, 0, 0⟩, fun _ => ⟨0, 0, 0⟩⟩⟩

instance : Inhabited CTree := ⟨.empty []⟩

instance : Inhabited CEntry := ⟨⟨0, 0, 0, [], default⟩⟩

/-- The tight rows of a chart. -/
def CEntry.rowsT (n : ℕ) (q : CEntry) : List ℕ := [q.i, q.j, q.k].filter fun m => decide (m < n)

/-- The tight caps of a chart, as the sides of `chartXC`. -/
def CEntry.capJ (n : ℕ) (q : CEntry) : Finset (Fin 4) :=
  univ.filter fun e : Fin 4 => e.val < 3 ∧ (n + e.val = q.i ∨ n + e.val = q.j ∨ n + e.val = q.k)

/-- The constraints of a chart: the rows, and each tight row both ways. -/
def tightBase (rowsQ : List Con) (S : List ℕ) : List Con :=
  rowsQ ++ S.flatMap fun m => [rowsQ.getD m con0, negCon (rowsQ.getD m con0)]

theorem tightBase_holds {rowsQ : List Con} {S : List ℕ} {u : Fin 3 → ℝ}
    (hr : ∀ k ∈ rowsQ, k.holds u)
    (ht : ∀ m ∈ S, ∑ a, ((rowsQ.getD m con0).1 a : ℝ) * u a = (rowsQ.getD m con0).2) :
    ∀ k ∈ tightBase rowsQ S, k.holds u := by
  intro k hk
  rcases List.mem_append.1 hk with hk | hk
  · exact hr k hk
  · obtain ⟨m, hm, hk⟩ := List.mem_flatMap.1 hk
    have e := ht m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · unfold Con.holds; rw [e]
    · unfold Con.holds; simp only [negCon]; push_cast
      simp only [neg_mul, sum_neg_distrib, e, le_refl]

/-- Every triple `i < j < k` of constraints with a nonzero determinant has a chart. -/
def compOK (rowsQ : List Con) (w : Fin 3 → Fin 3 → ℚ) (tab : List CEntry) : Bool :=
  (List.range (rowsQ.length + 3)).all fun i => (List.range (rowsQ.length + 3)).all fun j =>
    (List.range (rowsQ.length + 3)).all fun k =>
      !(decide (i < j) && decide (j < k)) ||
        decide (det3Q (nrmQ rowsQ w i) (nrmQ rowsQ w j) (nrmQ rowsQ w k) = 0) ||
          tab.any fun q => q.i == i && q.j == j && q.k == k

/-! ### A point of a cell -/

/-- **A point of a cell is the image of a point of the unit cube.** Marks in the cell, the
cosines of `J` on their caps and the others in `[−1, cap]`: some `z` in the unit cube gives these
marks and cosines. -/
theorem cell_point (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4)) (cl : Cell)
    (hf : cl.fits J = true) (u : Fin 3 → ℝ) (hin : InCell cl u) (x : Fin 3 → ℝ)
    (hx : ∀ e : Fin 3, -1 ≤ x e ∧
      x e ≤ b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2)
    (hJ : ∀ e : Fin 3, e.castSucc ∈ J →
      x e = b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2) :
    ∃ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) ∧ (∀ a, (cl.U a).ev z = u a) ∧
      ∀ e, (chartXC b w J cl e).ev z = x e := by
  set capR : Fin 3 → ℝ := fun e => (b e : ℝ) + (w e (ends e).1 : ℝ) * u (ends e).1
    + (w e (ends e).2 : ℝ) * u (ends e).2
  set z := zC cl J capR x u
  obtain ⟨e0, e1, e2⟩ := ev_U cl J capR x u hf hin
  have hU : ∀ a, (cl.U a).ev z = u a := fun a => by
    rw [U_ev]
    fin_cases a
    · simpa using e0
    · simpa using e1
    · simpa using e2
  refine ⟨z, ?_, hU, ?_⟩
  · intro i
    change zC cl J capR x u i ∈ _
    by_cases h1 : ∃ a, cl.sw a = true ∧ cl.vidx a = i
    · obtain ⟨a, ha, hi⟩ := h1
      rw [zC_sw cl J capR x u ha i hi]
      obtain ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := hin
      have hl : (cl.lo a).ev (pre0 u a) (pre1 u a) ≤ u a ∧
          u a ≤ (cl.hi a).ev (pre0 u a) (pre1 u a) := by
        fin_cases a <;> simp_all [pre0, pre1]
      exact ⟨div_nonneg (by linarith) (by linarith),
        div_le_one_of_le₀ (by linarith) (by linarith)⟩
    · by_cases h2 : ∃ e : Fin 3, e.castSucc ∉ J ∧ cl.sidx J e = i
      · obtain ⟨e, he, hi⟩ := h2
        rw [zC_side cl J capR x u he i hi]
        have hxe := hx e
        exact ⟨div_nonneg (by linarith [hxe.1]) (by simp only [capR]; linarith [hxe.1, hxe.2]),
          div_le_one_of_le₀ (by simp only [capR]; linarith [hxe.2])
            (by simp only [capR]; linarith [hxe.1, hxe.2])⟩
      · push Not at h1 h2
        have : zC cl J capR x u i = 0 := by
          unfold zC
          rw [Fintype.sum_eq_zero, Fintype.sum_eq_zero, add_zero]
          · intro e; rw [ite_eq_right_iff]; rintro ⟨h, h'⟩; exact absurd h' (h2 e h)
          · intro a; rw [ite_eq_right_iff]; rintro ⟨h, h'⟩; exact absurd h' (h1 a h)
        rw [this]; exact ⟨le_refl _, zero_le_one⟩
  · intro e
    have hcp : (capC b w cl e).ev z = capR e := by
      simp only [capC, QE.ev, hU, capR]
    unfold chartXC
    split_ifs with he
    · rw [hcp, hJ e he]
    · simp only [QE.ev]
      rw [hcp, zv_of_lt _ _ (sidxC_lt cl J hf e he),
        show z ⟨cl.sidx J e, sidxC_lt cl J hf e he⟩ = (x e + 1) / (capR e + 1) from
          zC_side cl J capR x u he _ rfl]
      have hxe := hx e
      by_cases hz : capR e + 1 = 0
      · rw [hz, div_zero, zero_mul]; simp only [capR] at hz; push_cast; linarith [hxe.1, hxe.2]
      · field_simp; ring

/-! ### Vertex charts from cells -/

section Charts

variable {rowsQ : List Con} {b : Fin 3 → ℚ} {w : Fin 3 → Fin 3 → ℚ}

theorem tight_row_of {p : Fin ((rowsQ.map conR).length + 3)} (hp : p.val < rowsQ.length)
    {x u : Fin 3 → ℝ} (ht : PTight (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) x p u) :
    ∑ a, ((rowsQ.getD p.val con0).1 a : ℝ) * u a = (rowsQ.getD p.val con0).2 := by
  have hp' : p.val < (rowsQ.map conR).length := by simpa using hp
  have hcast : p = Fin.castAdd 3 ⟨p.val, hp'⟩ := Fin.ext rfl
  rw [hcast] at ht
  have := (pTight_row (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) x ⟨p.val, hp'⟩ u).1 ht
  rw [List.getD_eq_getElem _ _ hp]
  simpa [conR] using this

theorem tight_cap_of {p : Fin ((rowsQ.map conR).length + 3)} (e : Fin 3)
    (hp : p.val = rowsQ.length + e.val) {x u : Fin 3 → ℝ}
    (ht : PTight (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) x p u) :
    x e = b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2 := by
  have hcast : p = Fin.natAdd (rowsQ.map conR).length e := Fin.ext (by simp [hp])
  rw [hcast] at ht
  have := (pTight_cap (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) x e u).1 ht
  rw [this]
  have hv := capQ_val b w e u
  fin_cases e <;> simpa using hv

end Charts

/-- **The vertex charts of a rational piece from cells.** A table of charts that covers every
triple of constraints with a nonzero determinant (`compOK`), whose cover trees check and whose
cells fit: if the row is at most `L` at the point of every cell wherever the Gram determinant is
`≥ 0`, the piece has its vertex charts. -/
theorem vertexCharts_of_cells (rowsQ : List Con) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (L : ℝ) (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (tab : List CEntry)
    (hcomp : compOK rowsQ w tab = true)
    (hcov : ∀ q ∈ tab, q.tree.ok q.cells (tightBase rowsQ (q.rowsT rowsQ.length)) = true)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.cells, cl.fits (q.capJ rowsQ.length) = true)
    (H : ∀ q ∈ tab, ∀ cl ∈ q.cells, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w (q.capJ rowsQ.length) cl e).ev z) →
        R ((chartXC b w (q.capJ rowsQ.length) cl 0).ev z)
          ((chartXC b w (q.capJ rowsQ.length) cl 1).ev z)
          ((chartXC b w (q.capJ rowsQ.length) cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z)
          (cl.u2.ev z) ≤ L) :
    VertexCharts (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) L R := by
  intro i j k hij hjk hdet X Y Z u hr hX0 hX hY0 hY hZ0 hZ hg hi hj hk
  set n := rowsQ.length
  have hN : (rowsQ.map conR).length + 3 = n + 3 := by simp [n]
  -- the chart of the triple
  have hdetQ : det3Q (nrmQ rowsQ w i.val) (nrmQ rowsQ w j.val) (nrmQ rowsQ w k.val) ≠ 0 := by
    intro h0
    apply hdet
    rw [nrm_eq, nrm_eq, nrm_eq, det3_eq_cast, h0, Rat.cast_zero]
  have hq : ∃ q ∈ tab, q.i = i.val ∧ q.j = j.val ∧ q.k = k.val := by
    simp only [compOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at hcomp
    rcases hcomp i.val (by omega) j.val (by omega) k.val (by omega) with (h | h) | h
    · rcases h with h | h
      · exact absurd (show i.val < j.val from hij) h
      · exact absurd (show j.val < k.val from hjk) h
    · exact absurd h hdetQ
    · obtain ⟨q, hq, ⟨h1, h2⟩, h3⟩ := h
      exact ⟨q, hq, h1, h2, h3⟩
  obtain ⟨q, hq, qi, qj, qk⟩ := hq
  have htight : ∀ p ∈ [i, j, k],
      PTight (rowsQ.map conR) (capQ b w 0) (capQ b w 1) (capQ b w 2) ![X, Y, Z] p u := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have hidx : ∀ m : ℕ, (m = q.i ∨ m = q.j ∨ m = q.k) →
      ∃ p : Fin ((rowsQ.map conR).length + 3), p ∈ [i, j, k] ∧ p.val = m := by
    rintro m (rfl | rfl | rfl)
    · exact ⟨i, by simp, qi.symm⟩
    · exact ⟨j, by simp, qj.symm⟩
    · exact ⟨k, by simp, qk.symm⟩
  -- the cell of the marks
  have hbase : ∀ kk ∈ tightBase rowsQ (q.rowsT n), kk.holds u := by
    refine tightBase_holds (fun kk hk => ?_) (fun m hm => ?_)
    · exact (conR_ok kk u).1 (hr _ (List.mem_map_of_mem hk))
    · simp only [CEntry.rowsT, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hm
      obtain ⟨p, hp, hpv⟩ := hidx m hm.1
      have := tight_row_of (rowsQ := rowsQ) (b := b) (w := w) (p := p) (by omega) (htight p hp)
      rwa [hpv] at this
  obtain ⟨cl, hcl, hin⟩ := CTree.cover q.cells q.tree _ (hcov q hq) u hbase
  -- the point of the cell
  set x : Fin 3 → ℝ := ![X, Y, Z]
  have hcapv : ∀ e : Fin 3, (![capQ b w 0, capQ b w 1, capQ b w 2] e).val u =
      b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2 := by
    intro e; fin_cases e <;> simpa using capQ_val b w _ u
  have hx : ∀ e : Fin 3, -1 ≤ x e ∧
      x e ≤ b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2 := by
    intro e
    rw [← hcapv e]
    fin_cases e
    · exact ⟨by simpa [x] using hX0, by simpa [x] using hX⟩
    · exact ⟨by simpa [x] using hY0, by simpa [x] using hY⟩
    · exact ⟨by simpa [x] using hZ0, by simpa [x] using hZ⟩
  have hJ : ∀ e : Fin 3, e.castSucc ∈ q.capJ n →
      x e = b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2 := by
    intro e he
    simp only [CEntry.capJ, mem_filter, mem_univ, true_and, Fin.val_castSucc] at he
    obtain ⟨p, hp, hpv⟩ := hidx _ he.2
    exact tight_cap_of (rowsQ := rowsQ) e hpv (htight p hp)
  obtain ⟨z, hz, hU, hX'⟩ := cell_point b w (q.capJ n) cl (hfit q hq cl hcl) u hin x hx hJ
  have hgz : 0 ≤ Charts.gram (fun e => (chartXC b w (q.capJ n) cl e).ev z) := by
    have : (fun e => (chartXC b w (q.capJ n) cl e).ev z) = x := funext hX'
    rw [this]; simpa [Charts.gram, x] using hg
  have key := H q hq cl hcl z hz hgz
  have hu0 : cl.u0.ev z = u 0 := by simpa [Cell.U] using hU 0
  have hu1 : cl.u1.ev z = u 1 := by simpa [Cell.U] using hU 1
  have hu2 : cl.u2.ev z = u 2 := by simpa [Cell.U] using hU 2
  rw [hX', hX', hX', hu0, hu1, hu2] at key
  simpa [x] using key

/-! ### The row bound on a cell, with the product transfers -/

/-- The three pieces `(κ_e/m_e) u_i u_j` of `−qf (Qt κ t)` at the marks of a cell. -/
def kapPiecesC {c : ℕ} (P : List ℕ) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (t : Fin c × Fin c × Fin c) (cl : Cell) : List FEx :=
  [0, 1, 2].map fun e : Fin 3 =>
    .mul (qFEx P (kapCoef κ t e)) (.mul (qeFEx P (cutU cl (ends e).1)) (qeFEx P (cutU cl (ends e).2)))

/-- Every coefficient of `kapPiecesC` encodes along `P`. -/
def kapOKC {c : ℕ} (P : List ℕ) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (t : Fin c × Fin c × Fin c) : Bool :=
  (List.finRange 3).all fun e => qokF P (kapCoef κ t e)

theorem ev_kapPiecesC {c : ℕ} (P : List ℕ) (i2 : ℕ)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (t : Fin c × Fin c × Fin c) (cl : Cell)
    (hk : kapOKC P κ t = true) (hU : ∀ a, qeOKF P (cutU cl a) = true) (z : Fin 3 → ℝ) :
    ((kapPiecesC P κ t cl).map fun e => (e.toEx P i2).ev P z).sum =
      -qf (Qt (κR κ) t) ![cl.u0.ev z, cl.u1.ev z, cl.u2.ev z] := by
  simp only [kapOKC, List.all_eq_true, List.mem_finRange, true_implies] at hk
  rw [qf_Qt]
  have hq : ∀ e : Fin 3, ((qFEx P (kapCoef κ t e)).toEx P i2).ev P z = (kapCoef κ t e : ℝ) :=
    fun e => ev_qFEx_i2 P i2 z _ (hk e)
  have hm : ∀ a : Fin 3, ((qeFEx P (cutU cl a)).toEx P i2).ev P z = (cutU cl a).ev z :=
    fun a => ev_qeFEx P i2 z _ (hU a)
  simp only [kapPiecesC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [FEx.toEx, Ex.ev, hq, hm]
  simp only [kapCoef, κR, ends, cutU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cntS_eq]
  push_cast
  ring

/-- **The row bound on a cell for a triple row with product transfers.** The cut engine's pieces
`cutPieces` (split by Legendre index, `splitAll`) followed by `kapPiecesC`, bound, elevated in two
levels and accepted by the tree: then on the unit cube, wherever the Gram determinant of the cell's
cosines is `≥ 0`, the row `trow S (G3) (mdK T κ) t` at the cell's point is at most `L`. -/
theorem cellOK_of_cutPiecesK {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (hOK : chartFExOK P FT t L F ∅ = true) (hcut : cutOK P ubar t F b w J cl = true)
    (hkOK : kapOKC P κ t = true)
    (ms : List ℕ) (hg3 : (cutPieces P FT ubar t L F b w J cl).all g3ok = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst =
      splitAll ms (cutPieces P FT ubar t L F b w J cl) ++ kapPiecesC P κ t cl)
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (gs : List (ℕ × ℕ × List (Cfg × ℕ)))
    (hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2))
    (hgel : ∀ g ∈ gs, elevSumOK cfg extra g.1 g.2.1 g.2.2 = true)
    (hgx : ∀ g ∈ gs, okBFast cfg g.2.1 = true)
    (helev : elevSumOK cfg 0 We x (gs.map fun g => (cfg, g.2.1)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term} (hGOK : gramTermsOKC b w J cl E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
        trow S (T.fd.G3 S) (mdK T κ) t ((chartXC b w J cl 0).ev z) ((chartXC b w J cl 1).ev z)
          ((chartXC b w J cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z) (cl.u2.ev z) ≤ L := by
  intro z hz hg
  have hGz := gram_nonneg_of_OKC b w J cl E_G G hGOK z hg
  have hpos := sound_FEx_elev_groups hc hP ps hp hqB gs hgs hgel hgx helev hx hy hG hbG tr hchk
    z hz hGz
  have hU : ∀ a, qeOKF P (cutU cl a) = true := by
    intro a
    have := hcut
    simp only [cutOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at this
    exact (this a).1.1.1.1
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z).sum =
      ((splitAll ms (cutPieces P FT ubar t L F b w J cl)).map fun e => (e.toEx P i2).ev P z).sum +
        ((kapPiecesC P κ t cl).map fun e => (e.toEx P i2).ev P z).sum := by
    rw [← List.sum_append, ← List.map_append, ← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3,
    ev_sum_cutPieces hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hcut z,
    ev_kapPiecesC P i2 κ t cl hkOK hU z, rowPiecesC, sum_pieces T ubar S z hh hn] at hpos
  rw [trow_mdK]
  linarith

/-- `cellOK_of_cutPiecesK` with the elevation in one level. The cut engine's pieces -/
theorem cellOK_of_cutPiecesK1 {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (hOK : chartFExOK P FT t L F ∅ = true) (hcut : cutOK P ubar t F b w J cl = true)
    (hkOK : kapOKC P κ t = true)
    (ms : List ℕ) (hg3 : (cutPieces P FT ubar t L F b w J cl).all g3ok = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst =
      splitAll ms (cutPieces P FT ubar t L F b w J cl) ++ kapPiecesC P κ t cl)
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (helev : elevSumOK cfg extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term} (hGOK : gramTermsOKC b w J cl E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
        trow S (T.fd.G3 S) (mdK T κ) t ((chartXC b w J cl 0).ev z) ((chartXC b w J cl 1).ev z)
          ((chartXC b w J cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z) (cl.u2.ev z) ≤ L := by
  intro z hz hg
  have hGz := gram_nonneg_of_OKC b w J cl E_G G hGOK z hg
  have hpos := sound_FEx_elev_pieces hc hP ps hp hqB helev hx hy hG hbG tr hchk
    z hz hGz
  have hU : ∀ a, qeOKF P (cutU cl a) = true := by
    intro a
    have := hcut
    simp only [cutOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at this
    exact (this a).1.1.1.1
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z).sum =
      ((splitAll ms (cutPieces P FT ubar t L F b w J cl)).map fun e => (e.toEx P i2).ev P z).sum +
        ((kapPiecesC P κ t cl).map fun e => (e.toEx P i2).ev P z).sum := by
    rw [← List.sum_append, ← List.map_append, ← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3,
    ev_sum_cutPieces hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hcut z,
    ev_kapPiecesC P i2 κ t cl hkOK hU z, rowPiecesC, sum_pieces T ubar S z hh hn] at hpos
  rw [trow_mdK]
  linarith

end D4Packing.CasePairs.T2f.CellCharts
