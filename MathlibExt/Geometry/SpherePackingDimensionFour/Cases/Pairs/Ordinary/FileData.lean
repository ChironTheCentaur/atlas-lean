/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.PairRowPoly

/-!
# The data of a deposit file as tables

`FileTab c` holds a marked certificate file's data as computable tables: the class sizes, the
random forms `Q_k`, the degrees and matrices of the root forms, the pair and triple types, `λ`, the
shares `ν`, the edges, the flows and the margins. `FileTab.fd` and `FileTab.md` read them as the
bridge's `FormData` and `MoveData`, and `FileTab.rowData` gives the data of each pair row, whose
`PairRowData.Spec` is proved once for all files (`FileTab.spec`) from one decidable check of the
flow keys (`FileTab.flowKeysOK`).

The generator `gen_data.py` (BB7-T2e tools) writes the tables of a file. It replaces the file's
weight `1 − a/h'` (its rounded-up `h'`) by the statement's `1 − a/ū` with the identity
`1 − a/h' = (1 − a/ū) + a (1/ū − 1/h')`, so the `α = 1` forms carry `(1/ū − 1/h') F₀` (padded to
the larger degrees), and it multiplies every number by one integer `λ > 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ordinary

open Finset D4Packing.MarkedBridge D4Packing.Marked
open scoped Classical

/-- An integer from its sign and its base-`2²⁵⁶` digits, most significant first. -/
def zc (neg : Bool) (l : List ℕ) : ℤ :=
  let v : ℤ := (l.foldl (fun acc d => acc * 2 ^ 256 + d) 0 : ℕ)
  if neg then -v else v

/-- The tables of a deposit file with `c` classes. -/
structure FileTab (c : ℕ) where
  /-- The class sizes. -/
  n : List ℕ
  /-- The number of random forms. -/
  K : ℕ
  /-- The matrices `Q_1, …, Q_K` on the labels `r` (`r < c`) and `r′` (`c + r`). -/
  Q : List (List (List ℤ))
  /-- The degrees `D_α[r][s]`. -/
  deg : List (List (List ℤ))
  /-- The matrices `F_{α,r,k}`: anchor index `0` when `k = 0`, then the blocks by class. -/
  root : List (List (List (List (List ℤ))))
  /-- The pair types. -/
  ps : List (Fin c × Fin c)
  /-- The triple types. -/
  ts : List (Fin c × Fin c × Fin c)
  /-- `λ`. -/
  lam : ℚ
  /-- The shares `ν_{r,p}`. -/
  share : List ((Fin c × (Fin c × Fin c)) × ℚ)
  /-- The edges `E_p`. -/
  edge : List ((Fin c × Fin c) × List ℚ)
  /-- The flows `Φ_{t,p} = f₀ + f₁ a + f₂ b`. -/
  flow : List (((Fin c × Fin c × Fin c) × (Fin c × Fin c)) × (List ℚ × List ℚ × List ℚ))
  /-- The margins `μ_{t,r}`. -/
  marg : List (((Fin c × Fin c × Fin c) × Fin c) × ℚ)

namespace FileTab

variable {c : ℕ} (T : FileTab c)

/-- The degree `D_α[r][s]` (`-1` outside the table). -/
def degOf (α : Fin 2) (r s : Fin c) : ℤ := ((T.deg.getD α []).getD r []).getD s (-1)

/-- The matrix `F_{α,r,k}`. -/
def mat (α : Fin 2) (r : Fin c) (k : ℕ) : List (List ℤ) := ((T.root.getD α []).getD r []).getD k []

/-- The first index of the block of class `s` in `F_{α,r,k}`. -/
def off (α : Fin 2) (r : Fin c) (k : ℕ) (s : Fin c) : ℕ :=
  (if k = 0 then 1 else 0) +
    ((List.finRange c).filter (fun s' => s' < s)).foldr
      (fun s' acc => D4Packing.Engine.blen (T.degOf α r s') k + acc) 0

/-- The index of an entry key of `F_{α,r,k}`. -/
def idx (α : Fin 2) (r : Fin c) (k : ℕ) : Option (Fin c × ℕ) → ℕ
  | none => if k = 0 then 0 else (T.mat α r k).length
  | some (s, t) => T.off α r k s + t

/-- The label index of `(r, b)`: `r`, or `c + r` for `r′`. -/
def lab (l : Fin c × Bool) : ℕ := (if l.2 then c else 0) + l.1

/-- The form data of the file. -/
def fd : FormData (Fin c) where
  K := T.K
  Q k l l' := ((T.Q.getD (k - 1) []).getD (lab l) []).getD (lab l') 0
  nr α r := ((T.root.getD α []).getD r []).length
  deg := T.degOf
  F α r k o o' := ((T.mat α r k).getD (T.idx α r k o) []).getD (T.idx α r k o') 0

/-- A flow entry (zero when the key is absent). -/
def flowOf (t : Fin c × Fin c × Fin c) (p : Fin c × Fin c) : List ℚ × List ℚ × List ℚ :=
  (T.flow.lookup (t, p)).getD ([], [], [])

/-- The moved-term data of the file. -/
noncomputable def md : MoveData (Fin c) where
  ps := T.ps
  ts := T.ts
  lam := T.lam
  share r p := ((T.share.lookup (r, p)).getD 0 : ℚ)
  edge p y := QPoly.ev ((T.edge.lookup p).getD []) y
  flow t p y a b := QPoly.ev (T.flowOf t p).1 y + a * QPoly.ev (T.flowOf t p).2.1 y
    + b * QPoly.ev (T.flowOf t p).2.2 y
  marg t r := ((T.marg.lookup (t, r)).getD 0 : ℚ)

/-- The three sides of a triple type, as a list. -/
def sidesL (t : Fin c × Fin c × Fin c) : List (Fin c × Fin c) :=
  [(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]

/-- Every flow key `(t, p)` has `p` a side of `t`. -/
def flowKeysOK : Bool := T.flow.all fun e => decide (e.1.2 ∈ sidesL e.1.1)

/-- The share of a pair row on its first and second marks. -/
def shareOf (r : Fin c) (p : Fin c × Fin c) : ℚ := (T.share.lookup (r, p)).getD 0

/-- The data of the pair row `p`, with `ū` given by `ubar`. -/
def rowData (ubar : Fin c → ℚ) (p : Fin c × Fin c) : PairRowData where
  h1 := 1 / ubar p.1
  h2 := 1 / ubar p.2
  c := (T.n.getD p.1 0 : ℚ) * ((T.n.getD p.2 0 : ℚ) - if p.1 = p.2 then 1 else 0) /
    (if p.1 = p.2 then 2 else 1)
  σ1 := if p.1 = p.2 then T.shareOf p.1 p / 2 else T.shareOf p.1 p
  σ2 := if p.1 = p.2 then T.shareOf p.1 p / 2 else T.shareOf p.2 p
  E := (T.edge.lookup p).getD []
  Φ0 := T.ts.foldr (fun t acc => QPoly.add (T.flowOf t p).1 acc) []
  Φ1 := T.ts.foldr (fun t acc => QPoly.add (T.flowOf t p).2.1 acc) []
  Φ2 := T.ts.foldr (fun t acc => QPoly.add (T.flowOf t p).2.2 acc) []

theorem cntS_ne_zero {t : Fin c × Fin c × Fin c} {p : Fin c × Fin c} (h : p ∈ sidesL t) :
    cntS t p ≠ 0 := by
  have hn : ∀ e : Fin 3, 0 ≤ ind (sideT t e = p) := fun e => by unfold ind; split_ifs <;> norm_num
  obtain ⟨e, he⟩ : ∃ e : Fin 3, sideT t e = p := by
    simp only [sidesL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact ⟨0, by simp [sideT, h]⟩
    · exact ⟨1, by simp [sideT, h]⟩
    · exact ⟨2, by simp [sideT, h]⟩
  have h1 : ind (sideT t e = p) = 1 := by simp [ind, he]
  have : 0 < cntS t p := by
    unfold cntS
    calc (0 : ℝ) < ind (sideT t e = p) := by rw [h1]; norm_num
      _ ≤ ∑ e' : Fin 3, ind (sideT t e' = p) :=
        single_le_sum (fun e' _ => hn e') (mem_univ e)
  exact this.ne'

theorem flow_ind (hok : T.flowKeysOK = true) (t : Fin c × Fin c × Fin c) (p : Fin c × Fin c)
    (y a b : ℝ) : ind (cntS t p ≠ 0) * T.md.flow t p y a b = T.md.flow t p y a b := by
  by_cases hs : p ∈ sidesL t
  · simp [ind, cntS_ne_zero hs]
  · have hl : T.flow.lookup (t, p) = none := by
      rcases hlk : T.flow.lookup (t, p) with _ | v
      · rfl
      · exfalso
        obtain ⟨l1, l2, hl, -⟩ := List.lookup_eq_some_iff.mp hlk
        have hm : ((t, p), v) ∈ T.flow := by rw [hl]; simp
        have := List.all_eq_true.mp hok _ hm
        simp only [decide_eq_true_eq] at this
        exact hs this
    simp [md, flowOf, hl]

theorem sum_flow (t0 : List (Fin c × Fin c × Fin c)) (p : Fin c × Fin c) (y a b : ℝ) :
    (t0.map fun t => T.md.flow t p y a b).sum =
      QPoly.ev (t0.foldr (fun t acc => QPoly.add (T.flowOf t p).1 acc) []) y
        + a * QPoly.ev (t0.foldr (fun t acc => QPoly.add (T.flowOf t p).2.1 acc) []) y
        + b * QPoly.ev (t0.foldr (fun t acc => QPoly.add (T.flowOf t p).2.2 acc) []) y := by
  induction t0 with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.foldr_cons, QPoly.ev_add, md]
    ring

/-- **Each pair row of the file is described by `rowData`.** -/
theorem spec {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hok : T.flowKeysOK = true) (p : Fin c × Fin c) :
    (T.rowData ubar p).Spec S T.md p := by
  refine ⟨by simp [rowData, hh], by simp [rowData, hh], ?_, ?_, fun y => rfl, fun y a b => ?_⟩
  · rw [card_pairTuples, hn, hn]
    simp only [rowData, mP, ind]
    split_ifs <;> push_cast <;> ring
  · intro a b
    simp only [rowData, md, shareOf]
    split_ifs with h
    · push_cast; ring
    · rfl
  · have : (T.md.ts.map fun t => ind (cntS t p ≠ 0) * T.md.flow t p y a b) =
        T.ts.map fun t => T.md.flow t p y a b :=
      List.map_congr_left fun t _ => T.flow_ind hok t p y a b
    rw [this, sum_flow]
    rfl

/-- **The chart conditions of a pair row of the file** on the statement's box `[0, ū]²`, from the
kernel checks `rowZOK` and `chartsOK` (on the file's box `[0, H/E]²`, `ū ≤ H/E`). -/
theorem pairCharts {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hok : T.flowKeysOK = true) (p : Fin c × Fin c) {q N : ℕ} {Lz : ℤ}
    (hz : rowZOK T.fd (T.rowData ubar p) p.1 p.2 q N) {Bb W1 W2 H1 H2 E : ℤ} {cv : ChartCovers}
    (hc : chartsOK (rowZ T.fd (T.rowData ubar p) p.1 p.2 q Lz) N Bb W1 W2 H1 H2 E cv = true)
    (hu1 : 0 ≤ ubar p.1 ∧ ubar p.1 ≤ (H1 : ℚ) / E) (hu2 : 0 ≤ ubar p.2 ∧ ubar p.2 ≤ (H2 : ℚ) / E) :
    Charts.PairCharts (S.h p.1) (S.h p.2) ((Bb : ℝ) / E) ((W1 : ℝ) / E) ((W2 : ℝ) / E)
      ((Lz : ℝ) / q) (rowP S T.fd T.md p) := by
  have hR := rowP_eq T.fd S T.md p (T.spec S ubar hh hn hok p)
  have H := pairCharts_of (rowEnc_of T.fd (T.rowData ubar p) p.1 p.2 Lz hz) (rowP S T.fd T.md p)
    (fun y a b => by rw [hR]; ring) hc
  have cast : ∀ (x : ℚ) (H : ℤ), (0 ≤ x ∧ x ≤ (H : ℚ) / E) → 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (H : ℝ) / E :=
    fun x H h => ⟨by exact_mod_cast h.1, by
      have h2 : ((x : ℚ) : ℝ) ≤ (((H : ℚ) / E : ℚ) : ℝ) := Rat.cast_le.mpr h.2
      simpa using h2⟩
  rw [hh, hh]
  exact pairCharts_mono (fun y => QPoly.ev (rowA T.fd (T.rowData ubar p) p.1 p.2) y)
    (fun y => QPoly.ev (rowB1 T.fd (T.rowData ubar p) p.1 p.2) y)
    (fun y => QPoly.ev (rowB2 T.fd (T.rowData ubar p) p.1 p.2) y)
    (fun y a b => by rw [hR]; ring) H (cast _ _ hu1).1 (cast _ _ hu2).1
    (cast _ _ hu1).2 (cast _ _ hu2).2

end FileTab

end D4Packing.CasePairs.Ordinary
