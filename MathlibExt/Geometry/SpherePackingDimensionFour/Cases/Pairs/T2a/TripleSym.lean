/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CutCharts

/-!
# Vertex-symmetry reduction for triple-row charts

For a triple type `t = (r, s, u)` with two equal classes (`r = s` or `s = u`) whose same-class
flow polynomial is symmetric in the two endpoint marks, the triple row `rowT S T.fd T.md t` is
invariant under swapping the corresponding two vertices. Consequently, the 63 box-chart
obligations of `Charts.TripleCharts` reduce to:
- 16 canonical charts under `S₃` when `r = s = u`,
- 36 canonical charts under `(0 ↔ 1)` when `r = s`,
- 36 canonical charts under `(1 ↔ 2)` when `s = u`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2a

open Finset D4Packing.Marked D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open scoped Classical

/-! ## Row symmetry under vertex swaps -/

theorem mainT_swap01 {C ι : Type} [Fintype ι] (S : System C ι) (G3 : Fn3 C) {r s u : C}
    (h01 : r = s) (X Y Z A B D : ℝ) :
    mainT S G3 r s u X Z Y B A D = mainT S G3 r s u X Y Z A B D := by
  subst h01
  simp only [mainT, perms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termσ, sd3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem mainT_swap12 {C ι : Type} [Fintype ι] (S : System C ι) (G3 : Fn3 C) {r s u : C}
    (h12 : s = u) (X Y Z A B D : ℝ) :
    mainT S G3 r s u Y X Z A D B = mainT S G3 r s u X Y Z A B D := by
  subst h12
  simp only [mainT, perms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termσ, sd3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem rowT_swap01 {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c) (S : System (Fin c) ι)
    {t : Fin c × Fin c × Fin c} (h01 : t.1 = t.2.1)
    (hfl : (T.flowOf t (t.1, t.1)).2.1 = (T.flowOf t (t.1, t.1)).2.2) (X Y Z A B D : ℝ) :
    rowT S T.fd T.md t X Z Y B A D = rowT S T.fd T.md t X Y Z A B D := by
  rcases t with ⟨r, s, u⟩
  simp only at h01 hfl
  subst h01
  simp only [rowT, mainT_swap01 S (T.fd.G3 S) rfl, MoveData.movT, MoveData.sideTerm, FileTab.md,
    sideT, thirdT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hfl]
  ring

theorem rowT_swap12 {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c) (S : System (Fin c) ι)
    {t : Fin c × Fin c × Fin c} (h12 : t.2.1 = t.2.2)
    (hfl : (T.flowOf t (t.2.1, t.2.1)).2.1 = (T.flowOf t (t.2.1, t.2.1)).2.2) (X Y Z A B D : ℝ) :
    rowT S T.fd T.md t Y X Z A D B = rowT S T.fd T.md t X Y Z A B D := by
  rcases t with ⟨r, s, u⟩
  simp only at h12 hfl
  subst h12
  simp only [rowT, mainT_swap12 S (T.fd.G3 S) rfl, MoveData.movT, MoveData.sideTerm, FileTab.md,
    sideT, thirdT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hfl]
  ring

/-! ## Vertex swaps on charts `(F, J)` -/

/-- Swap vertices `0` and `1` on a face `F`. -/
def swap01F (F : Fin 3 → Option Bool) : Fin 3 → Option Bool := ![F 1, F 0, F 2]

/-- Swap vertices `1` and `2` on a face `F`. -/
def swap12F (F : Fin 3 → Option Bool) : Fin 3 → Option Bool := ![F 0, F 2, F 1]

/-- Action of `(0 ↔ 1)` on side indices `01, 02, 12`. -/
def swap01E : Fin 3 → Fin 3 := ![0, 2, 1]

/-- Action of `(1 ↔ 2)` on side indices `01, 02, 12`. -/
def swap12E : Fin 3 → Fin 3 := ![1, 0, 2]

/-- Swap vertices `0` and `1` on a tight-side set `J`. -/
def swap01J (J : Finset (Fin 3)) : Finset (Fin 3) := J.image swap01E

/-- Swap vertices `1` and `2` on a tight-side set `J`. -/
def swap12J (J : Finset (Fin 3)) : Finset (Fin 3) := J.image swap12E

/-- Single-chart bound predicate for a triple row. -/
def ChartOK (hA b : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) : Prop :=
  ∀ p ∈ chart hA b w F J, 0 ≤ gram p.1 → R (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) ≤ L

theorem chartOK_of_cube (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (F : Fin 3 → Option Bool) (J : Finset (Fin 3))
    (hJ : J.card = nfree F)
    (H : ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ gram (fun e => (chartX hA b w F J e).ev z) →
        R ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
          ((chartX hA b w F J 2).ev z) ((chartU hA F 0).ev z) ((chartU hA F 1).ev z)
          ((chartU hA F 2).ev z) ≤ L) :
    ChartOK ![(hA 0 : ℝ), hA 1, hA 2] ![(b 0 : ℝ), b 1, b 2]
      (triW (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1) (w 2 2)) L R F J := by
  intro p hp hg
  obtain ⟨⟨hu, hx⟩, hF0, hF1, hJp⟩ := hp
  set hR : Fin 3 → ℝ := fun a => (hA a : ℝ)
  set bR : Fin 3 → ℝ := fun e => (b e : ℝ)
  set wR : Fin 3 → Fin 3 → ℝ := fun e a => (w e a : ℝ)
  have ehR : (![(hA 0 : ℝ), hA 1, hA 2] : Fin 3 → ℝ) = hR := by
    funext a; fin_cases a <;> rfl
  have ebR : (![(b 0 : ℝ), b 1, b 2] : Fin 3 → ℝ) = bR := by
    funext a; fin_cases a <;> rfl
  rw [ehR] at hu hF1
  rw [ebR] at hx hJp
  set capR : Fin 3 → ℝ := fun e => bR e + wR e (ends e).1 * p.2 (ends e).1
    + wR e (ends e).2 * p.2 (ends e).2
  have hcap : ∀ e, cap bR (triW (wR 0 0) (wR 0 1) (wR 1 0) (wR 1 2) (wR 2 1) (wR 2 2)) p.2 e =
      capR e := fun e => cap_triW bR wR p.2 e
  have hx' : ∀ e, -1 ≤ p.1 e ∧ p.1 e ≤ capR e := fun e => by rw [← hcap]; exact hx e
  set z := zOf hR capR F J p.1 p.2
  have hzU : ∀ a, (chartU hA F a).ev z = p.2 a := by
    intro a
    rw [ev_chartU]
    rcases hFa : F a with _ | _ | _
    · simp only
      have hl := fidx_lt_three F a hFa
      have hzv : QE.zv z (fidx F a) = z ⟨fidx F a, hl⟩ := by
        have := zv_eq z ⟨fidx F a, hl⟩; simpa using this
      rw [hzv, show z ⟨fidx F a, hl⟩ = p.2 a / hR a from
        zOf_free hR capR F J p.1 p.2 hFa _ rfl]
      obtain ⟨h0, h1⟩ := hu a
      by_cases hz : hR a = 0
      · simp only [hR] at hz h1 ⊢; rw [hz] at h1 ⊢; simp; linarith
      · simp only [hR] at hz ⊢; field_simp
    · simp only; exact (hF0 a hFa).symm
    · simp only; exact (hF1 a hFa).symm
  have hzX : ∀ e, (chartX hA b w F J e).ev z = p.1 e := by
    intro e
    have hc : (capQ hA b w F e).ev z = capR e := by rw [ev_capQ, hzU, hzU]
    rw [ev_chartX, hc]
    split_ifs with he
    · rw [hJp e he, hcap]
    · have hl := sidx_lt F J hJ e he
      have hzv : QE.zv z (sidx F J e) = z ⟨sidx F J e, hl⟩ := by
        have := zv_eq z ⟨sidx F J e, hl⟩; simpa using this
      rw [hzv, show z ⟨sidx F J e, hl⟩ = (p.1 e + 1) / (capR e + 1) from
        zOf_side hR capR F J p.1 p.2 he _ rfl]
      obtain ⟨h0, h1⟩ := hx' e
      by_cases hz : capR e + 1 = 0
      · rw [hz, div_zero, zero_mul]; linarith
      · field_simp; ring
  have hz : ∀ i, z i ∈ Set.Icc 0 1 := zOf_mem hR capR F J p.1 p.2 hu hx'
  have key := H z hz (by
    have : (fun e => (chartX hA b w F J e).ev z) = p.1 := funext hzX
    rw [this]; exact hg)
  rwa [hzX, hzX, hzX, hzU, hzU, hzU] at key

theorem chartOK_swap01 {h0 h2 b01 b02 w01 w02 w20 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hR : ∀ X Y Z A B D, R X Z Y B A D = R X Y Z A B D)
    {F : Fin 3 → Option Bool} {J : Finset (Fin 3)}
    (hOK : ChartOK ![h0, h0, h2] ![b01, b02, b02] (triW w01 w01 w02 w20 w02 w20) L R
      (swap01F F) (swap01J J)) :
    ChartOK ![h0, h0, h2] ![b01, b02, b02] (triW w01 w01 w02 w20 w02 w20) L R F J := by
  intro p hp hg
  obtain ⟨⟨hu, hx⟩, hF0, hF1, hJp⟩ := hp
  let x' : Fin 3 → ℝ := ![p.1 0, p.1 2, p.1 1]
  let u' : Fin 3 → ℝ := ![p.2 1, p.2 0, p.2 2]
  have hcap : ∀ e : Fin 3,
      cap ![b01, b02, b02] (triW w01 w01 w02 w20 w02 w20) u' e =
        cap ![b01, b02, b02] (triW w01 w01 w02 w20 w02 w20) p.2 (swap01E e) := by
    intro e
    fin_cases e <;> simp [cap, triW, swap01E, u', Fin.sum_univ_three]
    ring
  have hx' : ∀ e : Fin 3, x' e = p.1 (swap01E e) := by
    intro e; fin_cases e <;> rfl
  have hp' : (x', u') ∈ chart ![h0, h0, h2] ![b01, b02, b02] (triW w01 w01 w02 w20 w02 w20)
      (swap01F F) (swap01J J) := by
    refine ⟨⟨fun a => ?_, fun e => ?_⟩, fun a ha => ?_, fun a ha => ?_, fun e he => ?_⟩
    · fin_cases a
      · simpa [u'] using hu 1
      · simpa [u'] using hu 0
      · simpa [u'] using hu 2
    · dsimp only; rw [hx' e, hcap e]; exact hx (swap01E e)
    · fin_cases a
      · exact hF0 1 ha
      · exact hF0 0 ha
      · exact hF0 2 ha
    · fin_cases a
      · exact hF1 1 ha
      · exact hF1 0 ha
      · exact hF1 2 ha
    · dsimp only; rw [hx' e, hcap e]
      have hmem : swap01E e ∈ J := by
        simp only [swap01J, Finset.mem_image] at he
        obtain ⟨e', he', rfl⟩ := he
        have hinv : swap01E (swap01E e') = e' := by fin_cases e' <;> rfl
        rwa [hinv]
      exact hJp (swap01E e) hmem
  have hg' : 0 ≤ gram x' := by
    simp only [gram, x', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg ⊢
    linarith
  have key := hOK (x', u') hp' hg'
  simp only [x', u', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at key
  rwa [hR] at key

theorem chartOK_swap12 {h0 h1 b01 b12 w01 w10 w12 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hR : ∀ X Y Z A B D, R Y X Z A D B = R X Y Z A B D)
    {F : Fin 3 → Option Bool} {J : Finset (Fin 3)}
    (hOK : ChartOK ![h0, h1, h1] ![b01, b01, b12] (triW w01 w10 w01 w10 w12 w12) L R
      (swap12F F) (swap12J J)) :
    ChartOK ![h0, h1, h1] ![b01, b01, b12] (triW w01 w10 w01 w10 w12 w12) L R F J := by
  intro p hp hg
  obtain ⟨⟨hu, hx⟩, hF0, hF1, hJp⟩ := hp
  let x' : Fin 3 → ℝ := ![p.1 1, p.1 0, p.1 2]
  let u' : Fin 3 → ℝ := ![p.2 0, p.2 2, p.2 1]
  have hcap : ∀ e : Fin 3,
      cap ![b01, b01, b12] (triW w01 w10 w01 w10 w12 w12) u' e =
        cap ![b01, b01, b12] (triW w01 w10 w01 w10 w12 w12) p.2 (swap12E e) := by
    intro e
    fin_cases e <;> simp [cap, triW, swap12E, u', Fin.sum_univ_three]
    ring
  have hx' : ∀ e : Fin 3, x' e = p.1 (swap12E e) := by
    intro e; fin_cases e <;> rfl
  have hp' : (x', u') ∈ chart ![h0, h1, h1] ![b01, b01, b12] (triW w01 w10 w01 w10 w12 w12)
      (swap12F F) (swap12J J) := by
    refine ⟨⟨fun a => ?_, fun e => ?_⟩, fun a ha => ?_, fun a ha => ?_, fun e he => ?_⟩
    · fin_cases a
      · simpa [u'] using hu 0
      · simpa [u'] using hu 2
      · simpa [u'] using hu 1
    · dsimp only; rw [hx' e, hcap e]; exact hx (swap12E e)
    · fin_cases a
      · exact hF0 0 ha
      · exact hF0 2 ha
      · exact hF0 1 ha
    · fin_cases a
      · exact hF1 0 ha
      · exact hF1 2 ha
      · exact hF1 1 ha
    · dsimp only; rw [hx' e, hcap e]
      have hmem : swap12E e ∈ J := by
        simp only [swap12J, Finset.mem_image] at he
        obtain ⟨e', he', rfl⟩ := he
        have hinv : swap12E (swap12E e') = e' := by fin_cases e' <;> rfl
        rwa [hinv]
      exact hJp (swap12E e) hmem
  have hg' : 0 ≤ gram x' := by
    simp only [gram, x', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg ⊢
    linarith
  have key := hOK (x', u') hp' hg'
  simp only [x', u', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at key
  rwa [hR] at key

/-- Helper to pass from `ChartOK` on every valid `(F, J)` to `TripleCharts`. -/
theorem tripleCharts_of_chartOK {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = nfree F →
      ChartOK ![h0, h1, h2] ![b01, b02, b12] (triW w01 w10 w02 w20 w12 w21) L R F J) :
    TripleCharts h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R :=
  fun F J hJ p hp hg => H F J hJ p hp hg

/-- Convert a `TripleCharts` proof of a file's triple row to `TripleBound`. -/
theorem tripleBound_rowT {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c) (S : System (Fin c) ι)
    (t : Fin c × Fin c × Fin c) {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    (hC : TripleCharts h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L (rowT S T.fd T.md t)) :
    TripleBound h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L (rowT S T.fd T.md t) := by
  obtain ⟨A, B0, B1, B2, hR⟩ := rowT_affT T S t
  exact tripleBound_of_charts A B0 B1 B2 hR hC

/-! ## Finite enumeration helpers for `Finset (Fin 3)` -/

theorem finset_fin3_card_0 : ∀ J : Finset (Fin 3), J.card = 0 → J = ∅ := by decide

theorem finset_fin3_card_1 : ∀ J : Finset (Fin 3), J.card = 1 →
    J = {0} ∨ J = {1} ∨ J = {2} := by decide

theorem finset_fin3_card_2 : ∀ J : Finset (Fin 3), J.card = 2 →
    J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} := by decide

theorem finset_fin3_card_3 : ∀ J : Finset (Fin 3), J.card = 3 → J = {0, 1, 2} := by decide

end D4Packing.CasePairs.T2a
