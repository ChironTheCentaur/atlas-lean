/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExBridge
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFExPieces
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExBridge

/-!
# Triple charts under cosine ceilings

Some certificate files (the ladder files with `upper_cos`) bound a triple row only where every
cosine is also at most a ceiling `κ_rs`. On the larger domain of `TripleCharts` the row can exceed
its bound, so the charts must use the ceilings.

* `TripleChartsK`: `TripleCharts` with the hypotheses `X ≤ κ₀₁`, `Y ≤ κ₀₂`, `Z ≤ κ₁₂`;
  `tripleBoundK_rowT`: the row's bound on its domain under the ceilings.
* `ceilR κ L R`: the row `R` where the cosines are under their ceilings, and `L` elsewhere. The
  chart condition `ChartOK` of `ceilR κ L R` is the one of `R` with the ceilings as hypotheses, so
  the vertex swaps of `TripleSym` apply as they are (`ceilR_swap01`, `ceilR_swap12`).
* `CTree`, `checkC`: a subdivision tree with several constraint nets. The top nodes halve the net
  of the row and all constraint nets; a leaf hands its box to `FastCut.checkCut` with one of the
  constraints in the place of the Gram determinant. `checkC_sound`: where all constraints are
  `≥ 0`, so is the row.
* `chartOK_ceil_of_FEx`, `chartOK_ceil_of_FEx_pieces`: `ChartOK` of `ceilR` from kernel-checked
  data, as `chartOK_of_FEx` and `chartOK_of_FEx_pieces` of `FExBridge`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2a.CeilChart

open Finset MvPolynomial PackedBernstein PackedBernstein.Hom
open D4Packing.Marked D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastHom D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FastCut
open D4Packing.CasePairs.T2a.FExBridge
open scoped Classical

/-! ## The statements -/

/-- The chart conditions of a triple row with a ceiling on each cosine. -/
def TripleChartsK (h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ F J, J.card = nfree F →
    ∀ p ∈ chart ![h0, h1, h2] ![b01, b02, b12] (triW w01 w10 w02 w20 w12 w21) F J,
      p.1 0 ≤ κ01 → p.1 1 ≤ κ02 → p.1 2 ≤ κ12 →
        0 ≤ gram p.1 → R (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) ≤ L

/-- Without ceilings the condition is stronger. -/
theorem TripleChartsK.of_tripleCharts
    {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : TripleCharts h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R) :
    TripleChartsK h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L R :=
  fun F J hJ p hp _ _ _ hg => H F J hJ p hp hg

/-- **A triple row affine in its marks is at most `L`** at every point of its domain whose cosines
are under the ceilings, once `TripleChartsK` holds. -/
theorem tripleBoundK_of_charts {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (A B0 B1 B2 : ℝ → ℝ → ℝ → ℝ)
    (hR : ∀ X Y Z a b d, R X Y Z a b d = A X Y Z + B0 X Y Z * a + B1 X Y Z * b + B2 X Y Z * d)
    (hC : TripleChartsK h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L R)
    {X Y Z a b d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ h0) (hb0 : 0 ≤ b) (hb1 : b ≤ h1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ h2)
    (hX0 : -1 ≤ X) (hX1 : X ≤ b01 + w01 * a + w10 * b) (hXκ : X ≤ κ01)
    (hY0 : -1 ≤ Y) (hY1 : Y ≤ b02 + w02 * a + w20 * d) (hYκ : Y ≤ κ02)
    (hZ0 : -1 ≤ Z) (hZ1 : Z ≤ b12 + w12 * b + w21 * d) (hZκ : Z ≤ κ12)
    (hg : 0 ≤ gram ![X, Y, Z]) : R X Y Z a b d ≤ L := by
  have key := le_of_charts (σ := Fin 3) ![h0, h1, h2] ![b01, b02, b12]
    (triW w01 w10 w02 w20 w12 w21)
    (fun x u => R (x 0) (x 1) (x 2) (u 0) (u 1) (u 2)) (fun x => A (x 0) (x 1) (x 2))
    (fun x => ![B0 (x 0) (x 1) (x 2), B1 (x 0) (x 1) (x 2), B2 (x 0) (x 1) (x 2)])
    (fun x u => by simp [hR, Fin.sum_univ_three, add_assoc]) L
    (fun x => (x 0 ≤ κ01 ∧ x 1 ≤ κ02 ∧ x 2 ≤ κ12) ∧ 0 ≤ gram x)
    (fun F J hJ p hp hgp => hC F J hJ p hp hgp.1.1 hgp.1.2.1 hgp.1.2.2 hgp.2)
    ![X, Y, Z] ⟨by simp [*], hg⟩ ![a, b, d]
    ⟨fun i => by fin_cases i <;> simp [*], fun e => by
      fin_cases e <;> simp [cap, triW, Fin.sum_univ_three, *] <;> linarith⟩
  simpa using key

/-- `tripleBoundK_of_charts` for a triple row of a file. -/
theorem tripleBoundK_rowT {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c) (S : System (Fin c) ι)
    (t : Fin c × Fin c × Fin c)
    {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ}
    (hC : TripleChartsK h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L
      (rowT S T.fd T.md t))
    {X Y Z a b d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ h0) (hb0 : 0 ≤ b) (hb1 : b ≤ h1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ h2)
    (hX0 : -1 ≤ X) (hX1 : X ≤ b01 + w01 * a + w10 * b) (hXκ : X ≤ κ01)
    (hY0 : -1 ≤ Y) (hY1 : Y ≤ b02 + w02 * a + w20 * d) (hYκ : Y ≤ κ02)
    (hZ0 : -1 ≤ Z) (hZ1 : Z ≤ b12 + w12 * b + w21 * d) (hZκ : Z ≤ κ12)
    (hg : 0 ≤ gram ![X, Y, Z]) : rowT S T.fd T.md t X Y Z a b d ≤ L := by
  obtain ⟨A, B0, B1, B2, hR⟩ := rowT_affT T S t
  exact tripleBoundK_of_charts A B0 B1 B2 hR hC ha0 ha1 hb0 hb1 hd0 hd1 hX0 hX1 hXκ hY0 hY1 hYκ
    hZ0 hZ1 hZκ hg

/-! ## The row with the ceilings folded in -/

/-- The row `R` where every cosine is under its ceiling, and the bound `L` elsewhere. -/
noncomputable def ceilR (κ01 κ02 κ12 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun X Y Z a b d => if X ≤ κ01 ∧ Y ≤ κ02 ∧ Z ≤ κ12 then R X Y Z a b d else L

theorem ceilR_swap01 {κ01 κ κ' L : ℝ} (hκ : κ = κ') {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hR : ∀ X Y Z A B D, R X Z Y B A D = R X Y Z A B D) (X Y Z A B D : ℝ) :
    ceilR κ01 κ κ' L R X Z Y B A D = ceilR κ01 κ κ' L R X Y Z A B D := by
  subst hκ
  simp only [ceilR, hR, and_comm (a := Z ≤ κ)]

theorem ceilR_swap12 {κ κ' κ12 L : ℝ} (hκ : κ = κ') {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hR : ∀ X Y Z A B D, R Y X Z A D B = R X Y Z A B D) (X Y Z A B D : ℝ) :
    ceilR κ κ' κ12 L R Y X Z A D B = ceilR κ κ' κ12 L R X Y Z A B D := by
  subst hκ
  simp only [ceilR, hR, and_left_comm (a := Y ≤ κ)]

/-- `ChartOK` of the folded row on every chart gives `TripleChartsK`. -/
theorem tripleChartsK_of_chartOK
    {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = nfree F →
      ChartOK ![h0, h1, h2] ![b01, b02, b12] (triW w01 w10 w02 w20 w12 w21) L
        (ceilR κ01 κ02 κ12 L R) F J) :
    TripleChartsK h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L R := by
  intro F J hJ p hp h0 h1 h2 hg
  have := H F J hJ p hp hg
  rwa [ceilR, ite_eq_left ⟨h0, h1, h2⟩] at this

/-! ## Trees with several constraint nets -/

/-- A subdivision tree whose leaves are trees for one constraint. -/
inductive CTree where
  /-- check the box with the constraint net `e` (a `FastCut` stub) -/
  | leaf (e : ℕ) (t : Tree)
  /-- split at the midpoint of axis `a` -/
  | node (a : ℕ) (l r : CTree)

/-- Run the tree on the net `x` of the row (lower bounds) and the constraint nets `ys` (upper
bounds); the holes of the leaves are the entries of `HS`. -/
def checkC (c : Cfg) (HS : List (Tree × ℕ × ℕ)) : CTree → ℕ → List ℕ → Bool
  | .leaf e t, x, ys =>
    match ys[e]? with
    | some y => checkCut c HS t x y
    | none => false
  | .node a l r, x, ys =>
    checkC c HS l (halve c a 0 false x) (ys.map (halve c a 0 true)) &&
      checkC c HS r (halve c a 1 false x) (ys.map (halve c a 1 true))

/-- The net `y` is good and lies above the coefficients `cg`. -/
def UpNet (c : Cfg) (y : ℕ) (cg : (Fin 3 → ℕ) → ℝ) : Prop :=
  c.Ok y ∧ ∀ k, c.Valid k → cg k ≤ (c.decode y k : ℝ)

/-- **Soundness of `checkC`**: where every constraint is `≥ 0`, so is the row. -/
theorem checkC_sound {c : Cfg} (hc : c.Good) {HS : List (Tree × ℕ × ℕ)}
    (hS : ∀ p ∈ HS, check c p.1 p.2.1 p.2.2 = true) :
    ∀ (t : CTree) (x : ℕ) (ys : List ℕ) (cp : (Fin 3 → ℕ) → ℝ)
      (cgs : List ((Fin 3 → ℕ) → ℝ)), c.Ok x →
      (∀ k, c.Valid k → (c.decode x k : ℝ) ≤ cp k) → List.Forall₂ (UpNet c) ys cgs →
      checkC c HS t x ys = true →
      ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
        (∀ cg ∈ cgs, 0 ≤ eval z (bernsteinExpansion c.deg cg)) →
          0 ≤ eval z (bernsteinExpansion c.deg cp)
  | .leaf e t, x, ys, cp, cgs, hx, hp, hys, h, z, hz, hz0 => by
    simp only [checkC] at h
    cases he : ys[e]? with
    | none => simp [he] at h
    | some y =>
      simp only [he] at h
      obtain ⟨hlt, hy⟩ := List.getElem?_eq_some_iff.1 he
      have hlt' : e < cgs.length := hys.length_eq ▸ hlt
      have hup : UpNet c y cgs[e] := hy ▸ hys.get hlt hlt'
      exact check_sound_of_good hc _ hx hup.1 cp cgs[e] hp hup.2 (check_fill hS t x y h) z hz
        (hz0 _ (List.getElem_mem hlt'))
  | .node a l r, x, ys, cp, cgs, hx, hp, hys, h, z, hz, hz0 => by
    have hSp := hc.spec
    simp only [checkC, Bool.and_eq_true] at h
    rcases le_total (z (ax a)) (1 / 2) with hle | hge
    · set z' := Function.update z (ax a) (2 * z (ax a))
      have hz' : ∀ i, z' i ∈ Set.Icc 0 1 := fun i => by
        by_cases hi : i = ax a
        · subst hi; simp only [z', Function.update_self]
          exact ⟨by linarith [(hz (ax a)).1], by linarith⟩
        · simpa [z', Function.update_of_ne hi] using hz i
      have hback : Function.update z' (ax a) (1 / 2 * z' (ax a)) = z := by
        ext i; by_cases hi : i = ax a
        · subst hi; simp [z']
        · simp [z', Function.update_of_ne hi]
      have hys' : List.Forall₂ (UpNet c) (ys.map (halve c a 0 true))
          (cgs.map (bernsteinSubdivideLeft (ax a) (1 / 2))) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact hys.imp fun y cg hg => ⟨hSp.halve_ok y a 0 true hg.1, upper_left hSp hg.1 a hg.2⟩
      have ih := checkC_sound hc hS l _ _ (bernsteinSubdivideLeft (ax a) (1 / 2) cp) _
        (hSp.halve_ok x a 0 false hx) (lower_left hSp hx a hp) hys' h.1 z' hz' (by
          intro cg hcg
          obtain ⟨cg0, h0, rfl⟩ := List.mem_map.1 hcg
          rw [eval_bernsteinExpansion_subdivideLeft, hback]
          exact hz0 cg0 h0)
      rwa [eval_bernsteinExpansion_subdivideLeft, hback] at ih
    · set z' := Function.update z (ax a) (2 * z (ax a) - 1)
      have hz' : ∀ i, z' i ∈ Set.Icc 0 1 := fun i => by
        by_cases hi : i = ax a
        · subst hi; simp only [z', Function.update_self]
          exact ⟨by linarith, by linarith [(hz (ax a)).2]⟩
        · simpa [z', Function.update_of_ne hi] using hz i
      have hback : Function.update z' (ax a) (1 / 2 + (1 - 1 / 2) * z' (ax a)) = z := by
        ext i; by_cases hi : i = ax a
        · subst hi; simp [z']; ring
        · simp [z', Function.update_of_ne hi]
      have hys' : List.Forall₂ (UpNet c) (ys.map (halve c a 1 true))
          (cgs.map (bernsteinSubdivideRight c.deg (ax a) (1 / 2))) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact hys.imp fun y cg hg => ⟨hSp.halve_ok y a 1 true hg.1, upper_right hSp hg.1 a hg.2⟩
      have ih := checkC_sound hc hS r _ _ (bernsteinSubdivideRight c.deg (ax a) (1 / 2) cp) _
        (hSp.halve_ok x a 1 false hx) (lower_right hSp hx a hp) hys' h.2 z' hz' (by
          intro cg hcg
          obtain ⟨cg0, h0, rfl⟩ := List.mem_map.1 hcg
          rw [eval_bernsteinExpansion_subdivideRight, hback]
          exact hz0 cg0 h0)
      rwa [eval_bernsteinExpansion_subdivideRight, hback] at ih

/-! ## The constraints of a chart -/

/-- A constraint net with its data: which constraint (`none` the Gram determinant, `some e` the
ceiling of the side `e`), the denominator, the terms, the net, its shift and field width. -/
structure Con where
  /-- the constraint: the Gram determinant, or the ceiling of a side -/
  kind : Option (Fin 3)
  /-- the denominator of the terms -/
  E : ℕ
  /-- the terms -/
  G : List Term
  /-- the packed net -/
  y : ℕ
  /-- the shift of the net -/
  kg : ℕ
  /-- the width of the fields of the root tensor -/
  FG : ℕ

/-- The constraint as an expression on the chart. -/
def conQE (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (κ : Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (J : Finset (Fin 3)) : Option (Fin 3) → QE
  | none => gramQE hA b w F J
  | some e => .add (.q (κ e)) (.mul (.q (-1)) (chartX hA b w F J e))

/-- The check of a constraint: the terms are the expression times `E`, and the net lies above
their root tensor. -/
def Con.ok (cfg : Cfg) (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (κ : Fin 3 → ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (q : Con) : Bool :=
  decide (0 < q.E) &&
    p3Zero (p3add (p3OfTerms q.G) (p3smul (-(q.E : ℚ)) (p3OfQE (conQE hA b w κ F J q.kind)))) &&
    Terms.fits cfg q.G && okBFast cfg q.y && bindUpFast cfg q.y q.kg q.FG (Terms.conv cfg q.G)

/-- The control coefficients that the net of a constraint bounds. -/
noncomputable def Con.net (cfg : Cfg) (q : Con) : (Fin 3 → ℕ) → ℝ :=
  fun k => (Terms.rt (Terms.conv cfg q.G) k : ℝ) / 2 ^ q.kg

theorem Con.upNet {cfg : Cfg} (hc : cfg.Good) {hA b : Fin 3 → ℚ} {w : Fin 3 → Fin 3 → ℚ}
    {κ : Fin 3 → ℚ} {F : Fin 3 → Option Bool} {J : Finset (Fin 3)} {q : Con}
    (h : q.ok cfg hA b w κ F J = true) : UpNet cfg q.y (q.net cfg) := by
  simp only [Con.ok, Bool.and_eq_true] at h
  exact ⟨Cfg.okB_spec (okB_of_Fast h.1.2), bindUp_spec hc (bindUp_of_Fast h.2)⟩

theorem Con.nonneg {cfg : Cfg} (hc : cfg.Good) {hA b : Fin 3 → ℚ} {w : Fin 3 → Fin 3 → ℚ}
    {κ : Fin 3 → ℚ} {F : Fin 3 → Option Bool} {J : Finset (Fin 3)} {q : Con}
    (h : q.ok cfg hA b w κ F J = true) (z : Fin 3 → ℝ)
    (hg : 0 ≤ Charts.gram (fun e => (chartX hA b w F J e).ev z))
    (hκ : ∀ e, (chartX hA b w F J e).ev z ≤ κ e) :
    0 ≤ eval z (bernsteinExpansion cfg.deg (q.net cfg)) := by
  simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hE, h0⟩, hfit⟩, -⟩, -⟩ := h
  have hz := p3ev_zero z _ h0
  rw [p3ev_add, p3ev_ofTerms, p3ev_smul, p3ev_ofQE] at hz
  have hq : 0 ≤ (conQE hA b w κ F J q.kind).ev z := by
    rcases hk : q.kind with _ | e
    · have hge : (gramQE hA b w F J).ev z =
          Charts.gram (fun e => (chartX hA b w F J e).ev z) := by
        simp [gramQE, Charts.gram, TripleEx.QE.ev]; ring
      simpa only [conQE, hge] using hg
    · have := hκ e
      simp only [conQE, TripleEx.QE.ev]
      push_cast; linarith
  have hE' : (0 : ℝ) < q.E := by exact_mod_cast hE
  have hT : 0 ≤ Terms.ev q.G z := by
    have := mul_nonneg hE'.le hq
    push_cast at hz; linarith
  have hF : 0 < ∏ i, ((cfg.deg i).factorial : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have hdiv : eval z (bernsteinExpansion cfg.deg (q.net cfg)) =
      (∏ i, ((cfg.deg i).factorial : ℝ)) * Terms.ev q.G z / 2 ^ q.kg := by
    rw [← Terms.eval_bernsteinExpansion_rt hc hfit z, eval_bernsteinExpansion_eq,
      eval_bernsteinExpansion_eq, sum_div]
    exact sum_congr rfl fun k _ => by simp only [Con.net]; ring
  rw [hdiv]
  exact div_nonneg (mul_nonneg hF.le hT) (by positivity)

/-- The row's net is `≥ 0` wherever the Gram determinant is and the cosines are under the
ceilings. -/
theorem net_nonneg {cfg : Cfg} (hc : cfg.Good) {hA b : Fin 3 → ℚ} {w : Fin 3 → Fin 3 → ℚ}
    {κ : Fin 3 → ℚ} {F : Fin 3 → Option Bool} {J : Finset (Fin 3)} (cons : List Con)
    (hcons : ∀ q ∈ cons, q.ok cfg hA b w κ F J = true) {HS : List (Tree × ℕ × ℕ)}
    (hS : ∀ p ∈ HS, check cfg p.1 p.2.1 p.2.2 = true) {x : ℕ} (hx : okBFast cfg x = true)
    (t : CTree) (hchk : checkC cfg HS t x (cons.map Con.y) = true)
    (cp : (Fin 3 → ℕ) → ℝ) (hp : ∀ k, cfg.Valid k → (cfg.decode x k : ℝ) ≤ cp k)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (hg : 0 ≤ Charts.gram (fun e => (chartX hA b w F J e).ev z))
    (hκ : ∀ e, (chartX hA b w F J e).ev z ≤ κ e) :
    0 ≤ eval z (bernsteinExpansion cfg.deg cp) := by
  refine checkC_sound hc hS t x _ cp (cons.map (Con.net cfg)) (Cfg.okB_spec (okB_of_Fast hx)) hp
    ?_ hchk z hz ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun q hq => Con.upNet hc (hcons q hq)
  · intro cg hcg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hcg
    exact Con.nonneg hc (hcons q hq) z hg hκ

/-! ## `ChartOK` of the folded row -/

section Chart

variable {c : ℕ} {ι : Type} [Fintype ι]
  (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ kapQ : Fin c → Fin c → ℚ)
  (S : System (Fin c) ι) (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
  (hmatch : FT.matches T ubar bQ wQ = true)
  (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
  (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (hJ : J.card = Charts.nfree F)

/-- The marks' bounds of a triple. -/
def tH : Fin 3 → ℚ := fun k => ubar ((![t.1, t.2.1, t.2.2] : Fin 3 → Fin c) k)

/-- A table on the sides of a triple. -/
def tB : Fin 3 → ℚ := fun k =>
  bQ ((![t.1, t.2.1, t.2.2] : Fin 3 → Fin c) (ends k).1)
    ((![t.1, t.2.1, t.2.2] : Fin 3 → Fin c) (ends k).2)

/-- The slopes of a triple. -/
def tW : Fin 3 → Fin 3 → ℚ :=
  wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
    (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)

/-- The statement of a chart of a triple row under the ceilings `kapQ`. -/
def ChartK : Prop :=
  ChartOK ![(ubar t.1 : ℝ), (ubar t.2.1 : ℝ), (ubar t.2.2 : ℝ)]
    ![(bQ t.1 t.2.1 : ℝ), (bQ t.1 t.2.2 : ℝ), (bQ t.2.1 t.2.2 : ℝ)]
    (triW (wQ t.1 t.2.1 : ℝ) (wQ t.2.1 t.1 : ℝ) (wQ t.1 t.2.2 : ℝ) (wQ t.2.2 t.1 : ℝ)
      (wQ t.2.1 t.2.2 : ℝ) (wQ t.2.2 t.2.1 : ℝ))
    (L : ℝ) (ceilR (kapQ t.1 t.2.1) (kapQ t.1 t.2.2) (kapQ t.2.1 t.2.2) L (rowT S T.fd T.md t)) F J

include hJ in
/-- `ChartK` from the row's bound at the points of the unit cube under the ceilings. -/
theorem chartK_of_cube
    (H : ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartX (tH ubar t) (tB bQ t) (tW wQ t) F J e).ev z) →
      (∀ e, (chartX (tH ubar t) (tB bQ t) (tW wQ t) F J e).ev z ≤ tB kapQ t e) →
      rowT S T.fd T.md t ((chartX (tH ubar t) (tB bQ t) (tW wQ t) F J 0).ev z)
        ((chartX (tH ubar t) (tB bQ t) (tW wQ t) F J 1).ev z)
        ((chartX (tH ubar t) (tB bQ t) (tW wQ t) F J 2).ev z)
        ((chartU (tH ubar t) F 0).ev z) ((chartU (tH ubar t) F 1).ev z)
        ((chartU (tH ubar t) F 2).ev z) ≤ L) :
    ChartK T ubar bQ wQ kapQ S t L F J := by
  have key := chartOK_of_cube (tH ubar t) (tB bQ t) (tW wQ t) (L : ℝ)
    (ceilR (kapQ t.1 t.2.1) (kapQ t.1 t.2.2) (kapQ t.2.1 t.2.2) L (rowT S T.fd T.md t)) F J hJ
    fun z hz hg => by
      unfold ceilR
      split_ifs with hκ
      · refine H z hz hg fun e => ?_
        fin_cases e
        · exact hκ.1
        · exact hκ.2.1
        · exact hκ.2.2
      · exact le_rfl
  simpa only [ChartK, tH, tB, tW, ends, wrow, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using key

include hh hn hmatch ht hJ in
/-- **Chart closure under the ceilings**, the row bound as one net: `chartOK_of_FEx` with a
`CTree` and any constraints. -/
theorem chartOK_ceil_of_FEx
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ} (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (hFExOK : chartFExOK P FT t L F J = true)
    {cfg : Cfg} (hc : cfg.Good) {ks : List ℕ} {Fb kp x : ℕ}
    (hb : bindFEx cfg P i2 (chartFEx P FT t L F J) ks Fb kp x = true)
    (hx : okBFast cfg x = true) (cons : List Con)
    (hcons : ∀ q ∈ cons,
      q.ok cfg (tH ubar t) (tB bQ t) (tW wQ t) (tB kapQ t) F J = true)
    {HS : List (Tree × ℕ × ℕ)} (hS : ∀ p ∈ HS, check cfg p.1 p.2.1 p.2.2 = true)
    (tr : CTree) (hchk : checkC cfg HS tr x (cons.map Con.y) = true) :
    ChartK T ubar bQ wQ kapQ S t L F J := by
  refine chartK_of_cube T ubar bQ wQ kapQ S t L F J hJ fun z hz hg hκ => ?_
  have hH := bindH_of_FEx hb
  have hnet := net_nonneg hc cons hcons hS hx tr hchk
    (rH cfg P ((chartFEx P FT t L F J).toEx P i2) ks kp)
    (bindH_spec ⟨hc.1, hc.2.1, hc.2.2.1⟩ hH) z hz hg hκ
  rw [eval_bernsteinExpansion_rH hP (bindH_parts hH).2.1] at hnet
  have hF : 0 < (∏ i, ((cfg.deg i).factorial : ℝ)) / 2 ^ kp :=
    div_pos (prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _) (by positivity)
  have hpos := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hnet hF)
    (by exact_mod_cast kf_pos hP ks : (0 : ℝ) < (kf P ks : ℝ))
  rw [ev_chartFEx P i2 hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F J hFExOK z] at hpos
  exact sub_nonneg.1 hpos

include hh hn hmatch ht hJ in
/-- **Chart closure under the ceilings**, the row bound in pieces: `chartOK_of_FEx_pieces` with a
`CTree` and any constraints. -/
theorem chartOK_ceil_of_FEx_pieces
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ} (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (hFExOK : chartFExOK P FT t L F J = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = chartFExPieces P FT t L F J)
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (helev : elevSumOK cfg extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast cfg x = true) (cons : List Con)
    (hcons : ∀ q ∈ cons,
      q.ok cfg (tH ubar t) (tB bQ t) (tW wQ t) (tB kapQ t) F J = true)
    {HS : List (Tree × ℕ × ℕ)} (hS : ∀ p ∈ HS, check cfg p.1 p.2.1 p.2.2 = true)
    (tr : CTree) (hchk : checkC cfg HS tr x (cons.map Con.y) = true) :
    ChartK T ubar bQ wQ kapQ S t L F J := by
  refine chartK_of_cube T ubar bQ wQ kapQ S t L F J hJ fun z hz hg hκ => ?_
  have htree := net_nonneg hc cons hcons hS hx tr hchk (fun k => (cfg.decode x k : ℝ))
    (fun _ _ => le_rfl) z hz hg hκ
  have hqok : ∀ q ∈ ps.map fun r => (r.2.1, r.2.2.2.2), q.1.Ok q.2 := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact Cfg.okB_spec (okB_of_Fast (hqB r hr))
  have hshapes : ∀ r ∈ ps, 0 < r.2.1.n0 ∧ 0 < r.2.1.n1 ∧ 0 < r.2.1.n2 := by
    intro r hr
    have h := helev
    simp only [elevSumOK, bindNat_eq, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Nat.ble_eq, List.mem_map] at h
    have hs := h.1.1.2 (r.2.1, r.2.2.2.2) ⟨r, hr, rfl⟩
    exact ⟨hs.1.1.1.1.1, hs.1.1.1.2, hs.1.2⟩
  have hup := elevSumOK_eval ⟨hc.1, hc.2.1, hc.2.2.1⟩ hqok helev z hz
  have hbound : ∀ l : List (FEx × Cfg × List ℕ × ℕ × ℕ), (∀ q ∈ l, q ∈ ps) →
      (l.map fun q =>
        eval z (bernsteinExpansion q.2.1.deg fun k => (q.2.1.decode q.2.2.2.2 k : ℝ))).sum ≤
      ((2 ^ (shL + extra) : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) *
        (l.map fun q => (q.1.toEx P i2).ev P z).sum := by
    intro l
    induction l with
    | nil => simp
    | cons r rs ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hr := hl r (by simp)
      exact add_le_add (bindFExScaled_eval (hshapes r hr) hP (hp r hr) z hz)
        (ih fun q hq => hl q (by simp [hq]))
  rw [List.map_map] at hup
  have hpos : 0 ≤ (ps.map fun q => (q.1.toEx P i2).ev P z).sum :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) htree).trans
      (hup.trans (hbound ps fun _ h => h))) (by positivity)
  have hev := ev_chartFExPieces P i2 hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F J hFExOK z
  rw [← hps, List.map_map] at hev
  have hpos' : 0 ≤ ((ps.map ((fun e : FEx => (e.toEx P i2).ev P z) ∘ Prod.fst))).sum := hpos
  rw [hev] at hpos'
  exact sub_nonneg.1 hpos'

end Chart

end D4Packing.CasePairs.T2a.CeilChart
