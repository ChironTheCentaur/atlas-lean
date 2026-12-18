/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RadialInt
import Mathlib.Tactic.FieldSimp

/-!
# Level certificates of Section E.5 from integer data

Proposition E.5's rows `R°_r` and `R°_rl` (`rowDo`, `rowPo`) add to the rows of Proposition E.4
the terms `2 (T_Γ − L) Ω_r(ξ)` and `−L' Ω_r(ξ) − L Ω_l(ξ')`, where `L = Γ(2h̲_r) − Γ(2h)`. With a
common denominator `Den` of the weight's values and integer polynomials `Om_r = q Ω_r`,
`Lp_r = Den · L` and `Gp_r = q Den Γ(2h)`, the rows become integer tests:

* `pairL`: `-360360 q Den · R°_rl(ξ, ξ', x)` as a sum of products (`ev_pairL`);
* `qL`: `-q Den · R°_r(ξ)` as an integer polynomial in `ξ` (`ev_qL`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.RadInt

open Real Finset Matrix PackedBernstein D4Packing.Radial D4Packing.PackingBounds

/-- A sum of products times an integer. -/
def sT (c : ℤ) (T : List Term) : List Term := T.map fun t => (c * t.1, t.2)

theorem ev_sT (c : ℤ) (T : List Term) (z : Fin 3 → ℝ) :
    Terms.ev (sT c T) z = c * Terms.ev T z := by
  induction T with
  | nil => simp [Terms.ev, sT]
  | cons t T ih =>
    simp only [Terms.ev, sT, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Term.ev, Term.ev, Term.fac, Term.fac]
    push_cast
    ring

variable (D : RadData)

/-- `-360360 q Den · R°_rl(ξ, ξ', x)`, with `Or = q Ω_r`, `Ol = q Ω_l`, `Lr = Den · L_r`,
`Ll = Den · L_l`. -/
def pairL (Den : ℤ) (Or Ll Lr Ol : List ℤ) (r l : ℕ) : List Term :=
  sT Den (pairT D r l) ++ [(360360, Or, Ll, [1]), (360360, Lr, Ol, [1])]

/-- **A level pair row from its kernel test.** -/
theorem rowPo_nonpos {C : RadClasses} {Γ : ℝ → ℝ} {Ω : Fin 2 → ℝ → ℝ} {r l : Fin 2}
    (hkmax : D.kmax ≤ 12) (hq : 0 < D.q) {Den : ℕ} (hDen : 0 < Den) {Or Ll Lr Ol : List ℤ}
    (hOr : ∀ s, IPoly.ev Or s = D.q * Ω r s) (hOl : ∀ s, IPoly.ev Ol s = D.q * Ω l s)
    (hLr : ∀ s, IPoly.ev Lr s = Den * LG C Γ r s) (hLl : ∀ s, IPoly.ev Ll s = Den * LG C Γ l s)
    {c : Cfg} {t : Tree} {x0 y0 kp kg FP FG : ℕ} {a b e : Axis} {lo w : List ℤ}
    (hA : Terms.accepts c t x0 y0 kp kg FP FG a b e (pairL D Den Or Ll Lr Ol r l)
      (sepT lo w r l) = true)
    {ξ ξ' x : ℝ} (h0 : ξ ∈ Set.Icc a.lo a.hi) (h1 : ξ' ∈ Set.Icc b.lo b.hi)
    (h2 : x ∈ Set.Icc e.lo e.hi) (hG : 0 ≤ Terms.ev (sepT lo w r l) ![ξ, ξ', x]) :
    rowPo C D.cert Γ Ω r l ξ ξ' x ≤ 0 := by
  have key := Terms.sound_box hA ![ξ, ξ', x] h0 h1 h2 hG
  simp only [pairL, Terms.ev_append, ev_sT, Terms.ev_cons, Terms.ev_nil, Term.ev_mk,
    ev_pairT D hkmax hq, hOr, hOl, hLr, hLl, IPoly.ev_cons, IPoly.ev_nil] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at key
  push_cast at key
  have hq0 : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) < Den := by exact_mod_cast hDen
  have hpos : (0 : ℝ) < 360360 * D.q * Den := by positivity
  have k2 : 0 ≤ -(360360 * D.q * Den) * rowPo C D.cert Γ Ω r l ξ ξ' x := by
    simp only [rowPo]; linarith [key]
  by_contra hc
  have := mul_pos hpos (not_le.1 hc)
  linarith

/-- `-q Den · R°_r(ξ)` for rank `i`, with `Gp = q Den Γ(2h)`, `Lp = Den · L_r`, `Om = q Ω_r`,
`Tn = Den · T_Γ`. -/
def qL (n0 n1 r i Den : ℕ) (Gp Lp Om : List ℤ) (Tn : ℤ) : List ℤ :=
  IPoly.add (IPoly.smul Den (q0 D n0 n1 r i))
    (IPoly.smul (-1) (IPoly.add Gp (IPoly.smul 2 (IPoly.mul (IPoly.add [Tn] (IPoly.smul (-1) Lp))
      Om))))

/-- **A level one-point row from its kernel test.** -/
theorem rowDo_nonpos {C : RadClasses} {Γ : ℝ → ℝ} {Ω : Fin 2 → ℝ → ℝ} {r : Fin 2}
    (hq : 0 < D.q) (i : ℕ) {Den : ℕ} (hDen : 0 < Den) {Gp Lp Om : List ℤ} {Tn : ℤ} {a : Axis}
    {ξ : ℝ} (h : D4Packing.Reduction.oneOK (qL D C.n0 C.n1 r i Den Gp Lp Om Tn) a = true)
    (hξ : ξ ∈ Set.Icc a.lo a.hi) (hGp : IPoly.ev Gp ξ = D.q * Den * Γ (2 * C.hOf r ξ))
    (hLp : IPoly.ev Lp ξ = Den * LG C Γ r ξ) (hOm : IPoly.ev Om ξ = D.q * Ω r ξ)
    (hT : (Tn : ℝ) = Den * TG C Γ) :
    rowDo C D.cert Γ Ω r i ξ ≤ 0 := by
  have hqR : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hDR : (0 : ℝ) < Den := by exact_mod_cast hDen
  have A := D4Packing.Reduction.oneOK_spec h hξ
  have hE := ev_oneE D (C := C) (r := r) hq i ξ
  have hb : D.cert.bstar i = (D.beta.getD i 0 : ℝ) / D.q := rfl
  simp only [qL, q0, IPoly.ev_add, IPoly.ev_smul, IPoly.ev_mul, IPoly.ev_cons, IPoly.ev_nil, hE,
    hb, hGp, hLp, hOm, hT] at A
  have hsplit : rowDo C D.cert Γ Ω r i ξ = Γ (2 * C.hOf r ξ) +
      rowD C D.cert (fun _ => 0) r i ξ + 2 * (TG C Γ - LG C Γ r ξ) * Ω r ξ := by
    simp only [rowDo, rowD]; ring
  set R0 := rowD C D.cert (fun _ => 0) r i ξ
  push_cast at A
  have hqb : (D.q : ℝ) * ((D.beta.getD i 0 : ℝ) / D.q) = D.beta.getD i 0 := by field_simp
  have hp : (0 : ℝ) < D.q * Den := mul_pos hqR hDR
  have k2 : 0 ≤ -(D.q * Den) * rowDo C D.cert Γ Ω r i ξ := by
    rw [hsplit]
    have e : (D.q : ℝ) * (R0 + (D.beta.getD i 0 : ℝ) / D.q) = D.q * R0 + D.beta.getD i 0 := by
      rw [mul_add, hqb]
    rw [e] at A
    linarith [A]
  by_contra hc
  have := mul_pos hp (not_le.1 hc)
  linarith

end D4Packing.CasePairs.RadInt
