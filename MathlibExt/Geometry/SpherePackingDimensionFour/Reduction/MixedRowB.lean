/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedRow

/-!
# The pair test of Proposition 3.7 (b) of Jaswal (2026) as terms

`deltaB`: `Θb (Δ(h, k, t) - ε)` in case (b) (`μ_h = g(h)`, `W = 24`, `ε = 10⁻⁶`), as a sum of
products of integer polynomials in `h`, `k`, `t` (`ev_deltaB`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction

open Real Finset PackedBernstein D4Packing.PackingBounds

/-- `Θb (Δ - ε)` in case (b), `Θb = 2 · 64³ q sig² sigS Gn³`, `ε = qe / q`, on a cosine piece with
ramp flags `fl`. -/
def deltaB (U : List (List (List ℤ))) (P fq : List ℤ) (d : ℕ) (Rn Rd : ℤ) (fl : List Bool)
    (qe : ℤ) : List Term :=
  [(sigS (P.length - 5) Rd * Gn Rn Rd ^ 3, IPoly.mul gL gL, gL,
      cdiag U d Rn Rd (fl.getD 0 false) (fl.getD 1 false)),
    (sigS (P.length - 5) Rd * Gn Rn Rd ^ 3, gL, IPoly.mul gL gL,
      cdiag U d Rn Rd (fl.getD 0 false) (fl.getD 1 false)),
    (128 * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 2, gL, gL,
      IPoly.smul (2 * Gn Rn Rd) (rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 0)),
    (128 * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 2, IPoly.mul gL (tauL Rd), gL,
      rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 1),
    (128 * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 2, gL, IPoly.mul gL (tauL Rd),
      rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 1),
    (2 * sig d Rd * sig d Rd * Gn Rn Rd ^ 3 * 1536, gL, gL, sP P Rn Rd fl),
    (-2 * sig d Rd * sig d Rd * Gn Rn Rd ^ 3, IPoly.mul gL gL, gL, sP P Rn Rd fl),
    (-2 * sig d Rd * sig d Rd * Gn Rn Rd ^ 3, gL, IPoly.mul gL gL, sP P Rn Rd fl)] ++
  Terms.smul (64 ^ 3 * sig d Rd * sig d Rd * sigS (P.length - 5) Rd) (fqT fq (Gn Rn Rd) Rd) ++
  [(-2 * 64 ^ 3 * sig d Rd * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 3 * qe, [1], [1], [1])]

/-- The scale `Θb = 2 · 64³ q sig² sigS Gn³` of `deltaB`. -/
def thetaB (q d : ℕ) (P : List ℤ) (Rn Rd : ℤ) : ℤ :=
  2 * 64 ^ 3 * q * sig d Rd * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 3

theorem ev_deltaB {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) (P fq : List ℤ) (d : ℕ)
    {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) (hG : 0 < Gn Rn Rd) (hR2 : R ≤ 1.32)
    {qe : ℤ} (hqe : (qe : ℝ) * 10 ^ 6 = q) {fl : List Bool} {h k t : ℝ} (h2 : h ≤ 1.32)
    (k2 : k ≤ 1.32) (ht : SOK fl R t) :
    Terms.ev (deltaB U P fq d Rn Rd fl qe) ![h, k, t] = thetaB q d P Rn Rd *
      (mixedExtra (tripleOfInt q d R U) (Sfun q P R) (Ffun q (fq.getD 0 0) (fq.getD 1 0))
        (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g (tauf R) (xif R) 24 h k t - 1 / 10 ^ 6) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs : (sig d Rd : ℝ) ≠ 0 := by
    have : 0 < sig d Rd := by unfold sig; positivity
    exact_mod_cast this.ne'
  have hin := ev_inner hq U (d := d) hRd hR (ht 0 (by norm_num)) (ht 1 (by norm_num))
    (tauf R h) (tauf R k)
  have hb : bil (Jstar0Of q d U) (xif R h + xif R k) (VB d R 0 t) =
      (2 * IPoly.ev (rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 0) t +
        (tauf R h + tauf R k) *
          IPoly.ev (rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 1) t) /
        (sig d Rd * q) := by
    rw [← hin, xif, xif]
    field_simp
  have hq6 : (qe : ℝ) = q / 10 ^ 6 := by rw [← hqe]; ring
  rw [deltaB, Terms.ev_append, Terms.ev_append, Terms.ev_smul, ev_fqT hq fq hRd hR hG hR2 h2 k2]
  simp only [Terms.ev_cons, Terms.ev_nil, ev_term, ev_tauL hRd hR hG hR2 h2,
    ev_tauL hRd hR hG hR2 k2, ev_cdiag hq U hRd hR (ht 0 (by norm_num)) (ht 1 (by norm_num)),
    ev_sP hq P hRd hR ht, IPoly.ev_smul, IPoly.ev_mul, ev_gL h2, ev_gL k2, IPoly.ev_cons,
    IPoly.ev_nil]
  simp only [mixedExtra, thetaB]
  erw [hb]
  push_cast
  rw [hq6]
  field_simp
  ring

theorem thetaB_pos {q : ℕ} (hq : 0 < q) (d : ℕ) (P : List ℤ) {Rn Rd : ℤ} (hRd : 0 < Rd)
    (hG : 0 < Gn Rn Rd) : 0 < thetaB q d P Rn Rd := by
  have : (0 : ℤ) < q := by exact_mod_cast hq
  unfold thetaB sig sigS
  positivity

/-- **A pair piece of case (b) without cap credits**: `𝒦 + Δ ≤ ε` for `t ∈ [lo, hi]`. -/
theorem pairB_piece {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) (U : List (List (List ℤ))) (P fq : List ℤ) (d : ℕ)
    {Rn Rd : ℤ} (hRd : 0 < Rd) (hG : 0 < Gn Rn Rd) (hR2 : (Rn : ℝ) / Rd ≤ 1.32) {qe : ℤ}
    (hqe : (qe : ℝ) * 10 ^ 6 = q) {fl : List Bool} {lo hi : ℚ}
    (hsk : sokQ fl ((Rn : ℚ) / Rd) lo hi = true)
    {G : List Term} {c : Cfg} {tr : Tree} {x y kp kg FP FG : ℕ} {axH axT : Axis}
    (acc : Terms.accepts c tr x y kp kg FP FG axH axH axT
      (mixPair q mats (thetaB q d P Rn Rd) (deltaB U P fq d Rn Rd fl qe)) G = true)
    (cT : axCovers axT lo hi = true) {h k t : ℝ} (hh : h ∈ Set.Icc axH.lo axH.hi)
    (hk : k ∈ Set.Icc axH.lo axH.hi) (h1 : 1 ≤ h) (h2 : h ≤ 1.32) (k1 : 1 ≤ k) (k2 : k ≤ 1.32)
    (t1 : (lo : ℝ) ≤ t) (t2 : t ≤ hi) (hGv : 0 ≤ Terms.ev G ![h, k, t]) :
    (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t +
      mixedExtra (tripleOfInt q d ((Rn : ℝ) / Rd) U) (Sfun q P ((Rn : ℝ) / Rd))
        (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
        (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) 24 h k t ≤ 1 / 10 ^ 6 := by
  have := pair_of_accepts hq hp hl (thetaB_pos hq d P hRd hG) acc hh hk (mem_of_axCovers cT t1 t2)
    (by linarith) (by linarith)
    (ev_deltaB hq U P fq d hRd rfl hG hR2 hqe h2 k2 (sok_ofR hsk t1 t2)) hGv
  linarith

/-! ### The cap-credit piece with credits chosen per box -/

/-- The pair terms of a box of the piece `[-1, -0.607]` with the cap credits `cy` (`H(a)` against
`f_M(t + D(k - 1))`) and `cx` (`H(d)` against `f_M(t + D(h - 1))`) as the box allows. -/
def pairCrS (q : ℕ) (mats : List (List (List ℤ))) (hs : List ℤ) (En Ed Θ : ℤ) (Dt : List Term)
    (cy cx : Bool) : List Term :=
  Terms.smul (En ^ (hs.length - 1) * (10 ^ 9 * 500 * 122)) (mixPair q mats Θ Dt) ++
    Terms.smul (Θ * 277200) ((if cy then capY (haList hs En Ed) else []) ++
      (if cx then capX (haList hs En Ed) else []))

theorem ev_pairCrS {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) (hs : List ℤ) {En : ℤ} (hEn : 0 < En) (Ed Θ : ℤ)
    (Dt : List Term) (cy cx : Bool) {h k t X : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hD : Terms.ev Dt ![h, k, t] = Θ * X) :
    Terms.ev (pairCrS q mats hs En Ed Θ Dt cy cx) ![h, k, t] =
      Θ * ((q * (En : ℝ) ^ (hs.length - 1) * (10 ^ 9 * 500 * 3381840)) * (h ^ 4 * k ^ 4) *
        (-((radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t + X) +
          ((if cy then (hPoly hs q En Ed).eval (h ^ 2 - 1) * fM (t + D (k - 1)) else 0) +
            (if cx then (hPoly hs q En Ed).eval (k ^ 2 - 1) * fM (t + D (h - 1)) else 0)) /
            12.2)) := by
  rw [pairCrS, Terms.ev_append, Terms.ev_smul, Terms.ev_smul, Terms.ev_append,
    ev_mixPair hq hp hl Θ Dt hh hk hD]
  cases cy <;> cases cx <;>
  simp only [Bool.false_eq_true, ↓reduceIte, Terms.ev_nil, ev_capY, ev_capX,
    ev_haList hs q hq hEn, ev_mList, ev_dList] <;> push_cast <;> ring_nf

/-- `t + D(x) ≤ 0` on a box from its corner: `D` increases for `x ≥ 0`. -/
def capOK (k1 t1 : ℚ) : Bool := decide (t1 + 11 / 10 * (k1 - 1) + 19 / 5 * (k1 - 1) ^ 2 ≤ 0)

theorem cap_of {k1 t1 : ℚ} (h : capOK k1 t1 = true) {k t : ℝ} (k0 : 1 ≤ k) (kk : k ≤ k1)
    (tt : t ≤ t1) : t + D (k - 1) ≤ 0 := by
  have := of_decide_eq_true h
  have e : ((t1 + 11 / 10 * (k1 - 1) + 19 / 5 * (k1 - 1) ^ 2 : ℚ) : ℝ) ≤ 0 := by
    exact_mod_cast this
  push_cast at e
  unfold D
  nlinarith [mul_le_mul (sub_le_sub_right kk 1) (sub_le_sub_right kk 1) (by linarith)
    (by linarith : (0 : ℝ) ≤ (k1 : ℝ) - 1)]

/-- **A box of the cap-credit piece**: `𝒦 + X ≤` the cap credits on a box `[h₀, h₁] × [k₀, k₁] ×
[t₀, t₁]` with `1 ≤ h₀, k₀`, the credits used where `capOK` allows them. -/
theorem pair_credit_box {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))}
    (hp : mats.length ≤ 11) (hl : 1 ≤ (mats.getD 0 []).length) {hs : List ℤ} {En Ed : ℤ}
    (hEn : 0 < En) {Θ : ℤ} (hΘ : 0 < Θ) {Dt : List Term} {cy cx : Bool} {c : Cfg} {tr : Tree}
    {x y kp kg FP FG : ℕ} {axH axK axT : Axis}
    (acc : Terms.accepts c tr x y kp kg FP FG axH axK axT (pairCrS q mats hs En Ed Θ Dt cy cx) [] =
      true)
    {h1 k1 t1 : ℚ} (hy : cy = true → capOK k1 t1 = true) (hx : cx = true → capOK h1 t1 = true)
    {h k t X : ℝ} (hh : h ∈ Set.Icc axH.lo axH.hi) (hk : k ∈ Set.Icc axK.lo axK.hi)
    (ht : t ∈ Set.Icc axT.lo axT.hi) (h0 : 1 ≤ h) (hh1 : h ≤ h1) (k0 : 1 ≤ k) (kk1 : k ≤ k1)
    (tt1 : t ≤ t1) (Ha : 0 ≤ (hPoly hs q En Ed).eval (h ^ 2 - 1))
    (Hd : 0 ≤ (hPoly hs q En Ed).eval (k ^ 2 - 1)) (hD : Terms.ev Dt ![h, k, t] = Θ * X) :
    (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t + X ≤
      capCredit (fun a => (hPoly hs q En Ed).eval a) h k t := by
  have key := Terms.sound_box acc ![h, k, t] hh hk ht (by simp [Terms.ev])
  rw [ev_pairCrS hq hp hl hs hEn Ed Θ Dt cy cx (by linarith) (by linarith) hD] at key
  have hEn' : (0 : ℝ) < En := by exact_mod_cast hEn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hΘ' : (0 : ℝ) < Θ := by exact_mod_cast hΘ
  have hc : 0 < (Θ : ℝ) * ((q * (En : ℝ) ^ (hs.length - 1) * (10 ^ 9 * 500 * 3381840)) *
      (h ^ 4 * k ^ 4)) := by
    have : 0 < h := by linarith
    have : 0 < k := by linarith
    positivity
  rw [← mul_assoc] at key
  have key' := (mul_nonneg_iff_of_pos_left hc).1 key
  have e1 : (6.1 : ℝ) = 61 / 10 := by norm_num
  have e2 : (12.2 : ℝ) = 122 / 10 := by norm_num
  rw [e2] at key'
  have GY : (if cy then (hPoly hs q En Ed).eval (h ^ 2 - 1) * fM (t + D (k - 1)) else 0) / 2 ≤
      (hPoly hs q En Ed).eval (h ^ 2 - 1) * Gc (k - 1) t * (61 / 10) / 2 := by
    cases cy
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_div]
      have := Gc_nonneg' (k - 1) t
      positivity
    · have g := fM_le_Gc (cap_of (hy rfl) k0 kk1 tt1)
      rw [e1] at g
      have := mul_le_mul_of_nonneg_left g Ha
      simp only [↓reduceIte]
      have : fM (t + D (k - 1)) ≤ Gc (k - 1) t * (61 / 10) := by
        rw [div_le_iff₀ (by norm_num)] at g; linarith
      nlinarith
  have GX : (if cx then (hPoly hs q En Ed).eval (k ^ 2 - 1) * fM (t + D (h - 1)) else 0) / 2 ≤
      (hPoly hs q En Ed).eval (k ^ 2 - 1) * Gc (h - 1) t * (61 / 10) / 2 := by
    cases cx
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_div]
      have := Gc_nonneg' (h - 1) t
      positivity
    · have g := fM_le_Gc (cap_of (hx rfl) h0 hh1 tt1)
      rw [e1] at g
      simp only [↓reduceIte]
      have : fM (t + D (h - 1)) ≤ Gc (h - 1) t * (61 / 10) := by
        rw [div_le_iff₀ (by norm_num)] at g; linarith
      nlinarith
  simp only [capCredit]
  linarith

/-! ### A box cut at midpoints into charts -/

/-- A tree of midpoint cuts: a leaf is a chart, a node cuts an axis at its midpoint. -/
inductive SplitT
  | leaf (i : ℕ)
  | node (v : Fin 3) (l r : SplitT)

/-- A box with rational ends. -/
abbrev QBox := Fin 3 → ℚ × ℚ

/-- `z` lies in the box. -/
def QBox.mem (b : QBox) (z : Fin 3 → ℝ) : Prop := ∀ i, ((b i).1 : ℝ) ≤ z i ∧ z i ≤ (b i).2

theorem QBox.mem_of {a0 b0 a1 b1 a2 b2 : ℚ} {h k t : ℝ} (z0 : (a0 : ℝ) ≤ h ∧ h ≤ b0)
    (z1 : (a1 : ℝ) ≤ k ∧ k ≤ b1) (z2 : (a2 : ℝ) ≤ t ∧ t ≤ b2) :
    QBox.mem ![(a0, b0), (a1, b1), (a2, b2)] ![h, k, t] := by
  intro i
  fin_cases i
  exacts [z0, z1, z2]

/-- The charts of a cut tree on a box, with their boxes. -/
def SplitT.leaves : SplitT → QBox → List (ℕ × QBox)
  | .leaf i, b => [(i, b)]
  | .node v l r, b =>
      SplitT.leaves l (Function.update b v ((b v).1, ((b v).1 + (b v).2) / 2)) ++
        SplitT.leaves r (Function.update b v (((b v).1 + (b v).2) / 2, (b v).2))

theorem SplitT.mem_leaves : ∀ (t : SplitT) (b : QBox) (z : Fin 3 → ℝ), b.mem z →
    ∃ p ∈ t.leaves b, p.2.mem z
  | .leaf i, b, z, hz => ⟨(i, b), by simp [SplitT.leaves], hz⟩
  | .node v l r, b, z, hz => by
    simp only [SplitT.leaves, List.mem_append]
    rcases le_total (z v) ((((b v).1 + (b v).2) / 2 : ℚ) : ℝ) with hm | hm
    · obtain ⟨p, hp, hpz⟩ := SplitT.mem_leaves l
        (Function.update b v ((b v).1, ((b v).1 + (b v).2) / 2)) z fun i => by
        rcases eq_or_ne i v with rfl | hi
        · simp only [Function.update_self]; exact ⟨(hz i).1, hm⟩
        · simp only [Function.update_of_ne hi]; exact hz i
      exact ⟨p, Or.inl hp, hpz⟩
    · obtain ⟨p, hp, hpz⟩ := SplitT.mem_leaves r
        (Function.update b v (((b v).1 + (b v).2) / 2, (b v).2)) z fun i => by
        rcases eq_or_ne i v with rfl | hi
        · simp only [Function.update_self]; exact ⟨hm, (hz i).2⟩
        · simp only [Function.update_of_ne hi]; exact hz i
      exact ⟨p, Or.inr hp, hpz⟩

/-- **A chart of the cap-credit piece of case (b)**: on a box `b` (in `h, k, t`) where the
chart's credits are allowed, the kernel-checked acceptance of `pairCrS` gives
`𝒦 + Δ ≤ ` the cap credits `+ ε`. -/
theorem pairB_credit_chart {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))}
    (hp : mats.length ≤ 11) (hl : 1 ≤ (mats.getD 0 []).length) {hs : List ℤ} {En Ed : ℤ}
    (hEn : 0 < En) (U : List (List (List ℤ))) (P fq : List ℤ) (d : ℕ) {Rn Rd : ℤ} (hRd : 0 < Rd)
    (hG : 0 < Gn Rn Rd) (hR2 : (Rn : ℝ) / Rd ≤ 1.32) {qe : ℤ} (hqe : (qe : ℝ) * 10 ^ 6 = q)
    {fl : List Bool} {lo hi : ℚ} (hsk : sokQ fl ((Rn : ℚ) / Rd) lo hi = true) {cy cx : Bool}
    {c : Cfg} {tr : Tree} {x y kp kg FP FG : ℕ} {axH axK axT : Axis} {b : QBox}
    (acc : Terms.accepts c tr x y kp kg FP FG axH axK axT
      (pairCrS q mats hs En Ed (thetaB q d P Rn Rd) (deltaB U P fq d Rn Rd fl qe) cy cx) [] =
        true)
    (cH : axCovers axH (b 0).1 (b 0).2 = true) (cK : axCovers axK (b 1).1 (b 1).2 = true)
    (cT : axCovers axT (b 2).1 (b 2).2 = true) (hy : cy = true → capOK (b 1).2 (b 2).2 = true)
    (hx : cx = true → capOK (b 0).2 (b 2).2 = true) {h k t : ℝ} (hz : b.mem ![h, k, t])
    (h1 : 1 ≤ h) (h2 : h ≤ 1.32) (k1 : 1 ≤ k) (k2 : k ≤ 1.32) (t1 : (lo : ℝ) ≤ t) (t2 : t ≤ hi)
    (Ha : 0 ≤ (hPoly hs q En Ed).eval (h ^ 2 - 1)) (Hd : 0 ≤ (hPoly hs q En Ed).eval (k ^ 2 - 1)) :
    (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t +
      mixedExtra (tripleOfInt q d ((Rn : ℝ) / Rd) U) (Sfun q P ((Rn : ℝ) / Rd))
        (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
        (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) 24 h k t ≤
      capCredit (fun a => (hPoly hs q En Ed).eval a) h k t + 1 / 10 ^ 6 := by
  have z0 : ((b 0).1 : ℝ) ≤ h ∧ h ≤ (b 0).2 := hz 0
  have z1 : ((b 1).1 : ℝ) ≤ k ∧ k ≤ (b 1).2 := hz 1
  have z2 : ((b 2).1 : ℝ) ≤ t ∧ t ≤ (b 2).2 := hz 2
  have := pair_credit_box hq hp hl hEn (thetaB_pos hq d P hRd hG) acc hy hx
    (mem_of_axCovers cH z0.1 z0.2) (mem_of_axCovers cK z1.1 z1.2) (mem_of_axCovers cT z2.1 z2.2)
    h1 z0.2 k1 z1.2 z2.2 Ha Hd
    (ev_deltaB hq U P fq d hRd rfl hG hR2 hqe h2 k2 (sok_ofR hsk t1 t2))
  linarith

/-! ### The tests of case (b), assembled -/

/-- **The tests of case (b), assembled** from semidefiniteness, `hs ≥ 0`, the two kernel-checked
one-point tests (`β₀` on an axis containing `[1, 1.057624]`, `β₁` on axes covering
`[1.057623, R]`), the pair test (given `H(a), H(d) ≥ 0`) and the triple test, `R = Rn / Rd`. -/
theorem mixedB_tests_of {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))}
    (hp : mats.length ≤ 11) (hl : 1 ≤ (mats.getD 0 []).length)
    (hpsd : (radialOfInt q mats).PSD) {U : List (List (List ℤ))} {P fq hs : List ℤ} {d N : ℕ}
    {Rn Rd En Ed : ℤ} (hRd : 0 < Rd) (hG : 0 < Gn Rn Rd) (hR1 : 1 ≤ (Rn : ℝ) / Rd)
    (hR2 : (Rn : ℝ) / Rd ≤ 1.32) (hEn : 0 < En) (hEd : 0 < Ed)
    (hE : (Ed : ℝ) * (((Rn : ℝ) / Rd) ^ 2 - 1) = En)
    (hhs : hs.all (fun v => decide (0 ≤ v)) = true)
    (hpsdT : (tripleOfInt q d ((Rn : ℝ) / Rd) U).PSD) {β0 β1 : ℤ} {axI : Axis}
    (hI : oneOK (onePoly q mats (mixS q hs En Rn Rd 64) (mixS q hs En Rn Rd 64)
      (mixRC q U fq hs En Ed Rn Rd N 64 gL β0)) axI = true)
    (haxI : ∀ h : ℝ, 1 ≤ h → h ≤ 132203 / 125000 → h ∈ Set.Icc axI.lo axI.hi)
    (hO : ∀ h : ℝ, 1057623 / 1000000 ≤ h → h ≤ (Rn : ℝ) / Rd → ∃ axO : Axis,
      oneOK (onePoly q mats (mixS q hs En Rn Rd 64) (mixS q hs En Rn Rd 64)
        (mixRC q U fq hs En Ed Rn Rd N 64 gL β1)) axO = true ∧ h ∈ Set.Icc axO.lo axO.hi)
    (hpair : ∀ h k t : ℝ, 1 ≤ h → h ≤ (Rn : ℝ) / Rd → 1 ≤ k → k ≤ (Rn : ℝ) / Rd → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) →
      0 ≤ (hPoly hs q En Ed).eval (h ^ 2 - 1) → 0 ≤ (hPoly hs q En Ed).eval (k ^ 2 - 1) →
      (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t +
        mixedExtra (tripleOfInt q d ((Rn : ℝ) / Rd) U) (Sfun q P ((Rn : ℝ) / Rd))
          (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
          (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) 24 h k t ≤
        capCredit (fun a => (hPoly hs q En Ed).eval a) h k t + 1 / 10 ^ 6)
    (htriple : ∀ x y z, -1 ≤ x → x ≤ 1 - 1 / (2 * ((Rn : ℝ) / Rd) ^ 2) → -1 ≤ y →
      y ≤ 1 - 1 / (2 * ((Rn : ℝ) / Rd) ^ 2) → -1 ≤ z → z ≤ 1 - 1 / (2 * ((Rn : ℝ) / Rd) ^ 2) →
      0 ≤ 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
      (tripleOfInt q d ((Rn : ℝ) / Rd) U).C x y z + (tripleOfInt q d ((Rn : ℝ) / Rd) U).C x z y +
        (tripleOfInt q d ((Rn : ℝ) / Rd) U).C y z x ≤
        Sfun q P ((Rn : ℝ) / Rd) x + Sfun q P ((Rn : ℝ) / Rd) y + Sfun q P ((Rn : ℝ) / Rd) z) :
    MixedTests (radialOfInt q mats) (tripleOfInt q d ((Rn : ℝ) / Rd) U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P ((Rn : ℝ) / Rd))
      (Ffun q (fq.getD 0 0) (fq.getD 1 0)) (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g
      (tauf ((Rn : ℝ) / Rd)) (xif ((Rn : ℝ) / Rd)) ((Rn : ℝ) / Rd) N 24 (Lf N ((Rn : ℝ) / Rd))
      (1 / 10 ^ 6) ((β0 : ℝ) / q) ((β1 : ℝ) / q) := by
  have hEd' : (0 : ℝ) < Ed := by exact_mod_cast hEd
  have Hnn : ∀ a : ℝ, 0 ≤ a → a ≤ ((Rn : ℝ) / Rd) ^ 2 - 1 → 0 ≤ (hPoly hs q En Ed).eval a := by
    intro a ha0 ha
    refine hPoly_nonneg hhs q hEn hEd ha0 ?_
    rw [← hE]; exact mul_le_mul_of_nonneg_left ha hEd'.le
  refine ⟨hpsd, hpsdT, Hnn, fun h h1 h2 => ⟨fun hw => ?_, fun hw => ?_⟩,
    fun h k t h1 h2 k1 k2 t1 t2 => hpair h k t h1 h2 k1 k2 t1 t2
      (Hnn _ (by nlinarith) (by nlinarith)) (Hnn _ (by nlinarith) (by nlinarith)), htriple⟩
  · exact mixed_one_of hq hp hl U fq hEn hRd rfl hG hR2 N d (by norm_num) hI
      (by rw [ev_gL (by linarith)]; push_cast; ring)
      (haxI h h1 (by linarith [near_rw_lt])) h1 (by linarith) _ _
  · obtain ⟨axO, hO1, hO2⟩ := hO h (by linarith [near_lt_rw]) h2
    exact mixed_one_of hq hp hl U fq hEn hRd rfl hG hR2 N d (by norm_num) hO1
      (by rw [ev_gL (by linarith)]; push_cast; ring) hO2 h1 (by linarith) _ _

end D4Packing.Reduction
