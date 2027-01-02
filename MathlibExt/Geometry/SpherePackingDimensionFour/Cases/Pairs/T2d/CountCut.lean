/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.PairCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CountRows
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CountCells

/-!
# The pole pair row with several counts, by cells

The pair row of type `(0, pole)` of a slice of `tabA` with `R > 2.420` carries counts of Lemma C.4 (b)
(`Jb q`) and Lemma C.5 (b) (`Jd q v L₋ L₊`). With the pole's mark `0`, its domain is
`0 ≤ u ≤ h`, `−1 ≤ x ≤ b₀ + b_s u`, and the bound to prove is
`A x + B₁ x · u − N Σ_l c_l J_l(x, u) ≤ L`.

The domain is cut into vertical strips `x₁ < x ≤ x₂` (the first one closed), and each strip into
cells between lines `u = σ₁ x + τ₁` and `u = σ₂ x + τ₂`. A cell carries one branch per count; the
kernel checks, in rationals, that the branch's affine function is a lower bound of the count on the
cell (`brOK`, at the cell's corners: `Cells.lin_nonneg_trap`), and, in integers, that the row less
`N` times that affine bound is `≤ L` on the cell's two edges (two one-variable `coverChk` tests of
`chartQ`, `chart_le`); `Cells.le_of_trap_edges` then gives the cell. The lines need not be sorted:
`chainOK` only asks consecutive cells to share a line, the first to be a lower bound of the domain
and the last `u = h`.

* `CntQ`, `CntQ.J`, `CntQ.aff`, `brOK`, `aff_le_J`: the counts and their branches;
* `shiftZ`, `edgeOK`, `edge_le`: the row less an affine function, along an edge;
* `CellQ`, `cellOK`, `cell_le`: one cell;
* `StripQ`, `stripsOK`, `bound_of_strips`: the whole domain.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2d.CountCut

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedExplicit D4Packing.CasePairs.Ordinary

/-! ### Counts and branches -/

/-- A count of the pole pair row: `d = false` for Lemma C.4 (b) (`Jb q`), `d = true` for
Lemma C.5 (b) (`Jd q v L₋ L₊`), with its coefficient `c`. -/
structure CntQ where
  /-- Lemma C.5 (b) (`true`) or C.4 (b) (`false`). -/
  d : Bool
  /-- The cosine `q'`. -/
  q : ℚ
  /-- The mark scale `v'` (C.5 (b)). -/
  v : ℚ
  /-- The slope `L₋` (C.5 (b)). -/
  Lm : ℚ
  /-- The slope `L₊` (C.5 (b)). -/
  Lp : ℚ
  /-- The coefficient `c`. -/
  c : ℚ
deriving DecidableEq

/-- The count's `J(x, u)`. -/
noncomputable def CntQ.J (k : CntQ) : ℝ → ℝ → ℝ :=
  if k.d then Jd k.q k.v k.Lm k.Lp else Jb k.q

/-- The affine lower bound `(α, β, γ)`, `J ≥ α x + β u + γ`, of branch `br`: `1` the count is `1`,
`2` (C.5 (b)) the slope `L₋` part `1 − (u − L₋(x − q))/v`, `3` the same with `L₊`, else `0`. -/
def CntQ.aff (k : CntQ) (br : ℕ) : ℚ × ℚ × ℚ :=
  match k.d, br with
  | false, 1 => (0, 0, 1)
  | true, 1 => (0, 0, 1)
  | true, 2 => (k.Lm / k.v, -1 / k.v, 1 - k.Lm * k.q / k.v)
  | true, 3 => (k.Lp / k.v, -1 / k.v, 1 - k.Lp * k.q / k.v)
  | _, _ => (0, 0, 0)

/-- A cell `x₁ ≤ x ≤ x₂`, `σ₁ x + τ₁ ≤ u ≤ σ₂ x + τ₂`, with one branch per count, the integer form
`(K_a x + K_b u + K_c)/K_d` of `N` times its affine bound, and the charts of its two edges. -/
structure CellQ where
  /-- Left end. -/
  x1 : ℚ
  /-- Right end. -/
  x2 : ℚ
  /-- Lower line slope. -/
  s1 : ℚ
  /-- Lower line offset. -/
  t1 : ℚ
  /-- Upper line slope. -/
  s2 : ℚ
  /-- Upper line offset. -/
  t2 : ℚ
  /-- The branches. -/
  br : List ℕ
  /-- `N α` numerator. -/
  Ka : ℤ
  /-- `N β` numerator. -/
  Kb : ℤ
  /-- `N γ` numerator. -/
  Kc : ℤ
  /-- The common denominator. -/
  Kd : ℤ
  /-- The chart of the lower edge: `y` numerator, `y` denominator, mark denominator, mark
  numerator, cover. -/
  e1 : List ℤ × ℤ × ℤ × List ℤ × CoverData
  /-- The chart of the upper edge. -/
  e2 : List ℤ × ℤ × ℤ × List ℤ × CoverData

/-- `f ≥ 0` at the four corners of the cell. -/
def cornersOK (c : CellQ) (f : ℚ → ℚ → ℚ) : Bool :=
  decide (0 ≤ f c.x1 (c.s1 * c.x1 + c.t1)) && decide (0 ≤ f c.x2 (c.s1 * c.x2 + c.t1)) &&
    decide (0 ≤ f c.x1 (c.s2 * c.x1 + c.t2)) && decide (0 ≤ f c.x2 (c.s2 * c.x2 + c.t2))

/-- The branch `br` of the count `k` holds on the cell `c`. -/
def brOK (k : CntQ) (br : ℕ) (c : CellQ) : Bool :=
  match k.d, br with
  | false, 1 => decide (k.q ≤ c.x1)
  | true, 1 => cornersOK c (fun x u => k.Lm * (x - k.q) - u) &&
      cornersOK c (fun x u => k.Lp * (x - k.q) - u)
  | true, 2 => decide (c.x2 ≤ k.q) && decide (k.Lp ≤ k.Lm) &&
      cornersOK c (fun x u => u - k.Lm * (x - k.q))
  | true, 3 => decide (k.q ≤ c.x1) && decide (k.Lp ≤ k.Lm) &&
      cornersOK c (fun x u => u - k.Lp * (x - k.q))
  | _, _ => true

/-- The branch needs `x > x₁` strictly (a count of Lemma C.4 (b) at `1`). -/
def strictB (k : CntQ) (br : ℕ) : Bool := !k.d && br == 1

theorem cornersOK_spec {c : CellQ} {f : ℚ → ℚ → ℚ} (α β γ : ℚ)
    (hf : ∀ x u, f x u = α * x + β * u + γ) (h : cornersOK c f = true) {x u : ℝ}
    (hx1 : (c.x1 : ℝ) ≤ x) (hx2 : x ≤ c.x2) (hu1 : (c.s1 : ℝ) * x + c.t1 ≤ u)
    (hu2 : u ≤ (c.s2 : ℝ) * x + c.t2) : 0 ≤ (α : ℝ) * x + β * u + γ := by
  simp only [cornersOK, Bool.and_eq_true, decide_eq_true_eq, hf] at h
  obtain ⟨⟨⟨h11, h21⟩, h12⟩, h22⟩ := h
  refine Cells.lin_nonneg_trap (s1 := (c.s1 : ℝ)) (t1 := c.t1) (s2 := c.s2) (t2 := c.t2)
    (x1 := c.x1) (x2 := c.x2) ?_ ?_ ?_ ?_ hx1 hx2 hu1 hu2
  · exact_mod_cast h11
  · exact_mod_cast h21
  · exact_mod_cast h12
  · exact_mod_cast h22

theorem Jb_nonneg (q x u : ℝ) : 0 ≤ Jb q x u := by
  unfold Jb; split_ifs <;> norm_num

theorem Jd_nonneg (q v Lm Lp x u : ℝ) : 0 ≤ Jd q v Lm Lp x u := by
  unfold Jd; exact le_max_right _ _

/-- **A branch is a lower bound of its count on the cell.** -/
theorem aff_le_J (k : CntQ) (br : ℕ) (c : CellQ) (h : brOK k br c = true) {x u : ℝ}
    (hx1 : (c.x1 : ℝ) ≤ x) (hx2 : x ≤ c.x2) (hs : strictB k br = true → (c.x1 : ℝ) < x)
    (hu1 : (c.s1 : ℝ) * x + c.t1 ≤ u) (hu2 : u ≤ (c.s2 : ℝ) * x + c.t2) :
    ((k.aff br).1 : ℝ) * x + (k.aff br).2.1 * u + (k.aff br).2.2 ≤ k.J x u := by
  rcases k with ⟨d, q, v, Lm, Lp, cc⟩
  cases d with
  | false =>
    simp only [CntQ.J, Bool.false_eq_true, ↓reduceIte]
    rcases br with _ | _ | br
    · simp [CntQ.aff, Jb_nonneg]
    · simp only [brOK, decide_eq_true_eq] at h
      have hx : (q : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast h) (hs (by simp [strictB]))
      simp [CntQ.aff, Jb, hx]
    · simp [CntQ.aff, Jb_nonneg]
  | true =>
    simp only [CntQ.J, ↓reduceIte]
    rcases br with _ | _ | _ | _ | br
    · simp [CntQ.aff, Jd_nonneg]
    · simp only [brOK, Bool.and_eq_true] at h
      have e1 := cornersOK_spec (Lm) (-1) (-(Lm * q)) (fun x u => by ring) h.1 hx1 hx2 hu1 hu2
      have e2 := cornersOK_spec (Lp) (-1) (-(Lp * q)) (fun x u => by ring) h.2 hx1 hx2 hu1 hu2
      push_cast at e1 e2
      have hm : u - min ((Lm : ℝ) * (x - q)) ((Lp : ℝ) * (x - q)) ≤ 0 := by
        rcases min_choice ((Lm : ℝ) * (x - q)) ((Lp : ℝ) * (x - q)) with hc | hc <;> rw [hc] <;>
          linarith
      simp only [CntQ.aff, Jd, max_eq_right hm, zero_div, sub_zero]
      push_cast; norm_num
    · simp only [brOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hq, hL⟩, hc⟩ := h
      have e := cornersOK_spec (-Lm) 1 (Lm * q) (fun x u => by ring) hc hx1 hx2 hu1 hu2
      push_cast at e
      have hxq : x - q ≤ 0 := by
        have : x ≤ (q : ℝ) := hx2.trans (by exact_mod_cast hq)
        linarith
      have hmin : min ((Lm : ℝ) * (x - q)) ((Lp : ℝ) * (x - q)) = Lm * (x - q) :=
        min_eq_left (mul_le_mul_of_nonpos_right (by exact_mod_cast hL) hxq)
      have hpos : 0 ≤ u - Lm * (x - q) := by linarith
      simp only [CntQ.aff, Jd, hmin, max_eq_left hpos]
      push_cast
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      ring
    · simp only [brOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hq, hL⟩, hc⟩ := h
      have e := cornersOK_spec (-Lp) 1 (Lp * q) (fun x u => by ring) hc hx1 hx2 hu1 hu2
      push_cast at e
      have hxq : 0 ≤ x - q := by
        have : (q : ℝ) ≤ x := (by exact_mod_cast hq : (q : ℝ) ≤ c.x1).trans hx1
        linarith
      have hmin : min ((Lm : ℝ) * (x - q)) ((Lp : ℝ) * (x - q)) = Lp * (x - q) :=
        min_eq_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hxq)
      have hpos : 0 ≤ u - Lp * (x - q) := by linarith
      simp only [CntQ.aff, Jd, hmin, max_eq_left hpos]
      push_cast
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      ring
    · simp [CntQ.aff, Jd_nonneg]

/-- `Σ_l c_l (α_l, β_l, γ_l)` over the counts and their branches. -/
def affSum : List CntQ → List ℕ → ℚ × ℚ × ℚ
  | k :: ks, b :: bs =>
    ((k.c * (k.aff b).1 + (affSum ks bs).1), (k.c * (k.aff b).2.1 + (affSum ks bs).2.1),
      (k.c * (k.aff b).2.2 + (affSum ks bs).2.2))
  | _, _ => (0, 0, 0)

/-- Every branch holds, with `c ≥ 0`, one branch per count. -/
def allOK (c : CellQ) : List CntQ → List ℕ → Bool
  | k :: ks, b :: bs => decide (0 ≤ k.c) && brOK k b c && allOK c ks bs
  | [], [] => true
  | _, _ => false

/-- Some branch needs `x > x₁`. -/
def anyStrict : List CntQ → List ℕ → Bool
  | k :: ks, b :: bs => strictB k b || anyStrict ks bs
  | _, _ => false

/-- The real sum `Σ_l c_l J_l(x, u)`. -/
noncomputable def jSum (ks : List CntQ) (x u : ℝ) : ℝ := (ks.map fun k => (k.c : ℝ) * k.J x u).sum

theorem affSum_le (c : CellQ) : ∀ (ks : List CntQ) (bs : List ℕ), allOK c ks bs = true →
    ∀ {x u : ℝ}, (c.x1 : ℝ) ≤ x → x ≤ c.x2 → (anyStrict ks bs = true → (c.x1 : ℝ) < x) →
      (c.s1 : ℝ) * x + c.t1 ≤ u → u ≤ (c.s2 : ℝ) * x + c.t2 →
      ((affSum ks bs).1 : ℝ) * x + (affSum ks bs).2.1 * u + (affSum ks bs).2.2 ≤ jSum ks x u
  | [], [], _, x, u, _, _, _, _, _ => by simp [affSum, jSum]
  | [], _ :: _, h, _, _, _, _, _, _, _ => by simp [allOK] at h
  | _ :: _, [], h, _, _, _, _, _, _, _ => by simp [allOK] at h
  | k :: ks, b :: bs, h, x, u, hx1, hx2, hs, hu1, hu2 => by
    simp only [allOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hb⟩, hr⟩ := h
    have e1 := aff_le_J k b c hb hx1 hx2 (fun h' => hs (by simp [anyStrict, h'])) hu1 hu2
    have e2 := affSum_le c ks bs hr hx1 hx2 (fun h' => hs (by simp [anyStrict, h'])) hu1 hu2
    have hcR : (0 : ℝ) ≤ k.c := by exact_mod_cast hc
    simp only [affSum, jSum, List.map_cons, List.sum_cons] at e2 ⊢
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left e1 hcR]

/-! ### Edges -/

/-- The row `P` less `(K_a y + K_b a + K_c)/K_d`, over the denominator `K_d q`. -/
def shiftZ (P : PairRowZ) (Ka Kb Kc Kd : ℤ) : PairRowZ where
  A := IPoly.add (IPoly.smul Kd P.A) (IPoly.smul (-P.q) [Kc, Ka])
  B1 := IPoly.add (IPoly.smul Kd P.B1) [-P.q * Kb]
  B2 := IPoly.smul Kd P.B2
  q := Kd * P.q
  Lz := Kd * P.Lz

/-- The chart of an edge `u = σ x + τ`, `x ∈ [x₁, x₂]`: `y = (Y₀ + Y₁ s)/d`, `a = (A₀ + A₁ s)/E`,
the kernel test of `chartQ` of the shifted row, and the lengths `chart_le` asks. -/
def edgeOK (P : PairRowZ) (N : ℕ) (Ka Kb Kc Kd : ℤ) (x1 x2 σ τ : ℚ)
    (e : List ℤ × ℤ × ℤ × List ℤ × CoverData) : Bool :=
  match e with
  | ([Y0, Y1], d, E, [A0, A1], cv) =>
    decide (0 < d) && decide (0 < E) && decide ((Y0 : ℚ) / d = x1) &&
      decide (((Y0 + Y1 : ℤ) : ℚ) / d = x2) && decide ((A0 : ℚ) / E = σ * x1 + τ) &&
      decide (((A0 + A1 : ℤ) : ℚ) / E = σ * x2 + τ) &&
      decide ((shiftZ P Ka Kb Kc Kd).A.length ≤ N + 1) &&
      decide ((shiftZ P Ka Kb Kc Kd).B1.length ≤ N + 1) &&
      decide ((shiftZ P Ka Kb Kc Kd).B2.length ≤ N + 1) &&
      coverChk (chartQ (shiftZ P Ka Kb Kc Kd) [Y0, Y1] d N E [A0, A1] [0]) cv
  | _ => false

theorem ev_two (a b : ℤ) (s : ℝ) : IPoly.ev [a, b] s = a + s * b := by
  simp [IPoly.ev_cons, IPoly.ev_nil]

/-- **The row less the affine bound, along an edge.** -/
theorem edge_le {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    {Ka Kb Kc Kd : ℤ} (hKd : 0 < Kd) {x1 x2 σ τ : ℚ} (hx : x1 < x2) {e}
    (he : edgeOK P N Ka Kb Kc Kd x1 x2 σ τ e = true) (x : ℝ) (hx1 : (x1 : ℝ) ≤ x)
    (hx2 : x ≤ x2) :
    (A x - (Ka * x + Kc) / Kd) + ((σ : ℝ) * x + τ) * (B1 x - Kb / Kd) ≤ L := by
  obtain ⟨y, d, E, a, cv⟩ := e
  match y, a with
  | [Y0, Y1], [A0, A1] =>
    simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hE⟩, hy1⟩, hy2⟩, ha1⟩, ha2⟩, lA⟩, lB1⟩, lB2⟩, hc⟩ := he
    obtain ⟨hD, hsum, hcv⟩ := coverChk_spec hc
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hER : (0 : ℝ) < E := by exact_mod_cast hE
    have hKR : (0 : ℝ) < Kd := by exact_mod_cast hKd
    have hqR : (0 : ℝ) < P.q := by exact_mod_cast h.hq
    have hx12 : (0 : ℝ) < x2 - x1 := by
      have : (x1 : ℝ) < x2 := by exact_mod_cast hx
      linarith
    set s : ℝ := (x - x1) / (x2 - x1) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hx12.le
    have hs1 : s ≤ 1 := (div_le_one hx12).2 (by linarith)
    have ey1 : (Y0 : ℝ) / d = x1 := by exact_mod_cast hy1
    have ey2 : ((Y0 : ℝ) + Y1) / d = x2 := by exact_mod_cast hy2
    have ea1 : (A0 : ℝ) / E = σ * x1 + τ := by exact_mod_cast ha1
    have ea2 : ((A0 : ℝ) + A1) / E = σ * x2 + τ := by exact_mod_cast ha2
    have hyx : IPoly.ev [Y0, Y1] s / d = x := by
      rw [ev_two]
      have e1 : (Y1 : ℝ) / d = x2 - x1 := by
        rw [← ey1, ← ey2]; field_simp; ring
      calc ((Y0 : ℝ) + s * Y1) / d = Y0 / d + s * (Y1 / d) := by field_simp
        _ = x := by rw [ey1, e1, hs]; field_simp; ring
    have hax : IPoly.ev [A0, A1] s / E = σ * x + τ := by
      rw [ev_two]
      have e1 : (A1 : ℝ) / E = σ * (x2 - x1) := by
        have : (A1 : ℝ) / E = ((A0 : ℝ) + A1) / E - A0 / E := by field_simp; ring
        rw [this, ea1, ea2]; ring
      calc ((A0 : ℝ) + s * A1) / E = A0 / E + s * (A1 / E) := by field_simp
        _ = σ * x + τ := by rw [ea1, e1, hs]; field_simp; ring
    have hq0 : 0 < (shiftZ P Ka Kb Kc Kd).q := by
      show 0 < Kd * P.q
      exact mul_pos hKd h.hq
    have key := chart_le (shiftZ P Ka Kb Kc Kd)
      (fun y => IPoly.ev (shiftZ P Ka Kb Kc Kd).A y / (shiftZ P Ka Kb Kc Kd).q)
      (fun y => IPoly.ev (shiftZ P Ka Kb Kc Kd).B1 y / (shiftZ P Ka Kb Kc Kd).q)
      (fun y => IPoly.ev (shiftZ P Ka Kb Kc Kd).B2 y / (shiftZ P Ka Kb Kc Kd).q)
      ((shiftZ P Ka Kb Kc Kd).Lz / (shiftZ P Ka Kb Kc Kd).q) hq0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl hd hE lA lB1 lB2 hD
      hsum hcv s ⟨hs0, hs1⟩
    rw [hyx, hax] at key
    simp only [shiftZ, IPoly.ev_add, IPoly.ev_smul, IPoly.ev_cons, IPoly.ev_nil] at key
    have hq' : (Kd : ℝ) * P.q ≠ 0 := (mul_pos hKR hqR).ne'
    rw [h.hA, h.hB1, h.hL]
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
    · push_cast; field_simp; ring
    · push_cast; field_simp
  | [], _ => simp [edgeOK] at he
  | [_], _ => simp [edgeOK] at he
  | _ :: _ :: _ :: _, _ => simp [edgeOK] at he
  | [_, _], [] => simp [edgeOK] at he
  | [_, _], [_] => simp [edgeOK] at he
  | [_, _], _ :: _ :: _ :: _ => simp [edgeOK] at he

/-! ### Cells -/

/-- The checks of one cell: `x₁ < x₂`, its branches, `K/K_d = N · affSum`, both edges. -/
def cellOK (P : PairRowZ) (N : ℕ) (ks : List CntQ) (n : ℚ) (c : CellQ) : Bool :=
  decide (c.x1 < c.x2) && allOK c ks c.br && decide (0 < c.Kd) &&
    decide ((c.Ka : ℚ) / c.Kd = n * (affSum ks c.br).1) &&
    decide ((c.Kb : ℚ) / c.Kd = n * (affSum ks c.br).2.1) &&
    decide ((c.Kc : ℚ) / c.Kd = n * (affSum ks c.br).2.2) &&
    edgeOK P N c.Ka c.Kb c.Kc c.Kd c.x1 c.x2 c.s1 c.t1 c.e1 &&
    edgeOK P N c.Ka c.Kb c.Kc c.Kd c.x1 c.x2 c.s2 c.t2 c.e2

/-- **One cell.** -/
theorem cell_le {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (ks : List CntQ) {n : ℚ} (hn : 0 ≤ n) {c : CellQ} (hc : cellOK P N ks n c = true) {x u : ℝ}
    (hx1 : (c.x1 : ℝ) ≤ x) (hx2 : x ≤ c.x2) (hs : anyStrict ks c.br = true → (c.x1 : ℝ) < x)
    (hu1 : (c.s1 : ℝ) * x + c.t1 ≤ u) (hu2 : u ≤ (c.s2 : ℝ) * x + c.t2) :
    A x + B1 x * u - n * jSum ks x u ≤ L := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hx, hall⟩, hKd⟩, hKa⟩, hKb⟩, hKc⟩, he1⟩, he2⟩ := hc
  have hKR : (0 : ℝ) < c.Kd := by exact_mod_cast hKd
  have eKa : (c.Ka : ℝ) / c.Kd = n * (affSum ks c.br).1 := by exact_mod_cast hKa
  have eKb : (c.Kb : ℝ) / c.Kd = n * (affSum ks c.br).2.1 := by exact_mod_cast hKb
  have eKc : (c.Kc : ℝ) / c.Kd = n * (affSum ks c.br).2.2 := by exact_mod_cast hKc
  have hJ := affSum_le c ks c.br hall hx1 hx2 hs hu1 hu2
  have hT := Cells.le_of_trap_edges (P := fun x => A x - (c.Ka * x + c.Kc) / c.Kd)
    (Q := fun x => B1 x - c.Kb / c.Kd) (L := L) (x1 := c.x1) (x2 := c.x2)
    (edge_le h hKd hx he1) (edge_le h hKd hx he2) hx1 hx2 hu1 hu2
  have hnR : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : ((c.Ka : ℝ) * x + c.Kc) / c.Kd = c.Ka / c.Kd * x + c.Kc / c.Kd := by
    field_simp
  rw [e1, eKa, eKc, eKb] at hT
  nlinarith [mul_le_mul_of_nonneg_left hJ hnR]

/-! ### Strips -/

/-- A strip `x₁ < x ≤ x₂` and its cells, lowest first. -/
structure StripQ where
  /-- Left end. -/
  x1 : ℚ
  /-- Right end. -/
  x2 : ℚ
  /-- The cells. -/
  cells : List CellQ

/-- Consecutive cells share a line, the first starts at `lo`, the last ends at `top`. -/
def chainOK (top : ℚ × ℚ) : ℚ × ℚ → List CellQ → Bool
  | _, [] => false
  | lo, [c] => decide (c.s1 = lo.1) && decide (c.t1 = lo.2) && decide (c.s2 = top.1) &&
      decide (c.t2 = top.2)
  | lo, c :: c' :: cs => decide (c.s1 = lo.1) && decide (c.t1 = lo.2) &&
      chainOK top (c.s2, c.t2) (c' :: cs)

theorem chain_mem (top : ℚ × ℚ) : ∀ (lo : ℚ × ℚ) (cs : List CellQ), chainOK top lo cs = true →
    ∀ {x u : ℝ}, (lo.1 : ℝ) * x + lo.2 ≤ u → u ≤ (top.1 : ℝ) * x + top.2 →
      ∃ c ∈ cs, (c.s1 : ℝ) * x + c.t1 ≤ u ∧ u ≤ (c.s2 : ℝ) * x + c.t2
  | _, [], h, _, _, _, _ => by simp [chainOK] at h
  | lo, [c], h, x, u, h1, h2 => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h
    exact ⟨c, List.mem_singleton_self c, by rw [e1, e2]; exact h1, by rw [e3, e4]; exact h2⟩
  | lo, c :: c' :: cs, h, x, u, h1, h2 => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨e1, e2⟩, hr⟩ := h
    by_cases hu : u ≤ (c.s2 : ℝ) * x + c.t2
    · exact ⟨c, List.mem_cons_self, by rw [e1, e2]; exact h1, hu⟩
    · obtain ⟨c'', hm, hc⟩ := chain_mem top (c.s2, c.t2) (c' :: cs) hr (le_of_lt (not_le.mp hu))
        h2
      exact ⟨c'', List.mem_cons_of_mem c hm, hc⟩

/-- The domain's lower line in the strip: `u = 0`, or `u = (x − b₀)/b_s` (`b_s > 0`). -/
def bottomOK (b0 bs : ℚ) (lo : ℚ × ℚ) : Bool :=
  (decide (lo.1 = 0) && decide (lo.2 = 0)) ||
    (decide (0 < bs) && decide (lo.1 = 1 / bs) && decide (lo.2 = -b0 / bs))

theorem bottom_le {b0 bs : ℚ} {lo : ℚ × ℚ} (h : bottomOK b0 bs lo = true) {x u : ℝ} (hu : 0 ≤ u)
    (hx : x ≤ b0 + bs * u) : (lo.1 : ℝ) * x + lo.2 ≤ u := by
  simp only [bottomOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨e1, e2⟩ | ⟨⟨hb, e1⟩, e2⟩
  · rw [e1, e2]; simpa using hu
  · have hbR : (0 : ℝ) < bs := by exact_mod_cast hb
    rw [e1, e2]; push_cast
    have : (1 / (bs : ℝ)) * x + -(b0 : ℝ) / bs = (x - b0) / bs := by field_simp; ring
    rw [this, div_le_iff₀ hbR]; linarith

/-- The strips from `a`, the first one (`first`) closed on the left, cover `[a, xmax]`, each a
chain of cells with the strip's ends, no strict branch in the first strip. The cells' own checks
(`cellOK`) are a separate hypothesis, so that they can be checked strip by strip. -/
def stripsOK (P : PairRowZ) (N : ℕ) (ks : List CntQ) (n h b0 bs xmax : ℚ) :
    ℚ → Bool → List StripQ → Bool
  | a, first, [] => !first && decide (xmax ≤ a)
  | a, first, st :: sts => decide (st.x1 = a) &&
      (match st.cells with
        | [] => false
        | c :: _ => bottomOK b0 bs (c.s1, c.t1) && chainOK (0, h) (c.s1, c.t1) st.cells) &&
      st.cells.all (fun c => decide (c.x1 = st.x1) && decide (c.x2 = st.x2) &&
        (!first || !anyStrict ks c.br)) &&
      stripsOK P N ks n h b0 bs xmax st.x2 false sts

theorem strips_le {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (hR : RowEnc P N A B1 B2 L)
    (ks : List CntQ) {n h b0 bs xmax : ℚ} (hn : 0 ≤ n) :
    ∀ (a : ℚ) (first : Bool) (sts : List StripQ),
      stripsOK P N ks n h b0 bs xmax a first sts = true →
      List.Forall (fun st => ∀ c ∈ st.cells, cellOK P N ks n c = true) sts → ∀ {x u : ℝ},
      ((a : ℝ) < x ∨ (x = a ∧ first = true)) → x ≤ xmax → 0 ≤ u → u ≤ h → x ≤ b0 + bs * u →
      A x + B1 x * u - n * jSum ks x u ≤ L
  | a, first, [], hok, _, x, u, hx, hxm, _, _, _ => by
    simp only [stripsOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    obtain ⟨hf, hm⟩ := hok
    rcases hx with hx | ⟨_, hf'⟩
    · have : (xmax : ℝ) ≤ a := by exact_mod_cast hm
      linarith
    · rw [hf] at hf'; exact absurd hf' (by simp)
  | a, first, st :: sts, hok, hcl, x, u, hx, hxm, hu0, hu1, hxu => by
    rw [List.forall_cons] at hcl
    simp only [stripsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨⟨⟨ha, hch⟩, hall⟩, hrest⟩ := hok
    by_cases hx2 : x ≤ st.x2
    · obtain ⟨c0, cs, hcs⟩ : ∃ c0 cs, st.cells = c0 :: cs := by
        cases e : st.cells with
        | nil => rw [e] at hch; simp at hch
        | cons c0 cs => exact ⟨c0, cs, rfl⟩
      rw [hcs] at hch
      simp only [Bool.and_eq_true] at hch
      obtain ⟨hb, hc⟩ := hch
      have hlo := bottom_le hb hu0 hxu
      obtain ⟨c, hcm, hc1, hc2⟩ := chain_mem (0, h) _ (c0 :: cs) hc hlo (by simpa using hu1)
      rw [← hcs] at hcm
      have hcc := hall c hcm
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcc
      obtain ⟨⟨e1, e2⟩, hst⟩ := hcc
      have hcell := hcl.1 c hcm
      have hxa : (a : ℝ) ≤ x := by rcases hx with hx | ⟨hx, _⟩ <;> [exact hx.le; exact hx.ge]
      refine cell_le hR ks hn hcell (by rw [e1, ha]; exact hxa) (by rw [e2]; exact hx2) ?_ hc1 hc2
      intro hs
      rcases hx with hx | ⟨_, hf⟩
      · rw [e1, ha]; exact hx
      · rcases hst with hst | hst
        · rw [hf] at hst; exact absurd hst (by simp)
        · rw [hst] at hs; exact absurd hs (by simp)
    · exact strips_le hR ks hn st.x2 false sts hrest hcl.2 (Or.inl (lt_of_not_ge hx2)) hxm hu0 hu1 hxu

/-- **The pole pair row with its counts on its whole domain**, from `stripsOK` from `-1` with
`xmax = b₀ + b_s h` and `b_s ≥ 0`. -/
theorem bound_of_strips {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ}
    (hR : RowEnc P N A B1 B2 L) (ks : List CntQ) {n h b0 bs : ℚ} (hn : 0 ≤ n) (hbs : 0 ≤ bs)
    (sts : List StripQ) (hok : stripsOK P N ks n h b0 bs (b0 + bs * h) (-1) true sts = true)
    (hcs : List.Forall (fun st => ∀ c ∈ st.cells, cellOK P N ks n c = true) sts)
    {x u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ h) (hx0 : -1 ≤ x) (hx1 : x ≤ b0 + bs * u) :
    A x + B1 x * u - n * jSum ks x u ≤ L := by
  have hbsR : (0 : ℝ) ≤ bs := by exact_mod_cast hbs
  refine strips_le hR ks hn (-1) true sts hok hcs ?_ ?_ hu0 hu1 hx1
  · rcases eq_or_lt_of_le hx0 with e | e
    · exact Or.inr ⟨by rw [← e]; push_cast; ring, rfl⟩
    · exact Or.inl (by push_cast; exact e)
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left hu1 hbsR]

end D4Packing.CasePairs.T2d.CountCut
