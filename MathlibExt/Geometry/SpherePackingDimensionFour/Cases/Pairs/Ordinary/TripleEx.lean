/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.FileData
public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHom
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Bounds

/-!
# The triple rows of a file on the charts, as expressions

A triple row of the bridge (`rowT S fd M t`, the main part `mainT` of `G3` plus the moved terms
`movT`) is written for the tables `FileTab` of a deposit file as an expression `QE` with rational
constants in three variables, built along the row's own structure (sums over the six orders, the
two states and the degrees, the blocks of `F_{α,r,k}` in Horner form, `H_k` by its three-term
recurrence), never expanded. `QE.toEx` writes it as an expression `Ex` of the Kronecker binding
(`PackedBernsteinHom`), whose constants are `n / ∏ Pⱼ ^ kⱼ`.

On the chart `(F, J)` of `Charts.TripleCharts` the free marks are `u_a = h_a z_i`, the cosines of
`J` are at their caps and the others are `−1 + z_j (cap + 1)` (`chartU`, `chartX`). Main results:

* `sum_pieces`: the pieces of the row (`pieces`: the moved terms with the bound `L`, then one piece
  for each order `σ` and state `α`) add up to `L − rowT` at any arguments.
* `tripleCharts_of`: `TripleCharts` holds once, on every chart, `R ≤ L` at the chart's point for
  every `z` in the unit cube where the Gram determinant is `≥ 0`.
* `tripleCharts_rowT`: the chart conditions of a triple row of the file from the sums of its
  pieces on the charts; `tripleCharts_mono` moves them from the file's box to a smaller one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ordinary.TripleEx

open Finset D4Packing.MarkedBridge D4Packing.Marked PackedBernstein.Hom
open scoped Classical

/-! ## Expressions with rational constants -/

/-- An expression in three variables with rational constants. -/
inductive QE where
  | q (r : ℚ)
  | v (i : ℕ)
  | add (a b : QE)
  | mul (a b : QE)

namespace QE

/-- The variable `i` (indices past `2` stand for `2`, as in `Ex`). -/
noncomputable def zv (z : Fin 3 → ℝ) (i : ℕ) : ℝ := if i = 0 then z 0 else if i = 1 then z 1 else z 2

/-- The value at `z`. -/
noncomputable def ev (z : Fin 3 → ℝ) : QE → ℝ
  | .q r => (r : ℝ)
  | .v i => zv z i
  | .add a b => a.ev z + b.ev z
  | .mul a b => a.ev z * b.ev z

/-- The sum of a list of expressions (no extra node for one summand). -/
def sumL : List QE → QE
  | [] => .q 0
  | [a] => a
  | a :: b :: l => .add a (sumL (b :: l))

/-- Horner form `c₀ + x (c₁ + x (c₂ + ⋯))` (no extra node at the end). -/
def horner (x : QE) : List QE → QE
  | [] => .q 0
  | [a] => a
  | a :: b :: l => .add a (.mul x (horner x (b :: l)))

theorem ev_sumL (z : Fin 3 → ℝ) : ∀ l : List QE, (sumL l).ev z = (l.map (ev z)).sum
  | [] => by simp [sumL, ev]
  | [a] => by simp [sumL]
  | a :: b :: l => by
    rw [sumL, ev, ev_sumL z (b :: l)]
    simp

theorem ev_horner_cons (z : Fin 3 → ℝ) (x a : QE) (l : List QE) :
    (horner x (a :: l)).ev z = a.ev z + x.ev z * (horner x l).ev z := by
  rcases l with _ | ⟨b, l⟩
  · simp [horner, ev]
  · rfl

theorem ev_horner_ofFn (z : Fin 3 → ℝ) (x : QE) :
    ∀ (n : ℕ) (f : Fin n → QE),
      (horner x (List.ofFn f)).ev z = ∑ i : Fin n, (f i).ev z * x.ev z ^ (i : ℕ)
  | 0, f => by simp [horner, ev]
  | n + 1, f => by
    rw [List.ofFn_succ, ev_horner_cons, ev_horner_ofFn z x n, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem ev_horner_map (z : Fin 3 → ℝ) (x : QE) :
    ∀ l : List ℚ, (horner x (l.map QE.q)).ev z = QPoly.ev l (x.ev z)
  | [] => by simp [horner, ev]
  | a :: l => by
    rw [List.map_cons, ev_horner_cons, ev_horner_map z x l]
    simp [ev]

/-! ### Writing the constants as `n / ∏ Pⱼ ^ kⱼ` -/

/-- The multiplicity of `p` in `d` (at most `f`) and the rest. -/
def vcount (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, d => (0, d)
  | f + 1, d =>
    if 1 < p ∧ d % p = 0 then ((vcount p f (d / p)).1 + 1, (vcount p f (d / p)).2) else (0, d)

/-- The exponents of `d` along `P`, greedily. -/
def vals : List ℕ → ℕ → List ℕ
  | [], _ => []
  | p :: P, d => (vcount p 64 d).1 :: vals P (vcount p 64 d).2

/-- The constant `r` as `num / ∏ Pⱼ ^ kⱼ`. -/
def qe (P : List ℕ) (r : ℚ) : Ex := .c r.num (vals P r.den)

/-- The encoding of `r` is exact: `∏ Pⱼ ^ kⱼ` is the denominator. -/
def qok (P : List ℕ) (r : ℚ) : Bool := kf P (vals P r.den) == (r.den : ℤ)

/-- The expression `Ex` of the binding. -/
def toEx (P : List ℕ) : QE → Ex
  | .q r => qe P r
  | .v i => .v i
  | .add a b => .add (toEx P a) (toEx P b)
  | .mul a b => .mul (toEx P a) (toEx P b)

/-- Every constant is encoded exactly. -/
def ok (P : List ℕ) : QE → Bool
  | .q r => qok P r
  | .v _ => true
  | .add a b => ok P a && ok P b
  | .mul a b => ok P a && ok P b

theorem ev_v (P : List ℕ) (z : Fin 3 → ℝ) (i : ℕ) : Ex.ev P z (.v i) = zv z i := by
  rcases i with _ | _ | i <;> simp [Ex.ev, zv]

theorem ev_toEx (P : List ℕ) (z : Fin 3 → ℝ) :
    ∀ e : QE, ok P e = true → Ex.ev P z (toEx P e) = e.ev z
  | .q r, h => by
    simp only [ok, qok, beq_iff_eq] at h
    simp only [toEx, qe, Ex.ev, ev, h]
    push_cast
    exact (Rat.cast_def r).symm
  | .v i, _ => by simp only [toEx, ev]; exact ev_v P z i
  | .add a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    simp only [toEx, Ex.ev, ev, ev_toEx P z a h.1, ev_toEx P z b h.2]
  | .mul a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    simp only [toEx, Ex.ev, ev, ev_toEx P z a h.1, ev_toEx P z b h.2]

theorem vcount_one (p f : ℕ) : vcount p f 1 = (0, 1) := by
  rcases f with _ | f
  · rfl
  · simp only [vcount]
    split_ifs with h
    · exfalso; have := h.2; rw [Nat.mod_eq_of_lt h.1] at this; exact one_ne_zero this
    · rfl

theorem pscale_vals_one : ∀ P : List ℕ, pscale P [] (vals P 1) = 1
  | [] => rfl
  | p :: P => by simp [vals, vcount_one, pscale, pscale_vals_one P]

theorem ok_sumL (P : List ℕ) : ∀ l : List QE, (∀ e ∈ l, ok P e = true) → ok P (sumL l) = true
  | [], _ => by simp [sumL, ok, qok, kf, pscale_vals_one]
  | [a], h => by simpa [sumL] using h
  | a :: b :: l, h => by
    simp only [sumL, ok, Bool.and_eq_true]
    exact ⟨h a (by simp), ok_sumL P (b :: l) fun e he => h e (by simp_all)⟩

end QE

open QE

/-! ## The chart point -/

/-- The number of free marks of `F` before `a`: the variable of the free mark `a`. -/
def fidx (F : Fin 3 → Option Bool) (a : Fin 3) : ℕ :=
  ((List.finRange 3).filter fun b => decide (b < a ∧ F b = none)).length

/-- The number of free marks. -/
def nf (F : Fin 3 → Option Bool) : ℕ := ((List.finRange 3).filter fun b => decide (F b = none)).length

/-- The variable of a side `e` not in `J`: after the free marks, in order. -/
def sidx (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (e : Fin 3) : ℕ :=
  nf F + ((List.finRange 3).filter fun b => decide (b < e ∧ b ∉ J)).length

/-- The ends of the sides `01`, `02`, `12`. -/
def ends : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The mark `a` on the chart: `0`, `h_a`, or `h_a z_i` when it is free. -/
def chartU (hA : Fin 3 → ℚ) (F : Fin 3 → Option Bool) (a : Fin 3) : QE :=
  match F a with
  | some false => .q 0
  | some true => .q (hA a)
  | none => .mul (.q (hA a)) (.v (fidx F a))

/-- The cap of the side `e` at the chart's marks: `b_e + w_{e,i} u_i + w_{e,j} u_j`. -/
def capQ (hA : Fin 3 → ℚ) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (e : Fin 3) : QE :=
  .add (.add (.q (b e)) (.mul (.q (w e (ends e).1)) (chartU hA F (ends e).1)))
    (.mul (.q (w e (ends e).2)) (chartU hA F (ends e).2))

/-- The cosine of the side `e` on the chart: its cap on `J`, else `−1 + z_j (cap + 1)`. -/
def chartX (hA : Fin 3 → ℚ) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (J : Finset (Fin 3)) (e : Fin 3) : QE :=
  if e ∈ J then capQ hA b w F e
  else .add (.q (-1)) (.mul (.v (sidx F J e)) (.add (capQ hA b w F e) (.q 1)))

/-- The slopes in the layout of `Charts.triW`: the weights of the two ends of each side. -/
def wrow (w01 w10 w02 w20 w12 w21 : ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![w01, w10, 0], ![w02, 0, w20], ![0, w12, w21]]

theorem fidx_inj : ∀ (F : Fin 3 → Option Bool) (a a' : Fin 3), F a = none → F a' = none →
    fidx F a = fidx F a' → a = a' := by decide

theorem fidx_lt : ∀ (F : Fin 3 → Option Bool) (a : Fin 3), F a = none → fidx F a < nf F := by
  decide

theorem sidx_inj : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (e e' : Fin 3), e ∉ J →
    e' ∉ J → sidx F J e = sidx F J e' → e = e' := by decide

theorem sidx_lt : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = Charts.nfree F →
    ∀ e, e ∉ J → sidx F J e < 3 := by decide

theorem nf_le (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (e : Fin 3) : nf F ≤ sidx F J e :=
  Nat.le_add_right _ _

theorem zv_eq (z : Fin 3 → ℝ) (i : Fin 3) : zv z i = z i := by
  fin_cases i <;> simp [zv]

theorem nf_le_three : ∀ F : Fin 3 → Option Bool, nf F ≤ 3 := by decide

theorem fidx_lt_three (F : Fin 3 → Option Bool) (a : Fin 3) (h : F a = none) : fidx F a < 3 :=
  lt_of_lt_of_le (fidx_lt F a h) (nf_le_three F)

/-- The chart variables of a point `(x, u)`: `u_a / h_a` at the variable of a free mark `a`,
`(x_e + 1) / (cap_e + 1)` at the variable of a side `e ∉ J`. -/
noncomputable def zOf (hA : Fin 3 → ℝ) (capR : Fin 3 → ℝ) (F : Fin 3 → Option Bool)
    (J : Finset (Fin 3)) (x u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (∑ a, if F a = none ∧ fidx F a = i then u a / hA a else 0) +
    ∑ e, if e ∉ J ∧ sidx F J e = i then (x e + 1) / (capR e + 1) else 0

section zOf

variable (hA capR : Fin 3 → ℝ) (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (x u : Fin 3 → ℝ)

theorem zOf_free {a : Fin 3} (ha : F a = none) (i : Fin 3) (hi : fidx F a = i) :
    zOf hA capR F J x u i = u a / hA a := by
  unfold zOf
  rw [sum_eq_single a, ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, hi⟩), Fintype.sum_eq_zero, add_zero]
  · intro e
    rw [ite_eq_right_iff]
    rintro ⟨-, he⟩
    exfalso
    have := fidx_lt F a ha
    have := nf_le F J e
    omega
  · intro a' _ ha'
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exfalso
    exact ha' (fidx_inj F a' a h1 ha (by omega))
  · simp

theorem zOf_side {e : Fin 3} (he : e ∉ J) (i : Fin 3) (hi : sidx F J e = i) :
    zOf hA capR F J x u i = (x e + 1) / (capR e + 1) := by
  unfold zOf
  rw [Fintype.sum_eq_zero, zero_add, sum_eq_single e, ite_eq_left_of_eq_true _ _ (eq_true ⟨he, hi⟩)]
  · intro e' _ he'
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exfalso
    exact he' (sidx_inj F J e' e h1 he (by omega))
  · simp
  · intro a
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exfalso
    have := fidx_lt F a h1
    have := nf_le F J e
    omega

theorem zOf_mem (hu : ∀ a, 0 ≤ u a ∧ u a ≤ hA a) (hx : ∀ e, -1 ≤ x e ∧ x e ≤ capR e)
    (i : Fin 3) : zOf hA capR F J x u i ∈ Set.Icc 0 1 := by
  by_cases h1 : ∃ a, F a = none ∧ fidx F a = i
  · obtain ⟨a, ha, hi⟩ := h1
    rw [zOf_free hA capR F J x u ha i hi]
    obtain ⟨h0, h1⟩ := hu a
    exact ⟨div_nonneg h0 (h0.trans h1), div_le_one_of_le₀ h1 (h0.trans h1)⟩
  · by_cases h2 : ∃ e, e ∉ J ∧ sidx F J e = i
    · obtain ⟨e, he, hi⟩ := h2
      rw [zOf_side hA capR F J x u he i hi]
      obtain ⟨h0, h1⟩ := hx e
      exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith)
        (by linarith)⟩
    · push Not at h1 h2
      have : zOf hA capR F J x u i = 0 := by
        unfold zOf
        rw [Fintype.sum_eq_zero, Fintype.sum_eq_zero, add_zero]
        · intro e; rw [ite_eq_right_iff]; rintro ⟨h, h'⟩; exact absurd h' (h2 e h)
        · intro a; rw [ite_eq_right_iff]; rintro ⟨h, h'⟩; exact absurd h' (h1 a h)
      rw [this]; exact ⟨le_refl _, zero_le_one⟩

end zOf

theorem ev_chartU (hA : Fin 3 → ℚ) (F : Fin 3 → Option Bool) (z : Fin 3 → ℝ) (a : Fin 3) :
    (chartU hA F a).ev z = match F a with
      | some false => 0
      | some true => (hA a : ℝ)
      | none => (hA a : ℝ) * zv z (fidx F a) := by
  unfold chartU
  rcases F a with _ | _ | _ <;> simp [ev]

theorem ev_capQ (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (z : Fin 3 → ℝ) (e : Fin 3) :
    (capQ hA b w F e).ev z = (b e : ℝ) + (w e (ends e).1 : ℝ) * (chartU hA F (ends e).1).ev z
      + (w e (ends e).2 : ℝ) * (chartU hA F (ends e).2).ev z := by
  simp [capQ, ev]

theorem ev_chartX (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (J : Finset (Fin 3)) (z : Fin 3 → ℝ) (e : Fin 3) :
    (chartX hA b w F J e).ev z = if e ∈ J then (capQ hA b w F e).ev z
      else -1 + zv z (sidx F J e) * ((capQ hA b w F e).ev z + 1) := by
  unfold chartX
  split_ifs <;> simp [ev]

/-- The cap of `Charts` with the slopes `triW` is the two-term cap of `capQ`. -/
theorem cap_triW (b : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (e : Fin 3) :
    Charts.cap b (Charts.triW (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1) (w 2 2)) u e =
      b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2 := by
  fin_cases e <;> simp [Charts.cap, Charts.triW, ends, Fin.sum_univ_three] <;> ring

/-- **The chart conditions from the chart variables.** If on every chart `(F, J)` the row is at
most `L` at the chart's point for every `z` in the unit cube where the Gram determinant is `≥ 0`,
the chart conditions `TripleCharts` hold. -/
theorem tripleCharts_of (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = Charts.nfree F →
      ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
        0 ≤ Charts.gram (fun e => (chartX hA b w F J e).ev z) →
          R ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
            ((chartX hA b w F J 2).ev z) ((chartU hA F 0).ev z) ((chartU hA F 1).ev z)
            ((chartU hA F 2).ev z) ≤ L) :
    Charts.TripleCharts (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0) (w 1 2)
      (w 2 1) (w 2 2) L R := by
  intro F J hJ p hp hg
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
  have hcap : ∀ e, Charts.cap bR (Charts.triW (wR 0 0) (wR 0 1) (wR 1 0) (wR 1 2) (wR 2 1)
      (wR 2 2)) p.2 e = capR e := fun e => cap_triW bR wR p.2 e
  have hx' : ∀ e, -1 ≤ p.1 e ∧ p.1 e ≤ capR e := fun e => by rw [← hcap]; exact hx e
  set z := zOf hR capR F J p.1 p.2
  have hzU : ∀ a, (chartU hA F a).ev z = p.2 a := by
    intro a
    rw [ev_chartU]
    rcases hFa : F a with _ | _ | _
    · simp only
      have hl := fidx_lt_three F a hFa
      have : zv z (fidx F a) = z ⟨fidx F a, hl⟩ := by
        have := zv_eq z ⟨fidx F a, hl⟩; simpa using this
      rw [this, show z ⟨fidx F a, hl⟩ = p.2 a / hR a from
        zOf_free hR capR F J p.1 p.2 hFa _ rfl]
      obtain ⟨h0, h1⟩ := hu a
      by_cases hz : hR a = 0
      · simp only [hR] at hz h1 ⊢; rw [hz] at h1 ⊢; simp; linarith
      · simp only [hR] at hz ⊢; field_simp
    · simp only; exact (hF0 a hFa).symm
    · simp only; exact (hF1 a hFa).symm
  have hzX : ∀ e, (chartX hA b w F J e).ev z = p.1 e := by
    intro e
    have hc : (capQ hA b w F e).ev z = capR e := by
      rw [ev_capQ, hzU, hzU]
    rw [ev_chartX, hc]
    split_ifs with he
    · rw [hJp e he, hcap]
    · have hl := sidx_lt F J hJ e he
      have : zv z (sidx F J e) = z ⟨sidx F J e, hl⟩ := by
        have := zv_eq z ⟨sidx F J e, hl⟩; simpa using this
      rw [this, show z ⟨sidx F J e, hl⟩ = (p.1 e + 1) / (capR e + 1) from
        zOf_side hR capR F J p.1 p.2 he _ rfl]
      obtain ⟨h0, h1⟩ := hx' e
      by_cases hz : capR e + 1 = 0
      · rw [hz, div_zero, zero_mul]; linarith
      · field_simp; ring
  have hz : ∀ i, z i ∈ Set.Icc 0 1 := zOf_mem hR capR F J p.1 p.2 hu hx'
  have key := H F J hJ z hz (by
    have : (fun e => (chartX hA b w F J e).ev z) = p.1 := funext hzX
    rw [this]; exact hg)
  rwa [hzX, hzX, hzX, hzU, hzU, hzU] at key

end D4Packing.CasePairs.Ordinary.TripleEx
