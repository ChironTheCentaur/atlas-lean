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
noncomputable def zv (z : Fin 3 → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then z 0 else if i = 1 then z 1 else z 2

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
def nf (F : Fin 3 → Option Bool) : ℕ :=
  ((List.finRange 3).filter fun b => decide (F b = none)).length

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

/-! ## The triple row of a file as pieces -/

/-- `1` or `0`, in `ℚ`. -/
def indQ (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

theorem ind_eq (p : Prop) [Decidable p] : ind p = ((indQ p : ℚ) : ℝ) := by
  unfold ind indQ; split_ifs <;> simp

/-- The value of a list of three expressions at `i`. -/
theorem ev_vec3 (z : Fin 3 → ℝ) (A B D : QE) (i : Fin 3) :
    (![A, B, D] i).ev z = ![A.ev z, B.ev z, D.ev z] i := by
  fin_cases i <;> rfl

/-- The cosine of the side `{p, q}` of a triple, for expressions. -/
def sd3Q (X Y Z : QE) : Fin 3 → Fin 3 → QE
  | 0, 1 => X | 1, 0 => X | 0, 2 => Y | 2, 0 => Y | _, _ => Z

theorem ev_sd3Q (z : Fin 3 → ℝ) (X Y Z : QE) (i j : Fin 3) :
    (sd3Q X Y Z i j).ev z = sd3 (X.ev z) (Y.ev z) (Z.ev z) i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `z − xy`. -/
def zxyQ (X Y Z : QE) : QE := .add Z (.mul (.q (-1)) (.mul X Y))

/-- `(1 − x²)(1 − y²)`. -/
def oxyQ (X Y : QE) : QE :=
  .mul (.add (.q 1) (.mul (.q (-1)) (.mul X X))) (.add (.q 1) (.mul (.q (-1)) (.mul Y Y)))

/-- `(H_k, H_{k+1})` by the three-term recurrence. -/
def HP (X Y Z : QE) : ℕ → QE × QE
  | 0 => (.q 1, zxyQ X Y Z)
  | k + 1 => ((HP X Y Z k).2,
      .mul (.q (1 / (k + 2 : ℚ)))
        (.add (.mul (.mul (.q (2 * k + 3)) (zxyQ X Y Z)) (HP X Y Z k).2)
          (.mul (.mul (.q (-(k + 1 : ℚ))) (oxyQ X Y)) (HP X Y Z k).1)))

theorem ev_HP (z : Fin 3 → ℝ) (X Y Z : QE) : ∀ k,
    (HP X Y Z k).1.ev z = D4Packing.Engine.Hk k (X.ev z) (Y.ev z) (Z.ev z) ∧
      (HP X Y Z k).2.ev z = D4Packing.Engine.Hk (k + 1) (X.ev z) (Y.ev z) (Z.ev z)
  | 0 => by
    refine ⟨by simp [HP, ev, D4Packing.Engine.Hk_zero], ?_⟩
    simp only [HP, zxyQ, ev]; rw [D4Packing.Engine.Hk_one]; push_cast; ring
  | k + 1 => by
    obtain ⟨h1, h2⟩ := ev_HP z X Y Z k
    refine ⟨h2, ?_⟩
    have hr := D4Packing.Engine.Hk_rec (k + 1) (X.ev z) (Y.ev z) (Z.ev z)
    simp only [Nat.add_sub_cancel] at hr
    simp only [HP, zxyQ, oxyQ, ev, h1, h2]
    have hk : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have e : D4Packing.Engine.Hk (k + 1 + 1) (X.ev z) (Y.ev z) (Z.ev z) =
        ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Z.ev z - X.ev z * Y.ev z) *
          D4Packing.Engine.Hk (k + 1) (X.ev z) (Y.ev z) (Z.ev z) -
          ((k + 1 : ℕ) : ℝ) * ((1 - X.ev z ^ 2) * (1 - Y.ev z ^ 2)) *
            D4Packing.Engine.Hk k (X.ev z) (Y.ev z) (Z.ev z)) / ((k + 1 + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hk, mul_comm]; exact hr
    rw [e]
    push_cast
    field_simp
    ring

variable {c : ℕ} (T : FileTab c) (ubar : Fin c → ℚ)

/-- The class size `n_r`. -/
def nQ (r : Fin c) : ℚ := (T.n.getD r 0 : ℚ)

/-- The number of ordered triples of points of the type `t`. -/
def cardQ (t : Fin c × Fin c × Fin c) : ℚ :=
  nQ T t.1 * (nQ T t.2.1 - indQ (t.1 = t.2.1)) *
    (nQ T t.2.2 - indQ (t.1 = t.2.2) - indQ (t.2.1 = t.2.2))

/-- The number of orders that keep the type `t`. -/
def mTQ (t : Fin c × Fin c × Fin c) : ℚ :=
  (perms3.map fun σ => indQ (![t.1, t.2.1, t.2.2] σ.1 = t.1 ∧ ![t.1, t.2.1, t.2.2] σ.2.1 = t.2.1 ∧
    ![t.1, t.2.1, t.2.2] σ.2.2 = t.2.2)).sum

/-- The weight `ω_α` at the mark `a` of class `r`: `1 − a/ū_r` or `a`. -/
def omQ (α : Fin 2) (r : Fin c) (a : QE) : QE :=
  if α = 0 then .add (.q 1) (.mul (.q (-(1 / ubar r))) a) else a

/-- The block of `F_{α,r,k}` between the classes `s` and `t` at the cosines `X`, `Y`
(Horner in both). -/
def bilQ (α : Fin 2) (r : Fin c) (k : ℕ) (s t : Fin c) (X Y : QE) : QE :=
  horner X (List.ofFn fun t1 : Fin (D4Packing.Engine.blen (T.fd.deg α r s) k) =>
    horner Y (List.ofFn fun t2 : Fin (D4Packing.Engine.blen (T.fd.deg α r t) k) =>
      .q (T.fd.F α r k (some (s, t1)) (some (t, t2)))))

/-- The part of state `α` of `G3` at the classes `r, s, t`, cosines `X, Y, Z` and mark `a`. -/
def G3Q (α : Fin 2) (r s t : Fin c) (X Y Z a : QE) : QE :=
  sumL ((List.range (T.fd.nr α r)).map fun k =>
    .mul (omQ ubar α r a) (.mul (bilQ T α r k s t X Y) (HP X Y Z k).1))

/-- The root piece of the order `σ` and the state `α`: `−(N/m) · G3_α ∘ σ`. -/
def rootQ (t : Fin c × Fin c × Fin c) (σ : Fin 3 × Fin 3 × Fin 3) (α : Fin 2)
    (X Y Z A B D : QE) : QE :=
  .mul (.q (-(cardQ T t / mTQ t)))
    (G3Q T ubar α (![t.1, t.2.1, t.2.2] σ.1) (![t.1, t.2.1, t.2.2] σ.2.1)
      (![t.1, t.2.1, t.2.2] σ.2.2) (sd3Q X Y Z σ.1 σ.2.1) (sd3Q X Y Z σ.1 σ.2.2)
      (sd3Q X Y Z σ.2.1 σ.2.2) (![A, B, D] σ.1))

/-- The margin `μ_{t,r}`. -/
def margQ (t : Fin c × Fin c × Fin c) (r : Fin c) : ℚ := (T.marg.lookup (t, r)).getD 0

/-- The number of positions of `t` of class `q`. -/
def cntCQ (t : Fin c × Fin c × Fin c) (q : Fin c) : ℚ :=
  indQ (t.1 = q) + indQ (t.2.1 = q) + indQ (t.2.2 = q)

/-- The number of sides of `t` of type `p`. -/
def cntSQ (t : Fin c × Fin c × Fin c) (p : Fin c × Fin c) : ℚ :=
  indQ (sideT t 0 = p) + indQ (sideT t 1 = p) + indQ (sideT t 2 = p)

/-- The edge `E_p(y)`. -/
def edgeQ (p : Fin c × Fin c) (y : QE) : QE := horner y (((T.edge.lookup p).getD []).map .q)

/-- The flow `Φ_{t,p}(y, a, b)`. -/
def flowQ (t : Fin c × Fin c × Fin c) (p : Fin c × Fin c) (y a b : QE) : QE :=
  .add (.add (horner y ((T.flowOf t p).1.map .q)) (.mul a (horner y ((T.flowOf t p).2.1.map .q))))
    (.mul b (horner y ((T.flowOf t p).2.2.map .q)))

/-- The part of the side `e` of the row `t` (`MoveData.sideTerm`). -/
def sideQ (t : Fin c × Fin c × Fin c) (e : Fin 3) (y a b cc : QE) : QE :=
  .mul (.q (1 / cntSQ t (sideT t e)))
    (.add (flowQ T t (sideT t e) y a b)
      (.mul (.mul (.q (nQ T (thirdT t e) - indQ ((sideT t e).1 = thirdT t e)
          - indQ ((sideT t e).2 = thirdT t e))) (edgeQ T (sideT t e) y)) cc))

/-- The moved piece: `L` minus the moved terms of the row `t`. -/
def movedQ (t : Fin c × Fin c × Fin c) (L : ℚ) (X Y Z A B D : QE) : QE :=
  sumL [.q L, .mul (.q (margQ T t t.1 / cntCQ t t.1)) A,
    .mul (.q (margQ T t t.2.1 / cntCQ t t.2.1)) B,
    .mul (.q (margQ T t t.2.2 / cntCQ t t.2.2)) D, sideQ T t 0 X A B D, sideQ T t 1 Y A D B,
    sideQ T t 2 Z B D A]

/-- **The pieces of `L − rowT`**: the moved piece, then the root pieces of the six orders (in the
order of `perms3`), state `0` then state `1`. -/
def pieces (t : Fin c × Fin c × Fin c) (L : ℚ) (X Y Z A B D : QE) : List QE :=
  movedQ T t L X Y Z A B D ::
    perms3.flatMap fun σ => [rootQ T ubar t σ 0 X Y Z A B D, rootQ T ubar t σ 1 X Y Z A B D]


section Eval

variable {ι : Type} [Fintype ι] (S : System (Fin c) ι) (z : Fin 3 → ℝ)

theorem ev_bilQ (α : Fin 2) (r : Fin c) (k : ℕ) (s t : Fin c) (X Y : QE) :
    (bilQ T α r k s t X Y).ev z =
      ∑ t1 : Fin (D4Packing.Engine.blen (T.fd.deg α r s) k),
        ∑ t2 : Fin (D4Packing.Engine.blen (T.fd.deg α r t) k),
          X.ev z ^ (t1 : ℕ) *
            (Y.ev z ^ (t2 : ℕ) * (T.fd.F α r k (some (s, t1)) (some (t, t2)) : ℝ)) := by
  unfold bilQ
  rw [ev_horner_ofFn]
  refine sum_congr rfl fun t1 _ => ?_
  rw [ev_horner_ofFn, sum_mul]
  refine sum_congr rfl fun t2 _ => ?_
  simp only [ev]; push_cast; ring

omit [Fintype ι] in
theorem ev_G3Q (hh : ∀ r, S.h r = ubar r) (α : Fin 2) (r s t : Fin c) (X Y Z a : QE) :
    (G3Q T ubar α r s t X Y Z a).ev z =
      ∑ k ∈ range (T.fd.nr α r), om S α r (a.ev z) *
        ((∑ t1 : Fin (D4Packing.Engine.blen (T.fd.deg α r s) k),
          ∑ t2 : Fin (D4Packing.Engine.blen (T.fd.deg α r t) k),
            X.ev z ^ (t1 : ℕ) *
              (Y.ev z ^ (t2 : ℕ) * (T.fd.F α r k (some (s, t1)) (some (t, t2)) : ℝ)))
          * D4Packing.Engine.Hk k (X.ev z) (Y.ev z) (Z.ev z)) := by
  unfold G3Q
  rw [ev_sumL, List.map_map, list_range_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, ev, ev_bilQ, (ev_HP z X Y Z k).1]
  congr 1
  unfold omQ om
  split_ifs
  · simp only [ev, hh]; push_cast; ring
  · rfl

omit [Fintype ι] in
theorem ev_root_pair (hh : ∀ r, S.h r = ubar r) (t : Fin c × Fin c × Fin c)
    (σ : Fin 3 × Fin 3 × Fin 3) (X Y Z A B D : QE) :
    (rootQ T ubar t σ 0 X Y Z A B D).ev z + (rootQ T ubar t σ 1 X Y Z A B D).ev z =
      -((cardQ T t / mTQ t : ℚ) : ℝ) * termσ (T.fd.G3 S) t.1 t.2.1 t.2.2 (X.ev z) (Y.ev z) (Z.ev z)
        (A.ev z) (B.ev z) (D.ev z) σ := by
  simp only [rootQ, ev, ev_G3Q T ubar S z hh, ev_sd3Q, ev_vec3]
  simp only [termσ, FormData.G3, Fin.sum_univ_two]
  push_cast
  ring

theorem cm_eq (hn : ∀ r, ncl S.cls r = T.n.getD r 0) (t : Fin c × Fin c × Fin c) :
    ((cardQ T t / mTQ t : ℚ) : ℝ) =
      ((S.tripleTuples t.1 t.2.1 t.2.2).card : ℝ) / mT t.1 t.2.1 t.2.2 := by
  rw [card_tripleTuples, card_pairTuples, hn, hn, hn]
  simp only [cardQ, mTQ, nQ, mT, perms3, ind_eq]
  push_cast
  simp

theorem cntC_eq (t : Fin c × Fin c × Fin c) (q : Fin c) : cntC t q = (cntCQ t q : ℝ) := by
  unfold cntC cntCQ
  rw [Fin.sum_univ_three]
  change ind (t.1 = q) + ind (t.2.1 = q) + ind (t.2.2 = q) = _
  rw [ind_eq, ind_eq, ind_eq]
  push_cast; rfl

theorem cntS_eq (t : Fin c × Fin c × Fin c) (p : Fin c × Fin c) : cntS t p = (cntSQ t p : ℝ) := by
  unfold cntS cntSQ
  rw [Fin.sum_univ_three, ind_eq, ind_eq, ind_eq]
  push_cast; rfl

theorem ev_moved (hn : ∀ r, ncl S.cls r = T.n.getD r 0) (t : Fin c × Fin c × Fin c) (L : ℚ)
    (X Y Z A B D : QE) :
    (movedQ T t L X Y Z A B D).ev z =
      L - T.md.movT S t (X.ev z) (Y.ev z) (Z.ev z) (A.ev z) (B.ev z) (D.ev z) := by
  simp only [movedQ, ev_sumL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev, sideQ,
    flowQ, edgeQ, ev_horner_map, MoveData.movT, MoveData.sideTerm, FileTab.md, margQ, cntC_eq,
    cntS_eq, hn, nQ, ind_eq]
  push_cast
  ring

/-- **The pieces add up to `L − rowT`.** For a system with mark bounds `ū` and the file's class
sizes, the pieces of the triple row `t` sum, at any arguments, to `L` minus the bridge's row. -/
theorem sum_pieces (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (X Y Z A B D : QE) :
    ((pieces T ubar t L X Y Z A B D).map (ev z)).sum =
      L - rowT S T.fd T.md t (X.ev z) (Y.ev z) (Z.ev z) (A.ev z) (B.ev z) (D.ev z) := by
  rw [pieces, List.map_cons, List.sum_cons, list_sum_flatMap, ev_moved T S z hn]
  have h : (perms3.map fun σ => (([rootQ T ubar t σ 0 X Y Z A B D,
      rootQ T ubar t σ 1 X Y Z A B D]).map (ev z)).sum) =
      perms3.map fun σ => -((cardQ T t / mTQ t : ℚ) : ℝ) * termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
        (X.ev z) (Y.ev z) (Z.ev z) (A.ev z) (B.ev z) (D.ev z) σ := by
    refine List.map_congr_left fun σ _ => ?_
    rw [← ev_root_pair T ubar S z hh]
    simp
  rw [h, List.sum_map_mul_left, cm_eq T S hn]
  simp only [rowT, mainT]
  ring

end Eval

/-! ## The chart conditions of a triple row of the file -/

/-- The pieces of `L − rowT` on the chart `(F, J)` with the mark box `hA`, the caps `b`, `w`. -/
def rowPieces (t : Fin c × Fin c × Fin c) (L : ℚ) (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) : List QE :=
  pieces T ubar t L (chartX hA b w F J 0) (chartX hA b w F J 1) (chartX hA b w F J 2)
    (chartU hA F 0) (chartU hA F 1) (chartU hA F 2)

/-- The pieces as expressions of the binding, with their values. -/
theorem sum_toEx (P : List ℕ) (z : Fin 3 → ℝ) (l : List QE) (hl : l.all (ok P) = true) :
    (l.map fun e => Ex.ev P z (e.toEx P)).sum = (l.map (ev z)).sum := by
  congr 1
  refine List.map_congr_left fun e he => ev_toEx P z e ?_
  exact List.all_eq_true.mp hl e he

/-- **The chart conditions of a triple row of the file** on the box `hA`, from the sums of its
pieces on the charts. -/
theorem tripleCharts_rowT {ι : Type} [Fintype ι] (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = Charts.nfree F →
      ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
        0 ≤ Charts.gram (fun e => (chartX hA b w F J e).ev z) →
          0 ≤ ((rowPieces T ubar t L hA b w F J).map (ev z)).sum) :
    Charts.TripleCharts (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0) (w 1 2)
      (w 2 1) (w 2 2) L (rowT S T.fd T.md t) := by
  refine tripleCharts_of hA b w L _ fun F J hJ z hz hg => ?_
  have := H F J hJ z hz hg
  rw [rowPieces, sum_pieces T ubar S z hh hn] at this
  linarith

/-- The triple rows of a file are affine in the marks. -/
theorem rowT_affT {ι : Type} [Fintype ι] (S : System (Fin c) ι) (t : Fin c × Fin c × Fin c) :
    AffT (rowT S T.fd T.md t) := by
  have hfl : ∀ t p, AffP (T.md.flow t p) := fun t p =>
    ⟨fun y => QPoly.ev (T.flowOf t p).1 y, fun y => QPoly.ev (T.flowOf t p).2.1 y,
      fun y => QPoly.ev (T.flowOf t p).2.2 y, fun y a b => by simp only [FileTab.md]; ring⟩
  obtain ⟨A, B0, B1, B2, h1⟩ := mainT_affT S (T.fd.G3 S) (T.fd.G3_aff S) t.1 t.2.1 t.2.2
  obtain ⟨A', B0', B1', B2', h2⟩ := movT_affT T.md S hfl t
  exact ⟨fun X Y Z => A X Y Z + A' X Y Z, fun X Y Z => B0 X Y Z + B0' X Y Z,
    fun X Y Z => B1 X Y Z + B1' X Y Z, fun X Y Z => B2 X Y Z + B2' X Y Z,
    fun X Y Z a b d => by simp only [rowT, h1, h2]; ring⟩

/-- **Smaller mark boxes.** The chart conditions of a row affine in its marks on a box pass to
every smaller box with the same caps. -/
theorem tripleCharts_mono {h0 h1 h2 h0' h1' h2' b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hR : AffT R)
    (H : Charts.TripleCharts h0' h1' h2' b01 b02 b12 w01 w10 w02 w20 w12 w21 L R)
    (le0 : h0 ≤ h0') (le1 : h1 ≤ h1') (le2 : h2 ≤ h2') :
    Charts.TripleCharts h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R := by
  obtain ⟨A, B0, B1, B2, hR⟩ := hR
  intro F J _ p hp hg
  obtain ⟨⟨hu, hx⟩, -, -, -⟩ := hp
  have u0 := hu 0
  have u1 := hu 1
  have u2 := hu 2
  have x0 := hx 0
  have x1 := hx 1
  have x2 := hx 2
  simp only [Charts.cap, Charts.triW, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, add_zero] at u0 u1 u2 x0 x1 x2
  refine Charts.triple_le h0' h1' h2' b01 b02 b12 w01 w10 w02 w20 w12 w21 L R A B0 B1 B2 hR H
    _ _ _ _ _ _ ⟨u0.1, u0.2.trans le0⟩ ⟨u1.1, u1.2.trans le1⟩ ⟨u2.1, u2.2.trans le2⟩
    ⟨x0.1, by linarith [x0.2]⟩ ⟨x1.1, by linarith [x1.2]⟩ ⟨x2.1, by linarith [x2.2]⟩ ?_
  simpa [Charts.gram] using hg

end D4Packing.CasePairs.Ordinary.TripleEx
