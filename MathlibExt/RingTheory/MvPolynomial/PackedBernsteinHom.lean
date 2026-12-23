/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinFast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

/-!
# Root binding by one homogenised evaluation

The other root bindings of the packed engine (`bindLo`, `bindLoD`, `bindLoF`) need the polynomial
as a sum of products of univariate factors and convert every factor to the Bernstein basis. A
polynomial given as an expression (`Ex`: constants `n / ∏ⱼ Pⱼ ^ kⱼ`, three variables, sums and
products, shared subterms) is instead bound here by one evaluation of the expression, in
homogenised form, at one integer point.

`hv` evaluates an expression at `β` and carries the degree `d` it is homogenised to and the
exponents `ks` of the cleared denominator; `lift` raises both. For the expression `E`, the result
is the value at `(x, y) = (β, 1)` of a form `H` that is, in every coordinate `i`, homogeneous of
degree `dᵢ` in `(xᵢ, yᵢ)`, with integer coefficients `a_k` (`hp`, `hv_hp`), and with

`H(z, 1 - z) = ∏ⱼ Pⱼ ^ ksⱼ · E(z)`     (`evR_lift`).

So `a_k` is `C(n, k)` times the `k`-th Bernstein coefficient of `∏ Pⱼ ^ ksⱼ · E`, and at the
Kronecker point `βᵢ = 2 ^ (F · strideᵢ)` the base-`2 ^ F` digits of `H(β, 1)` (moved up by
`2 ^ (F - 1)`) are the `a_k`, provided `∑ |a_k| < 2 ^ (F - 1)`; that sum is at most the
evaluation of the expression with absolute constants at `β = 1` (`Ex.abs`, `sum_abs_le`).

`bindH` checks that bound, reads the digits and compares them, in natural numbers, with the
fields of a packed root `x`: `(xₘ − O) 2 ^ kp ≤ k! (n − k)! · a_k`. Main results:

* `bindH_spec`: if `bindH` accepts, the decoded fields of `x` are lower bounds of the real net
  `rH` (`k! (n − k)! a_k / 2 ^ kp`), whose Bernstein expansion is a positive multiple of the
  expression (`eval_bernsteinExpansion_rH`).
* `sound_pieces`: the expression split in pieces, each bound in its own declaration against its
  own root, the roots summed field by field (`sumOK`), and the engine's tree accepted: on the unit
  cube, wherever the Gram polynomial `G` is `≥ 0`, the sum of the pieces is `≥ 0`.
-/

@[expose] public section

namespace PackedBernstein.Hom

open MvPolynomial Finset

/-! ### The computation -/

/-- An expression in three variables with rational constants `n / ∏ⱼ Pⱼ ^ kⱼ`. Variables past
`2` stand for the variable `2`. -/
inductive Ex where
  | c (n : ℤ) (ks : List ℕ)
  | v (i : ℕ)
  | add (a b : Ex)
  | mul (a b : Ex)

/-- A homogenised value: `v = ∏ Pⱼ^ksⱼ · ∏ (1 + βᵢ)^dᵢ · E(β/(1+β))`. -/
structure HV where
  /-- the value -/
  v : ℤ
  /-- the exponents of the cleared denominator -/
  ks : List ℕ
  /-- the degree along coordinate `0` -/
  d0 : ℕ
  /-- the degree along coordinate `1` -/
  d1 : ℕ
  /-- the degree along coordinate `2` -/
  d2 : ℕ

/-- Entrywise maximum of exponent lists (missing entries are `0`). -/
def zmax : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l, b :: l' => max a b :: zmax l l'

/-- Entrywise sum of exponent lists (missing entries are `0`). -/
def zadd : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l, b :: l' => (a + b) :: zadd l l'

/-- Entrywise `≤` of exponent lists (missing entries are `0`). -/
def zle : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: l, [] => a == 0 && zle l []
  | a :: l, b :: l' => Nat.ble a b && zle l l'

/-- `∏ Pⱼ ^ (k'ⱼ − kⱼ)`. -/
def pscale : List ℕ → List ℕ → List ℕ → ℤ
  | p :: P, k :: ks, k' :: ks' => (p : ℤ) ^ (k' - k) * pscale P ks ks'
  | p :: P, [], k' :: ks' => (p : ℤ) ^ k' * pscale P [] ks'
  | _, _, _ => 1

/-- A homogenised value raised to the exponents `ks` and the degrees `d`. -/
def lift (P : List ℕ) (b0 b1 b2 : ℤ) (x : HV) (ks : List ℕ) (d0 d1 d2 : ℕ) : ℤ :=
  x.v * pscale P x.ks ks * (1 + b0) ^ (d0 - x.d0) * (1 + b1) ^ (d1 - x.d1) * (1 + b2) ^ (d2 - x.d2)

/-- The homogenised value of an expression at `β`. -/
def hv (P : List ℕ) (b0 b1 b2 : ℤ) : Ex → HV
  | .c n ks => ⟨n, ks, 0, 0, 0⟩
  | .v 0 => ⟨b0, [], 1, 0, 0⟩
  | .v 1 => ⟨b1, [], 0, 1, 0⟩
  | .v _ => ⟨b2, [], 0, 0, 1⟩
  | .add a b =>
    let x := hv P b0 b1 b2 a
    let y := hv P b0 b1 b2 b
    let ks := zmax x.ks y.ks
    let d0 := max x.d0 y.d0
    let d1 := max x.d1 y.d1
    let d2 := max x.d2 y.d2
    ⟨lift P b0 b1 b2 x ks d0 d1 d2 + lift P b0 b1 b2 y ks d0 d1 d2, ks, d0, d1, d2⟩
  | .mul a b =>
    let x := hv P b0 b1 b2 a
    let y := hv P b0 b1 b2 b
    ⟨x.v * y.v, zadd x.ks y.ks, x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2⟩

/-- The expression with every constant replaced by its absolute value. -/
def Ex.abs : Ex → Ex
  | .c n ks => .c (n.natAbs : ℤ) ks
  | .v i => .v i
  | .add a b => .add a.abs b.abs
  | .mul a b => .mul a.abs b.abs

/-- Per-axis factor lists `k! (n − k)!`. -/
def facs (n : ℕ) : List ℕ := (List.range (n + 1)).map fun k => k.factorial * (n - k).factorial

/-- The products `A_i B_j C_l` in flat order (last index fastest). -/
def fac3 (n0 n1 n2 : ℕ) : List ℕ :=
  (facs n0).flatMap fun a => (facs n1).flatMap fun b => (facs n2).map fun c => a * b * c

/-- **The binding test**, in natural numbers. With `n = deg c`, the evaluation of the expression
with absolute constants bounds the coefficients below `2 ^ (F - 1)`, and for every field `m`
(multi-index `k`), `(x_m − O) 2^kp ≤ k! (n − k)! (d_m − 2^(F−1))`, where `d_m` is digit `m` of the
homogenised value at the Kronecker point, moved up by `2 ^ (F - 1)` in every digit. -/
def bindH (c : Cfg) (P : List ℕ) (e : Ex) (ks : List ℕ) (F kp x : ℕ) : Bool :=
  let A := hv P 1 1 1 e.abs
  decide (0 < F) && zle A.ks ks && Nat.ble A.d0 (c.n0 - 1) && Nat.ble A.d1 (c.n1 - 1) &&
    Nat.ble A.d2 (c.n2 - 1) &&
    decide (lift P 1 1 1 A ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) < ((2 ^ (F - 1) : ℕ) : ℤ)) &&
    (let b2 : ℤ := ((2 ^ F : ℕ) : ℤ)
     let b1 : ℤ := ((2 ^ (F * c.n2) : ℕ) : ℤ)
     let b0 : ℤ := ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ)
     let V := lift P b0 b1 b2 (hv P b0 b1 b2 e) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1)
     let Q := (V + ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ)).toNat
     (((digs F 16 c.N Q).zip (digs c.W 16 c.N x)).zip
        (fac3 (c.n0 - 1) (c.n1 - 1) (c.n2 - 1))).all fun p =>
       Nat.ble (p.1.2 * 2 ^ kp + p.2 * 2 ^ (F - 1)) (p.2 * p.1.1 + c.O * 2 ^ kp))

/-! ### Exponent lists -/

theorem zmax_getD : ∀ (a b : List ℕ) (j : ℕ),
    (zmax a b).getD j 0 = max (a.getD j 0) (b.getD j 0)
  | [], b, j => by simp [zmax]
  | x :: a, [], j => by simp [zmax]
  | x :: a, y :: b, 0 => by simp [zmax]
  | x :: a, y :: b, j + 1 => by
    simp only [zmax, List.getD_cons_succ]; exact zmax_getD a b j

theorem zadd_getD : ∀ (a b : List ℕ) (j : ℕ),
    (zadd a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], b, j => by simp [zadd]
  | x :: a, [], j => by simp [zadd]
  | x :: a, y :: b, 0 => by simp [zadd]
  | x :: a, y :: b, j + 1 => by
    simp only [zadd, List.getD_cons_succ]; exact zadd_getD a b j

theorem zle_spec : ∀ {a b : List ℕ}, zle a b = true → ∀ j, a.getD j 0 ≤ b.getD j 0
  | [], b, _, j => by simp
  | x :: a, [], h, j => by
    simp only [zle, Bool.and_eq_true, beq_iff_eq] at h
    rcases j with _ | j
    · simp [h.1]
    · simpa using zle_spec h.2 j
  | x :: a, y :: b, h, j => by
    simp only [zle, Bool.and_eq_true, Nat.ble_eq] at h
    rcases j with _ | j
    · simpa using h.1
    · simpa using zle_spec h.2 j

/-- `pscale` as a product over the primes. -/
theorem pscale_eq : ∀ (P a b : List ℕ), pscale P a b =
    ∏ j ∈ range P.length, ((P.getD j 0 : ℕ) : ℤ) ^ (b.getD j 0 - a.getD j 0)
  | [], a, b => by simp [pscale]
  | p :: P, k :: a, k' :: b => by
    rw [pscale, pscale_eq P a b, List.length_cons, prod_range_succ']
    simp [mul_comm]
  | p :: P, [], k' :: b => by
    rw [pscale, pscale_eq P [] b, List.length_cons, prod_range_succ']
    simp [mul_comm]
  | p :: P, k :: a, [] => by
    rw [show pscale (p :: P) (k :: a) [] = 1 from rfl, List.length_cons, prod_range_succ']
    simp
  | p :: P, [], [] => by
    rw [show pscale (p :: P) [] [] = 1 from rfl, List.length_cons, prod_range_succ']
    simp

/-- The cleared denominator `∏ Pⱼ ^ ksⱼ`. -/
def kf (P ks : List ℕ) : ℤ := pscale P [] ks

theorem kf_eq (P ks : List ℕ) :
    kf P ks = ∏ j ∈ range P.length, ((P.getD j 0 : ℕ) : ℤ) ^ ks.getD j 0 := by
  simp [kf, pscale_eq]

theorem kf_mul_pscale (P : List ℕ) {a b : List ℕ} (h : ∀ j, a.getD j 0 ≤ b.getD j 0) :
    kf P a * pscale P a b = kf P b := by
  rw [kf_eq, kf_eq, pscale_eq, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_add, Nat.add_sub_cancel' (h j)]

theorem kf_zadd (P a b : List ℕ) : kf P (zadd a b) = kf P a * kf P b := by
  simp only [kf_eq, zadd_getD, pow_add, prod_mul_distrib]

theorem kf_pos {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) (ks : List ℕ) : 0 < kf P ks := by
  rw [kf_eq]
  refine prod_pos fun j hj => pow_pos ?_ _
  have hj := mem_range.1 hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact_mod_cast hP _ (List.getElem_mem hj)

theorem pscale_nonneg (P a b : List ℕ) : 0 ≤ pscale P a b := by
  rw [pscale_eq]
  refine prod_nonneg fun j hj => pow_nonneg ?_ _
  exact_mod_cast Nat.zero_le _

/-! ### The form behind a homogenised value -/

/-- The variables of a form: `xᵢ` is `inl i`, `yᵢ` is `inr i`. -/
abbrev V3 := Fin 3 ⊕ Fin 3

/-- A form with the data of a homogenised value. -/
structure HP where
  /-- the form -/
  p : MvPolynomial V3 ℤ
  /-- the exponents of the cleared denominator -/
  ks : List ℕ
  /-- the degree along coordinate `0` -/
  d0 : ℕ
  /-- the degree along coordinate `1` -/
  d1 : ℕ
  /-- the degree along coordinate `2` -/
  d2 : ℕ

/-- The degrees of a form, as a function. -/
def HP.dv (x : HP) : Fin 3 → ℕ := ![x.d0, x.d1, x.d2]

/-- `lift` on forms: `1 + βᵢ` becomes `yᵢ + xᵢ`. -/
noncomputable def liftP (P : List ℕ) (x : HP) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    MvPolynomial V3 ℤ :=
  x.p * C (pscale P x.ks ks) * (X (.inr 0) + X (.inl 0)) ^ (d0 - x.d0) *
    (X (.inr 1) + X (.inl 1)) ^ (d1 - x.d1) * (X (.inr 2) + X (.inl 2)) ^ (d2 - x.d2)

/-- The form behind `hv`. -/
noncomputable def hp (P : List ℕ) : Ex → HP
  | .c n ks => ⟨C n, ks, 0, 0, 0⟩
  | .v 0 => ⟨X (.inl 0), [], 1, 0, 0⟩
  | .v 1 => ⟨X (.inl 1), [], 0, 1, 0⟩
  | .v _ => ⟨X (.inl 2), [], 0, 0, 1⟩
  | .add a b =>
    let x := hp P a
    let y := hp P b
    let ks := zmax x.ks y.ks
    let d0 := max x.d0 y.d0
    let d1 := max x.d1 y.d1
    let d2 := max x.d2 y.d2
    ⟨liftP P x ks d0 d1 d2 + liftP P y ks d0 d1 d2, ks, d0, d1, d2⟩
  | .mul a b =>
    let x := hp P a
    let y := hp P b
    ⟨x.p * y.p, zadd x.ks y.ks, x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2⟩

/-- The point `(x, y) = (β, 1)`. -/
def pt (b0 b1 b2 : ℤ) : V3 → ℤ := Sum.elim ![b0, b1, b2] fun _ => 1

theorem eval_liftP (P : List ℕ) (b0 b1 b2 : ℤ) (x : HP) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    eval (pt b0 b1 b2) (liftP P x ks d0 d1 d2) =
      lift P b0 b1 b2 ⟨eval (pt b0 b1 b2) x.p, x.ks, x.d0, x.d1, x.d2⟩ ks d0 d1 d2 := by
  simp [liftP, lift, pt]

/-- **`hv` is the evaluation of `hp` at `(β, 1)`.** -/
theorem hv_hp (P : List ℕ) (b0 b1 b2 : ℤ) : ∀ e, hv P b0 b1 b2 e =
    ⟨eval (pt b0 b1 b2) (hp P e).p, (hp P e).ks, (hp P e).d0, (hp P e).d1, (hp P e).d2⟩
  | .c n ks => by simp [hv, hp]
  | .v 0 => by simp [hv, hp, pt]
  | .v 1 => by simp [hv, hp, pt]
  | .v (i + 2) => by simp [hv, hp, pt]
  | .add a b => by
    simp only [hv, hp]
    rw [hv_hp P b0 b1 b2 a, hv_hp P b0 b1 b2 b]
    simp [eval_liftP]
  | .mul a b => by
    simp only [hv, hp]
    rw [hv_hp P b0 b1 b2 a, hv_hp P b0 b1 b2 b]
    simp

/-! ### Homogeneity -/

/-- `p` is homogeneous of degree `dᵢ` in `(xᵢ, yᵢ)`, for every `i`. -/
def IsForm (p : MvPolynomial V3 ℤ) (d : Fin 3 → ℕ) : Prop :=
  ∀ m ∈ p.support, ∀ i, m (.inl i) + m (.inr i) = d i

theorem hom_C (n : ℤ) : IsForm (C n) 0 := by
  intro m hm i
  rw [mem_support_iff, coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

theorem hom_X (s : V3) (i : Fin 3) (hs : s = .inl i ∨ s = .inr i) :
    IsForm (X s) (Pi.single i 1) := by
  classical
  intro m hm j
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp

theorem IsForm.congr {p : MvPolynomial V3 ℤ} {d d' : Fin 3 → ℕ} (h : IsForm p d) (e : d = d') :
    IsForm p d' := e ▸ h

theorem IsForm.add {p q : MvPolynomial V3 ℤ} {d : Fin 3 → ℕ} (hp : IsForm p d) (hq : IsForm q d) :
    IsForm (p + q) d := by
  classical
  intro m hm i
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact hp m h i
  · exact hq m h i

theorem IsForm.mul {p q : MvPolynomial V3 ℤ} {d d' : Fin 3 → ℕ} (hp : IsForm p d)
    (hq : IsForm q d') :
    IsForm (p * q) (d + d') := by
  classical
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hm)
  have := hp a ha i
  have := hq b hb i
  simp only [Finsupp.coe_add, Pi.add_apply]
  omega

theorem IsForm.pow {p : MvPolynomial V3 ℤ} {d : Fin 3 → ℕ} (hp : IsForm p d) :
    ∀ k : ℕ, IsForm (p ^ k) (k • d)
  | 0 => by simpa using hom_C 1
  | k + 1 => by rw [pow_succ, succ_nsmul]; exact (hp.pow k).mul hp

theorem hom_side (i : Fin 3) : IsForm (X (.inr i) + X (.inl i)) (Pi.single i 1) :=
  (hom_X _ i (.inr rfl)).add (hom_X _ i (.inl rfl))

theorem hom_liftP (P : List ℕ) {x : HP} (hx : IsForm x.p x.dv) (ks : List ℕ) {d0 d1 d2 : ℕ}
    (h0 : x.d0 ≤ d0) (h1 : x.d1 ≤ d1) (h2 : x.d2 ≤ d2) :
    IsForm (liftP P x ks d0 d1 d2) ![d0, d1, d2] := by
  refine ((((hx.mul (hom_C _)).mul ((hom_side 0).pow _)).mul ((hom_side 1).pow _)).mul
    ((hom_side 2).pow _)).congr ?_
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  fin_cases i <;> simp [HP.dv] <;> omega

theorem hom_hp (P : List ℕ) : ∀ e, IsForm (hp P e).p (hp P e).dv
  | .c n ks => (hom_C n).congr (by funext i; fin_cases i <;> rfl)
  | .v 0 => (hom_X _ 0 (.inl rfl)).congr (by funext i; fin_cases i <;> rfl)
  | .v 1 => (hom_X _ 1 (.inl rfl)).congr (by funext i; fin_cases i <;> rfl)
  | .v (i + 2) => (hom_X _ 2 (.inl rfl)).congr (by funext i; fin_cases i <;> rfl)
  | .add a b => by
    simp only [hp]
    exact (hom_liftP P (hom_hp P a) _ (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)).add
      (hom_liftP P (hom_hp P b) _ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))
  | .mul a b => by
    simp only [hp]
    refine ((hom_hp P a).mul (hom_hp P b)).congr ?_
    funext i
    fin_cases i <;> simp [HP.dv]

/-! ### The form at `(z, 1 - z)` -/

/-- The value of an expression at a real point. -/
noncomputable def Ex.ev (P : List ℕ) (z : Fin 3 → ℝ) : Ex → ℝ
  | .c n ks => (n : ℝ) / (kf P ks : ℝ)
  | .v 0 => z 0
  | .v 1 => z 1
  | .v _ => z 2
  | .add a b => a.ev P z + b.ev P z
  | .mul a b => a.ev P z * b.ev P z

/-- The point `(x, y) = (z, 1 - z)`. -/
noncomputable def ptR (z : Fin 3 → ℝ) : V3 → ℝ := Sum.elim z fun i => 1 - z i

/-- Evaluation of a form at `(z, 1 - z)`. -/
noncomputable def evR (z : Fin 3 → ℝ) : MvPolynomial V3 ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) (ptR z)

theorem evR_liftP (P : List ℕ) (z : Fin 3 → ℝ) {x : HP} {ks : List ℕ}
    (hks : ∀ j, x.ks.getD j 0 ≤ ks.getD j 0) (d0 d1 d2 : ℕ) {E : ℝ}
    (hx : evR z x.p = (kf P x.ks : ℝ) * E) :
    evR z (liftP P x ks d0 d1 d2) = (kf P ks : ℝ) * E := by
  simp only [liftP, map_mul, map_pow, map_add, hx]
  simp only [evR, eval₂Hom_C, Int.coe_castRingHom, eval₂Hom_X', ptR, Sum.elim_inl, Sum.elim_inr,
    sub_add_cancel,
    one_pow, mul_one]
  rw [← kf_mul_pscale P hks]
  push_cast
  ring

/-- **The form at `(z, 1 - z)`** is the expression times its cleared denominator. -/
theorem evR_hp {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) (z : Fin 3 → ℝ) :
    ∀ e, evR z (hp P e).p = (kf P (hp P e).ks : ℝ) * e.ev P z
  | .c n ks => by
    have := kf_pos hP ks
    simp only [hp, evR, eval₂Hom_C, Ex.ev, Int.coe_castRingHom]
    field_simp
  | .v 0 => by simp [hp, evR, ptR, Ex.ev, kf, pscale]
  | .v 1 => by simp [hp, evR, ptR, Ex.ev, kf, pscale]
  | .v (i + 2) => by simp [hp, evR, ptR, Ex.ev, kf, pscale]
  | .add a b => by
    simp only [hp, map_add, Ex.ev]
    rw [evR_liftP P z (fun j => by rw [zmax_getD]; exact le_max_left _ _) _ _ _ (evR_hp hP z a),
      evR_liftP P z (fun j => by rw [zmax_getD]; exact le_max_right _ _) _ _ _ (evR_hp hP z b)]
    ring
  | .mul a b => by
    simp only [hp, map_mul, Ex.ev, evR_hp hP z a, evR_hp hP z b, kf_zadd]
    push_cast
    ring

/-! ### Coefficient bounds from the absolute expression -/

/-- Every coefficient of `q` bounds the absolute value of `p`'s. -/
def Dom (p q : MvPolynomial V3 ℤ) : Prop := ∀ m, |p.coeff m| ≤ q.coeff m

theorem Dom.nonneg {p q : MvPolynomial V3 ℤ} (h : Dom p q) (m : V3 →₀ ℕ) : 0 ≤ q.coeff m :=
  (abs_nonneg _).trans (h m)

theorem Dom.add {p q p' q' : MvPolynomial V3 ℤ} (hp : Dom p p') (hq : Dom q q') :
    Dom (p + q) (p' + q') := fun m => by
  have e1 : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  have e2 : (p' + q').coeff m = p'.coeff m + q'.coeff m := by simp
  rw [e1, e2]
  exact (abs_add_le _ _).trans (add_le_add (hp m) (hq m))

theorem Dom.mul {p q p' q' : MvPolynomial V3 ℤ} (hp : Dom p p') (hq : Dom q q') :
    Dom (p * q) (p' * q') := fun m => by
  classical
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hp _) (hq _) (abs_nonneg _) (hp.nonneg _)

theorem dom_C (n : ℤ) : Dom (C n) (C (n.natAbs : ℤ)) := fun m => by
  rw [coeff_C, coeff_C]
  split_ifs <;> simp

theorem dom_C_self {n : ℤ} (h : 0 ≤ n) : Dom (C n) (C n) := fun m => by
  rw [coeff_C]
  split_ifs <;> simp [abs_of_nonneg h]

theorem dom_X (s : V3) : Dom (X s) (X s) := fun m => by
  classical
  rw [coeff_X]
  split_ifs <;> simp

theorem Dom.pow {p q : MvPolynomial V3 ℤ} (h : Dom p q) : ∀ k : ℕ, Dom (p ^ k) (q ^ k)
  | 0 => by simpa using dom_C_self zero_le_one
  | k + 1 => by rw [pow_succ, pow_succ]; exact (h.pow k).mul h

theorem dom_side (i : Fin 3) : Dom (X (.inr i) + X (.inl i)) (X (.inr i) + X (.inl i)) :=
  (dom_X _).add (dom_X _)

theorem dom_liftP (P : List ℕ) {x y : HP} (h : Dom x.p y.p) (hk : x.ks = y.ks) (h0 : x.d0 = y.d0)
    (h1 : x.d1 = y.d1) (h2 : x.d2 = y.d2) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    Dom (liftP P x ks d0 d1 d2) (liftP P y ks d0 d1 d2) := by
  simp only [liftP, hk, h0, h1, h2]
  exact (((h.mul (dom_C_self (pscale_nonneg _ _ _))).mul ((dom_side 0).pow _)).mul
    ((dom_side 1).pow _)).mul ((dom_side 2).pow _)

theorem hp_abs_shape (P : List ℕ) : ∀ e, (hp P e.abs).ks = (hp P e).ks ∧
    (hp P e.abs).d0 = (hp P e).d0 ∧ (hp P e.abs).d1 = (hp P e).d1 ∧ (hp P e.abs).d2 = (hp P e).d2
  | .c n ks => by simp [hp, Ex.abs]
  | .v 0 => by simp [hp, Ex.abs]
  | .v 1 => by simp [hp, Ex.abs]
  | .v (i + 2) => by simp [hp, Ex.abs]
  | .add a b => by
    obtain ⟨a1, a2, a3, a4⟩ := hp_abs_shape P a
    obtain ⟨b1, b2, b3, b4⟩ := hp_abs_shape P b
    simp only [hp, Ex.abs, a1, a2, a3, a4, b1, b2, b3, b4, and_self]
  | .mul a b => by
    obtain ⟨a1, a2, a3, a4⟩ := hp_abs_shape P a
    obtain ⟨b1, b2, b3, b4⟩ := hp_abs_shape P b
    simp only [hp, Ex.abs, a1, a2, a3, a4, b1, b2, b3, b4, and_self]

theorem dom_hp (P : List ℕ) : ∀ e, Dom (hp P e).p (hp P e.abs).p
  | .c n ks => by simpa [hp, Ex.abs] using dom_C n
  | .v 0 => by simpa [hp, Ex.abs] using dom_X _
  | .v 1 => by simpa [hp, Ex.abs] using dom_X _
  | .v (i + 2) => by simpa [hp, Ex.abs] using dom_X _
  | .add a b => by
    obtain ⟨a1, a2, a3, a4⟩ := hp_abs_shape P a
    obtain ⟨b1, b2, b3, b4⟩ := hp_abs_shape P b
    simp only [hp, Ex.abs]
    rw [a1, a2, a3, a4, b1, b2, b3, b4]
    exact (dom_liftP P (dom_hp P a) a1.symm a2.symm a3.symm a4.symm _ _ _ _).add
      (dom_liftP P (dom_hp P b) b1.symm b2.symm b3.symm b4.symm _ _ _ _)
  | .mul a b => by
    simp only [hp, Ex.abs]
    exact (dom_hp P a).mul (dom_hp P b)

theorem pt_one : pt 1 1 1 = fun _ => 1 := by
  funext s
  rcases s with i | i
  · fin_cases i <;> rfl
  · rfl

/-- **The coefficient sum bound.** -/
theorem sum_abs_le {p q : MvPolynomial V3 ℤ} (h : Dom p q) :
    ∑ m ∈ p.support, |p.coeff m| ≤ eval (pt 1 1 1) q := by
  rw [pt_one, eval_eq']
  simp only [one_pow, prod_const_one, mul_one]
  calc ∑ m ∈ p.support, |p.coeff m| ≤ ∑ m ∈ p.support, q.coeff m := sum_le_sum fun m _ => h m
    _ ≤ ∑ m ∈ q.support, q.coeff m := by
      refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => h.nonneg m
      rw [mem_support_iff] at hm ⊢
      have := h m
      have : 0 < |p.coeff m| := abs_pos.2 hm
      omega

/-! ### Reading the coefficients off the Kronecker point -/

theorem getD_flatMap_nat {L : List ℕ} {f : ℕ → List ℕ} {m : ℕ} (hf : ∀ a, (f a).length = m)
    {i j : ℕ} (hi : i < L.length) (hj : j < m) :
    (L.flatMap f).getD (i * m + j) 0 = (f (L.getD i 0)).getD j 0 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    rw [List.flatMap_cons]
    rcases i with _ | i
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < (f a).length by
        rw [hf]; exact hj)]
    · have e : (i + 1) * m + j = (f a).length + (i * m + j) := by rw [hf]; ring
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, ih (by simpa using hi)]
      simp

theorem length_flatMap_nat {L : List ℕ} {f : ℕ → List ℕ} {m : ℕ} (hf : ∀ a, (f a).length = m) :
    (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, hf, ih]; ring

theorem facs_getD {n k : ℕ} (hk : k ≤ n) :
    (facs n).getD k 0 = k.factorial * (n - k).factorial := by
  simp [facs, List.getD_eq_getElem?_getD, List.getElem?_range (Nat.lt_succ_of_le hk)]

theorem length_fac3 (n0 n1 n2 : ℕ) :
    (fac3 n0 n1 n2).length = (n0 + 1) * (n1 + 1) * (n2 + 1) := by
  rw [fac3, length_flatMap_nat (m := (n1 + 1) * (n2 + 1)) fun a => by
    rw [length_flatMap_nat (m := n2 + 1) fun b => by simp [facs]]; simp [facs]]
  simp [facs, mul_assoc]

theorem fac3_getD {n0 n1 n2 : ℕ} {k : Fin 3 → ℕ} (h0 : k 0 ≤ n0) (h1 : k 1 ≤ n1) (h2 : k 2 ≤ n2) :
    (fac3 n0 n1 n2).getD ((k 0 * (n1 + 1) + k 1) * (n2 + 1) + k 2) 0 =
      (k 0).factorial * (n0 - k 0).factorial * ((k 1).factorial * (n1 - k 1).factorial) *
        ((k 2).factorial * (n2 - k 2).factorial) := by
  have e : (k 0 * (n1 + 1) + k 1) * (n2 + 1) + k 2 =
      k 0 * ((n1 + 1) * (n2 + 1)) + (k 1 * (n2 + 1) + k 2) := by ring
  rw [fac3, e, getD_flatMap_nat (m := (n1 + 1) * (n2 + 1)) (fun a => by
      rw [length_flatMap_nat (m := n2 + 1) fun b => by simp [facs]]; simp [facs])
    (by simp [facs]; omega) (by nlinarith),
    getD_flatMap_nat (m := n2 + 1) (fun b => by simp [facs]) (by simp [facs]; omega) (by omega)]
  rw [facs_getD h0, facs_getD h1]
  simp [facs, List.getD_eq_getElem?_getD, List.getElem?_range (Nat.lt_succ_of_le h2)]

theorem all_zip3 {N : ℕ} {f g : ℕ → ℕ} {L : List ℕ} (hL : L.length = N)
    {R : (ℕ × ℕ) × ℕ → Bool}
    (h : ((((List.range N).map f).zip ((List.range N).map g)).zip L).all R = true) {p : ℕ}
    (hp : p < N) : R ((f p, g p), L.getD p 0) = true := by
  rw [List.all_eq_true] at h
  have hl : p < ((((List.range N).map f).zip ((List.range N).map g)).zip L).length := by
    simp [hL, hp]
  have := h _ (List.getElem_mem hl)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hL ▸ hp), hp] using this

/-- The monomial `xᵏ yⁿ⁻ᵏ`. -/
noncomputable def mono (n k : Fin 3 → ℕ) : V3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim k fun i => n i - k i)

@[simp] theorem mono_inl (n k : Fin 3 → ℕ) (i : Fin 3) : mono n k (.inl i) = k i := rfl

@[simp] theorem mono_inr (n k : Fin 3 → ℕ) (i : Fin 3) : mono n k (.inr i) = n i - k i := rfl

theorem eq_mono {n : Fin 3 → ℕ} {m : V3 →₀ ℕ} (h : ∀ i, m (.inl i) + m (.inr i) = n i) :
    m = mono n fun i => m (.inl i) := by
  ext s
  rcases s with i | i
  · rfl
  · simp only [mono_inr]; have := h i; omega

/-- The form a binding test reads: the expression's form lifted to `ks` and the layout's
degrees. -/
noncomputable def form (c : Cfg) (P : List ℕ) (e : Ex) (ks : List ℕ) : MvPolynomial V3 ℤ :=
  liftP P (hp P e) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1)

/-- The real net `bindH` bounds: `k! (n − k)! a_k / 2 ^ kp`. -/
noncomputable def rH (c : Cfg) (P : List ℕ) (e : Ex) (ks : List ℕ) (kp : ℕ) (k : Fin 3 → ℕ) : ℝ :=
  (((k 0).factorial * (c.deg 0 - k 0).factorial * ((k 1).factorial * (c.deg 1 - k 1).factorial) *
    ((k 2).factorial * (c.deg 2 - k 2).factorial) : ℕ) : ℝ) *
      ((form c P e ks).coeff (mono c.deg k) : ℝ) / 2 ^ kp

/-- The shape part of `bindH`. -/
structure ShapeOK (c : Cfg) (P : List ℕ) (e : Ex) (ks : List ℕ) : Prop where
  ks_le : ∀ j, (hp P e).ks.getD j 0 ≤ ks.getD j 0
  d0_le : (hp P e).d0 ≤ c.n0 - 1
  d1_le : (hp P e).d1 ≤ c.n1 - 1
  d2_le : (hp P e).d2 ≤ c.n2 - 1

theorem ShapeOK.isForm {c : Cfg} {P : List ℕ} {e : Ex} {ks : List ℕ} (h : ShapeOK c P e ks) :
    IsForm (form c P e ks) c.deg :=
  (hom_liftP P (hom_hp P e) ks h.d0_le h.d1_le h.d2_le).congr rfl

theorem deg_lt {c : Cfg} (hn : 0 < c.n0 ∧ 0 < c.n1 ∧ 0 < c.n2) {k : Fin 3 → ℕ}
    (hk : ∀ i, k i ≤ c.deg i) : k 0 < c.n0 ∧ k 1 < c.n1 ∧ k 2 < c.n2 := by
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
  simp only [Cfg.deg, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  omega

theorem radix_inj {n q q' r r' : ℕ} (h : q * n + r = q' * n + r') (hr : r < n) (hr' : r' < n) :
    q = q' ∧ r = r' := by
  have hn : 0 < n := by omega
  have e1 : (q * n + r) / n = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr, zero_add]
  have e2 : (q' * n + r') / n = q' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr', zero_add]
  have hq : q = q' := by rw [← e1, ← e2, h]
  subst hq
  exact ⟨rfl, by omega⟩

/-- **The digits.** If the shape fits and the coefficients' absolute sum is below `2 ^ (F - 1)`,
digit `idx k` of the moved-up Kronecker value is `a_k + 2 ^ (F - 1)`. -/
theorem dig_kron {c : Cfg} (hn : 0 < c.n0 ∧ 0 < c.n1 ∧ 0 < c.n2) {P : List ℕ} {e : Ex}
    {ks : List ℕ} (hs : ShapeOK c P e ks) {F : ℕ} (hF : 0 < F)
    (hA : lift P 1 1 1 (hv P 1 1 1 e.abs) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) <
      ((2 ^ (F - 1) : ℕ) : ℤ)) {k : Fin 3 → ℕ} (hk : c.Valid k) :
    (dig F ((lift P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ)
        ((2 ^ F : ℕ) : ℤ) (hv P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ)
          ((2 ^ F : ℕ) : ℤ) e) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) +
        ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ)).toNat) (c.idx k) : ℤ) =
      (form c P e ks).coeff (mono c.deg k) + ((2 ^ (F - 1) : ℕ) : ℤ) := by
  classical
  set L := form c P e ks with hLdef
  set B : ℤ := ((2 ^ F : ℕ) : ℤ)
  set off : ℤ := ((2 ^ (F - 1) : ℕ) : ℤ)
  have hL := hs.isForm
  obtain ⟨n0, n1, n2⟩ := hn
  have hdeg : ∀ i, c.deg i + 1 = ![c.n0, c.n1, c.n2] i := by
    intro i; fin_cases i <;> simp [Cfg.deg] <;> omega
  let g : (V3 →₀ ℕ) → ℕ := fun m => c.idx fun i => m (.inl i)
  have hle : ∀ m ∈ L.support, ∀ i, m (.inl i) ≤ c.deg i := fun m hm i => by
    have := hL m hm i; omega
  have hg : ∀ m ∈ L.support, g m ∈ range c.N := fun m hm => by
    obtain ⟨a0, a1, a2⟩ := deg_lt ⟨n0, n1, n2⟩ (hle m hm)
    exact mem_range.2 (idx_lt a0 a1 a2)
  -- the value at the Kronecker point
  have hV : lift P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ) B
      (hv P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ) B e) ks
        (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) = ∑ m ∈ L.support, L.coeff m * B ^ g m := by
    rw [hv_hp, ← eval_liftP]
    change eval _ L = _
    rw [eval_eq']
    refine sum_congr rfl fun m _ => ?_
    congr 1
    rw [Fintype.prod_sum_type, Fin.prod_univ_three]
    simp only [pt, Sum.elim_inl, Sum.elim_inr, one_pow, prod_const_one, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, B, g, Cfg.idx]
    push_cast
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  let Lc : List ℤ := (List.range c.N).map fun p => ∑ m ∈ L.support with g m = p, L.coeff m
  have hLc : ∀ p < c.N, Lc.getD p 0 = ∑ m ∈ L.support with g m = p, L.coeff m := fun p hp => by
    simp [Lc, List.getD_eq_getElem?_getD, List.getElem?_range hp]
  have hlen : Lc.length = c.N := by simp [Lc]
  have hsum : ∑ m ∈ L.support, L.coeff m * B ^ g m = hz B Lc := by
    rw [hz_eq_sum, hlen, ← sum_fiberwise_of_maps_to hg]
    refine sum_congr rfl fun p hp => ?_
    rw [hLc p (mem_range.1 hp), sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [(mem_filter.1 hm).2]
  have hQ : (hz B Lc + off * (rep c.N F : ℤ)) = hz B (Lc.map (· + off)) := by
    rw [hz_map_add, hz_replicate, hlen, rep_eq hF]
  -- the coefficients are small
  have hdom : Dom L (form c P e.abs ks) := by
    obtain ⟨a1, a2, a3, a4⟩ := hp_abs_shape P e
    exact dom_liftP P (dom_hp P e) a1.symm a2.symm a3.symm a4.symm _ _ _ _
  have habs : eval (pt 1 1 1) (form c P e.abs ks) =
      lift P 1 1 1 (hv P 1 1 1 e.abs) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) := by
    rw [hv_hp, ← eval_liftP]; rfl
  have hsmall : ∀ a ∈ Lc, |a| < off := by
    intro a ha
    simp only [Lc, List.mem_map, List.mem_range] at ha
    obtain ⟨p, -, rfl⟩ := ha
    calc |∑ m ∈ L.support with g m = p, L.coeff m|
        ≤ ∑ m ∈ L.support with g m = p, |L.coeff m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ L.support, |L.coeff m| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ ≤ _ := sum_abs_le hdom
      _ < off := by rw [habs]; exact hA
  have hidx : c.idx k < c.N := by
    obtain ⟨a0, a1, a2⟩ := deg_lt ⟨n0, n1, n2⟩ hk
    exact idx_lt a0 a1 a2
  rw [hV, hsum, hQ, dig_hz hF Lc hsmall (by rw [hlen]; exact hidx), hLc _ hidx]
  congr 1
  rw [sum_eq_single (mono c.deg k)]
  · intro m hm hne
    obtain ⟨hm, hgm⟩ := mem_filter.1 hm
    exfalso
    apply hne
    rw [eq_mono (hL m hm)]
    obtain ⟨a0, a1, a2⟩ := deg_lt ⟨n0, n1, n2⟩ (hle m hm)
    obtain ⟨b0, b1, b2⟩ := deg_lt ⟨n0, n1, n2⟩ hk
    simp only [g, Cfg.idx] at hgm
    obtain ⟨e1, e2⟩ := radix_inj hgm a2 b2
    obtain ⟨e3, e4⟩ := radix_inj e1 a1 b1
    congr 1
    funext i
    fin_cases i <;> simp [e2, e3, e4]
  · intro hm
    rcases (mem_filter.not.1 hm |> not_and.1) with h
    by_cases hs' : mono c.deg k ∈ L.support
    · exact absurd rfl (h hs')
    · exact notMem_support_iff.1 hs'

/-! ### The binding test, decoded -/

theorem bindH_parts {c : Cfg} {P : List ℕ} {e : Ex} {ks : List ℕ} {F kp x : ℕ}
    (h : bindH c P e ks F kp x = true) :
    0 < F ∧ ShapeOK c P e ks ∧
      lift P 1 1 1 (hv P 1 1 1 e.abs) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) <
        ((2 ^ (F - 1) : ℕ) : ℤ) ∧
      (((digs F 16 c.N (lift P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ)
        ((2 ^ F : ℕ) : ℤ) (hv P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ)
          ((2 ^ F : ℕ) : ℤ) e) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) +
        ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ)).toNat).zip (digs c.W 16 c.N x)).zip
          (fac3 (c.n0 - 1) (c.n1 - 1) (c.n2 - 1))).all (fun p =>
        Nat.ble (p.1.2 * 2 ^ kp + p.2 * 2 ^ (F - 1)) (p.2 * p.1.1 + c.O * 2 ^ kp)) = true := by
  simp only [bindH, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hF, hk⟩, h0⟩, h1⟩, h2⟩, hA⟩, hall⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := hp_abs_shape P e
  rw [hv_hp] at hk h0 h1 h2
  simp only [a1, a2, a3, a4] at hk h0 h1 h2
  exact ⟨hF, ⟨zle_spec hk, h0, h1, h2⟩, hA, hall⟩

/-- **The binding test is sound**: the decoded fields of `x` are at most the real net `rH`. -/
theorem bindH_spec {c : Cfg} (hn : 0 < c.n0 ∧ 0 < c.n1 ∧ 0 < c.n2) {P : List ℕ} {e : Ex}
    {ks : List ℕ} {F kp x : ℕ} (h : bindH c P e ks F kp x = true) :
    ∀ k, c.Valid k → (c.decode x k : ℝ) ≤ rH c P e ks kp k := by
  intro k hk
  obtain ⟨hF, hs, hA, hall⟩ := bindH_parts h
  obtain ⟨n0, n1, n2⟩ := hn
  rw [digs_eq, digs_eq] at hall
  have hlen : (fac3 (c.n0 - 1) (c.n1 - 1) (c.n2 - 1)).length = c.N := by
    rw [length_fac3, Nat.sub_add_cancel n0, Nat.sub_add_cancel n1, Nat.sub_add_cancel n2]; rfl
  have hidx : c.idx k < c.N := by
    obtain ⟨a0, a1, a2⟩ := deg_lt ⟨n0, n1, n2⟩ hk
    exact idx_lt a0 a1 a2
  have hR := all_zip3 hlen hall hidx
  simp only [Nat.ble_eq] at hR
  have hk0 := hk 0; have hk1 := hk 1; have hk2 := hk 2
  simp only [Cfg.deg, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hk0 hk1 hk2
  have ei : c.idx k = (k 0 * (c.n1 - 1 + 1) + k 1) * (c.n2 - 1 + 1) + k 2 := by
    rw [Nat.sub_add_cancel n1, Nat.sub_add_cancel n2]; rfl
  rw [ei, fac3_getD hk0 hk1 hk2, ← ei] at hR
  have hd := dig_kron ⟨n0, n1, n2⟩ hs hF hA hk
  set a := (form c P e ks).coeff (mono c.deg k)
  set fac := (k 0).factorial * (c.n0 - 1 - k 0).factorial *
    ((k 1).factorial * (c.n1 - 1 - k 1).factorial) * ((k 2).factorial * (c.n2 - 1 - k 2).factorial)
  set D := dig F ((lift P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ)
        ((2 ^ F : ℕ) : ℤ) (hv P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ)
          ((2 ^ F : ℕ) : ℤ) e) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) +
        ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ)).toNat) (c.idx k)
  have hz : ((dig c.W x (c.idx k) : ℕ) : ℤ) * 2 ^ kp + fac * 2 ^ (F - 1) ≤
      fac * (D : ℤ) + c.O * 2 ^ kp := by exact_mod_cast hR
  rw [hd] at hz
  push_cast at hz
  have hint : (c.decode x k) * 2 ^ kp ≤ (fac : ℤ) * a := by
    simp only [Cfg.decode, Cfg.field]
    change (((dig c.W x (c.idx k) : ℕ) : ℤ) - c.O) * 2 ^ kp ≤ _
    nlinarith
  have hfac : (((k 0).factorial * (c.deg 0 - k 0).factorial *
      ((k 1).factorial * (c.deg 1 - k 1).factorial) *
      ((k 2).factorial * (c.deg 2 - k 2).factorial) : ℕ) : ℝ) = (fac : ℝ) := by
    simp [fac, Cfg.deg]
  rw [rH, hfac, le_div_iff₀ (by positivity)]
  exact_mod_cast hint

/-! ### The Bernstein expansion of the bound net -/

theorem evR_eq_sum (z : Fin 3 → ℝ) (p : MvPolynomial V3 ℤ) :
    evR z p = ∑ m ∈ p.support, (p.coeff m : ℝ) * ∏ s, ptR z s ^ m s := by
  simp [evR, eval₂Hom, eval₂_eq']

theorem sum_mono {n : Fin 3 → ℕ} {p : MvPolynomial V3 ℤ} (hp : IsForm p n) (Fm : (V3 →₀ ℕ) → ℝ)
    (h0 : ∀ m, p.coeff m = 0 → Fm m = 0) :
    ∑ k : (i : Fin 3) → Fin (n i + 1), Fm (mono n fun i => k i) = ∑ m ∈ p.support, Fm m := by
  classical
  have hinj : Set.InjOn (fun k : (i : Fin 3) → Fin (n i + 1) => mono n fun i => k i)
      ↑(univ : Finset ((i : Fin 3) → Fin (n i + 1))) := by
    intro k _ k' _ hkk
    funext i
    have := congrArg (fun m : V3 →₀ ℕ => m (.inl i)) hkk
    exact Fin.ext (by simpa using this)
  rw [← sum_image hinj]
  symm
  refine sum_subset (fun m hm => ?_) fun m _ hm => h0 m (notMem_support_iff.1 hm)
  rw [mem_image]
  refine ⟨fun i => ⟨m (.inl i), by have := hp m hm i; omega⟩, mem_univ _, ?_⟩
  exact (eq_mono (hp m hm)).symm

/-- **The bound net expands to the expression**: `∏ nᵢ! / 2 ^ kp · ∏ Pⱼ ^ ksⱼ · E`. -/
theorem eval_bernsteinExpansion_rH {c : Cfg} {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {e : Ex}
    {ks : List ℕ} (hs : ShapeOK c P e ks) (kp : ℕ) (z : Fin 3 → ℝ) :
    eval z (bernsteinExpansion c.deg (rH c P e ks kp)) =
      (∏ i, ((c.deg i).factorial : ℝ)) / 2 ^ kp * ((kf P ks : ℝ) * e.ev P z) := by
  have hR : evR z (form c P e ks) = (kf P ks : ℝ) * e.ev P z :=
    evR_liftP P z hs.ks_le _ _ _ (evR_hp hP z e)
  rw [← hR, evR_eq_sum, ← sum_mono hs.isForm (fun m => ((form c P e ks).coeff m : ℝ) *
    ∏ s, ptR z s ^ m s) (fun m hm => by simp [hm]), eval_bernsteinExpansion_eq, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hc : ∀ i, ((k i : ℕ).factorial : ℝ) * ((c.deg i - k i).factorial : ℝ) *
      ((c.deg i).choose (k i) : ℝ) = ((c.deg i).factorial : ℝ) := fun i => by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (k i).isLt)
    rw [← this]; push_cast; ring
  simp only [rH, Fintype.prod_sum_type, ptR, Sum.elim_inl, Sum.elim_inr, mono_inl, mono_inr,
    Fin.prod_univ_three, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  rw [← hc 0, ← hc 1, ← hc 2]
  push_cast
  ring

/-! ### Soundness of a chart bound in pieces -/

theorem rH_shape {c cP : Cfg} (h0 : cP.n0 = c.n0) (h1 : cP.n1 = c.n1) (h2 : cP.n2 = c.n2)
    (P : List ℕ) (e : Ex) (ks : List ℕ) (kp : ℕ) : rH cP P e ks kp = rH c P e ks kp := by
  funext k
  simp [rH, form, Cfg.deg, h0, h1, h2]

theorem shapeOK_shape {c cP : Cfg} (h0 : cP.n0 = c.n0) (h1 : cP.n1 = c.n1) (h2 : cP.n2 = c.n2)
    {P : List ℕ} {e : Ex} {ks : List ℕ} (h : ShapeOK cP P e ks) : ShapeOK c P e ks :=
  ⟨h.ks_le, h0 ▸ h.d0_le, h1 ▸ h.d1_le, h2 ▸ h.d2_le⟩

theorem eval_bernsteinExpansion_listSum {ι : Type*} (n : Fin 3 → ℕ) (f : ι → (Fin 3 → ℕ) → ℝ)
    (z : Fin 3 → ℝ) : ∀ L : List ι,
    eval z (bernsteinExpansion n fun k => (L.map fun q => f q k).sum) =
      (L.map fun q => eval z (bernsteinExpansion n (f q))).sum
  | [] => by simp [eval_bernsteinExpansion_eq]
  | q :: L => by
    rw [List.map_cons, List.sum_cons, ← eval_bernsteinExpansion_listSum n f z L,
      eval_bernsteinExpansion_eq, eval_bernsteinExpansion_eq, eval_bernsteinExpansion_eq,
      ← sum_add_distrib]
    simp only [List.map_cons, List.sum_cons, add_mul]

/-- **A chart bound in pieces, sound.** The layout `c` is good; the expression is split in
pieces `(eᵢ, Fᵢ, xᵢ)`, each bound by `bindH` against its own root `xᵢ` (in a layout `cP` of the
same shape); the roots sum, field by field, to at least the root `x` of the tree; the Gram
polynomial `G` is bound above by `y`; and the engine accepts the tree. Then on the closed unit
cube, wherever `G ≥ 0`, the sum of the pieces is `≥ 0`. -/
theorem sound_pieces {c cP : Cfg} (hc : c.Good) (h0 : cP.n0 = c.n0) (h1 : cP.n1 = c.n1)
    (h2 : cP.n2 = c.n2) {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {ks : List ℕ} {kp : ℕ}
    (pcs : List (Ex × ℕ × ℕ)) (hb : ∀ q ∈ pcs, bindH cP P q.1 ks q.2.1 kp q.2.2 = true)
    {x y kg FG : ℕ} (hsum : sumOK c cP x (pcs.map fun q => q.2.2) = true)
    (hx : c.okB x = true) (hy : c.okB y = true) {G : List Term} (hG : Terms.fits c G = true)
    (hbG : bindUp c y kg FG (Terms.conv c G) = true) (t : Tree) (hchk : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :
    0 ≤ (pcs.map fun q => q.1.ev P z).sum := by
  obtain ⟨n0, n1, n2, hrest⟩ := hc
  have hnP : 0 < cP.n0 ∧ 0 < cP.n1 ∧ 0 < cP.n2 := by rw [h0, h1, h2]; exact ⟨n0, n1, n2⟩
  have hF : 0 < ∏ i, ((c.deg i).factorial : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have hcp : ∀ k, c.Valid k → (c.decode x k : ℝ) ≤
      (pcs.map fun q => rH c P q.1 ks kp k).sum := by
    intro k hk
    have hkP : cP.Valid k := by
      intro i; have := hk i; fin_cases i <;> simp_all [Cfg.deg]
    have hidx : cP.idx k = c.idx k := by simp [Cfg.idx, h1, h2]
    have hm : c.idx k < c.N := by
      obtain ⟨k0, k1, k2⟩ := deg_lt ⟨n0, n1, n2⟩ hk; exact idx_lt k0 k1 k2
    have hsm : ((c.field x (c.idx k) : ℤ) - c.O) ≤
        ((pcs.map fun q => q.2.2).map fun xi => (cP.field xi (c.idx k) : ℤ) - cP.O).sum := by
      simp only [sumOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hsum
      exact hsum _ hm
    have hpart : ∀ q ∈ pcs, ((((cP.field q.2.2 (c.idx k) : ℤ) - cP.O : ℤ)) : ℝ) ≤
        rH c P q.1 ks kp k := by
      intro q hq
      have := bindH_spec hnP (hb q hq) k hkP
      rw [rH_shape h0 h1 h2] at this
      simpa [Cfg.decode, hidx] using this
    calc (c.decode x k : ℝ) = (((c.field x (c.idx k) : ℤ) - c.O : ℤ) : ℝ) := by
          simp [Cfg.decode]
      _ ≤ ((((pcs.map fun q => q.2.2).map fun xi =>
            (cP.field xi (c.idx k) : ℤ) - cP.O).sum : ℤ) : ℝ) := by exact_mod_cast hsm
      _ ≤ _ := by
        rw [List.map_map]
        clear hsm hsum hb
        induction pcs with
        | nil => simp
        | cons q pcs ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp, Int.cast_add]
          exact add_le_add (hpart q (by simp)) (ih fun q hq => hpart q (by simp [hq]))
  have hdivG : eval z (bernsteinExpansion c.deg fun k => (Terms.rt (Terms.conv c G) k : ℝ) / 2 ^ kg)
      = (∏ i, ((c.deg i).factorial : ℝ)) * Terms.ev G z / 2 ^ kg := by
    rw [← Terms.eval_bernsteinExpansion_rt ⟨n0, n1, n2, hrest⟩ hG z, eval_bernsteinExpansion_eq,
      eval_bernsteinExpansion_eq, sum_div]
    exact sum_congr rfl fun k _ => by ring
  have hc : c.Good := ⟨n0, n1, n2, hrest⟩
  have key := check_sound_of_good hc t (Cfg.okB_spec hx) (Cfg.okB_spec hy)
    (fun k => (pcs.map fun q => rH c P q.1 ks kp k).sum)
    (fun k => (Terms.rt (Terms.conv c G) k : ℝ) / 2 ^ kg) hcp (bindUp_spec hc hbG) hchk z hz
    (by rw [hdivG]; exact div_nonneg (mul_nonneg hF.le hz0) (by positivity))
  rw [eval_bernsteinExpansion_listSum] at key
  set K : ℝ := (∏ i, ((c.deg i).factorial : ℝ)) / 2 ^ kp * (kf P ks : ℝ)
  have hK : 0 < K := mul_pos (div_pos hF (by positivity)) (by exact_mod_cast kf_pos hP ks)
  have he : ∀ q ∈ pcs, eval z (bernsteinExpansion c.deg (rH c P q.1 ks kp)) = K * q.1.ev P z :=
    fun q hq => by
      rw [eval_bernsteinExpansion_rH hP (shapeOK_shape h0 h1 h2 (bindH_parts (hb q hq)).2.1)]
      ring
  rw [List.map_congr_left he, List.sum_map_mul_left] at key
  exact nonneg_of_mul_nonneg_right (by linarith) hK

end PackedBernstein.Hom
