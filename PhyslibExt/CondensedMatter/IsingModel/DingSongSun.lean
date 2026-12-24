/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.InterfaceFreeEnergyUpper
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Ising Covariances are Largest at Zero Field (Ding–Song–Sun)

A finite graph with edge set `E`, couplings `J ≥ 0` and an external field `g : V → ℝ` **of any
sign**. The expectations are those of `Sharpness.expJ`, with weight
`exp (∑_{e ∈ E} J_e σ_e + ∑_x g_x σ_x)`.

* `expJ_spin_add_sub_le`: for `h ≥ 0`,
  `⟨σ_o⟩_{g+h} - ⟨σ_o⟩_{g-h} ≤ ⟨σ_o⟩_h - ⟨σ_o⟩_{-h}` (Theorem 1.1 of the paper).
* `cov_le_zero_field`: `⟨σ_u σ_v⟩_g - ⟨σ_u⟩_g ⟨σ_v⟩_g ≤ ⟨σ_u σ_v⟩_0` (Corollary 1.3).
* `expJ_spin_mul_sq_le`: `U₄(u, v, W, W) ≤ 0` at zero field for every real combination
  `W = ∑_x w_x σ_x`, signs allowed. This is the second order term of `cov_le_zero_field` along
  `g = t w`.

The paper allows the values `±∞` for the fields; here all fields are finite.

## Proof

The proof follows the paper: induction on the number of vertices and on the number of vertices where
`h` is not zero. Pick `v ≠ o` with `h_v > 0`. The means `⟨σ_o⟩_{±h}` are mixtures, with one weight
`α`, of the model with `h_v = 0` and the model with `σ_v = ±1`; in the second one `v` is removed and
its spin becomes a field on its neighbours. For `⟨σ_o⟩_{g±h}` there is no common mixture, but one
shift of the field at `v` serves both signs as an inequality (`scalar_step`, Lemma 2.1 of the
paper). Here the shift is given by an explicit formula.

`cov_le_zero_field` needs no limit: the case `h = δ_v` already gives it.

## References

* J. Ding, J. Song, R. Sun, *A new correlation inequality for Ising models with external fields*,
  arXiv:2107.09243.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace StatMech.Ising.DingSongSun

open StatMech.Sharpness StatMech.Sharpness.InterfaceFreeEnergyUpper

/-! ## A. The scalar inequality -/

/-- Addition law of `tanh`: `tanh (x + y) = tanhAdd (tanh x) (tanh y)`. -/
noncomputable def tanhAdd (a d : ℝ) : ℝ := (a + d) / (1 + a * d)

private lemma tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

private lemma one_add_mul_pos {a d : ℝ} (ha : |a| < 1) (hd : |d| ≤ 1) : 0 < 1 + a * d := by
  have h : |a * d| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg d]
  linarith [(abs_lt.mp h).1]

private lemma one_sub_tanhAdd {a d : ℝ} (h : 0 < 1 + a * d) :
    1 - tanhAdd a d = (1 - a) * (1 - d) / (1 + a * d) := by
  unfold tanhAdd; field_simp; ring

private lemma one_add_tanhAdd {a d : ℝ} (h : 0 < 1 + a * d) :
    1 + tanhAdd a d = (1 + a) * (1 + d) / (1 + a * d) := by
  unfold tanhAdd; field_simp; ring

/-- `tanhAdd z c` is a mixture of `z` and `1`. -/
private lemma tanhAdd_eq_mix {z c : ℝ} (h : 0 < 1 + z * c) :
    tanhAdd z c = (1 - c) / (1 + z * c) * z + (1 - (1 - c) / (1 + z * c)) := by
  unfold tanhAdd; field_simp; ring

/-- One field shift `d` serves both signs (Ding, Song and Sun, Lemma 2.1), in the case
`a + b ≥ 0`. -/
private lemma exists_shift {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1) (hab : b ≤ a)
    (hs : 0 ≤ a + b) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ d, |d| < 1 ∧
      (1 - c) / (1 + (a - b) / 2 * c) * (1 - tanhAdd a d) ≤ 1 - tanhAdd a c ∧
      (1 - c) / (1 + (a - b) / 2 * c) * (1 + tanhAdd b d) ≤ 1 + tanhAdd b (-c) := by
  obtain ⟨ha1, ha2⟩ := abs_lt.mp ha
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
  have ha0 : 0 ≤ a := by linarith
  set D : ℝ := 1 + (a - b) / 2 * c with hD
  have hDpos : 0 < D := by have := mul_nonneg (sub_nonneg.2 hab) hc0; rw [hD]; linarith
  set N : ℝ := (1 + a * c) + a * D with hN
  have hac : 0 ≤ a * c := mul_nonneg ha0 hc0
  have hNpos : 0 < N := by have := mul_nonneg ha0 hDpos.le; rw [hN]; linarith
  set d : ℝ := (a + b) / 2 * c / N with hd
  have hdN : d * N = (a + b) / 2 * c := by rw [hd]; field_simp
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hd1 : d < 1 := by
    rw [hd, div_lt_one hNpos, hN, hD]
    have := mul_nonneg (sub_nonneg.2 hab) hc0
    nlinarith [mul_nonneg ha0 this]
  have hdabs : |d| < 1 := abs_lt.2 ⟨by linarith, hd1⟩
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc1.le⟩
  have hncabs : |-c| ≤ 1 := by rwa [abs_neg]
  have p1 := one_add_mul_pos ha hdabs.le
  have p2 := one_add_mul_pos ha hcabs
  have p3 := one_add_mul_pos hb hdabs.le
  have p4 := one_add_mul_pos hb hncabs
  -- the choice of `d`
  have key : (1 + a * c) * (1 - d) = D * (1 + a * d) := by
    have : d * ((1 + a * c) + a * D) = (1 + a * c) - D := by
      rw [← hN, hdN, hD]; ring
    linarith
  have key2 : (1 + b * -c) * (1 + d) ≤ D * (1 + b * d) := by
    -- the two left sides add to `2 D`, the two right quotients to at least `2`
    have e : 1 + b * -c = 2 * D - (1 + a * c) := by rw [hD]; ring
    have h1 : (0 : ℝ) < 1 - d := by linarith
    have h2 : (1 - d) * ((1 + b * -c) * (1 + d)) ≤ (1 - d) * (D * (1 + b * d)) := by
      have : (1 - d) * ((1 + b * -c) * (1 + d)) =
          2 * D * (1 - d) * (1 + d) - (1 + d) * (D * (1 + a * d)) := by
        rw [e, ← key]; ring
      rw [this]
      have q : 0 ≤ D * ((a + b) * d + (2 + a - b) * d ^ 2) := by
        have : 0 ≤ (2 + a - b) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
        exact mul_nonneg hDpos.le (add_nonneg (mul_nonneg hs hd0) this)
      nlinarith [q]
    exact le_of_mul_le_mul_left h2 h1
  refine ⟨d, hdabs, ?_, ?_⟩
  · rw [one_sub_tanhAdd p1, one_sub_tanhAdd p2, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) p2]
    apply le_of_eq
    linear_combination (1 - c) * (1 - a) * key
  · rw [one_add_tanhAdd p3, one_add_tanhAdd p4, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) p4]
    have : 0 ≤ (1 - c) * (1 + b) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left key2 this]

private lemma scalar_step_aux {p q m m' a b c z X W : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : |a| < 1) (hb : |b| < 1) (hab : b ≤ a) (hs : 0 ≤ a + b)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h1 : ∀ d, |d| < 1 → (m + p * tanhAdd a d) - (m' + q * tanhAdd b d) ≤ X)
    (h2 : (m + p) - (m' - q) ≤ W) (h3 : a - b ≤ 2 * z) :
    (m + p * tanhAdd a c) - (m' + q * tanhAdd b (-c)) ≤
      (1 - c) / (1 + z * c) * X + (1 - (1 - c) / (1 + z * c)) * W := by
  obtain ⟨d, hd, e1, e2⟩ := exists_shift ha hb hab hs hc0 hc1
  set α : ℝ := (1 - c) / (1 + z * c) with hα
  set αw : ℝ := (1 - c) / (1 + (a - b) / 2 * c) with hαw
  have hpos : 0 < 1 + (a - b) / 2 * c := by
    have := mul_nonneg (sub_nonneg.2 hab) hc0; linarith
  have hle : (a - b) / 2 * c ≤ z * c := mul_le_mul_of_nonneg_right (by linarith) hc0
  have hpos' : 0 < 1 + z * c := by linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hpos'.le
  have hααw : α ≤ αw := div_le_div_of_nonneg_left (by linarith) hpos (by linarith)
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hpos']
    have : 0 ≤ (a - b) / 2 * c := mul_nonneg (by linarith) hc0
    linarith
  have t1 : 0 ≤ 1 - tanhAdd a d := by
    rw [one_sub_tanhAdd (one_add_mul_pos ha hd.le)]
    exact div_nonneg (mul_nonneg (by linarith [(abs_lt.mp ha).2]) (by linarith [(abs_lt.mp hd).2]))
      (one_add_mul_pos ha hd.le).le
  have t2 : 0 ≤ 1 + tanhAdd b d := by
    rw [one_add_tanhAdd (one_add_mul_pos hb hd.le)]
    exact div_nonneg (mul_nonneg (by linarith [(abs_lt.mp hb).1]) (by linarith [(abs_lt.mp hd).1]))
      (one_add_mul_pos hb hd.le).le
  have f1 : α * (1 - tanhAdd a d) ≤ 1 - tanhAdd a c :=
    (mul_le_mul_of_nonneg_right hααw t1).trans e1
  have f2 : α * (1 + tanhAdd b d) ≤ 1 + tanhAdd b (-c) :=
    (mul_le_mul_of_nonneg_right hααw t2).trans e2
  have g1 := mul_le_mul_of_nonneg_left f1 hp
  have g2 := mul_le_mul_of_nonneg_left f2 hq
  have g3 := mul_le_mul_of_nonneg_left (h1 d hd) hα0
  have g4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hα1)
  linarith

private lemma tanhAdd_neg_neg (a d : ℝ) : tanhAdd (-a) (-d) = -tanhAdd a d := by
  unfold tanhAdd; rw [neg_mul_neg, ← neg_add, neg_div]

/-- The scalar inequality behind the induction step, for either sign of `a + b`. -/
lemma scalar_step {p q m m' a b c z X W : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : |a| < 1) (hb : |b| < 1) (hab : b ≤ a)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h1 : ∀ d, |d| < 1 → (m + p * tanhAdd a d) - (m' + q * tanhAdd b d) ≤ X)
    (h2 : (m + p) - (m' - q) ≤ W) (h3 : a - b ≤ 2 * z) :
    (m + p * tanhAdd a c) - (m' + q * tanhAdd b (-c)) ≤
      (1 - c) / (1 + z * c) * X + (1 - (1 - c) / (1 + z * c)) * W := by
  rcases le_total 0 (a + b) with hs | hs
  · exact scalar_step_aux hp hq ha hb hab hs hc0 hc1 h1 h2 h3
  · have := scalar_step_aux (p := q) (q := p) (m := -m') (m' := -m) (a := -b) (b := -a) (c := c)
      (z := z) (X := X) (W := W) hq hp (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
      (by linarith) hc0 hc1 (fun d hd => ?_) (by linarith) (by linarith)
    · rw [tanhAdd_neg_neg, show tanhAdd (-b) c = -tanhAdd b (-c) by
        rw [← tanhAdd_neg_neg, neg_neg]] at this
      linarith
    · have := h1 (-d) (by rwa [abs_neg])
      rw [show tanhAdd (-b) d = -tanhAdd b (-d) by rw [← tanhAdd_neg_neg, neg_neg],
        show tanhAdd (-a) d = -tanhAdd a (-d) by rw [← tanhAdd_neg_neg, neg_neg]]
      linarith

/-! ## B. Conditioning on one spin -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges that do not touch `v`. -/
def cutE (E : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) := E.filter fun e => v ∉ e

/-- The field on `x` created by the spin `σ_v = 1`. -/
noncomputable def star (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (v x : V) : ℝ :=
  if x ≠ v ∧ s(v, x) ∈ E then J s(v, x) else 0

omit [Fintype V] in
lemma star_nonneg {E : Finset (Sym2 V)} {J : Sym2 V → ℝ} (hJ : ∀ e ∈ E, 0 ≤ J e) (v x : V) :
    0 ≤ star E J v x := by
  unfold star; split_ifs with h
  exacts [hJ _ h.2, le_rfl]

omit [Fintype V] in
@[simp] lemma star_self (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (v : V) : star E J v v = 0 := by
  simp [star]

/-- The constant contributed by a loop at `v`, if there is one. -/
noncomputable def loop (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (v : V) : ℝ :=
  if s(v, v) ∈ E then J s(v, v) else 0

lemma sum_bond_split (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (v : V) (s : ConfigSpace V) :
    ∑ e ∈ E, J e * bond s e = ∑ e ∈ cutE E v, J e * bond s e + loop E J v +
      spin s v * ∑ x, star E J v x * spin s x := by
  have h1 : ∑ e ∈ E.filter (fun e => v ∈ e), J e * bond s e =
      ∑ x, if s(v, x) ∈ E then J s(v, x) * (spin s v * spin s x) else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => s(v, x)) ?_ ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x _ y _ h; exact Sym2.congr_right.1 h
    · intro e he
      rw [mem_filter] at he
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 he.2
      exact ⟨x, by simpa using he.1, rfl⟩
    · intro x _; rw [bond_mk]
  have h2 : ∑ x, (if s(v, x) ∈ E then J s(v, x) * (spin s v * spin s x) else 0) =
      loop E J v + spin s v * ∑ x, star E J v x * spin s x := by
    rw [← Finset.add_sum_erase _ _ (mem_univ v),
      ← Finset.add_sum_erase _ (fun x => star E J v x * spin s x) (mem_univ v),
      star_self, zero_mul, zero_add, Finset.mul_sum]
    congr 1
    · simp [loop, spin_sq]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := (mem_erase.1 hx).1
      by_cases h : s(v, x) ∈ E <;> simp [star, h, hx']
      ring
  rw [← Finset.sum_filter_add_sum_filter_not E (fun e => v ∈ e), h1, h2]
  unfold cutE; ring

/-- The field seen by the other spins when `σ_v = ε`. -/
noncomputable def condField (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (v : V) (ε : ℝ) :
    V → ℝ := fun x => Function.update f v 0 x + ε * star E J v x

omit [Fintype V] in
@[simp] lemma condField_self (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (v : V) (ε : ℝ) :
    condField E J f v ε v = 0 := by simp [condField]

lemma sum_update_field (f : V → ℝ) (v : V) (H : ℝ) (s : ConfigSpace V) :
    ∑ x, Function.update f v H x * spin s x =
      H * spin s v + ∑ x, Function.update f v 0 x * spin s x := by
  rw [← Finset.add_sum_erase _ _ (mem_univ v),
    ← Finset.add_sum_erase _ (fun x => Function.update f v 0 x * spin s x) (mem_univ v)]
  simp only [Function.update_self, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Function.update_of_ne (mem_erase.1 hx).1, Function.update_of_ne (mem_erase.1 hx).1]

/-- The weight, split according to the spin at `v`. -/
lemma wJ_split (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (v : V) (H : ℝ)
    (s : ConfigSpace V) :
    wJ E J (Function.update f v H) s = Real.exp (loop E J v) *
      ((1 + spin s v) / 2 * (Real.exp H * wJ (cutE E v) J (condField E J f v 1) s) +
        (1 - spin s v) / 2 * (Real.exp (-H) * wJ (cutE E v) J (condField E J f v (-1)) s)) := by
  have hc : ∀ ε : ℝ, ∑ x, condField E J f v ε x * spin s x =
      ∑ x, Function.update f v 0 x * spin s x + ε * ∑ x, star E J v x * spin s x := by
    intro ε
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold condField; ring
  unfold wJ
  rw [sum_bond_split E J v s, sum_update_field, hc, hc]
  rcases spin_eq_pm s v with h | h <;> rw [h]
  · rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
    simp only [sub_self, zero_div, zero_mul, add_zero, one_mul, mul_one, ← Real.exp_add]
    congr 1; ring
  · rw [show ((1 : ℝ) + -1) / 2 = 0 by norm_num, show ((1 : ℝ) - -1) / 2 = 1 by norm_num]
    simp only [zero_mul, zero_add, one_mul, ← Real.exp_add]
    congr 1; ring

/-- Flip the spin at `v`. -/
def flipAt (v : V) (s : ConfigSpace V) : ConfigSpace V := Function.update s v (!s v)

omit [Fintype V] in
lemma flipAt_involutive (v : V) : Function.Involutive (flipAt v) := by
  intro s; simp [flipAt]

omit [Fintype V] in
lemma spin_flipAt_self (v : V) (s : ConfigSpace V) : spin (flipAt v s) v = -spin s v := by
  cases h : s v <;> simp [flipAt, spin, h]

omit [Fintype V] in
lemma spin_flipAt_of_ne {v x : V} (hx : x ≠ v) (s : ConfigSpace V) :
    spin (flipAt v s) x = spin s x := by simp [flipAt, spin, Function.update_of_ne hx]

lemma wJ_flipAt (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {f : V → ℝ} {v : V} (hf : f v = 0)
    (s : ConfigSpace V) : wJ (cutE E v) J f (flipAt v s) = wJ (cutE E v) J f s := by
  unfold wJ
  congr 2
  · refine Finset.sum_congr rfl fun e he => ?_
    have hv : v ∉ e := (mem_filter.1 he).2
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.mem_iff, not_or] at hv
      rw [bond_mk, bond_mk, spin_flipAt_of_ne (Ne.symm hv.1), spin_flipAt_of_ne (Ne.symm hv.2)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = v
    · subst hx; simp [hf]
    · rw [spin_flipAt_of_ne hx]

lemma sum_spin_mul_eq_zero {v : V} {F : ConfigSpace V → ℝ} (hF : ∀ s, F (flipAt v s) = F s) :
    ∑ s, spin s v * F s = 0 := by
  have h : ∑ s, spin s v * F s = ∑ s, -(spin s v * F s) := by
    rw [← Equiv.sum_comp (flipAt_involutive v).toPerm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Function.Involutive.coe_toPerm]
    rw [spin_flipAt_self, hF]; ring
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- Sums of an observable that does not see `v`, with and without `σ_v`. -/
lemma sum_wJ_split (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (v : V) (H : ℝ)
    {F : ConfigSpace V → ℝ} (hF : ∀ s, F (flipAt v s) = F s) :
    (∑ s, F s * wJ E J (Function.update f v H) s = Real.exp (loop E J v) / 2 *
      (Real.exp H * ∑ s, F s * wJ (cutE E v) J (condField E J f v 1) s +
        Real.exp (-H) * ∑ s, F s * wJ (cutE E v) J (condField E J f v (-1)) s)) ∧
    (∑ s, spin s v * F s * wJ E J (Function.update f v H) s = Real.exp (loop E J v) / 2 *
      (Real.exp H * ∑ s, F s * wJ (cutE E v) J (condField E J f v 1) s -
        Real.exp (-H) * ∑ s, F s * wJ (cutE E v) J (condField E J f v (-1)) s)) := by
  have z : ∀ ε, ∑ s, spin s v * (F s * wJ (cutE E v) J (condField E J f v ε) s) = 0 := fun ε =>
    sum_spin_mul_eq_zero fun s => by rw [hF, wJ_flipAt E J (condField_self E J f v ε)]
  set L := Real.exp (loop E J v)
  have z1 := z 1
  have z2 := z (-1)
  constructor
  · calc _ = ∑ s, (L / 2 * Real.exp H * (F s * wJ (cutE E v) J (condField E J f v 1) s) +
          L / 2 * Real.exp (-H) * (F s * wJ (cutE E v) J (condField E J f v (-1)) s) +
          L / 2 * Real.exp H * (spin s v * (F s * wJ (cutE E v) J (condField E J f v 1) s)) -
          L / 2 * Real.exp (-H) *
            (spin s v * (F s * wJ (cutE E v) J (condField E J f v (-1)) s))) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [wJ_split]; ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [← Finset.mul_sum]
          rw [z1, z2]; ring
  · calc _ = ∑ s, (L / 2 * Real.exp H * (F s * wJ (cutE E v) J (condField E J f v 1) s) -
          L / 2 * Real.exp (-H) * (F s * wJ (cutE E v) J (condField E J f v (-1)) s) +
          L / 2 * Real.exp H * (spin s v * (F s * wJ (cutE E v) J (condField E J f v 1) s)) +
          L / 2 * Real.exp (-H) *
            (spin s v * (F s * wJ (cutE E v) J (condField E J f v (-1)) s))) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [wJ_split]
          linear_combination (L / 2 * F s * (Real.exp H * wJ (cutE E v) J (condField E J f v 1) s -
            Real.exp (-H) * wJ (cutE E v) J (condField E J f v (-1)) s)) * spin_sq s v
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          simp only [← Finset.mul_sum]
          rw [z1, z2]; ring

/-- The mean spin `⟨σ_x⟩` in the field `f`. -/
noncomputable def mag (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  expJ E J f fun s => spin s x

lemma abs_mag_lt_one (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (x : V) :
    |mag E J f x| < 1 := by
  have hZ := ZJ_pos E J f
  have h1 : 0 < ∑ s, (1 + spin s x) * wJ E J f s := by
    refine Finset.sum_pos' (fun s _ => ?_) ⟨fun _ => true, mem_univ _, ?_⟩
    · exact mul_nonneg (by linarith [(abs_le.1 (abs_spin_le_one s x)).1]) (wJ_nonneg _ _ _ _)
    · exact mul_pos (by simp [spin]) (wJ_pos _ _ _ _)
  have h2 : 0 < ∑ s, (1 - spin s x) * wJ E J f s := by
    refine Finset.sum_pos' (fun s _ => ?_) ⟨fun _ => false, mem_univ _, ?_⟩
    · exact mul_nonneg (by linarith [(abs_le.1 (abs_spin_le_one s x)).2]) (wJ_nonneg _ _ _ _)
    · exact mul_pos (by simp [spin]) (wJ_pos _ _ _ _)
  simp only [add_mul, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
  have hZ' : ∑ s, wJ E J f s = ZJ E J f := rfl
  rw [hZ'] at h1 h2
  unfold mag expJ
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ hZ]; linarith
  · rw [div_lt_one hZ]; linarith

lemma ZJ_split (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (v : V) (H : ℝ) :
    ZJ E J (Function.update f v H) = Real.exp (loop E J v) / 2 *
      (Real.exp H * ZJ (cutE E v) J (condField E J f v 1) +
        Real.exp (-H) * ZJ (cutE E v) J (condField E J f v (-1))) := by
  have := (sum_wJ_split E J f v H (F := fun _ => 1) fun _ => rfl).1
  simpa [ZJ] using this

/-- Effect of the field at `v` on `⟨σ_v⟩`. -/
lemma mag_update_self (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (v : V) (H K : ℝ) :
    mag E J (Function.update f v (H + K)) v =
      tanhAdd (mag E J (Function.update f v H) v) (Real.tanh K) := by
  have key : ∀ H, mag E J (Function.update f v H) v =
      (Real.exp H * ZJ (cutE E v) J (condField E J f v 1) -
        Real.exp (-H) * ZJ (cutE E v) J (condField E J f v (-1))) /
      (Real.exp H * ZJ (cutE E v) J (condField E J f v 1) +
        Real.exp (-H) * ZJ (cutE E v) J (condField E J f v (-1))) := by
    intro H
    have := (sum_wJ_split E J f v H (F := fun _ => 1) fun _ => rfl).2
    simp only [mul_one, one_mul] at this
    unfold mag expJ
    rw [this, ZJ_split, mul_div_mul_left _ _ (by positivity)]
    rfl
  have hP := ZJ_pos (cutE E v) J (condField E J f v 1)
  have hM := ZJ_pos (cutE E v) J (condField E J f v (-1))
  set P := ZJ (cutE E v) J (condField E J f v 1)
  set M := ZJ (cutE E v) J (condField E J f v (-1))
  rw [key, key, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, neg_add, Real.exp_add,
    Real.exp_add]
  have e1 := Real.exp_pos H
  have e2 := Real.exp_pos (-H)
  have e3 := Real.exp_pos K
  have e4 := Real.exp_pos (-K)
  generalize Real.exp H = p at *
  generalize Real.exp (-H) = q at *
  generalize Real.exp K = r at *
  generalize Real.exp (-K) = t at *
  have n1 : 0 < p * P + q * M := by positivity
  have n2 : 0 < p * r * P + q * t * M := by positivity
  have n3 : 0 < r + t := by positivity
  unfold tanhAdd
  have e : 1 + (p * P - q * M) / (p * P + q * M) * ((r - t) / 2 / ((r + t) / 2)) =
      2 * (p * r * P + q * t * M) / ((p * P + q * M) * (r + t)) := by field_simp; ring
  rw [e]
  field_simp
  ring

/-- `⟨σ_o⟩` through the two conditional means given `σ_v`. -/
lemma mag_update_of_ne (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) {o v : V} (ho : o ≠ v)
    (H : ℝ) :
    mag E J (Function.update f v H) o =
      (mag (cutE E v) J (condField E J f v 1) o + mag (cutE E v) J (condField E J f v (-1)) o) / 2 +
      (mag (cutE E v) J (condField E J f v 1) o - mag (cutE E v) J (condField E J f v (-1)) o) / 2 *
        mag E J (Function.update f v H) v := by
  have h1 := (sum_wJ_split E J f v H (F := fun s => spin s o) fun s => spin_flipAt_of_ne ho s).1
  have h2 := (sum_wJ_split E J f v H (F := fun _ => 1) fun _ => rfl).2
  simp only [mul_one, one_mul] at h2
  have hP := ZJ_pos (cutE E v) J (condField E J f v 1)
  have hM := ZJ_pos (cutE E v) J (condField E J f v (-1))
  unfold mag expJ
  rw [h1, h2, ZJ_split, mul_div_mul_left _ _ (by positivity), mul_div_mul_left _ _ (by positivity)]
  change _ = _ + _ * ((_ * ZJ _ _ _ - _ * ZJ _ _ _) / _)
  have e1 := Real.exp_pos H
  have e2 := Real.exp_pos (-H)
  field_simp
  ring

lemma mag_neg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) (x : V) :
    mag E J (-f) x = -mag E J f x := expJ_spin_neg_field E J f x

lemma mag_mono {E : Finset (Sym2 V)} {J : Sym2 V → ℝ} (hJ : ∀ e ∈ E, 0 ≤ J e) {f f' : V → ℝ}
    (h : ∀ x, f x ≤ f' x) (x : V) : mag E J f x ≤ mag E J f' x :=
  expJ_mono_field E J f f' hJ h (monotone_spin x)

/-! ## C. The Ding–Song–Sun inequality -/

/-- The induction: `S` contains every vertex that carries an edge, `T` every vertex where `h` is
not zero. -/
private lemma main_aux (n : ℕ) : ∀ (S : Finset V), S.card = n →
    ∀ (m : ℕ) (T : Finset V), T.card = m → T ⊆ S →
    ∀ (E : Finset (Sym2 V)) (J : Sym2 V → ℝ), (∀ e ∈ E, 0 ≤ J e) → (∀ e ∈ E, ∀ x ∈ e, x ∈ S) →
    ∀ (g h : V → ℝ), (∀ x, 0 ≤ h x) → (∀ x, x ∉ T → h x = 0) → ∀ o,
      mag E J (g + h) o - mag E J (g - h) o ≤ 2 * mag E J h o := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro S hS m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro T hT hTS E J hJ hE g h hh hhT o
  by_cases hT' : ∃ v ∈ T, v ≠ o
  · -- remove the field at `v`, or remove `v`
    obtain ⟨v, hvT, hvo⟩ := hT'
    have hov : o ≠ v := Ne.symm hvo
    have hvS := hTS hvT
    set h0 := Function.update h v 0 with hh0
    have hh0n : ∀ x, 0 ≤ h0 x := by
      intro x; by_cases hx : x = v
      · subst hx; simp [hh0]
      · rw [hh0, Function.update_of_ne hx]; exact hh x
    have inner : ∀ g' : V → ℝ, ∀ x, mag E J (g' + h0) x - mag E J (g' - h0) x ≤
        2 * mag E J h0 x := fun g' => ihm (T.erase v).card
      (by rw [← hT]; exact Finset.card_erase_lt_of_mem hvT) (T.erase v) rfl
      ((erase_subset _ _).trans hTS) E J hJ hE g' h0 hh0n (by
        intro x hx
        by_cases hxv : x = v
        · subst hxv; simp [hh0]
        · rw [hh0, Function.update_of_ne hxv]
          exact hhT x fun hxT => hx (mem_erase.2 ⟨hxv, hxT⟩))
    have outer := ihn (S.erase v).card (by rw [← hS]; exact Finset.card_erase_lt_of_mem hvS)
      (S.erase v) rfl (S.erase v).card (S.erase v) rfl subset_rfl (cutE E v) J
      (fun e he => hJ e (mem_filter.1 he).1)
      (fun e he x hx => mem_erase.2 ⟨fun hxv => (mem_filter.1 he).2 (hxv ▸ hx),
        hE e (mem_filter.1 he).1 x hx⟩)
      (Function.update g v 0) (condField E J h v 1)
      (fun x => add_nonneg (hh0n x) (by simpa using star_nonneg hJ v x))
      (by
        intro x hx
        by_cases hxv : x = v
        · subst hxv; simp
        · have hxS : x ∉ S := fun h => hx (mem_erase.2 ⟨hxv, h⟩)
          have : s(v, x) ∉ E := fun he => hxS (hE _ he x (by simp))
          simp [condField, star, this, Function.update_of_ne hxv, hhT x fun h => hxS (hTS h)]) o
    have hE' : ∀ e ∈ cutE E v, 0 ≤ J e := fun e he => hJ e (mem_filter.1 he).1
    -- the three fields, written as updates at `v`
    have r1 : g + h = Function.update (g + h) v (g v + h v) := by
      rw [← Pi.add_apply, Function.update_eq_self]
    have r2 : g - h = Function.update (g - h) v (g v + -h v) := by
      rw [← sub_eq_add_neg, ← Pi.sub_apply, Function.update_eq_self]
    have r3 : h = Function.update h v (0 + h v) := by rw [zero_add, Function.update_eq_self]
    have u1 : ∀ H, Function.update g v H + h0 = Function.update (g + h) v H := by
      intro H; ext x; by_cases hx : x = v
      · subst hx; simp [hh0]
      · simp [hh0, Function.update_of_ne hx]
    have u2 : ∀ H, Function.update g v H - h0 = Function.update (g - h) v H := by
      intro H; ext x; by_cases hx : x = v
      · subst hx; simp [hh0]
      · simp [hh0, Function.update_of_ne hx]
    have c1 : Function.update g v 0 + condField E J h v 1 = condField E J (g + h) v 1 := by
      ext x; by_cases hx : x = v
      · subst hx; simp [condField]
      · simp [condField, Function.update_of_ne hx]; ring
    have c2 : Function.update g v 0 - condField E J h v 1 = condField E J (g - h) v (-1) := by
      ext x; by_cases hx : x = v
      · subst hx; simp [condField]
      · simp [condField, Function.update_of_ne hx]; ring
    rw [c1, c2] at outer
    have mono : ∀ f : V → ℝ, mag (cutE E v) J (condField E J f v (-1)) o ≤
        mag (cutE E v) J (condField E J f v 1) o := fun f =>
      mag_mono hE' (fun x => by unfold condField; linarith [star_nonneg hJ v x]) o
    set a := mag E J (Function.update (g + h) v (g v)) v with ha
    set b := mag E J (Function.update (g - h) v (g v)) v with hb
    set z := mag E J h0 v with hz
    have hab : b ≤ a := mag_mono hJ (fun x => by
      by_cases hx : x = v
      · subst hx; simp
      · simp only [Function.update_of_ne hx, Pi.sub_apply, Pi.add_apply]; linarith [hh x]) v
    have habz : a - b ≤ 2 * z := by
      have := inner (Function.update g v (g v)) v
      rwa [u1, u2] at this
    have hc0 : 0 ≤ Real.tanh (h v) := tanh_nonneg (hh v)
    have hc1 : Real.tanh (h v) < 1 := Real.tanh_lt_one _
    have step := scalar_step (c := Real.tanh (h v)) (z := z) (X := 2 * mag E J h0 o)
      (W := 2 * mag (cutE E v) J (condField E J h v 1) o)
      (sub_nonneg.2 (mono (g + h)) |> fun h => div_nonneg h zero_le_two)
      (sub_nonneg.2 (mono (g - h)) |> fun h => div_nonneg h zero_le_two)
      (m := (mag (cutE E v) J (condField E J (g + h) v 1) o +
        mag (cutE E v) J (condField E J (g + h) v (-1)) o) / 2)
      (m' := (mag (cutE E v) J (condField E J (g - h) v 1) o +
        mag (cutE E v) J (condField E J (g - h) v (-1)) o) / 2)
      (abs_mag_lt_one _ _ _ _) (abs_mag_lt_one _ _ _ _) hab hc0 hc1
      (fun d hd => by
        have hd' := Real.tanh_artanh (Set.mem_Ioo.2 (abs_lt.1 hd))
        have := inner (Function.update g v (g v + Real.artanh d)) o
        rw [u1, u2, mag_update_of_ne E J (g + h) hov, mag_update_of_ne E J (g - h) hov,
          mag_update_self, mag_update_self, hd'] at this
        exact this)
      (by linarith) habz
    have hz1 := abs_mag_lt_one E J h0 v
    have e3 := mag_update_of_ne E J h hov (0 + h v)
    have e4 := mag_update_of_ne E J h hov 0
    rw [mag_update_self, ← hh0, ← hz, ← r3] at e3
    rw [← hh0, ← hz] at e4
    have e1 := mag_update_of_ne E J (g + h) hov (g v + h v)
    have e2 := mag_update_of_ne E J (g - h) hov (g v + -h v)
    rw [mag_update_self, ← ha, ← r1] at e1
    rw [mag_update_self, ← hb, ← r2, Real.tanh_neg] at e2
    rw [e1, e2, e3]
    refine step.trans (le_of_eq ?_)
    rw [e4]
    rw [tanhAdd_eq_mix (one_add_mul_pos hz1 (abs_le.2 ⟨by linarith, hc1.le⟩))]
    ring
  · -- only the field at `o` is left
    push Not at hT'
    have hho : ∀ x, x ≠ o → h x = 0 := fun x hx => hhT x fun hxT => hx (hT' x hxT)
    have r1 : g + h = Function.update g o (g o + h o) := by
      ext x; by_cases hx : x = o
      · subst hx; simp
      · simp [Function.update_of_ne hx, hho x hx]
    have r2 : g - h = Function.update g o (g o + -h o) := by
      ext x; by_cases hx : x = o
      · subst hx; simp [sub_eq_add_neg]
      · simp [Function.update_of_ne hx, hho x hx]
    have r3 : h = Function.update (0 : V → ℝ) o (0 + h o) := by
      ext x; by_cases hx : x = o
      · subst hx; simp
      · simp [Function.update_of_ne hx, hho x hx]
    have z0 : mag E J (Function.update (0 : V → ℝ) o 0) o = 0 := by
      have := mag_neg E J 0 o
      rw [neg_zero] at this
      rw [show Function.update (0 : V → ℝ) o 0 = 0 from Function.update_eq_self o (0 : V → ℝ)]
      linarith
    have e3 : mag E J h o = Real.tanh (h o) := by
      conv_lhs => rw [r3]
      rw [mag_update_self, z0]; simp [tanhAdd]
    rw [e3, r1, r2, mag_update_self, mag_update_self, Real.tanh_neg]
    have ha := abs_mag_lt_one E J (Function.update g o (g o)) o
    set a := mag E J (Function.update g o (g o)) o
    have hc0 : 0 ≤ Real.tanh (h o) := tanh_nonneg (hh o)
    have hc1 : Real.tanh (h o) < 1 := Real.tanh_lt_one _
    set c := Real.tanh (h o)
    have p1 : 0 < 1 + a * c := one_add_mul_pos ha (abs_le.2 ⟨by linarith, hc1.le⟩)
    have p2 : 0 < 1 + a * -c := one_add_mul_pos ha (by
      rw [abs_neg]; exact abs_le.2 ⟨by linarith, hc1.le⟩)
    unfold tanhAdd
    rw [div_sub_div _ _ p1.ne' p2.ne', div_le_iff₀ (mul_pos p1 p2)]
    have : 0 ≤ c * (a ^ 2 * (1 - c ^ 2)) :=
      mul_nonneg hc0 (mul_nonneg (sq_nonneg a) (by nlinarith))
    nlinarith

/-- **The Ding–Song–Sun inequality** (arXiv:2107.09243, Theorem 1.1, finite fields).
For ferromagnetic couplings, any real field `g` and any field `h ≥ 0`,
`⟨σ_o⟩_{g+h} - ⟨σ_o⟩_{g-h} ≤ ⟨σ_o⟩_h - ⟨σ_o⟩_{-h}`. -/
theorem expJ_spin_add_sub_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (g h : V → ℝ) (hh : ∀ x, 0 ≤ h x) (o : V) :
    expJ E J (g + h) (fun s => spin s o) - expJ E J (g - h) (fun s => spin s o) ≤
      expJ E J h (fun s => spin s o) - expJ E J (-h) (fun s => spin s o) := by
  have := main_aux _ (univ : Finset V) rfl _ univ rfl subset_rfl E J hJ (fun _ _ _ _ => mem_univ _)
    g h hh (fun x hx => absurd (mem_univ x) hx) o
  have hn := mag_neg E J h o
  unfold mag at this hn
  rw [hn]; linarith

/-! ## D. Covariances are largest at zero field -/

/-- Covariance through the conditional means given `σ_v`. -/
lemma cov_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (f : V → ℝ) {o v : V} (ho : o ≠ v) :
    expJ E J f (fun s => spin s v * spin s o) - mag E J f o * mag E J f v =
      (mag (cutE E v) J (condField E J f v 1) o - mag (cutE E v) J (condField E J f v (-1)) o) / 2 *
        (1 - mag E J f v ^ 2) := by
  have hf : f = Function.update f v (f v) := (Function.update_eq_self v f).symm
  have h1 := (sum_wJ_split E J f v (f v) (F := fun s => spin s o)
    fun s => spin_flipAt_of_ne ho s).2
  have h2 := (sum_wJ_split E J f v (f v) (F := fun _ => 1) fun _ => rfl).2
  have h3 := ZJ_split E J f v (f v)
  have h4 := mag_update_of_ne E J f ho (f v)
  simp only [mul_one, one_mul] at h2
  rw [← hf] at h1 h2 h3 h4
  have hP := ZJ_pos (cutE E v) J (condField E J f v 1)
  have hM := ZJ_pos (cutE E v) J (condField E J f v (-1))
  have e1 := Real.exp_pos (f v)
  have e2 := Real.exp_pos (-f v)
  set A := mag (cutE E v) J (condField E J f v 1) o with hA
  set B := mag (cutE E v) J (condField E J f v (-1)) o with hB
  have hC : expJ E J f (fun s => spin s v * spin s o) =
      (1 + mag E J f v) / 2 * A - (1 - mag E J f v) / 2 * B := by
    rw [hA, hB]
    unfold mag expJ
    rw [h1, h2, h3, mul_div_mul_left _ _ (by positivity), mul_div_mul_left _ _ (by positivity)]
    change _ = (1 + (_ * ZJ _ _ _ - _ * ZJ _ _ _) / _) / 2 * _ -
      (1 - (_ * ZJ _ _ _ - _ * ZJ _ _ _) / _) / 2 * _
    field_simp
    ring
  rw [hC, h4]; ring

/-- **Covariances are largest at zero field** (Ding–Song–Sun, Corollary 1.3, finite fields).
For ferromagnetic couplings and a real field `g` of any sign,
`⟨σ_u σ_v⟩_g - ⟨σ_u⟩_g ⟨σ_v⟩_g ≤ ⟨σ_u σ_v⟩_0`. -/
theorem cov_le_zero_field (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (g : V → ℝ) (u v : V) :
    expJ E J g (fun s => spin s u * spin s v) -
        expJ E J g (fun s => spin s u) * expJ E J g (fun s => spin s v) ≤
      expJ E J 0 (fun s => spin s u * spin s v) := by
  by_cases huv : u = v
  · subst huv
    have one : ∀ f, expJ E J f (fun s => spin s u * spin s u) = 1 := by
      intro f
      simp only [spin_sq]
      unfold expJ
      simp only [one_mul]
      exact div_self (ZJ_pos E J f).ne'
    rw [one, one]
    linarith [mul_self_nonneg (expJ E J g fun s => spin s u)]
  have m0 : ∀ x, mag E J 0 x = 0 := fun x => by
    have := mag_neg E J 0 x
    rw [neg_zero] at this; linarith
  have cg := cov_eq E J g huv
  have c0 := cov_eq E J 0 huv
  rw [m0, m0] at c0
  -- the inequality with `h` equal to `1` at `v`
  have key := expJ_spin_add_sub_le E J hJ g (Function.update (0 : V → ℝ) v 1) (fun x => by
    by_cases hx : x = v
    · subst hx; simp
    · simp [Function.update_of_ne hx]) u
  have r1 : g + Function.update (0 : V → ℝ) v 1 = Function.update g v (g v + 1) := by
    ext x; by_cases hx : x = v
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  have r2 : g - Function.update (0 : V → ℝ) v 1 = Function.update g v (g v + -1) := by
    ext x; by_cases hx : x = v
    · subst hx; simp [sub_eq_add_neg]
    · simp [Function.update_of_ne hx]
  have z1 : mag E J (Function.update (0 : V → ℝ) v 0) v = 0 := by
    rw [show Function.update (0 : V → ℝ) v 0 = 0 from Function.update_eq_self v (0 : V → ℝ),
      m0]
  have z2 := mag_update_of_ne E J 0 huv 0
  rw [z1, show Function.update (0 : V → ℝ) v 0 = 0 from Function.update_eq_self v (0 : V → ℝ),
    m0] at z2
  have k0 := mag_update_of_ne E J 0 huv (0 + 1)
  rw [mag_update_self, z1, zero_add] at k0
  have key' : mag E J (Function.update g v (g v + 1)) u -
      mag E J (Function.update g v (g v + -1)) u ≤
        2 * mag E J (Function.update (0 : V → ℝ) v 1) u := by
    have hn := mag_neg E J (Function.update (0 : V → ℝ) v 1) u
    rw [r1, r2] at key
    unfold mag at hn ⊢
    rw [hn] at key; linarith
  rw [mag_update_of_ne E J g huv, mag_update_of_ne E J g huv, mag_update_self, mag_update_self,
    Function.update_eq_self, k0, Real.tanh_neg] at key'
  have ha := abs_mag_lt_one E J g v
  set a := mag E J g v
  have hc0 : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 one_pos) (Real.cosh_pos 1)
  have hc1 : Real.tanh 1 < 1 := Real.tanh_lt_one _
  set c := Real.tanh 1
  have mono := mag_mono (E := cutE E v) (J := J) (fun e he => hJ e (mem_filter.1 he).1)
    (f := condField E J g v (-1)) (f' := condField E J g v 1)
    (fun x => by unfold condField; linarith [star_nonneg hJ v x]) u
  have cg' : expJ E J g (fun s => spin s u * spin s v) -
      expJ E J g (fun s => spin s u) * expJ E J g (fun s => spin s v) =
        (mag (cutE E v) J (condField E J g v 1) u -
          mag (cutE E v) J (condField E J g v (-1)) u) / 2 * (1 - a ^ 2) := by
    rw [← cg]; simp only [mul_comm (spin _ v)]; rfl
  have c0' : expJ E J 0 (fun s => spin s u * spin s v) =
      (mag (cutE E v) J (condField E J 0 v 1) u -
          mag (cutE E v) J (condField E J 0 v (-1)) u) / 2 := by
    simp only [mul_comm (spin _ v)] at c0
    linarith
  rw [cg', c0']
  set p := (mag (cutE E v) J (condField E J g v 1) u -
    mag (cutE E v) J (condField E J g v (-1)) u) / 2
  set p0 := (mag (cutE E v) J (condField E J 0 v 1) u -
    mag (cutE E v) J (condField E J 0 v (-1)) u) / 2
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.2 mono) zero_le_two
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc1.le⟩
  have p1 : 0 < 1 + a * c := one_add_mul_pos ha hcabs
  have p2 : 0 < 1 + a * -c := one_add_mul_pos ha (by rwa [abs_neg])
  have hdiff : tanhAdd a c - tanhAdd a (-c) =
      2 * c * (1 - a ^ 2) / ((1 + a * c) * (1 + a * -c)) := by
    unfold tanhAdd
    rw [div_sub_div _ _ p1.ne' p2.ne']
    congr 1; ring
  have h0c : tanhAdd 0 c = c := by simp [tanhAdd]
  rw [h0c] at key'
  have k1 : p * (tanhAdd a c - tanhAdd a (-c)) ≤ 2 * (p0 * c) := by linarith
  have a2 : 0 ≤ 1 - a ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one a).2 ha; linarith
  have hprod : (1 + a * c) * (1 + a * -c) ≤ 1 := by nlinarith [sq_nonneg (a * c)]
  have k2 : 2 * c * (1 - a ^ 2) ≤ tanhAdd a c - tanhAdd a (-c) := by
    rw [hdiff, le_div_iff₀ (mul_pos p1 p2)]
    exact mul_le_of_le_one_right (by positivity) hprod
  have k3 := (mul_le_mul_of_nonneg_left k2 hp).trans k1
  have : (2 * c) * (p * (1 - a ^ 2)) ≤ (2 * c) * p0 := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-! ## E. The fourth cumulant `U₄(u, v, W, W) ≤ 0` -/

/-- Second order necessary condition at a minimum with value zero. -/
private lemma second_deriv_nonneg {φ φ' : ℝ → ℝ} {D : ℝ} (h0 : ∀ t, 0 ≤ φ t) (hz : φ 0 = 0)
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : HasDerivAt φ' D 0) : 0 ≤ D := by
  by_contra hD
  push Not at hD
  have hmin : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t => by rw [hz]; exact h0 t
  have d0 : φ' 0 = 0 := hmin.hasDerivAt_eq_zero (h1 0)
  have hs := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (gt_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hs
  obtain ⟨ε, hε, hs⟩ := hs
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope φ φ' (half_pos hε)
    (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => h1 t)
  have hneg := hs (y := ξ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; linarith [hξ.2]) (ne_of_gt hξ.1)
  rw [slope_def_field, d0, sub_zero, sub_zero, div_neg_iff] at hneg
  have hφ : φ' ξ < 0 := by
    rcases hneg with h | h
    · exact absurd hξ.1 (not_lt.2 h.2.le)
    · exact h.1
  rw [e, hz, sub_zero, sub_zero, div_neg_iff] at hφ
  rcases hφ with h | h
  · linarith [h.2]
  · linarith [h.1, h0 (ε / 2)]

/-- `U₄(u, v, W, W) ≤ 0` for every real combination `W = ∑_x w_x σ_x`, signs allowed:
`⟨σ_u σ_v W²⟩ ≤ ⟨σ_u σ_v⟩ ⟨W²⟩ + 2 ⟨σ_u W⟩ ⟨σ_v W⟩` at zero field. For `w ≥ 0` this is Lebowitz's
inequality. -/
theorem expJ_spin_mul_sq_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (w : V → ℝ) (u v : V) :
    expJ E J 0 (fun s => spin s u * spin s v * (∑ x, w x * spin s x) ^ 2) ≤
      expJ E J 0 (fun s => spin s u * spin s v) * expJ E J 0 (fun s => (∑ x, w x * spin s x) ^ 2) +
        2 * expJ E J 0 (fun s => spin s u * ∑ x, w x * spin s x) *
          expJ E J 0 (fun s => spin s v * ∑ x, w x * spin s x) := by
  set W : ConfigSpace V → ℝ := fun s => ∑ x, w x * spin s x with hW
  let M : (ConfigSpace V → ℝ) → ℝ → ℝ := fun F t => ∑ s, F s * wJ E J (fun x => t * w x) s
  have hM : ∀ F t, HasDerivAt (M F) (M (fun s => F s * W s) t) t := by
    intro F t
    refine (HasDerivAt.fun_sum (u := univ) (A := fun s t => F s * wJ E J (fun x => t * w x) s)
      (A' := fun s => F s * W s * wJ E J (fun x => t * w x) s) fun s _ => ?_)
    have e : ∀ t, wJ E J (fun x => t * w x) s =
        Real.exp ((∑ e ∈ E, J e * bond s e) + t * W s) := by
      intro t; unfold wJ
      rw [hW]; simp only [Finset.mul_sum, mul_assoc]
    simp only [e]
    have := ((((hasDerivAt_id t).mul_const (W s)).const_add
      (∑ e ∈ E, J e * bond s e)).exp).const_mul (F s)
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hM0 : ∀ F, M F 0 = expJ E J 0 F * ZJ E J 0 := by
    intro F
    have : (fun x => (0 : ℝ) * w x) = 0 := by ext; simp
    simp only [M, this]
    unfold expJ
    rw [div_mul_cancel₀ _ (ZJ_pos E J 0).ne']
  set c := expJ E J 0 fun s => spin s u * spin s v with hc
  let F1 : ConfigSpace V → ℝ := fun _ => 1
  let Fu : ConfigSpace V → ℝ := fun s => spin s u
  let Fv : ConfigSpace V → ℝ := fun s => spin s v
  let Fuv : ConfigSpace V → ℝ := fun s => spin s u * spin s v
  let D : (ConfigSpace V → ℝ) → (ConfigSpace V → ℝ) := fun F s => F s * W s
  have hD : ∀ F t, HasDerivAt (M F) (M (D F) t) t := hM
  have hφ1 : ∀ t, HasDerivAt
      (fun t => c * (M F1 t * M F1 t) - M Fuv t * M F1 t + M Fu t * M Fv t)
      (c * (M (D F1) t * M F1 t + M F1 t * M (D F1) t) -
        (M (D Fuv) t * M F1 t + M Fuv t * M (D F1) t) +
        (M (D Fu) t * M Fv t + M Fu t * M (D Fv) t)) t := fun t =>
    ((((hD F1 t).mul (hD F1 t)).const_mul c).sub ((hD Fuv t).mul (hD F1 t))).add
      ((hD Fu t).mul (hD Fv t))
  have hφ2 := ((((hD (D F1) 0).mul (hD F1 0)).add ((hD F1 0).mul (hD (D F1) 0))).const_mul c).sub
    (((hD (D Fuv) 0).mul (hD F1 0)).add ((hD Fuv 0).mul (hD (D F1) 0))) |>.add
    (((hD (D Fu) 0).mul (hD Fv 0)).add ((hD Fu 0).mul (hD (D Fv) 0)))
  have m0 : ∀ x, expJ E J 0 (fun s => spin s x) = 0 := fun x => by
    have := mag_neg E J 0 x
    rw [neg_zero] at this; unfold mag at this; linarith
  have hZ := ZJ_pos E J 0
  have a1 : M F1 0 = ZJ E J 0 := by
    simp only [M, F1, zero_mul, one_mul]; rfl
  have au : M Fu 0 = 0 := by rw [hM0, m0, zero_mul]
  have av : M Fv 0 = 0 := by rw [hM0, m0, zero_mul]
  have auv : M Fuv 0 = c * ZJ E J 0 := hM0 _
  have res := second_deriv_nonneg (fun t => ?_) ?_ hφ1 hφ2
  · have aW : M (D F1) 0 = 0 := by
      rw [hM0]
      have : expJ E J 0 (D F1) = 0 := by
        have e : expJ E J 0 (D F1) = ∑ x, w x * expJ E J 0 (fun s => spin s x) := by
          unfold expJ
          simp only [D, F1, W, one_mul, Finset.sum_mul, ← mul_div_assoc, Finset.mul_sum]
          rw [Finset.sum_comm, Finset.sum_div]
          simp only [mul_assoc]
        rw [e]; simp [m0]
      rw [this, zero_mul]
    have b1 : M (D (D F1)) 0 = expJ E J 0 (fun s => W s ^ 2) * ZJ E J 0 := by
      rw [hM0, show D (D F1) = fun s => W s ^ 2 from funext fun s => by simp only [D, F1]; ring]
    have b2 : M (D (D Fuv)) 0 = expJ E J 0 (fun s => spin s u * spin s v * W s ^ 2) *
        ZJ E J 0 := by
      rw [hM0, show D (D Fuv) = fun s => spin s u * spin s v * W s ^ 2 from
        funext fun s => by simp only [D, Fuv]; ring]
    have b3 : M (D Fu) 0 = expJ E J 0 (fun s => spin s u * W s) * ZJ E J 0 := hM0 _
    have b4 : M (D Fv) 0 = expJ E J 0 (fun s => spin s v * W s) * ZJ E J 0 := hM0 _
    rw [a1, au, av, auv, aW, b1, b2, b3, b4] at res
    have : 0 ≤ ZJ E J 0 ^ 2 * (c * expJ E J 0 (fun s => W s ^ 2) +
        2 * expJ E J 0 (fun s => spin s u * W s) * expJ E J 0 (fun s => spin s v * W s) -
        expJ E J 0 (fun s => spin s u * spin s v * W s ^ 2)) := by
      refine res.trans (le_of_eq ?_); ring
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith
  · have hc' := cov_le_zero_field E J hJ (fun x => t * w x) u v
    have hZt := ZJ_pos E J (fun x => t * w x)
    have a1t : M F1 t = ZJ E J (fun x => t * w x) := by simp [M, F1, ZJ]
    rw [← hc] at hc'
    change M Fuv t / _ - M Fu t / _ * (M Fv t / _) ≤ c at hc'
    change 0 ≤ c * (M F1 t * M F1 t) - M Fuv t * M F1 t + M Fu t * M Fv t
    rw [a1t]
    set Z := ZJ E J (fun x => t * w x)
    have := mul_le_mul_of_nonneg_right hc' (mul_pos hZt hZt).le
    have e : (M Fuv t / Z - M Fu t / Z * (M Fv t / Z)) * (Z * Z) =
      M Fuv t * Z - M Fu t * M Fv t := by field_simp
    linarith
  · rw [a1, au, auv]; ring

end StatMech.Ising.DingSongSun
