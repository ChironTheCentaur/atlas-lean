/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrorsTaylor
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Outer Groups on a Wide Strip: the Vector-Valued Continuation (Qiu, `lem:wide`, part 1)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Lemma `lem:wide`: "The function `V_F` has a holomorphic extension to an open strip
containing `|Re z| ≤ a`, with `‖V_F(x+iY)‖ = ‖V_F(x)‖`." The proof re-expands "in steps smaller
than one quarter of the original uniform radius" and "continues the vectors up and down the strip".

`TwoMirrorsTaylor` (#1002) proves the Taylor step for the *scalar* conclusion of the two-mirror
lemma. Here the output is the *vector-valued holomorphic function* on the strip itself.

## Data
`D x : ℕ → E` for real `|x| < r` (in the application `D x k = V_F^{(k)}(x)`):
* Hankel (`IsHankel`), with a uniform Taylor bound `TaylorBound C ρ`;
* real coherence: `D x' = tshift (x' - x) (D x)` for `|x' - x| < ρ/8` (real analyticity).

## Results
* `tshift_add`: `tshift s (tshift t a) = tshift (s + t) a` for `‖s‖, ‖t‖ < ρ/4` (vector Cauchy
  product of the two Taylor series).
* `stripExt ρ D (x + iy) := ((tshift (i y/M))^[M] (D x)) 0`, `M = ⌊8|y|/ρ⌋₊ + 1` vertical steps.
* `differentiableOn_stripExt`, `stripExt_ofReal`, `norm_stripExt`: `stripExt` is holomorphic on
  `|Re z| < r`, extends `x ↦ D x 0`, and `‖stripExt (x + iy)‖ = ‖D x 0‖`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.WideStrip

open Complex Finset ComplexConjugate Filter Topology
open scoped Nat NNReal
open StatMech.Ising.Scaling.TwoMirrors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## Combinatorics -/

theorem factorial_add_add_le (j k l : ℕ) :
    ((j + k + l)! : ℝ) ≤ 2 ^ j * j ! * (4 ^ k * k !) * (4 ^ l * l !) := by
  have h1 : (j + (k + l)).choose j * j ! * (k + l)! = (j + (k + l))! := by
    have := Nat.add_choose_mul_factorial_mul_factorial (k + l) j
    rw [add_comm (k + l) j, mul_right_comm] at this; exact this
  have h2 : (k + l).choose k * k ! * l ! = (k + l)! := by
    have := Nat.add_choose_mul_factorial_mul_factorial l k
    rw [add_comm l k, mul_right_comm] at this; exact this
  have c1 : (j + (k + l)).choose j ≤ 2 ^ (j + (k + l)) := Nat.choose_le_two_pow _ _
  have c2 : (k + l).choose k ≤ 2 ^ (k + l) := Nat.choose_le_two_pow _ _
  have key : (j + k + l)! ≤ 2 ^ j * j ! * (4 ^ k * k !) * (4 ^ l * l !) := by
    rw [add_assoc, ← h1, ← h2]
    calc (j + (k + l)).choose j * j ! * ((k + l).choose k * k ! * l !)
        ≤ 2 ^ (j + (k + l)) * j ! * (2 ^ (k + l) * k ! * l !) := by gcongr
      _ = 2 ^ j * j ! * (4 ^ k * k !) * (4 ^ l * l !) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  exact_mod_cast key

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- Grouping an absolutely summable double series of vectors by antidiagonals. -/
theorem hasSum_antidiagonal_vec {f : ℕ × ℕ → E} {a : E} (hf : HasSum f a) :
    HasSum (fun N => ∑ p ∈ antidiagonal N, f p) a := by
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff (f := f)).2 hf
  refine h.sigma fun N => ?_
  have := hasSum_fintype (fun c : antidiagonal N => f c.1)
  simpa [Finset.sum_attach] using this

/-! ## Composition of Taylor shifts -/

omit [CompleteSpace E] in
theorem tshift_zero (a : ℕ → E) : tshift 0 a = a := by
  funext j
  unfold tshift
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp

omit [CompleteSpace E] in
theorem summable_double {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound C ρ a) {s t : ℂ}
    (hs : ‖s‖ < ρ / 4) (ht : ‖t‖ < ρ / 4) (j : ℕ) :
    Summable fun p : ℕ × ℕ =>
      ‖((s ^ p.1 / (p.1 ! : ℂ)) * (t ^ p.2 / (p.2 ! : ℂ))) • a (j + p.1 + p.2)‖ := by
  have hC : 0 ≤ C := by
    have := ha 0; simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have gs : Summable fun k : ℕ => ‖(4 * ‖s‖ / ρ) ^ k‖ := by
    simp_rw [norm_pow, Real.norm_eq_abs]
    refine summable_geometric_of_lt_one (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity), div_lt_one hρ]; linarith
  have gt : Summable fun k : ℕ => ‖(4 * ‖t‖ / ρ) ^ k‖ := by
    simp_rw [norm_pow, Real.norm_eq_abs]
    refine summable_geometric_of_lt_one (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity), div_lt_one hρ]; linarith
  have hprod := (summable_mul_of_summable_norm gs gt).mul_left (C * 2 ^ j * j ! / ρ ^ j)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod
  obtain ⟨k, l⟩ := p
  simp only
  rw [norm_smul, norm_mul, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast]
  have hk : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  have hl : (0 : ℝ) < l ! := by exact_mod_cast l.factorial_pos
  have hf := factorial_add_add_le j k l
  calc ‖s‖ ^ k / (k ! : ℝ) * (‖t‖ ^ l / (l ! : ℝ)) * ‖a (j + k + l)‖
      ≤ ‖s‖ ^ k / (k ! : ℝ) * (‖t‖ ^ l / (l ! : ℝ)) * (C * (j + k + l)! / ρ ^ (j + k + l)) :=
        mul_le_mul_of_nonneg_left (ha _) (by positivity)
    _ ≤ ‖s‖ ^ k / (k ! : ℝ) * (‖t‖ ^ l / (l ! : ℝ)) *
          (C * (2 ^ j * j ! * (4 ^ k * k !) * (4 ^ l * l !)) / ρ ^ (j + k + l)) := by
        gcongr
    _ = C * 2 ^ j * j ! / ρ ^ j * ((4 * ‖s‖ / ρ) ^ k * (4 * ‖t‖ / ρ) ^ l) := by
        rw [pow_add, pow_add, div_pow, div_pow, mul_pow, mul_pow]
        field_simp
    _ = _ := rfl

/-- **Composition of Taylor shifts**: `tshift s ∘ tshift t = tshift (s + t)` on data with a Taylor
bound, for steps below a quarter of the radius. -/
theorem tshift_add {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound C ρ a) {s t : ℂ}
    (hs : ‖s‖ < ρ / 4) (ht : ‖t‖ < ρ / 4) : tshift s (tshift t a) = tshift (s + t) a := by
  funext j
  set f : ℕ × ℕ → E := fun p =>
    ((s ^ p.1 / (p.1 ! : ℂ)) * (t ^ p.2 / (p.2 ! : ℂ))) • a (j + p.1 + p.2) with hf
  have hS : Summable f := (summable_double hρ ha hs ht j).of_norm
  have htρ : ‖t‖ < ρ := by linarith
  -- grouping by the first index
  have hfib : ∀ k, HasSum (fun l => f (k, l)) ((s ^ k / (k ! : ℂ)) • tshift t a (j + k)) := by
    intro k
    have h := ((summable_tshift hρ ha htρ (j + k)).of_norm).hasSum.const_smul (s ^ k / (k ! : ℂ))
    convert h using 1
    · funext l
      simp only [hf, mul_smul]
    · rfl
  have h1 : tshift s (tshift t a) j = ∑' p, f p :=
    (hS.hasSum.prod_fiberwise hfib).tsum_eq
  have hanti : ∀ N, ∑ p ∈ antidiagonal N, f p = ((s + t) ^ N / (N ! : ℂ)) • a (j + N) := by
    intro N
    rw [← sum_antidiagonal_pow_div, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := mem_antidiagonal.1 hp
    simp only [hf, add_assoc, hp']
  have h2 := hasSum_antidiagonal_vec hS.hasSum
  simp_rw [hanti] at h2
  rw [h1, ← h2.tsum_eq]
  rfl

/-! ### Imaginary steps and their iterates -/

theorem conj_I_mul_ofReal (t : ℝ) : (starRingEnd ℂ) (I * (t : ℂ)) = -(I * (t : ℂ)) := by
  simp [map_mul, Complex.conj_ofReal]

theorem norm_I_mul_ofReal (t : ℝ) : ‖I * (t : ℂ)‖ = |t| := by
  simp [Complex.norm_real]

/-- The invariant carried along the strip: uniform Taylor bound and Hankel Gram matrix. -/
def Good (C ρ : ℝ) (a : ℕ → E) : Prop := TaylorBound C ρ a ∧ IsHankel a

theorem good_tshift {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : Good C ρ a) {t : ℝ} (ht : |t| < ρ) :
    Good C ρ (tshift (I * (t : ℂ)) a) := by
  have h1 := conj_I_mul_ofReal t
  have h2 : ‖I * (t : ℂ)‖ < ρ := by rw [norm_I_mul_ofReal]; exact ht
  exact ⟨taylorBound_tshift hρ ha.1 ha.2 h1 h2, isHankel_tshift hρ ha.1 ha.2 h1 h2⟩

theorem good_iterate {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : Good C ρ a) {t : ℝ} (ht : |t| < ρ)
    (k : ℕ) : Good C ρ ((tshift (I * (t : ℂ)))^[k] a) := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact good_tshift hρ ih ht

/-- One-step commutation of Taylor shifts. -/
theorem tshift_comm {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound C ρ a) {s t : ℂ}
    (hs : ‖s‖ < ρ / 4) (ht : ‖t‖ < ρ / 4) : tshift s (tshift t a) = tshift t (tshift s a) := by
  rw [tshift_add hρ ha hs ht, tshift_add hρ ha ht hs, add_comm]

/-- An arbitrary small step commutes with iterated imaginary steps. -/
theorem iterate_tshift_comm {C ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : |t| < ρ / 4) {s : ℂ}
    (hs : ‖s‖ < ρ / 4) (k : ℕ) : ∀ {c : ℕ → E}, Good C ρ c →
      (tshift (I * (t : ℂ)))^[k] (tshift s c) = tshift s ((tshift (I * (t : ℂ)))^[k] c) := by
  have htn : ‖I * (t : ℂ)‖ < ρ / 4 := by rw [norm_I_mul_ofReal]; exact ht
  have htρ : |t| < ρ := by linarith
  induction k with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c hc
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      tshift_comm hρ hc.1 htn hs, ih (good_tshift hρ hc htρ)]

/-- Iterated imaginary steps of a sum split. -/
theorem iterate_tshift_add {C ρ : ℝ} (hρ : 0 < ρ) {t t' : ℝ} (ht : |t| < ρ / 4)
    (ht' : |t'| < ρ / 4) (k : ℕ) : ∀ {b : ℕ → E}, Good C ρ b →
      (tshift (I * ((t + t' : ℝ) : ℂ)))^[k] b =
        (tshift (I * (t : ℂ)))^[k] ((tshift (I * (t' : ℂ)))^[k] b) := by
  have htn : ‖I * (t : ℂ)‖ < ρ / 4 := by rw [norm_I_mul_ofReal]; exact ht
  have htn' : ‖I * (t' : ℂ)‖ < ρ / 4 := by rw [norm_I_mul_ofReal]; exact ht'
  have hsum : |t + t'| < ρ := by linarith [abs_add_le t t']
  have htρ' : |t'| < ρ := by linarith
  induction k with
  | zero => intro b _; rfl
  | succ k ih =>
    intro b hb
    have hsplit : tshift (I * ((t + t' : ℝ) : ℂ)) b =
        tshift (I * (t : ℂ)) (tshift (I * (t' : ℂ)) b) := by
      rw [tshift_add hρ hb.1 htn htn']; congr 1; push_cast; ring
    rw [Function.iterate_succ_apply, ih (good_tshift hρ hb hsum), hsplit,
      iterate_tshift_comm hρ ht' htn k (good_tshift hρ hb htρ'),
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]

/-- `q` equal steps make one step `q w`. -/
theorem iterate_tshift_eq {C ρ : ℝ} {b : ℕ → E} (hρ : 0 < ρ) (hb : TaylorBound C ρ b) {w : ℂ}
    (q : ℕ) (hq : ‖(q : ℂ) * w‖ < ρ / 4) : (tshift w)^[q] b = tshift ((q : ℂ) * w) b := by
  induction q with
  | zero => simp [tshift_zero]
  | succ q ih =>
    have hw : ‖w‖ ≤ ‖((q + 1 : ℕ) : ℂ) * w‖ := by
      rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (by
        rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos q)
    have hqw : ‖(q : ℂ) * w‖ ≤ ‖((q + 1 : ℕ) : ℂ) * w‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ q) (norm_nonneg _)
    rw [Function.iterate_succ_apply', ih (lt_of_le_of_lt hqw hq),
      tshift_add hρ hb (lt_of_le_of_lt hw hq) (lt_of_le_of_lt hqw hq)]
    congr 1; push_cast; ring

/-- Regrouping `q p` small steps into `p` steps of size `q w`. -/
theorem iterate_mul_tshift {C ρ : ℝ} (hρ : 0 < ρ) {u : ℝ} (q : ℕ)
    (hq : |(q : ℝ) * u| < ρ / 4) (p : ℕ) : ∀ {a : ℕ → E}, Good C ρ a →
      (tshift (I * (u : ℂ)))^[q * p] a = (tshift (I * (((q : ℝ) * u : ℝ) : ℂ)))^[p] a := by
  have hq' : ‖(q : ℂ) * (I * (u : ℂ))‖ < ρ / 4 := by
    have : (q : ℂ) * (I * (u : ℂ)) = I * (((q : ℝ) * u : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_I_mul_ofReal]; exact hq
  have hqρ : |(q : ℝ) * u| < ρ := by linarith
  rw [Function.iterate_mul]
  induction p with
  | zero => intro a _; rfl
  | succ p ih =>
    intro a ha
    have h0 : (tshift (I * (u : ℂ)))^[q] a = tshift (I * (((q : ℝ) * u : ℝ) : ℂ)) a := by
      rw [iterate_tshift_eq hρ ha.1 q hq']; congr 1; push_cast; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h0,
      ih (good_tshift hρ ha hqρ)]

/-- The vertical continuation does not depend on the number of steps. -/
theorem iterate_tshift_indep {C ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → E} (ha : Good C ρ a) (y : ℝ)
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (h1 : |y / m| < ρ / 4) (h2 : |y / m'| < ρ / 4) :
    (tshift (I * ((y / m : ℝ) : ℂ)))^[m] a = (tshift (I * ((y / m' : ℝ) : ℂ)))^[m'] a := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm0' : (m' : ℝ) ≠ 0 := by exact_mod_cast hm'.ne'
  set u : ℝ := y / (m * m')
  have e1 : (m' : ℝ) * u = y / m := by simp only [u]; field_simp
  have e2 : (m : ℝ) * u = y / m' := by simp only [u]; field_simp
  have k1 := iterate_mul_tshift hρ m' (e1 ▸ h1) m ha
  have k2 := iterate_mul_tshift hρ m (e2 ▸ h2) m' ha
  rw [e1] at k1; rw [e2] at k2
  rw [← k1, ← k2, Nat.mul_comm]

/-! ### The strip continuation -/

/-- Number of vertical steps used at height `y`: the steps are below `ρ / 8`. -/
noncomputable def stripN (ρ y : ℝ) : ℕ := ⌊8 * |y| / ρ⌋₊ + 1

theorem stripN_pos (ρ y : ℝ) : 0 < stripN ρ y := Nat.succ_pos _

theorem abs_div_stripN_lt {ρ : ℝ} (hρ : 0 < ρ) {y t : ℝ} (ht : |t| ≤ |y|) :
    |t / stripN ρ y| < ρ / 8 := by
  have hN : (0 : ℝ) < stripN ρ y := by exact_mod_cast stripN_pos ρ y
  have hfl : 8 * |y| / ρ < stripN ρ y := by
    unfold stripN; push_cast; exact Nat.lt_floor_add_one _
  rw [abs_div, abs_of_pos hN, div_lt_iff₀ hN]
  rw [div_lt_iff₀ hρ] at hfl
  linarith

/-- Derivative data at a point of the strip: `stripN` vertical imaginary steps from `D (Re z)`. -/
noncomputable def gData (ρ : ℝ) (D : ℝ → ℕ → E) (z : ℂ) : ℕ → E :=
  (tshift (I * ((z.im / stripN ρ z.im : ℝ) : ℂ)))^[stripN ρ z.im] (D z.re)

/-- **The vector-valued continuation to the strip** (Qiu, `lem:wide`). -/
noncomputable def stripExt (ρ : ℝ) (D : ℝ → ℕ → E) (z : ℂ) : E := gData ρ D z 0

/-- Hypotheses on the real derivative data. -/
structure StripData (C ρ r : ℝ) (D : ℝ → ℕ → E) : Prop where
  pos : 0 < ρ
  good : ∀ x, |x| < r → Good C ρ (D x)
  coh : ∀ x x', |x| < r → |x'| < r → |x' - x| < ρ / 8 → D x' = tshift ((x' - x : ℝ) : ℂ) (D x)

variable {C ρ r : ℝ} {D : ℝ → ℕ → E}

theorem StripData.good_gData (hD : StripData C ρ r D) {z : ℂ} (hz : |z.re| < r) :
    Good C ρ (gData ρ D z) :=
  good_iterate hD.pos (hD.good _ hz) (by linarith [abs_div_stripN_lt hD.pos (le_refl |z.im|),
    hD.pos]) _

/-- Any step count with steps below `ρ / 4` computes `gData`. -/
theorem StripData.gData_eq (hD : StripData C ρ r D) {z : ℂ} (hz : |z.re| < r) {m : ℕ}
    (hm : 0 < m) (h : |z.im / m| < ρ / 4) :
    gData ρ D z = (tshift (I * ((z.im / m : ℝ) : ℂ)))^[m] (D z.re) :=
  iterate_tshift_indep hD.pos (hD.good _ hz) z.im (stripN_pos ρ z.im) hm
    (by linarith [abs_div_stripN_lt hD.pos (le_refl |z.im|), hD.pos]) h

/-- **Complex coherence**: the data at `z + w` is the Taylor shift by `w` of the data at `z`. -/
theorem StripData.gData_add (hD : StripData C ρ r D) {z w : ℂ} (hz : |z.re| < r)
    (hzw : |z.re + w.re| < r) (hu : |w.re| < ρ / 8) (hv : |w.im| < ρ / 8) :
    gData ρ D (z + w) = tshift w (gData ρ D z) := by
  have hρ := hD.pos
  set x := z.re; set y := z.im; set u := w.re; set v := w.im
  set M := stripN ρ (|y| + |v|)
  have hM := stripN_pos ρ (|y| + |v|)
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM0c : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hyv : |(|y| + |v|)| = |y| + |v| := abs_of_nonneg (by positivity)
  have hy : |y / M| < ρ / 8 := abs_div_stripN_lt hρ (by rw [hyv]; linarith [abs_nonneg v])
  have hvM : |v / M| < ρ / 8 := abs_div_stripN_lt hρ (by rw [hyv]; linarith [abs_nonneg y])
  have hyvM : |(y + v) / M| < ρ / 8 := abs_div_stripN_lt hρ (by rw [hyv]; exact abs_add_le y v)
  have hgx := hD.good x hz
  have hre : (z + w).re = x + u := Complex.add_re z w
  have him : (z + w).im = y + v := Complex.add_im z w
  -- vertical step count `M` at `z + w`
  rw [hD.gData_eq (by rw [hre]; exact hzw) hM (by rw [him]; linarith), hre, him]
  rw [hD.gData_eq hz hM (by linarith)]
  -- horizontal coherence
  have hcoh := hD.coh x (x + u) hz hzw (by rw [add_sub_cancel_left]; linarith)
  rw [add_sub_cancel_left] at hcoh
  rw [hcoh]
  have hun : ‖((u : ℝ) : ℂ)‖ < ρ / 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  rw [iterate_tshift_comm hρ (by linarith) hun M hgx]
  have hsplit : ((y + v) / M : ℝ) = y / M + v / M := add_div y v M
  rw [hsplit, iterate_tshift_add hρ (by linarith) (by linarith) M hgx]
  have hR : (tshift (I * ((v / M : ℝ) : ℂ)))^[M] (D x) = tshift (I * (v : ℂ)) (D x) := by
    rw [iterate_tshift_eq hρ hgx.1 M]
    · congr 1; push_cast; field_simp
    · have : (M : ℂ) * (I * ((v / M : ℝ) : ℂ)) = I * (v : ℂ) := by push_cast; field_simp
      rw [this, norm_I_mul_ofReal]; linarith
  have hvn : ‖I * (v : ℂ)‖ < ρ / 4 := by rw [norm_I_mul_ofReal]; linarith
  rw [hR, iterate_tshift_comm hρ (by linarith) hvn M hgx]
  have hG := good_iterate hρ hgx (t := y / M) (by linarith) M
  rw [tshift_add hρ hG.1 hun hvn]
  congr 1
  rw [mul_comm]; exact Complex.re_add_im w

/-! ### Holomorphy from the local power series -/

/-- A vector power series with a Taylor bound is complex-differentiable at its centre. -/
theorem differentiableAt_tshift_series {A : ℕ → E} (hρ : 0 < ρ) (hA : TaylorBound C ρ A) :
    DifferentiableAt ℂ (fun w : ℂ => ∑' k, (w ^ k / (k ! : ℂ)) • A k) 0 := by
  set p : FormalMultilinearSeries ℂ ℂ E := fun k =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin k) ((k ! : ℂ)⁻¹ • A k)
  have hp : ∀ w : ℂ, p.sum w = ∑' k, (w ^ k / (k ! : ℂ)) • A k := by
    intro w; unfold FormalMultilinearSeries.sum
    congr 1; funext k
    simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_smul, div_eq_mul_inv]
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (by simpa using hA 0)
  let R : NNReal := ⟨ρ / 2, by positivity⟩
  have hR0 : (R : ℝ) = ρ / 2 := rfl
  have hrad : (R : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun k => ?_
    simp only [p, R, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_inv,
      Complex.norm_natCast]
    have hk : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
    calc (k ! : ℝ)⁻¹ * ‖A k‖ * (ρ / 2) ^ k ≤ (k ! : ℝ)⁻¹ * (C * k ! / ρ ^ k) * (ρ / 2) ^ k := by
          gcongr; exact hA k
      _ = C * (1 / 2) ^ k := by
          rw [div_pow]; field_simp; rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ C * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = C := mul_one C
  have hpos : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (NNReal.coe_pos.1 (by rw [hR0]; linarith))) hrad
  have h := (p.hasFPowerSeriesOnBall hpos).analyticAt.differentiableAt
  rw [show (fun w : ℂ => ∑' k, (w ^ k / (k ! : ℂ)) • A k) = p.sum from funext fun w => (hp w).symm]
  exact h

/-- **Holomorphy on the strip** `|Re z| < r`. -/
theorem StripData.differentiableOn_stripExt (hD : StripData C ρ r D) :
    DifferentiableOn ℂ (stripExt ρ D) {z | |z.re| < r} := by
  have hρ := hD.pos
  have hopen : IsOpen {z : ℂ | |z.re| < r} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hG := hD.good_gData hz
  have hser := differentiableAt_tshift_series hρ (A := gData ρ D z) hG.1
  rw [← sub_self z] at hser
  have hcomp : DifferentiableAt ℂ
      (fun ζ : ℂ => ∑' k, ((ζ - z) ^ k / (k ! : ℂ)) • gData ρ D z k) z :=
    hser.comp (𝕜 := ℂ) (f := fun ζ : ℂ => ζ - z) z (differentiableAt_id.sub_const z)
  refine hcomp.congr_of_eventuallyEq ?_
  have hre : ∀ᶠ ζ in nhds z, |(ζ - z).re| < ρ / 8 := by
    have : Continuous fun ζ : ℂ => |(ζ - z).re| :=
      continuous_abs.comp (Complex.continuous_re.comp (continuous_id.sub continuous_const))
    exact this.continuousAt.eventually_lt continuousAt_const (by simp; linarith)
  have him : ∀ᶠ ζ in nhds z, |(ζ - z).im| < ρ / 8 := by
    have : Continuous fun ζ : ℂ => |(ζ - z).im| :=
      continuous_abs.comp (Complex.continuous_im.comp (continuous_id.sub continuous_const))
    exact this.continuousAt.eventually_lt continuousAt_const (by simp; linarith)
  filter_upwards [hopen.mem_nhds hz, hre, him] with ζ hζ h1 h2
  have hzw : |z.re + (ζ - z).re| < r := by simpa using hζ
  have := hD.gData_add hz hzw h1 h2
  rw [add_sub_cancel] at this
  simp only [stripExt, this, tshift, zero_add]

omit [CompleteSpace E] in
/-- On the real axis the continuation is `D x 0`. -/
theorem stripExt_ofReal (x : ℝ) : stripExt ρ D x = D x 0 := by
  have h0 : stripN ρ 0 = 1 := by simp [stripN]
  simp [stripExt, gData, h0, tshift_zero]

/-- **Norm conservation** (Qiu): `‖V(x + iy)‖ = ‖V(x)‖`. -/
theorem StripData.norm_stripExt (hD : StripData C ρ r D) {z : ℂ} (hz : |z.re| < r) :
    ‖stripExt ρ D z‖ = ‖D z.re 0‖ := by
  have hρ := hD.pos
  have hstep : |z.im / stripN ρ z.im| < ρ / 8 := abs_div_stripN_lt hρ le_rfl
  unfold stripExt gData
  set t : ℝ := z.im / stripN ρ z.im
  have key : ∀ N, ‖(tshift (I * (t : ℂ)))^[N] (D z.re) 0‖ = ‖D z.re 0‖ := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply']
      have hG := good_iterate hρ (hD.good _ hz) (t := t) (by linarith) N
      rw [norm_tshift hρ hG.1 hG.2 (conj_I_mul_ofReal _) (by rw [norm_I_mul_ofReal]; linarith),
        ih]
  exact key _

end StatMech.Ising.Scaling.WideStrip
