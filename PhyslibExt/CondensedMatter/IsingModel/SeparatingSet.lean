/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.DingSongSun
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear Prediction Across a Separating Set in the Ising Model

A finite graph with edge set `E` and couplings `J ≥ 0`, at zero field. For vectors `a, b : V → ℝ`
write `G(a, b) = ⟨(∑ a_x σ_x) (∑ b_x σ_x)⟩` (`spinCov`). Let `D` be a set of vertices that separates
the supports of `f, h ≥ 0`: every edge that avoids `D` lies on one side.

* `exists_prediction`: there is `b` supported in `D` with `G(b, b) = G(b, f + h)` and
  `2 G(f, h) ≤ G(b, b)`. Here `∑ b_x σ_x` is the best linear prediction of `∑ (f + h)_x σ_x` from
  the spins in `D`.
* `exists_two_mul_spinCov_le_div`: if `D` is not empty, some `b ≠ 0` supported in `D` has
  `2 G(f, h) ≤ G(b, f + h)² / G(b, b)`. This is Lemma 15 of Shmalo's preprint, where the right side
  is a supremum over `b`.
* `two_mul_spinCov_le_of_forall`: a bound `G(b, f + h)² ≤ M G(b, b)` for all `b` supported in `D`
  gives `2 G(f, h) ≤ M`.
* `site_lower_bound`: `exp (-2 L) a_v² ≤ G(a, a)` if the couplings at `v` add up to at most `L`.

## Proof

Multiply the couplings at `D` by `t ∈ [0, 1]` and let `P(t)` be the least value of `G_t(W, W)` over
`W = f + h - b`, `b` supported in `D`. At the minimizer, `G_t(W, σ_u) = 0` for `u ∈ D`, so the
derivative of `G_t(W, W)` at fixed `W` is a sum of terms `U₄(u, v, W, W)`, which are `≤ 0` by
`DingSongSun.expJ_spin_mul_sq_le`. As `P(z) ≤ G_z(W, W)` for every `z`, the upper right slopes of
`P` are `≤ 0`; no differentiability of the minimizer is needed, only its continuity. At `t = 0` the
two sides are independent, and Griffiths' inequality compares `P(0)` with the full graph.

## References

* Y. Shmalo, *Strict power decay of critical Ising correlations in three dimensions*, preprint,
  Zenodo 25190341 (2026), Lemma 15.
* T. C. Huang, Hexagon preprint 2612.01421, Proposition 7.1 (the source named there).
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Filter Set

namespace StatMech.Ising.SeparatingSet

open StatMech.Sharpness StatMech.Sharpness.InterfaceFreeEnergyUpper StatMech.Ising.DingSongSun

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## A. The covariance form -/

/-- The linear combination `∑_x a_x σ_x`. -/
def lin (a : V → ℝ) (s : ConfigSpace V) : ℝ := ∑ x, a x * spin s x

/-- `G(a, b) = ⟨(∑ a_x σ_x) (∑ b_x σ_x)⟩` at zero field. -/
noncomputable def spinCov (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (a b : V → ℝ) : ℝ :=
  expJ E J 0 fun s => lin a s * lin b s

omit [DecidableEq V] in
lemma lin_add (a b : V → ℝ) (s : ConfigSpace V) : lin (a + b) s = lin a s + lin b s := by
  simp [lin, add_mul, sum_add_distrib]

omit [DecidableEq V] in
lemma lin_sub (a b : V → ℝ) (s : ConfigSpace V) : lin (a - b) s = lin a s - lin b s := by
  simp [lin, sub_mul, sum_sub_distrib]

omit [DecidableEq V] in
lemma lin_smul (c : ℝ) (a : V → ℝ) (s : ConfigSpace V) : lin (c • a) s = c * lin a s := by
  simp [lin, mul_sum, mul_assoc]

lemma lin_single (u : V) (s : ConfigSpace V) : lin (Pi.single u 1) s = spin s u := by
  simp [lin, Pi.single_apply]

variable (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)

lemma expJ_const_mul (c : ℝ) (F : ConfigSpace V → ℝ) :
    expJ E J 0 (fun s => c * F s) = c * expJ E J 0 F := by
  unfold expJ
  simp only [mul_assoc]
  rw [← mul_sum, mul_div_assoc]

lemma spinCov_comm (a b : V → ℝ) : spinCov E J a b = spinCov E J b a := by
  simp only [spinCov, mul_comm]

lemma spinCov_add_left (a a' b : V → ℝ) :
    spinCov E J (a + a') b = spinCov E J a b + spinCov E J a' b := by
  unfold spinCov; rw [← expJ_add]; simp only [lin_add, add_mul]

lemma spinCov_sub_left (a a' b : V → ℝ) :
    spinCov E J (a - a') b = spinCov E J a b - spinCov E J a' b := by
  unfold spinCov; rw [← expJ_sub]; simp only [lin_sub, sub_mul]

lemma spinCov_smul_left (c : ℝ) (a b : V → ℝ) : spinCov E J (c • a) b = c * spinCov E J a b := by
  unfold spinCov; rw [← expJ_const_mul]; simp only [lin_smul, mul_assoc]

lemma spinCov_add_right (a b b' : V → ℝ) :
    spinCov E J a (b + b') = spinCov E J a b + spinCov E J a b' := by
  rw [spinCov_comm, spinCov_add_left, spinCov_comm, spinCov_comm E J b']

lemma spinCov_sub_right (a b b' : V → ℝ) :
    spinCov E J a (b - b') = spinCov E J a b - spinCov E J a b' := by
  rw [spinCov_comm, spinCov_sub_left, spinCov_comm, spinCov_comm E J b']

lemma spinCov_self_nonneg (a : V → ℝ) : 0 ≤ spinCov E J a a :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (mul_self_nonneg _) (wJ_nonneg _ _ _ _))
    (ZJ_pos _ _ _).le

/-- Expansion in the first vector. -/
lemma spinCov_eq_sum (a b : V → ℝ) :
    spinCov E J a b = ∑ x, a x * spinCov E J (Pi.single x 1) b := by
  unfold spinCov expJ
  simp_rw [lin_single, ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [lin, sum_mul, sum_mul]
  exact sum_congr rfl fun x _ => by ring

/-- `G(a, b)` as a double sum. -/
lemma spinCov_eq_sum_sum (a b : V → ℝ) :
    spinCov E J a b = ∑ x, ∑ y, a x * b y * spinCov E J (Pi.single x 1) (Pi.single y 1) := by
  rw [spinCov_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [spinCov_comm, spinCov_eq_sum, mul_sum]
  exact sum_congr rfl fun y _ => by rw [spinCov_comm E J (Pi.single y 1)]; ring

/-! ## B. A lower bound at one site -/

lemma wJ_flip_ge {v : V} {L : ℝ} (hL : ∑ e ∈ E with v ∈ e, |J e| ≤ L) (s : ConfigSpace V) :
    Real.exp (-(2 * L)) * wJ E J 0 s ≤ wJ E J 0 (flipAt v s) := by
  unfold wJ
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  have h : ∑ e ∈ E, (J e * bond s e - J e * bond (flipAt v s) e) ≤
      ∑ e ∈ E, if v ∈ e then 2 * |J e| else 0 := by
    refine sum_le_sum fun e _ => ?_
    split_ifs with hv
    · have b1 : |bond s e| ≤ 1 := by rcases bond_eq_pm s e with h | h <;> simp [h]
      have b2 : |bond (flipAt v s) e| ≤ 1 := by
        rcases bond_eq_pm (flipAt v s) e with h | h <;> simp [h]
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
    · induction e using Sym2.inductionOn with
      | _ x y =>
        rw [Sym2.mem_iff, not_or] at hv
        rw [bond_mk, bond_mk, spin_flipAt_of_ne (Ne.symm hv.1), spin_flipAt_of_ne (Ne.symm hv.2),
          sub_self]
  rw [sum_sub_distrib, ← sum_filter, ← mul_sum] at h
  linarith

/-- **Lower bound at one site**: `exp (-2 L) a_v² ≤ G(a, a)`, where `L` bounds the sum of the
couplings at `v`. -/
theorem site_lower_bound {v : V} {L : ℝ} (hL : ∑ e ∈ E with v ∈ e, |J e| ≤ L) (a : V → ℝ) :
    Real.exp (-(2 * L)) * a v ^ 2 ≤ spinCov E J a a := by
  have hL0 : 0 ≤ L := (sum_nonneg fun e _ => abs_nonneg _).trans hL
  have hκ : Real.exp (-(2 * L)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set κ := Real.exp (-(2 * L)) with hκd
  have hκ0 : 0 < κ := Real.exp_pos _
  have hdiff : ∀ s, (lin a s - lin a (flipAt v s)) ^ 2 = 4 * a v ^ 2 := by
    intro s
    have : lin a s - lin a (flipAt v s) = 2 * (a v * spin s v) := by
      unfold lin
      rw [← sum_sub_distrib, sum_eq_single v]
      · rw [spin_flipAt_self]; ring
      · intro x _ hx; rw [spin_flipAt_of_ne hx, sub_self]
      · simp
    rw [this]
    calc _ = 4 * a v ^ 2 * (spin s v * spin s v) := by ring
      _ = _ := by rw [spin_sq, mul_one]
  have hsum : ∑ s, lin a s * lin a s * wJ E J 0 s =
      ∑ s, lin a (flipAt v s) * lin a (flipAt v s) * wJ E J 0 (flipAt v s) :=
    (Equiv.sum_comp (flipAt_involutive v).toPerm fun s => lin a s * lin a s * wJ E J 0 s).symm
  have key : ∑ s, 2 * (κ * a v ^ 2) * wJ E J 0 s ≤ ∑ s, lin a s * lin a s * wJ E J 0 s +
      ∑ s, lin a (flipAt v s) * lin a (flipAt v s) * wJ E J 0 (flipAt v s) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have h1 := wJ_flip_ge E J hL s
    have hw := wJ_nonneg E J 0 s
    have h2 := hdiff s
    set x := lin a s
    set y := lin a (flipAt v s)
    set w := wJ E J 0 s
    have h3 : y * y * (κ * w) ≤ y * y * wJ E J 0 (flipAt v s) :=
      mul_le_mul_of_nonneg_left h1 (mul_self_nonneg _)
    have h4 : x * x * (κ * w) ≤ x * x * w :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_self_nonneg _)
    have h5 : 2 * a v ^ 2 ≤ x * x + y * y := by nlinarith [sq_nonneg (x + y)]
    nlinarith [mul_le_mul_of_nonneg_right h5 (mul_nonneg hκ0.le hw)]
  rw [← hsum, ← mul_sum] at key
  unfold spinCov expJ
  rw [le_div_iff₀ (ZJ_pos _ _ _)]
  unfold ZJ
  linarith

/-- The covariance form is definite. -/
lemma eq_zero_of_spinCov_self {a : V → ℝ} (h : spinCov E J a a = 0) : a = 0 := by
  ext v
  have := site_lower_bound E J (v := v) le_rfl a
  rw [h] at this
  have h2 := nonpos_of_mul_nonpos_right this (Real.exp_pos _)
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))

/-! ## C. The best linear prediction from the spins in `D` -/

variable (D : Finset V)

/-- The covariance matrix of the spins in `D`. -/
noncomputable def covMat : Matrix D D ℝ :=
  Matrix.of fun x y => spinCov E J (Pi.single x.1 1) (Pi.single y.1 1)

/-- A vector on `D`, extended by zero. -/
def extD (c : D → ℝ) (x : V) : ℝ := if h : x ∈ D then c ⟨x, h⟩ else 0

/-- The coefficients of the best linear prediction of `∑ F_x σ_x` from the spins in `D`. -/
noncomputable def pred (F : V → ℝ) : V → ℝ :=
  extD D ((covMat E J D)⁻¹.mulVec fun x => spinCov E J (Pi.single x.1 1) F)

omit [Fintype V] in
lemma extD_of_notMem {c : D → ℝ} {x : V} (h : x ∉ D) : extD D c x = 0 := dite_eq_right h

lemma pred_of_notMem (F : V → ℝ) {x : V} (h : x ∉ D) : pred E J D F x = 0 := dite_eq_right h

lemma spinCov_extD (c : D → ℝ) (F : V → ℝ) :
    spinCov E J (extD D c) F = ∑ x : D, c x * spinCov E J (Pi.single x.1 1) F := by
  rw [spinCov_eq_sum, ← sum_subset (subset_univ D), ← sum_coe_sort D]
  · exact sum_congr rfl fun x _ => by simp [extD]
  · intro x _ hx; rw [extD_of_notMem D hx, zero_mul]

lemma covMat_mulVec (c : D → ℝ) (u : D) :
    (covMat E J D).mulVec c u = spinCov E J (Pi.single u.1 1) (extD D c) := by
  rw [spinCov_comm, spinCov_extD]
  simp only [Matrix.mulVec, dotProduct, covMat, Matrix.of_apply]
  exact sum_congr rfl fun x _ => by rw [spinCov_comm, mul_comm]

lemma covMat_det_ne_zero : (covMat E J D).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hc ?_
  have : spinCov E J (extD D c) (extD D c) = 0 := by
    rw [spinCov_extD]
    refine sum_eq_zero fun x _ => ?_
    rw [← covMat_mulVec, h0]; simp
  have := eq_zero_of_spinCov_self E J this
  ext x
  have := congrFun this x.1
  simpa [extD] using this

/-- The prediction error is orthogonal to the spins in `D`. -/
lemma spinCov_single_pred (F : V → ℝ) {u : V} (hu : u ∈ D) :
    spinCov E J (Pi.single u 1) (pred E J D F) = spinCov E J (Pi.single u 1) F := by
  have := covMat_mulVec E J D ((covMat E J D)⁻¹.mulVec fun x => spinCov E J (Pi.single x.1 1) F)
    ⟨u, hu⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (covMat_det_ne_zero E J D).isUnit,
    Matrix.one_mulVec] at this
  exact this.symm

lemma spinCov_pred (F : V → ℝ) {b : V → ℝ} (hb : ∀ x ∉ D, b x = 0) :
    spinCov E J b (pred E J D F) = spinCov E J b F := by
  rw [spinCov_eq_sum, spinCov_eq_sum E J b F]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ D
  · rw [spinCov_single_pred E J D F hx]
  · rw [hb x hx, zero_mul, zero_mul]

/-- The least prediction error. -/
lemma spinCov_pred_le (F : V → ℝ) {b : V → ℝ} (hb : ∀ x ∉ D, b x = 0) :
    spinCov E J (F - pred E J D F) (F - pred E J D F) ≤ spinCov E J (F - b) (F - b) := by
  have h1 := spinCov_pred E J D F hb
  have h2 := spinCov_pred E J D F (b := pred E J D F) fun x hx => pred_of_notMem E J D F hx
  have h3 := spinCov_self_nonneg E J (b - pred E J D F)
  simp only [spinCov_sub_left, spinCov_sub_right] at h3 ⊢
  have c1 := spinCov_comm E J F (pred E J D F)
  have c2 := spinCov_comm E J F b
  have c3 := spinCov_comm E J (pred E J D F) b
  linarith

/-! ## D. Weakening the couplings at `D` -/

/-- The couplings with those at `D` multiplied by `t`. -/
noncomputable def scaleJ (t : ℝ) (e : Sym2 V) : ℝ := if ∃ u ∈ D, u ∈ e then t * J e else J e

omit [Fintype V] in
lemma scaleJ_one : scaleJ J D 1 = J := by ext e; simp [scaleJ]

lemma hasDerivAt_expJ_scaleJ (F : ConfigSpace V → ℝ) (t : ℝ) :
    HasDerivAt (fun t => expJ E (scaleJ J D t) 0 F)
      (∑ e ∈ E with ∃ u ∈ D, u ∈ e, J e * (expJ E (scaleJ J D t) 0 (fun s => bond s e * F s) -
        expJ E (scaleJ J D t) 0 (fun s => bond s e) * expJ E (scaleJ J D t) 0 F)) t := by
  classical
  set E' := E.filter fun e => ∃ u ∈ D, u ∈ e
  let H : ConfigSpace V → ℝ := fun s => ∑ e ∈ E', J e * bond s e
  have hw : ∀ s t, HasDerivAt (fun t => wJ E (scaleJ J D t) 0 s)
      (H s * wJ E (scaleJ J D t) 0 s) t := by
    intro s t
    have e1 : ∀ t, ∑ e ∈ E, scaleJ J D t e * bond s e =
        t * H s + ∑ e ∈ E with ¬ ∃ u ∈ D, u ∈ e, J e * bond s e := by
      intro t
      rw [← sum_filter_add_sum_filter_not E fun e => ∃ u ∈ D, u ∈ e]
      congr 1
      · rw [mul_sum]
        exact sum_congr rfl fun e he => by rw [scaleJ, ite_eq_left (mem_filter.1 he).2, mul_assoc]
      · exact sum_congr rfl fun e he => by rw [scaleJ, ite_eq_right (mem_filter.1 he).2]
    unfold wJ
    simp only [e1]
    have := ((((hasDerivAt_id t).mul_const (H s)).add_const
      (∑ e ∈ E with ¬ ∃ u ∈ D, u ∈ e, J e * bond s e)).add_const
        (∑ x, (0 : V → ℝ) x * spin s x)).exp
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hN : HasDerivAt (fun t => ∑ s, F s * wJ E (scaleJ J D t) 0 s)
      (∑ s, F s * (H s * wJ E (scaleJ J D t) 0 s)) t :=
    HasDerivAt.fun_sum fun s _ => (hw s t).const_mul (F s)
  have hZ : HasDerivAt (fun t => ZJ E (scaleJ J D t) 0)
      (∑ s, H s * wJ E (scaleJ J D t) 0 s) t := HasDerivAt.fun_sum fun s _ => hw s t
  have hZ0 := (ZJ_pos E (scaleJ J D t) 0).ne'
  refine (hN.div hZ hZ0).congr_deriv ?_
  have h1 : ∑ s, F s * (H s * wJ E (scaleJ J D t) 0 s) =
      ∑ e ∈ E', J e * ∑ s, bond s e * F s * wJ E (scaleJ J D t) 0 s := by
    simp_rw [H, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun s _ => by ring
  have h2 : ∑ s, H s * wJ E (scaleJ J D t) 0 s =
      ∑ e ∈ E', J e * ∑ s, bond s e * wJ E (scaleJ J D t) 0 s := by
    simp_rw [H, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun s _ => by ring
  rw [h1, h2, sum_mul, mul_sum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun e _ => ?_
  unfold expJ
  field_simp

lemma continuous_spinCov_scaleJ (a b : V → ℝ) : Continuous fun t => spinCov E (scaleJ J D t) a b :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_expJ_scaleJ E J D _ t).continuousAt

lemma continuous_pred (F : V → ℝ) (x : V) : Continuous fun t => pred E (scaleJ J D t) D F x := by
  by_cases hx : x ∈ D
  · have hM : Continuous fun t => covMat E (scaleJ J D t) D :=
      continuous_matrix fun i j => continuous_spinCov_scaleJ E J D _ _
    have hI : Continuous fun t => (covMat E (scaleJ J D t) D)⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hM.matrix_det.inv₀ fun t => covMat_det_ne_zero E _ D).smul hM.matrix_adjugate
    have := hI.matrix_mulVec (continuous_pi fun y : D =>
      continuous_spinCov_scaleJ E J D (Pi.single y.1 1) F)
    have h2 := (continuous_apply (⟨x, hx⟩ : D)).comp this
    simp only [pred, extD, hx, dite_true]
    exact h2
  · simpa [pred_of_notMem _ _ D F hx] using continuous_const

/-- The prediction error for the weakened couplings. -/
noncomputable def predErr (F : V → ℝ) (t : ℝ) : ℝ :=
  spinCov E (scaleJ J D t) (F - pred E (scaleJ J D t) D F) (F - pred E (scaleJ J D t) D F)

lemma continuous_predErr (F : V → ℝ) : Continuous (predErr E J D F) := by
  unfold predErr
  simp only [spinCov_eq_sum_sum E (scaleJ J D _) (F - _)]
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  exact ((continuous_const.sub (continuous_pred E J D F x)).mul
    (continuous_const.sub (continuous_pred E J D F y))).mul (continuous_spinCov_scaleJ E J D _ _)

variable {J} in
/-- **The prediction error does not increase when the couplings at `D` are restored.** -/
theorem predErr_one_le_zero (hJ : ∀ e ∈ E, 0 ≤ J e) (F : V → ℝ) :
    predErr E J D F 1 ≤ predErr E J D F 0 := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary (a := 0) (b := 1)
    (B := fun _ => predErr E J D F 0) (B' := fun _ => 0) (continuous_predErr E J D F).continuousOn
    le_rfl continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) ?_ (by simp)
  intro t ht r hr
  set K := scaleJ J D t with hK
  have hK0 : ∀ e ∈ E, 0 ≤ K e := fun e he => by
    rw [hK]; unfold scaleJ; split_ifs
    exacts [mul_nonneg ht.1 (hJ e he), hJ e he]
  set W := F - pred E K D F with hW
  have horth : ∀ u ∈ D, expJ E K 0 (fun s => spin s u * ∑ x, W x * spin s x) = 0 := by
    intro u hu
    have h : spinCov E K (Pi.single u 1) W = 0 := by
      rw [hW, spinCov_sub_right, spinCov_single_pred E K D F hu, sub_self]
    simp only [spinCov, lin_single] at h
    exact h
  have hd := hasDerivAt_expJ_scaleJ E J D (fun s => lin W s * lin W s) t
  rw [← hK] at hd
  have hneg : ∑ e ∈ E with ∃ u ∈ D, u ∈ e, J e * (expJ E K 0 (fun s => bond s e *
      (lin W s * lin W s)) - expJ E K 0 (fun s => bond s e) *
        expJ E K 0 fun s => lin W s * lin W s) ≤ 0 := by
    refine sum_nonpos fun e he => ?_
    obtain ⟨heE, u, hu, hue⟩ := mem_filter.1 he
    obtain ⟨v, rfl⟩ := hue
    refine mul_nonpos_of_nonneg_of_nonpos (hJ _ heE) ?_
    have := expJ_spin_mul_sq_le E K hK0 W u v
    rw [horth u hu] at this
    simp only [bond_mk]
    simp only [pow_two] at this
    simp only [lin]
    linarith
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono t (show Set.Ioi t ⊆ {t}ᶜ from fun z hz => ne_of_gt (Set.mem_Ioi.1 hz)))
  refine Eventually.frequently ?_
  filter_upwards [hsl.eventually_lt_const (hneg.trans_lt hr), self_mem_nhdsWithin] with z hz htz
  refine lt_of_le_of_lt ?_ hz
  rw [slope_def_field, slope_def_field]
  have hzt : 0 < z - t := sub_pos.2 htz
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl) hzt.le
  exact spinCov_pred_le E (scaleJ J D z) D F fun x hx => pred_of_notMem E K D F hx

/-! ## E. The bound -/

/-- Without the couplings at `D` the two sides are uncorrelated. -/
lemma spinCov_scaleJ_zero (I : Set V)
    (hsep : ∀ x y, s(x, y) ∈ E → x ∉ D → y ∉ D → (x ∈ I ↔ y ∈ I)) {f h : V → ℝ}
    (hf : ∀ x ∉ I, f x = 0) (hh : ∀ x ∈ I, h x = 0) : spinCov E (scaleJ J D 0) f h = 0 := by
  classical
  let φ : ConfigSpace V → ConfigSpace V := fun s v => if v ∈ I then s v else !s v
  have hφ : Function.Involutive φ := fun s => by
    funext v; by_cases hv : v ∈ I <;> simp [φ, hv]
  have hs : ∀ s v, spin (φ s) v = if v ∈ I then spin s v else -spin s v := fun s v => by
    by_cases hv : v ∈ I
    · simp [φ, hv, spin]
    · cases h : s v <;> simp [φ, hv, spin, h]
  have hw : ∀ s, wJ E (scaleJ J D 0) 0 (φ s) = wJ E (scaleJ J D 0) 0 s := fun s => by
    unfold wJ
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    congr 1
    refine sum_congr rfl fun e he => ?_
    by_cases hD : ∃ u ∈ D, u ∈ e
    · simp [scaleJ, hD]
    · congr 1
      induction e using Sym2.inductionOn with
      | _ x y =>
        push Not at hD
        have hx : x ∉ D := fun h => hD x h (Sym2.mem_mk_left _ _)
        have hy : y ∉ D := fun h => hD y h (Sym2.mem_mk_right _ _)
        have := hsep x y he hx hy
        rw [bond_mk, bond_mk, hs, hs]
        by_cases h1 : x ∈ I
        · simp [h1, this.1 h1]
        · simp [h1, mt this.2 h1]
  have lf : ∀ s, lin f (φ s) = lin f s := fun s => sum_congr rfl fun x _ => by
    by_cases hx : x ∈ I
    · rw [hs, ite_eq_left hx]
    · rw [hf x hx, zero_mul, zero_mul]
  have lh : ∀ s, lin h (φ s) = -lin h s := fun s => by
    unfold lin
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ I
    · rw [hh x hx]; simp
    · rw [hs, ite_eq_right hx]; ring
  have h0 := Equiv.sum_comp hφ.toPerm fun s => lin f s * lin h s * wJ E (scaleJ J D 0) 0 s
  simp only [Function.Involutive.coe_toPerm, lf, lh, hw, mul_neg, neg_mul, sum_neg_distrib] at h0
  unfold spinCov expJ
  rw [show ∑ s, lin f s * lin h s * wJ E (scaleJ J D 0) 0 s = 0 by linarith, zero_div]

/-- Griffiths' inequality for the covariance form of a nonnegative vector. -/
lemma spinCov_mono (hdiag : ∀ e ∈ E, ¬ e.IsDiag) {J₁ J₂ : Sym2 V → ℝ} (h1 : ∀ e ∈ E, 0 ≤ J₁ e)
    (h12 : ∀ e ∈ E, J₁ e ≤ J₂ e) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) :
    spinCov E J₁ f f ≤ spinCov E J₂ f f := by
  rw [spinCov_eq_sum_sum, spinCov_eq_sum_sum E J₂]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf x) (hf y))
  unfold spinCov
  simp only [lin_single]
  by_cases hxy : x = y
  · subst hxy
    simp only [spin_sq]
    unfold expJ
    simp only [one_mul]
    exact ((div_self (ZJ_pos E J₁ 0).ne').trans (div_self (ZJ_pos E J₂ 0).ne').symm).le
  · have := expJ_mono_coupling E J₁ J₂ 0 hdiag h1 h12 (fun _ => le_rfl) {x, y}
    have e : spinProd ({x, y} : Finset V) = fun s => spin s x * spin s y := by
      ext s; simp [spinProd, prod_pair hxy]
    rwa [e] at this

variable {E J D}

/-- **Linear prediction across a separating set.** Let every edge that avoids `D` lie inside `I` or
outside `I`, and let `f, h ≥ 0` be supported inside and outside `I`. Then some `b` supported in `D`
has `G(b, b) = G(b, f + h)` and `2 G(f, h) ≤ G(b, b)`. -/
theorem exists_prediction (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e) (I : Set V)
    (hsep : ∀ x y, s(x, y) ∈ E → x ∉ D → y ∉ D → (x ∈ I ↔ y ∈ I)) {f h : V → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∀ x ∉ I, f x = 0) (hh : ∀ x ∈ I, h x = 0) :
    ∃ b : V → ℝ, (∀ x ∉ D, b x = 0) ∧ spinCov E J b b = spinCov E J b (f + h) ∧
      2 * spinCov E J f h ≤ spinCov E J b b := by
  set F := f + h with hF
  have hb : ∀ x ∉ D, pred E J D F x = 0 := fun x hx => pred_of_notMem E J D F hx
  have hbb := spinCov_pred E J D F hb
  refine ⟨pred E J D F, hb, hbb, ?_⟩
  have h1 := predErr_one_le_zero E D hJ F
  have h2 := spinCov_pred_le E (scaleJ J D 0) D F (b := 0) fun _ _ => rfl
  have h3 := spinCov_scaleJ_zero E J D I hsep hf hh
  have hle0 : ∀ e ∈ E, 0 ≤ scaleJ J D 0 e := fun e he => by
    unfold scaleJ; split_ifs
    exacts [by simp, hJ e he]
  have hle : ∀ e ∈ E, scaleJ J D 0 e ≤ J e := fun e he => by
    unfold scaleJ; split_ifs
    exacts [by simpa using hJ e he, le_rfl]
  have h4 := spinCov_mono E hdiag hle0 hle hf0
  have h5 := spinCov_mono E hdiag hle0 hle hh0
  have c1 := spinCov_comm E J F (pred E J D F)
  have c2 := spinCov_comm E J h f
  have c3 := spinCov_comm E (scaleJ J D 0) h f
  unfold predErr at h1
  rw [scaleJ_one] at h1
  have h6 := h1.trans h2
  rw [sub_zero] at h6
  have e1 : spinCov E J F F = spinCov E J f f + 2 * spinCov E J f h + spinCov E J h h := by
    rw [hF, spinCov_add_left, spinCov_add_right, spinCov_add_right, c2]; ring
  have e2 : spinCov E (scaleJ J D 0) F F =
      spinCov E (scaleJ J D 0) f f + spinCov E (scaleJ J D 0) h h := by
    rw [hF, spinCov_add_left, spinCov_add_right, spinCov_add_right, c3, h3]; ring
  rw [spinCov_sub_left, spinCov_sub_right, spinCov_sub_right] at h6
  linarith

/-- **Lemma 15 of Shmalo's preprint** (after Huang), with the supremum over `b` written as an
existence statement: `2 G(f, h) ≤ G(b, f + h)² / G(b, b)` for some `b ≠ 0` supported in `D`. -/
theorem exists_two_mul_spinCov_le_div (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (hD : D.Nonempty) (I : Set V)
    (hsep : ∀ x y, s(x, y) ∈ E → x ∉ D → y ∉ D → (x ∈ I ↔ y ∈ I)) {f h : V → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∀ x ∉ I, f x = 0) (hh : ∀ x ∈ I, h x = 0) :
    ∃ b : V → ℝ, b ≠ 0 ∧ (∀ x ∉ D, b x = 0) ∧
      2 * spinCov E J f h ≤ spinCov E J b (f + h) ^ 2 / spinCov E J b b := by
  obtain ⟨b, hb, hbb, hle⟩ := exists_prediction hdiag hJ I hsep hf0 hh0 hf hh
  by_cases h0 : b = 0
  · obtain ⟨u, hu⟩ := hD
    refine ⟨Pi.single u 1, by simp, fun x hx => ?_, ?_⟩
    · exact Pi.single_eq_of_ne (fun h => hx (by rw [h]; exact hu)) _
    · have : spinCov E J (0 : V → ℝ) 0 = 0 := by simpa using spinCov_smul_left E J 0 (0 : V → ℝ) 0
      rw [h0, this] at hle
      exact hle.trans (div_nonneg (sq_nonneg _) (spinCov_self_nonneg _ _ _))
  · refine ⟨b, h0, hb, hle.trans (le_of_eq ?_)⟩
    have : spinCov E J b b ≠ 0 := fun h => h0 (eq_zero_of_spinCov_self E J h)
    rw [← hbb]; field_simp

/-- A bound for every prediction from `D` bounds the correlation across `D`. -/
theorem two_mul_spinCov_le_of_forall (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (I : Set V) (hsep : ∀ x y, s(x, y) ∈ E → x ∉ D → y ∉ D → (x ∈ I ↔ y ∈ I)) {f h : V → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∀ x ∉ I, f x = 0) (hh : ∀ x ∈ I, h x = 0) {M : ℝ} (hM : 0 ≤ M)
    (H : ∀ b : V → ℝ, (∀ x ∉ D, b x = 0) → spinCov E J b (f + h) ^ 2 ≤ M * spinCov E J b b) :
    2 * spinCov E J f h ≤ M := by
  obtain ⟨b, hb, hbb, hle⟩ := exists_prediction hdiag hJ I hsep hf0 hh0 hf hh
  refine hle.trans ?_
  have h1 := H b hb
  rw [← hbb] at h1
  rcases (spinCov_self_nonneg E J b).eq_or_lt with h0 | h0
  · rwa [← h0]
  · rw [pow_two] at h1; exact le_of_mul_le_mul_right h1 h0

end StatMech.Ising.SeparatingSet
