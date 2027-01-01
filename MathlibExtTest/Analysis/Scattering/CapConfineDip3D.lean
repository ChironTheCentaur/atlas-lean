module

import MathlibExt.Analysis.Scattering.CapConfineDip3D
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Tests for `CapConfineDip3D`: axiom guards, a non-vacuity instance, and a control

* `dip_instance`: the parabola `X t = 1 − t + t²/2` (`x = 1`, `u = −1`, `m = 1`, `X_max = 1`,
  `δ = 2`) meets every hypothesis of `dip_lower`, which gives `X ≥ 1/2` on `[0, 1]`.
* `split_instance`: the Euclidean inner product meets the hypotheses of `quad_ge_of_small`.
* `confine_instance`: the line `t + i` in `ℂ` meets every hypothesis of `capConfine_fwd`.
* `steep_exits`: dropping the shallow condition (S) is fatal. The steeper parabola
  `1 − 2t + t²/2` has `X″ = 1` everywhere, so the bend holds, but `u² = 4 ≥ 2 m x = 2`, and it
  reaches `X(1) = −1/2`.
-/

open Set MathlibExt.Analysis.Scattering.CapConfineDip3D

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.hasDerivAt_fderiv_along' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_fderiv_along

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.quad_ge_of_small_fun' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quad_ge_of_small_fun

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.no_return' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_return

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.exit_of_sq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exit_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.dip_lower' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dip_lower

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.energy_mono' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_mono

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.hasDerivAt_minSq' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_minSq

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.quad_split' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quad_split

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.quad_ge_of_small' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quad_ge_of_small

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.deriv_nonneg_of_crit' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deriv_nonneg_of_crit

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.capConfine_fwd' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capConfine_fwd

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.capConfine_bwd' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capConfine_bwd

namespace MathlibExtTest.CapConfineDip3D

theorem hasDerivAt_par (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + a * t + b * t ^ 2) (a + 2 * b * t) t := by
  have := (((hasDerivAt_id' t).const_mul a).const_add 1).add ((hasDerivAt_pow 2 t).const_mul b)
  exact this.congr_deriv (by push_cast; ring)

theorem hasDerivAt_lin (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => a + 2 * b * t) (2 * b) t := by
  have := ((hasDerivAt_id' t).const_mul (2 * b)).const_add a
  exact this.congr_deriv (by ring)

/-- **Non-vacuity.** Every hypothesis of `dip_lower` holds for `X t = 1 − t + t²/2` on `[0, 1]`. -/
theorem dip_instance : ∀ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) - (-1) ^ 2 / (2 * 1) ≤
    1 + (-1) * s + (1 / 2) * s ^ 2 :=
  dip_lower (X := fun t => 1 + (-1) * t + (1 / 2) * t ^ 2)
    (X' := fun t => -1 + 2 * (1 / 2) * t) (X'' := fun _ => 2 * (1 / 2))
    (T := 1) (x := 1) (u := -1) (m := 1) (δ := 2) (Xmax := 1) one_pos two_pos
    (fun s _ => hasDerivAt_par _ _ s) (fun s _ => hasDerivAt_lin _ _ s)
    (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by nlinarith [hs.1, hs.2]) (by norm_num) (fun _ _ _ _ _ => by norm_num)

/-- **Control: (S) is needed.** `X t = 1 − 2t + t²/2` has `X″ = 1 = m` everywhere, so the bend
hypothesis of `dip_lower` holds, and `X ≤ 1` on `[0, 1]`; but `u² = 4 ≥ 2 m x = 2`, and `X` does not
stay positive on `[0, 1]`. -/
theorem steep_exits : (-2 : ℝ) ^ 2 ≥ 2 * 1 * 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, 1 + (-2) * s + (1 / 2) * s ^ 2 ≤ 1) ∧
    ¬ ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + (-2) * s + (1 / 2) * s ^ 2 := by
  refine ⟨by norm_num, fun s hs => by nlinarith [hs.1, hs.2], fun h => ?_⟩
  have := h 1 ⟨zero_le_one, le_rfl⟩
  norm_num at this

/-- **Non-vacuity of the split.** The Euclidean inner product on `ℝ²` with `n = e₀`, `m = H = 1`,
meets both hypotheses of `quad_split`, and `quad_ge_of_small` at `v₀ = v₁ = 1`, `δ = 1/8`. -/
theorem split_instance (w : EuclideanSpace ℝ (Fin 2)) (hw : ‖w‖ = 1)
    (hα : |inner ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) w| ≤ 1 / 8) :
    1 * 1 ^ 2 / 2 ≤ innerSL ℝ w w :=
  quad_ge_of_small (innerSL ℝ) (by simp) zero_le_one zero_le_one
    (fun v _ => by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])
    (fun a b => by rw [innerSL_apply_apply, one_mul]; exact abs_real_inner_le_norm a b)
    hw.ge hw.le zero_le_one hα (by norm_num)

/-- **Non-vacuity of the no-return lemma.** `f t = t²` on `[0, 1]`: its only critical point `0`
has `f″ = 2 > 0`, and `f′(0) = 0`. -/
theorem rise_instance : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 2 * t :=
  deriv_nonneg_of_crit (f := fun t => t ^ 2) (f' := fun t => 2 * t) (f'' := fun _ => 2)
    (fun t _ => (hasDerivAt_pow 2 t).congr_deriv (by push_cast; ring))
    (fun t _ => ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))
    (fun _ _ _ _ => two_pos) (by norm_num)

/-- **Control: the critical-point hypothesis is needed.** `f t = −t²` has `f′(0) = 0` but
`f′ < 0` after, and its critical point `0` has `f″ = −2`. -/
theorem fall_control : ¬ (0 : ℝ) < -2 ∧ ¬ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ -2 * t := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := h 1 ⟨zero_le_one, le_rfl⟩
  norm_num at this

open Complex in
theorem norm_line (s : ℝ) : ‖(s : ℂ) + I‖ = √(s ^ 2 + 1) := by
  rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring

theorem hasDerivAt_sq1 (s : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * s) s :=
  ((hasDerivAt_pow 2 s).add_const 1).congr_deriv (by push_cast; ring)

/-- **Non-vacuity of `capConfine_fwd`.** In `ℂ` (as a real inner product space), the line
`γ t = t + i` with `p = 0`, `s₀ = 1/2`, `ρ = 5/4`, `R₁ = 3/2` meets every hypothesis:
`X = √(t²+1) − 1/2`, `X″ = (t²+1)^{-3/2} ≥ 1/16` inside `‖γ‖ ≤ 5/4`, the sphere form with `γ″ = 0`,
`κ = 1/2`, `C₁ = 0`, and the exit at `t = 2`. -/
theorem confine_instance : ∃ b, 0 ≤ b ∧ (3 / 2 : ℝ) ≤ ‖((b : ℝ) : ℂ) + Complex.I‖ ∧
    ∀ t ∈ Icc 0 b, ‖((t : ℝ) : ℂ) + Complex.I‖ < 5 / 4 →
      0 < ‖((t : ℝ) : ℂ) + Complex.I + 0‖ - 1 / 2 := by
  have hs : ∀ s : ℝ, 0 < s ^ 2 + 1 := fun s => by positivity
  have hX : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ‖((s : ℝ) : ℂ) + Complex.I + 0‖ - 1 / 2)
      (t / √(t ^ 2 + 1)) t := by
    intro t
    have h := ((hasDerivAt_sq1 t).sqrt (hs t).ne').sub_const (1 / 2 : ℝ)
    have he : (fun s : ℝ => ‖((s : ℝ) : ℂ) + Complex.I + 0‖ - 1 / 2) =
        fun s => √(s ^ 2 + 1) - 1 / 2 := by funext s; rw [add_zero, norm_line]
    rw [he]; convert h using 1
    have : √(t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (hs t)).ne'
    field_simp
  have hX' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / √(t ^ 2 + 1))
      (1 / ((t ^ 2 + 1) * √(t ^ 2 + 1))) t := by
    intro t
    have hq : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.2 (hs t)
    have h := (hasDerivAt_id' t).div ((hasDerivAt_sq1 t).sqrt (hs t).ne') hq.ne'
    convert h using 1
    have hsq : √(t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (hs t).le
    field_simp
    nlinarith [hsq]
  refine capConfine_fwd (γ := fun t : ℝ => (t : ℂ) + Complex.I) (γ' := fun _ => 1)
    (γ'' := fun _ => 0) (p := 0) (s₀ := 1 / 2) (ρ := 5 / 4) (R₁ := 3 / 2) (τlo := 0)
    (κ := 1 / 2) (v₀ := 1) (C₁ := 0) (m := 1 / 16) (δ := 1) (Xmax := 2)
    (by norm_num) one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    (fun t => by simpa using ((hasDerivAt_id' t).ofReal_comp).add_const Complex.I)
    (fun t => hasDerivAt_const t (1 : ℂ)) hX hX' ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [norm_line]; norm_num
  · simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [add_zero, norm_line]; norm_num
  · intro t ht
    rw [add_zero, norm_line]
    rw [norm_line] at ht
    have : √(t ^ 2 + 1) ≤ 5 / 4 := ht
    linarith
  · intro t ht _ _ _
    rw [norm_line] at ht
    have hq : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.2 (hs t)
    have hsq : √(t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (hs t).le
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · intro t _ _
    norm_num
  · intro t _ _
    simp
  · refine ⟨2, by norm_num, ?_⟩
    rw [norm_line, show (3 / 2 : ℝ) = √(9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- The backward half on the same line (`γ (−t) = −t + i`). -/
theorem confine_instance_bwd : ∃ b, 0 ≤ b ∧ (3 / 2 : ℝ) ≤ ‖((-b : ℝ) : ℂ) + Complex.I‖ ∧
    ∀ t ∈ Icc 0 b, ‖((-t : ℝ) : ℂ) + Complex.I‖ < 5 / 4 →
      0 < ‖((-t : ℝ) : ℂ) + Complex.I + 0‖ - 1 / 2 := by
  have hs : ∀ s : ℝ, 0 < s ^ 2 + 1 := fun s => by positivity
  have hX : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ‖((s : ℝ) : ℂ) + Complex.I + 0‖ - 1 / 2)
      (t / √(t ^ 2 + 1)) t := by
    intro t
    have h := ((hasDerivAt_sq1 t).sqrt (hs t).ne').sub_const (1 / 2 : ℝ)
    have he : (fun s : ℝ => ‖((s : ℝ) : ℂ) + Complex.I + 0‖ - 1 / 2) =
        fun s => √(s ^ 2 + 1) - 1 / 2 := by funext s; rw [add_zero, norm_line]
    rw [he]; convert h using 1
    have : √(t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (hs t)).ne'
    field_simp
  have hX' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / √(t ^ 2 + 1))
      (1 / ((t ^ 2 + 1) * √(t ^ 2 + 1))) t := by
    intro t
    have hq : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.2 (hs t)
    have h := (hasDerivAt_id' t).div ((hasDerivAt_sq1 t).sqrt (hs t).ne') hq.ne'
    convert h using 1
    have hsq : √(t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (hs t).le
    field_simp
    nlinarith [hsq]
  refine capConfine_bwd (γ := fun t : ℝ => (t : ℂ) + Complex.I) (γ' := fun _ => 1)
    (γ'' := fun _ => 0) (p := 0) (s₀ := 1 / 2) (ρ := 5 / 4) (R₁ := 3 / 2) (τlo := 0)
    (κ := 1 / 2) (v₀ := 1) (C₁ := 0) (m := 1 / 16) (δ := 1) (Xmax := 2)
    (by norm_num) one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    (fun t => by simpa using ((hasDerivAt_id' t).ofReal_comp).add_const Complex.I)
    (fun t => hasDerivAt_const t (1 : ℂ)) hX hX' ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [norm_line]; norm_num
  · simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [add_zero, norm_line]; norm_num
  · intro t ht
    rw [add_zero, norm_line]
    rw [norm_line] at ht
    have : √(t ^ 2 + 1) ≤ 5 / 4 := ht
    linarith
  · intro t ht _ _ _
    rw [norm_line] at ht
    have hq : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.2 (hs t)
    have hsq : √(t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (hs t).le
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · intro t _ _
    norm_num
  · intro t _ _
    simp
  · refine ⟨2, by norm_num, ?_⟩
    simp only [Complex.ofReal_neg]
    rw [← Complex.ofReal_neg, norm_line, show (3 / 2 : ℝ) = √(9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- Non-vacuity of the chain rule: `f(y) = y²/2` along `γ s = s²`, so `Df(γ s)(γ' s) = 2 s³`,
with derivative `6 t² = (2t)² + t² · 2`. -/
example (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 * (2 * s)) (6 * t ^ 2) t := by
  have h := hasDerivAt_fderiv_along (D := fun y : ℝ => y • ContinuousLinearMap.id ℝ ℝ)
    (D2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))
    (γ := fun s => s ^ 2) (γ' := fun s => 2 * s) (t := t) (v := 2 * t) (a := 2)
    ((hasFDerivAt_id (t ^ 2)).smul_const (ContinuousLinearMap.id ℝ ℝ))
    (by simpa using (hasDerivAt_pow 2 t)) (by simpa using (hasDerivAt_id t).const_mul 2) rfl
  convert h using 1
  · ext s; simp
  · simp; ring

/-- Non-vacuity of the pointwise split: the real inner product on `ℂ`, normal `n = 1`, the
tangential launch `w = I`, with `m = H = 1`, `v₀ = v₁ = 1`, `δ = 1/5`, `ε = 1/2`. -/
example : (1 - 1 / 2 : ℝ) * 1 * 1 ^ 2 ≤ inner ℝ Complex.I Complex.I := by
  refine quad_ge_of_small_fun (fun a b : ℂ => inner ℝ a b) (n := (1 : ℂ)) (by simp)
    (m := 1) (H := 1) (v₀ := 1) (v₁ := 1) (δ := 1 / 5) (ε := 1 / 2) zero_le_one zero_le_one
    ?_ ?_ ?_
    (by simp) (by simp) zero_le_one ?_ (by norm_num)
  · intro v α
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  · intro v _; simp
  · intro a b; simpa [mul_assoc] using abs_real_inner_le_norm a b
  · simp

/-- Non-vacuity of no-return: `f t = t²` with `c = 1`, hit first at `b = 1` from `(0, 1)`; it stays
`≥ 1` on `[1, 3]`. -/
example : ∀ t ∈ Icc (1 : ℝ) 3, (1 : ℝ) ≤ t ^ 2 := by
  refine no_return (f := fun t : ℝ => t ^ 2) (f' := fun t => 2 * t) (f'' := fun _ => 2) (a := 0)
    (fun t _ => by simpa using hasDerivAt_pow 2 t)
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul 2) (fun _ _ _ _ => two_pos)
    one_pos ?_ (by norm_num)
  intro t ht
  nlinarith [ht.1, ht.2]

/-- Non-vacuity of `exit_of_sq`: the line `t ↦ t` in `ℝ` with `R₁ = 2`, `A = 4`, exit at `t = 3`. -/
example : ∃ t : ℝ, 0 ≤ t ∧ (2 : ℝ) ≤ ‖t‖ :=
  exit_of_sq (γ := fun t : ℝ => t) two_pos (by norm_num : (2 : ℝ) ^ 2 = 4)
    ⟨3, by norm_num, by simp; norm_num⟩

end MathlibExtTest.CapConfineDip3D
