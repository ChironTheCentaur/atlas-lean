/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.RamanujanMaster.RectCauchy
public import MathlibExt.Analysis.SpecialFunctions.RamanujanMaster.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The kernel `Γ(z) Γ(m + 1 - z) φ(-z)`, its line integrals, and their residue expansion

Fix `φ` holomorphic on `Re z > -b` with `‖φ(z)‖ ≤ C e^{P |Im z|}` (`P < π`), and `m : ℕ` with
`b ≤ m`. In the scale variable `u` (`y = e^u`), the line integral

`lineInt φ m c u = ∫ Γ(c + it) Γ(m + 1 - c - it) φ(-c - it) e^{-(c + it) u} dt`

converges for `0 < c < b` and `|Im u| < π - P`. For real `u < 0` (`0 < y < 1`) we move the line to
`Re z = -(N + 1/2)` one pole at a time, picking up the residues of `Γ` at `0, -1, …, -N`, and the
remaining line integral is `O(N^m e^{N u})`. Hence (`tendsto_lineInt_residues`)

`lineInt φ m c u = 2π ∑_k φ(k) (-1)^k (m + k)!/k! e^{k u}`.
-/

open Complex Set intervalIntegral Real MeasureTheory Filter Finset
open scoped Interval Topology

@[expose] public section

noncomputable section

namespace MetaMathlibExt.RamanujanMaster

open MetaMathlibExt.RectCauchy

/-- The hypotheses on `φ` in Ramanujan's master theorem, with the constants named. -/
structure Hyp (φ : ℂ → ℂ) (b C P : ℝ) : Prop where
  hb : 0 < b
  hdiff : DifferentiableOn ℂ φ {z : ℂ | -b < z.re}
  hC : 0 < C
  hP : P < π
  hbound : ∀ z : ℂ, -b < z.re → ‖φ z‖ ≤ C * Real.exp (P * |z.im|)

/-- The kernel `Γ(z) Γ(m + 1 - z) φ(-z)`. -/
def kernel (φ : ℂ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.Gamma z * Complex.Gamma (m + 1 - z) * φ (-z)

/-- The integrand `Γ(z) Γ(m + 1 - z) φ(-z) e^{-z u}`. -/
def integrand (φ : ℂ → ℂ) (m : ℕ) (u z : ℂ) : ℂ :=
  kernel φ m z * Complex.exp (-(z * u))

/-- The line integral over `Re z = c`. -/
def lineInt (φ : ℂ → ℂ) (m : ℕ) (c : ℝ) (u : ℂ) : ℂ :=
  ∫ t : ℝ, integrand φ m u (c + t * I)

variable {φ : ℂ → ℂ} {b C P : ℝ} {m : ℕ}

lemma Hyp.differentiableAt_neg (H : Hyp φ b C P) {z : ℂ} (hz : z.re < b) :
    DifferentiableAt ℂ (fun w => φ (-w)) z := by
  have hopen : IsOpen {w : ℂ | -b < w.re} := isOpen_lt continuous_const continuous_re
  have h : DifferentiableAt ℂ φ (-z) :=
    H.hdiff.differentiableAt (hopen.mem_nhds (by simp; linarith))
  exact h.comp z (differentiableAt_id.neg)

lemma Hyp.differentiableAt_integrand (H : Hyp φ b C P) (hm : b ≤ m) (u : ℂ) {z : ℂ}
    (hz : z.re < b) (hpole : ∀ n : ℕ, z ≠ -n) : DifferentiableAt ℂ (integrand φ m u) z := by
  have h1 : DifferentiableAt ℂ Complex.Gamma z := differentiableAt_Gamma z hpole
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((m : ℂ) + 1 - w)) z := by
    refine (differentiableAt_Gamma _ fun n h => ?_).comp z (by fun_prop)
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact ((h1.mul h2).mul (H.differentiableAt_neg hz)).mul (by fun_prop)

lemma Hyp.continuousAt_integrand (H : Hyp φ b C P) (hm : b ≤ m) (u : ℂ) {z : ℂ}
    (hz : z.re < b) (hpole : ∀ n : ℕ, z ≠ -n) : ContinuousAt (integrand φ m u) z :=
  (H.differentiableAt_integrand hm u hz hpole).continuousAt

/-- `z` with `1 ≤ |Im z|` is not an integer. -/
lemma ne_int_of_im {z : ℂ} (hz : 1 ≤ |z.im|) : ∀ n : ℤ, z ≠ n := by
  intro n h; rw [h] at hz; simp at hz; linarith

/-- `z` with `Re z = -(N + 1/2)` is not an integer. -/
lemma ne_int_of_re {z : ℂ} {N : ℕ} (hz : z.re = -(N + 1 / 2)) : ∀ n : ℤ, z ≠ n := by
  intro n h
  rw [h] at hz
  simp only [intCast_re] at hz
  have h2 : (2 : ℝ) * n = -(2 * N + 1) := by linarith
  have h3 : (2 : ℤ) * n = -(2 * N + 1) := by exact_mod_cast h2
  omega

lemma ne_neg_nat_of_ne_int {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) : ∀ n : ℕ, z ≠ -n := by
  intro n h; exact hz (-n) (by rw [h]; push_cast; ring)

/-- **Kernel bound.** -/
theorem Hyp.norm_kernel_le (H : Hyp φ b C P) {z : ℂ} (hzb : z.re < b) (hz : ∀ n : ℤ, z ≠ n)
    (hs : Real.exp (π * |z.im|) / 4 ≤ ‖Complex.sin (π * z)‖) :
    ‖kernel φ m z‖ ≤
      4 * π * C * ((m : ℝ) + ‖z‖) ^ m * Real.exp (-((π - P) * |z.im|)) := by
  unfold kernel
  rw [norm_mul]
  have h1 := norm_Gamma_mul_Gamma_le m hz hs
  have h2 := H.hbound (-z) (by simp; linarith)
  simp only [neg_im, abs_neg] at h2
  calc _ ≤ (4 * π * ((m : ℝ) + ‖z‖) ^ m * Real.exp (-(π * |z.im|))) *
        (C * Real.exp (P * |z.im|)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show -((π - P) * |z.im|) = -(π * |z.im|) + P * |z.im| by ring, Real.exp_add]
      ring

lemma norm_exp_neg_mul_le (z u : ℂ) :
    ‖Complex.exp (-(z * u))‖ ≤ Real.exp (|z.re| * |u.re|) * Real.exp (|z.im| * |u.im|) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [neg_re, mul_re]
  have h1 : -(z.re * u.re) ≤ |z.re| * |u.re| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h2 : z.im * u.im ≤ |z.im| * |u.im| := by
    rw [← abs_mul]; exact le_abs_self _
  linarith

/-- **Integrand bound**, off the real axis or on a line `Re z = -(N + 1/2)`. -/
theorem Hyp.norm_integrand_le (H : Hyp φ b C P) (u : ℂ) {z : ℂ} (hzb : z.re < b)
    (hz : 1 ≤ |z.im| ∨ ∃ N : ℕ, z.re = -(N + 1 / 2)) :
    ‖integrand φ m u z‖ ≤ 4 * π * C * Real.exp (|z.re| * |u.re|) * ((m : ℝ) + ‖z‖) ^ m *
      Real.exp (-((π - P - |u.im|) * |z.im|)) := by
  have hzi : ∀ n : ℤ, z ≠ n := by
    rcases hz with hz | ⟨N, hN⟩
    · exact ne_int_of_im hz
    · exact ne_int_of_re hN
  have hs : Real.exp (π * |z.im|) / 4 ≤ ‖Complex.sin (π * z)‖ := by
    rcases hz with hz | ⟨N, hN⟩
    · exact exp_div_four_le_norm_sin_pi_of_im hz
    · exact exp_div_four_le_norm_sin_pi_of_re hN
  unfold integrand
  rw [norm_mul]
  calc _ ≤ (4 * π * C * ((m : ℝ) + ‖z‖) ^ m * Real.exp (-((π - P) * |z.im|))) *
        (Real.exp (|z.re| * |u.re|) * Real.exp (|z.im| * |u.im|)) :=
        mul_le_mul (H.norm_kernel_le hzb hzi hs) (norm_exp_neg_mul_le z u) (norm_nonneg _)
          (by have := H.hC; positivity)
    _ = _ := by
      rw [show -((π - P - |u.im|) * |z.im|) = -((π - P) * |z.im|) + |z.im| * |u.im| by ring,
        Real.exp_add (-((π - P) * |z.im|))]
      ring

/-- A continuous function on `ℝ` with `‖f t‖ ≤ K (R + |t|)^m e^{-δ |t|}` for `|t| ≥ 1` is
integrable. -/
theorem integrable_of_continuous_of_bound {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {K R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (h : ∀ t : ℝ, 1 ≤ |t| → ‖f t‖ ≤ K * (R + |t|) ^ m * Real.exp (-(δ * |t|))) :
    Integrable f := by
  obtain ⟨M, hM0, hM⟩ := exists_pow_mul_exp_le m hR hδ
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * |B| + |K| * M))
    hf.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  by_cases ht : 1 ≤ |t|
  · have h1 := h t ht
    have h2 := hM t
    have h3 : ‖f t‖ ≤ |K| * (M * (1 + t ^ 2)⁻¹) :=
      h1.trans (by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self K) h2 (by positivity) (abs_nonneg K))
    have h4 : ‖f t‖ * (1 + t ^ 2) ≤ |K| * M := by
      rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hpos] at h3; linarith
    nlinarith [abs_nonneg B, norm_nonneg (f t)]
  · push Not at ht
    have hB' := hB t (by rw [Set.mem_Icc]; constructor <;> linarith [abs_lt.mp ht])
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
    have : ‖f t‖ ≤ |B| := hB'.trans (le_abs_self B)
    nlinarith [abs_nonneg K, norm_nonneg (f t), abs_nonneg B, mul_nonneg (abs_nonneg K) hM0]

/-- The bound on a vertical line `Re z = x`, in the form used for integrability. -/
theorem Hyp.norm_integrand_line_le (H : Hyp φ b C P) (u : ℂ) {x t : ℝ} (hxb : x < b)
    (ht : 1 ≤ |t| ∨ ∃ N : ℕ, x = -(N + 1 / 2)) :
    ‖integrand φ m u (x + t * I)‖ ≤ 4 * π * C * Real.exp (|x| * |u.re|) *
      (((m : ℝ) + |x|) + |t|) ^ m * Real.exp (-((π - P - |u.im|) * |t|)) := by
  have h := H.norm_integrand_le (m := m) u (z := x + t * I) (by simpa using hxb)
    (by simpa using ht)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at h
  refine h.trans ?_
  have hC := H.hC
  have hz : ‖(x : ℂ) + t * I‖ ≤ |x| + |t| := by
    simpa using Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + t * I)
  have hp : ((m : ℝ) + ‖(x : ℂ) + t * I‖) ^ m ≤ (((m : ℝ) + |x|) + |t|) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)

lemma ne_neg_nat_of_re {z : ℂ} (h : ∀ n : ℕ, z.re ≠ -n) : ∀ n : ℕ, z ≠ -n := by
  intro n hn; exact h n (by rw [hn]; simp)

lemma ne_neg_nat_of_im {z : ℂ} (h : z.im ≠ 0) : ∀ n : ℕ, z ≠ -n := by
  intro n hn; exact h (by rw [hn]; simp)

lemma half_ne_neg_nat (N n : ℕ) : -((N : ℝ) + 1 / 2) ≠ -n := by
  intro h
  have h2 : (2 : ℝ) * N + 1 = 2 * n := by linarith
  have h3 : (2 : ℤ) * N + 1 = 2 * n := by exact_mod_cast h2
  omega

lemma pos_ne_neg_nat {x : ℝ} (hx : 0 < x) (n : ℕ) : x ≠ -n := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  intro h; linarith

/-- The integrand is continuous on the line `Re z = x` if `x < b` and `x` is not a pole. -/
theorem Hyp.continuous_line (H : Hyp φ b C P) (hm : b ≤ m) (u : ℂ)
    {x : ℝ} (hxb : x < b) (hx : ∀ n : ℕ, x ≠ -n) :
    Continuous (fun t : ℝ => integrand φ m u (x + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (H.continuousAt_integrand hm u (by simpa using hxb)
    (ne_neg_nat_of_re (by simpa using hx))).comp (by fun_prop)

/-- The integrand is integrable on the line `Re z = x` if `x < b` and `x` is not a pole. -/
theorem Hyp.integrable_line (H : Hyp φ b C P) (hm : b ≤ m) {u : ℂ} (hu : |u.im| < π - P)
    {x : ℝ} (hxb : x < b) (hx : ∀ n : ℕ, x ≠ -n) :
    Integrable (fun t : ℝ => integrand φ m u (x + t * I)) := by
  have hcont := H.continuous_line hm u hxb hx
  exact integrable_of_continuous_of_bound (m := m) hcont (by positivity : (0 : ℝ) ≤ m + |x|)
    (by linarith : 0 < π - P - |u.im|) fun t ht => H.norm_integrand_line_le u hxb (Or.inl ht)

/-- Uniform decay of the integrand on a vertical strip `x₁ ≤ Re z ≤ x₂ < b`. -/
theorem Hyp.strip_decay (H : Hyp φ b C P) {u : ℂ} (hu : |u.im| < π - P) {x₁ x₂ : ℝ}
    (hx₂ : x₂ < b) : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Icc x₁ x₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖integrand φ m u (x + t * I)‖ ≤ ε := by
  intro ε hε
  set X := |x₁| + |x₂|
  set K := 4 * π * C * Real.exp (X * |u.re|)
  have hC := H.hC
  have hK : 0 ≤ K := by positivity
  obtain ⟨M, hM0, hM⟩ := exists_pow_mul_exp_le m (by positivity : (0 : ℝ) ≤ m + X)
    (by linarith : 0 < π - P - |u.im|)
  refine ⟨max 1 (K * M / ε), fun x hx t ht => ?_⟩
  have ht1 : 1 ≤ |t| := le_trans (le_max_left _ _) ht
  have ht2 : K * M / ε ≤ |t| := le_trans (le_max_right _ _) ht
  have hxX : |x| ≤ X := by
    rcases hx with ⟨h1, h2⟩
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      linarith [le_abs_self x₂, neg_abs_le x₁, abs_nonneg x₁, abs_nonneg x₂]
  have h := H.norm_integrand_line_le (m := m) u (lt_of_le_of_lt hx.2 hx₂) (Or.inl ht1)
  have hb1 : 4 * π * C * Real.exp (|x| * |u.re|) * (((m : ℝ) + |x|) + |t|) ^ m *
      Real.exp (-((π - P - |u.im|) * |t|)) ≤ K * (((m + X) + |t|) ^ m *
      Real.exp (-((π - P - |u.im|) * |t|))) := by
    have hk1 : 4 * π * C * Real.exp (|x| * |u.re|) ≤ K := by
      simp only [K]; gcongr
    have hp : (((m : ℝ) + |x|) + |t|) ^ m ≤ ((m + X) + |t|) ^ m := by gcongr
    rw [mul_assoc]
    exact mul_le_mul hk1 (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (by positivity) hK
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have htt : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  calc _ ≤ K * (M * (1 + t ^ 2)⁻¹) := h.trans (hb1.trans (mul_le_mul_of_nonneg_left (hM t) hK))
    _ = K * M / (1 + t ^ 2) := by ring
    _ ≤ ε := by
      rw [div_le_iff₀ hpos]
      rw [div_le_iff₀ hε] at ht2
      nlinarith

/-! ### Rectangles -/

lemma rectInt_congr {f g : ℂ → ℂ} {z w : ℂ}
    (h : ∀ p : ℂ, (p.re ∈ [[z.re, w.re]] ∧ (p.im = z.im ∨ p.im = w.im)) ∨
      (p.im ∈ [[z.im, w.im]] ∧ (p.re = z.re ∨ p.re = w.re)) → f p = g p) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  have e1 : (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) = ∫ x : ℝ in z.re..w.re, g (x + z.im * I) :=
    integral_congr fun x hx => h _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have e2 : (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) = ∫ x : ℝ in z.re..w.re, g (x + w.im * I) :=
    integral_congr fun x hx => h _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have e3 : (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) = ∫ y : ℝ in z.im..w.im, g (w.re + y * I) :=
    integral_congr fun y hy => h _ (Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩)
  have e4 : (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) = ∫ y : ℝ in z.im..w.im, g (z.re + y * I) :=
    integral_congr fun y hy => h _ (Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩)
  rw [e1, e2, e3, e4]

lemma rectInt_add_adjacent {f : ℂ → ℂ} {a b c T : ℝ}
    (hb₁ : IntervalIntegrable (fun x : ℝ => f (x + ((-T : ℝ) : ℂ) * I)) volume a b)
    (hb₂ : IntervalIntegrable (fun x : ℝ => f (x + ((-T : ℝ) : ℂ) * I)) volume b c)
    (ht₁ : IntervalIntegrable (fun x : ℝ => f (x + (T : ℂ) * I)) volume a b)
    (ht₂ : IntervalIntegrable (fun x : ℝ => f (x + (T : ℂ) * I)) volume b c) :
    rectInt f ⟨a, -T⟩ ⟨c, T⟩ = rectInt f ⟨a, -T⟩ ⟨b, T⟩ + rectInt f ⟨b, -T⟩ ⟨c, T⟩ := by
  unfold rectInt
  dsimp only
  rw [← integral_add_adjacent_intervals hb₁ hb₂, ← integral_add_adjacent_intervals ht₁ ht₂]
  ring

/-- The integrand is interval integrable along horizontal segments off the real axis. -/
lemma Hyp.intervalIntegrable_horiz (H : Hyp φ b C P) (hm : b ≤ m) (u : ℂ) {T a c : ℝ}
    (hT : T ≠ 0) (ha : a < b) (hc : c < b) :
    IntervalIntegrable (fun x : ℝ => integrand φ m u (x + T * I)) volume a c := by
  refine ContinuousOn.intervalIntegrable fun x hx => ContinuousAt.continuousWithinAt ?_
  have hxb : x < b := by
    rcases le_total a c with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.2]
    · rw [uIcc_of_ge h] at hx; linarith [hx.2]
  exact (H.continuousAt_integrand hm u (by simpa using hxb)
    (ne_neg_nat_of_im (by simpa using hT))).comp (by fun_prop)

/-! ### Residues of `Γ` -/

lemma Gamma_add_nat_eq_mul_prod (z : ℂ) (n : ℕ) (hz : ∀ j < n, z + j ≠ 0) :
    Complex.Gamma (z + n) = Complex.Gamma z * ∏ j ∈ range n, (z + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, show z + ((n + 1 : ℕ) : ℂ) = (z + n) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (hz n (by omega)), ih fun j hj => hz j (by omega)]
    ring

/-- The integrand times `z + k`, holomorphic near `z = -k`. -/
def resFun (φ : ℂ → ℂ) (m : ℕ) (u : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.Gamma (z + (k + 1 : ℕ)) / (∏ j ∈ range k, (z + j)) * Complex.Gamma (m + 1 - z) *
    φ (-z) * Complex.exp (-(z * u))

lemma integrand_eq_resFun_div (u : ℂ) (k : ℕ) {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    integrand φ m u z = resFun φ m u k z / (z - -(k : ℂ)) := by
  have hne : ∀ j : ℕ, z + j ≠ 0 := fun j h => hz j (by linear_combination h)
  have hG := Gamma_add_nat_eq_mul_prod z (k + 1) (fun j _ => hne j)
  rw [prod_range_succ] at hG
  have hP : ∏ j ∈ range k, (z + j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hne j
  have hk : z - -(k : ℂ) ≠ 0 := by rw [sub_neg_eq_add]; exact hne k
  have hk' : z + (k : ℂ) ≠ 0 := hne k
  unfold integrand kernel resFun
  rw [hG, sub_neg_eq_add]
  field_simp

/-- The domain where `resFun k` is holomorphic. -/
def resDom (b : ℝ) (k : ℕ) : Set ℂ :=
  {z : ℂ | -(k : ℝ) - 1 < z.re ∧ z.re < b ∧ (k = 0 ∨ z.re < 1 - k)}

lemma isOpen_resDom (b : ℝ) (k : ℕ) : IsOpen (resDom b k) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [resDom, true_or, and_true]
    exact (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  · have : resDom b k = {z : ℂ | -(k : ℝ) - 1 < z.re} ∩ {z : ℂ | z.re < b} ∩
        {z : ℂ | z.re < 1 - k} := by
      ext z; simp [resDom, hk.ne', and_assoc]
    rw [this]
    exact ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt continuous_re continuous_const)

lemma Hyp.differentiableOn_resFun (H : Hyp φ b C P) (hm : b ≤ m) (u : ℂ) (k : ℕ) :
    DifferentiableOn ℂ (resFun φ m u k) (resDom b k) := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hG1 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w + (k + 1 : ℕ))) z := by
    refine (differentiableAt_Gamma _ (ne_neg_nat_of_re fun n h => ?_)).comp z (by fun_prop)
    simp at h
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hP : ∏ j ∈ range k, (z + j) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj h => ?_
    have := congrArg Complex.re h
    simp at this
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
    rcases h3 with h3 | h3
    · subst h3; simp at hj
    · linarith
  have hG2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((m : ℂ) + 1 - w)) z := by
    refine (differentiableAt_Gamma _ fun n h => ?_).comp z (by fun_prop)
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  unfold resFun
  exact (((hG1.div (by fun_prop) hP).mul hG2).mul (H.differentiableAt_neg h2)).mul (by fun_prop)

/-- The value of `resFun k` at `-k`: `(-1)^k (m + k)!/k! φ(k) e^{k u}`. -/
def term (φ : ℂ → ℂ) (m : ℕ) (u : ℂ) (k : ℕ) : ℂ :=
  (-1) ^ k * ((m + k).factorial / k.factorial : ℂ) * φ k * Complex.exp (k * u)

lemma prod_neg_nat (k : ℕ) : ∏ j ∈ range k, (-(k : ℂ) + j) = (-1) ^ k * k.factorial := by
  rw [← prod_range_reflect, ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
    show ((-1 : ℂ)) ^ k = ∏ _j ∈ range k, (-1 : ℂ) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hj' : j + 1 ≤ k := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

lemma resFun_neg_nat (u : ℂ) (k : ℕ) : resFun φ m u k (-k) = term φ m u k := by
  unfold resFun term
  have h1 : -(k : ℂ) + ((k + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
  have h2 : (m : ℂ) + 1 - -(k : ℂ) = ((m + k : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [h1, Complex.Gamma_one, prod_neg_nat, h2, Complex.Gamma_nat_eq_factorial, neg_neg]
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [show -(-(k : ℂ) * u) = k * u by ring]
  field_simp
  have hs2 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [sq, hs]
  rw [hs2]; ring

/-! ### Moving the line of integration -/

/-- One pole: the rectangle `[-(k + 1/2), x₂] × [-T, T]` around `-k`. -/
theorem Hyp.rectInt_small (H : Hyp φ b C P) (hm : b ≤ m) (u : ℂ) (k : ℕ) {x₂ T : ℝ}
    (hT : 0 < T) (hk : -(k : ℝ) < x₂) (hx₂ : x₂ < b) (hpole : ∀ n : ℕ, x₂ ≠ -n)
    (hdom : k = 0 ∨ x₂ < 1 - k) :
    rectInt (integrand φ m u) ⟨-(k + 1 / 2), -T⟩ ⟨x₂, T⟩ = 2 * π * I * term φ m u k := by
  rw [rectInt_congr (g := fun z => resFun φ m u k z / (z - -(k : ℂ)))]
  · rw [rectInt_div_sub (isOpen_resDom b k) (H.differentiableOn_resFun hm u k), resFun_neg_nat]
    · intro z hz
      rw [mem_reProdIm] at hz
      obtain ⟨hre, -⟩ := hz
      rw [Set.uIcc_of_le (by simp; linarith)] at hre
      simp only [Set.mem_Icc] at hre
      refine ⟨by linarith [hre.1], by linarith [hre.2], hdom.imp id fun h => by linarith [hre.2]⟩
    · simp
    · simpa using hk
    · simp; linarith
    · simpa using hT
  · intro p hp
    refine integrand_eq_resFun_div u k ?_
    rcases hp with ⟨-, him⟩ | ⟨-, hre⟩
    · refine ne_neg_nat_of_im ?_
      rcases him with h | h <;> simp only at h <;> rw [h] <;> linarith
    · refine ne_neg_nat_of_re ?_
      rcases hre with h | h <;> simp only at h <;> rw [h]
      · exact half_ne_neg_nat k
      · exact hpole

/-- All poles `0, -1, …, -N` at once. -/
theorem Hyp.rectInt_big (H : Hyp φ b C P) (hm : b ≤ m) (u : ℂ) {c T : ℝ} (hT : 0 < T)
    (hc : 0 < c) (hcb : c < b) (N : ℕ) :
    rectInt (integrand φ m u) ⟨-(N + 1 / 2), -T⟩ ⟨c, T⟩ =
      2 * π * I * ∑ k ∈ range (N + 1), term φ m u k := by
  induction N with
  | zero =>
    simpa using H.rectInt_small hm u 0 hT (by simpa using hc) hcb (pos_ne_neg_nat hc) (Or.inl rfl)
  | succ N ih =>
    have hb := H.hb
    have hN : -((N : ℝ) + 1 / 2) < b := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
    have hN1 : -(((N + 1 : ℕ) : ℝ) + 1 / 2) < b := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; push_cast; linarith
    rw [rectInt_add_adjacent (b := -((N : ℝ) + 1 / 2))
      (H.intervalIntegrable_horiz hm u (by linarith) hN1 hN)
      (H.intervalIntegrable_horiz hm u (by linarith) hN hcb)
      (H.intervalIntegrable_horiz hm u hT.ne' hN1 hN)
      (H.intervalIntegrable_horiz hm u hT.ne' hN hcb), ih,
      H.rectInt_small hm u (N + 1) hT (by push_cast; linarith) hN (half_ne_neg_nat N)
        (Or.inr (by push_cast; linarith)), sum_range_succ _ (N + 1)]
    ring

/-- `lineInt c u = 2π ∑_{k ≤ N} term k + lineInt (-(N + 1/2)) u`. -/
theorem Hyp.lineInt_eq_sum_add (H : Hyp φ b C P) (hm : b ≤ m) {u : ℂ} (hu : |u.im| < π - P)
    {c : ℝ} (hc : 0 < c) (hcb : c < b) (N : ℕ) :
    lineInt φ m c u =
      2 * π * ∑ k ∈ range (N + 1), term φ m u k + lineInt φ m (-(N + 1 / 2)) u := by
  have hN : -((N : ℝ) + 1 / 2) < b := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hlim := tendsto_rectInt_strip (f := integrand φ m u) (a := -((N : ℝ) + 1 / 2)) (b := c)
    (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
    (H.integrable_line hm hu hN (half_ne_neg_nat N)) (H.integrable_line hm hu hcb (pos_ne_neg_nat hc))
    (H.strip_decay hu hcb)
  have hev : (fun T : ℝ => rectInt (integrand φ m u) ⟨-(N + 1 / 2), -T⟩ ⟨c, T⟩) =ᶠ[atTop]
      fun _ => 2 * π * I * ∑ k ∈ range (N + 1), term φ m u k :=
    (eventually_gt_atTop 0).mono fun T hT => H.rectInt_big hm u hT hc hcb N
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  unfold lineInt
  linear_combination (-I) * h + ((∫ t : ℝ, integrand φ m u (c + t * I)) -
    (∫ t : ℝ, integrand φ m u (↑(-((N : ℝ) + 1 / 2)) + t * I)) -
    2 * π * ∑ k ∈ range (N + 1), term φ m u k) * I_sq

/-- The remaining line integral on `Re z = -(N + 1/2)` for real `u = r`. -/
theorem Hyp.exists_norm_lineInt_half_le (H : Hyp φ b C P) (r : ℝ) :
    ∃ J : ℝ, ∀ N : ℕ, ‖lineInt φ m (-(N + 1 / 2)) r‖ ≤
      J * (((m : ℝ) + N + 1) ^ m * Real.exp ((N + 1 / 2) * r)) := by
  have hδ : 0 < π - P := by linarith [H.hP]
  have hC := H.hC
  set g₀ : ℝ → ℝ := fun t => (1 + |t|) ^ m * Real.exp (-((π - P) * |t|))
  have hg₀ : Integrable g₀ := by
    obtain ⟨M, -, hM⟩ := exists_pow_mul_exp_le m (by norm_num : (0 : ℝ) ≤ 1) hδ
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul M) (by fun_prop)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hM t
  refine ⟨4 * π * C * ∫ t, g₀ t, fun N => ?_⟩
  set A := 4 * π * C * (((m : ℝ) + N + 1) ^ m * Real.exp ((N + 1 / 2) * r))
  have hpt : ∀ t : ℝ, ‖integrand φ m (r : ℂ) ((-((N : ℝ) + 1 / 2) : ℝ) + t * I)‖ ≤ A * g₀ t := by
    intro t
    set z : ℂ := ((-((N : ℝ) + 1 / 2) : ℝ) : ℂ) + t * I
    have hzre : z.re = -((N : ℝ) + 1 / 2) := by simp [z]
    have hzim : z.im = t := by simp [z]
    have hzb : z.re < b := by
      rw [hzre]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith [H.hb]
    have hk := H.norm_kernel_le (m := m) hzb (ne_int_of_re hzre)
      (exp_div_four_le_norm_sin_pi_of_re hzre)
    have he : ‖Complex.exp (-(z * r))‖ = Real.exp ((N + 1 / 2) * r) := by
      rw [Complex.norm_exp]; congr 1; simp [z]; ring
    have hz : ‖z‖ ≤ (N + 1 / 2) + |t| := by
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [hzre, hzim, abs_neg, abs_of_nonneg (by positivity)] at this
      exact this
    have hmz : (m : ℝ) + ‖z‖ ≤ ((m : ℝ) + N + 1) * (1 + |t|) := by
      nlinarith [abs_nonneg t, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hp : ((m : ℝ) + ‖z‖) ^ m ≤ ((m : ℝ) + N + 1) ^ m * (1 + |t|) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmz m
    unfold integrand
    rw [norm_mul, he, hzim] at *
    rw [hzim] at hk
    calc ‖kernel φ m z‖ * Real.exp ((N + 1 / 2) * r)
        ≤ (4 * π * C * ((m : ℝ) + ‖z‖) ^ m * Real.exp (-((π - P) * |t|))) *
            Real.exp ((N + 1 / 2) * r) := by gcongr
      _ ≤ (4 * π * C * (((m : ℝ) + N + 1) ^ m * (1 + |t|) ^ m) *
            Real.exp (-((π - P) * |t|))) * Real.exp ((N + 1 / 2) * r) := by gcongr
      _ = A * g₀ t := by simp only [A, g₀]; ring
  have h := norm_integral_le_of_norm_le (hg₀.const_mul A) (Eventually.of_forall hpt)
  rw [MeasureTheory.integral_const_mul] at h
  unfold lineInt
  calc _ ≤ A * ∫ t, g₀ t := by simpa using h
    _ = _ := by simp only [A]; ring

lemma tendsto_poly_mul_exp_half (m : ℕ) {r : ℝ} (hr : r < 0) :
    Tendsto (fun N : ℕ => ((m : ℝ) + N + 1) ^ m * Real.exp ((N + 1 / 2) * r)) atTop (𝓝 0) := by
  set q := Real.exp r
  have hq0 : 0 < q := Real.exp_pos r
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr hr
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one m
    (by rw [abs_of_pos hq0]; exact hq1)).comp (tendsto_add_atTop_nat (m + 1))
  have h2 := (h.div_const (q ^ (m + 1))).mul_const (Real.exp (r / 2))
  rw [zero_div, zero_mul] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [show ((N : ℝ) + 1 / 2) * r = N * r + r / 2 by ring, Real.exp_add, Real.exp_nat_mul,
    pow_add]
  push_cast
  field_simp
  ring

/-- **Residue expansion** (R2): for real `u = r < 0`,
`lineInt φ m c r = 2π ∑_k (-1)^k (m + k)!/k! φ(k) e^{k r}`. -/
theorem Hyp.tendsto_lineInt_residues (H : Hyp φ b C P) (hm : b ≤ m) {r : ℝ} (hr : r < 0)
    {c : ℝ} (hc : 0 < c) (hcb : c < b) :
    Tendsto (fun N : ℕ => 2 * π * ∑ k ∈ range N, term φ m r k) atTop
      (𝓝 (lineInt φ m c r)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hu : |((r : ℂ)).im| < π - P := by simp; linarith [H.hP]
  obtain ⟨J, hJ⟩ := H.exists_norm_lineInt_half_le (m := m) r
  have hrem : Tendsto (fun N : ℕ => lineInt φ m (-(N + 1 / 2)) r) atTop (𝓝 0) := by
    refine squeeze_zero_norm hJ ?_
    simpa using (tendsto_poly_mul_exp_half m hr).const_mul J
  have h := (tendsto_const_nhds (x := lineInt φ m c r)).sub hrem
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [H.lineInt_eq_sum_add hm hu hc hcb N]
  ring

end MetaMathlibExt.RamanujanMaster
