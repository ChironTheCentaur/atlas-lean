/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessLineContinuation3D

/-!
# Continuation of a volume potential along a great circle (3D)

For orthonormal `a, b` and `R_s > 0` the great circle `t ↦ R_s (cos t • a + sin t • b)` of the
sphere `‖x‖ = R_s` has `‖R_s (cos t • a + sin t • b) - y‖² = R_s² + ‖y‖² - 2 R_s (cos t ⟪a, y⟫ +
sin t ⟪b, y⟫)`. With complex `cos`, `sin` this extends to complex `t`, and so does the outgoing
potential `∫ G_k(x - y) s(y) dy` restricted to the circle:

  `circF k s R_s a b t = ∫ exp(i k r) / (4π r) s(y) dy`, `r = (R_s² + ‖y‖² - 2 R_s (…))^{1/2}`.

If `s` vanishes outside `closedBall 0 ρ` and `2ρ cosh η < R_s`, then `circF` is **holomorphic
on the strip `|Im t| < η`** (the real part of the radicand stays positive there).

## Main results

* `cK_ofReal`, `circF_ofReal`: on real `t`, the potential at the point of the circle.
* `differentiableOn_circF`: holomorphy on the strip.
* `eq_zero_of_eq_zero_near_zero`: the identity theorem on the strip, from real `t` near `0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessCircleContinuation3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3 helmholtzGreen3D)
open MathlibExt.Analysis.Scattering.PhaselessLineContinuation3D (convex_strip)

/-- The point of the great circle at angle `t`. -/
def circPt (Rs : ℝ) (a b : R3) (t : ℝ) : R3 := Rs • (Real.cos t • a + Real.sin t • b)

/-- The complexified squared distance `R_s² + ‖y‖² - 2 R_s (cos t ⟪a, y⟫ + sin t ⟪b, y⟫)`. -/
def cw (Rs : ℝ) (a b y : R3) (t : ℂ) : ℂ :=
  ((Rs ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) -
    2 * (Rs : ℂ) * (Complex.cos t * (⟪a, y⟫ : ℂ) + Complex.sin t * (⟪b, y⟫ : ℂ))

/-- Its `t`-derivative. -/
def cwd (Rs : ℝ) (a b y : R3) (t : ℂ) : ℂ :=
  -(2 * (Rs : ℂ) * (-Complex.sin t * (⟪a, y⟫ : ℂ) + Complex.cos t * (⟪b, y⟫ : ℂ)))

/-- The complex distance. -/
def cr (Rs : ℝ) (a b y : R3) (t : ℂ) : ℂ := cw Rs a b y t ^ (1 / 2 : ℂ)

/-- The continued kernel `exp(i k r) / (4π r)`. -/
def cK (k Rs : ℝ) (a b y : R3) (t : ℂ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * cr Rs a b y t) / (4 * (Real.pi : ℂ) * cr Rs a b y t)

/-- Its `t`-derivative. -/
def cKd (k Rs : ℝ) (a b y : R3) (t : ℂ) : ℂ :=
  (Complex.exp (Complex.I * (k : ℂ) * cr Rs a b y t) *
      (Complex.I * (k : ℂ) * ((1 / 2 : ℂ) * cw Rs a b y t ^ ((1 / 2 : ℂ) - 1) *
        cwd Rs a b y t)) * (4 * (Real.pi : ℂ) * cr Rs a b y t) -
    Complex.exp (Complex.I * (k : ℂ) * cr Rs a b y t) *
      (4 * (Real.pi : ℂ) * ((1 / 2 : ℂ) * cw Rs a b y t ^ ((1 / 2 : ℂ) - 1) *
        cwd Rs a b y t))) / (4 * (Real.pi : ℂ) * cr Rs a b y t) ^ 2

/-- The continued potential along the circle. -/
def circF (k : ℝ) (s : R3 → ℂ) (Rs : ℝ) (a b : R3) (t : ℂ) : ℂ := ∫ y, cK k Rs a b y t * s y

/-! ### Real `t` -/

theorem norm_smul_add_sub_sq {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (Rs c s : ℝ) (y : R3) :
    ‖Rs • (c • a + s • b) - y‖ ^ 2 =
      Rs ^ 2 * (c ^ 2 + s ^ 2) + ‖y‖ ^ 2 - 2 * Rs * (c * ⟪a, y⟫ + s * ⟪b, y⟫) := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq y]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, haa, hbb, hab, hba, real_inner_comm y a,
    real_inner_comm y b]
  ring

theorem inner_sq_add_inner_sq_le {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (y : R3) : ⟪a, y⟫ ^ 2 + ⟪b, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := norm_smul_add_sub_sq ha hb hab 1 ⟪a, y⟫ ⟪b, y⟫ y
  have h0 := sq_nonneg ‖(1 : ℝ) • (⟪a, y⟫ • a + ⟪b, y⟫ • b) - y‖
  nlinarith

theorem norm_circPt_sub_sq {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (Rs : ℝ) (y : R3) (t : ℝ) :
    ‖circPt Rs a b t - y‖ ^ 2 =
      Rs ^ 2 + ‖y‖ ^ 2 - 2 * Rs * (Real.cos t * ⟪a, y⟫ + Real.sin t * ⟪b, y⟫) := by
  rw [circPt, norm_smul_add_sub_sq ha hb hab, Real.cos_sq_add_sin_sq, mul_one]

theorem norm_circPt {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    {Rs : ℝ} (hRs : 0 ≤ Rs) (t : ℝ) : ‖circPt Rs a b t‖ = Rs := by
  have h := norm_circPt_sub_sq ha hb hab Rs 0 t
  simp only [sub_zero, norm_zero, inner_zero_right, mul_zero, add_zero] at h
  have := norm_nonneg (circPt Rs a b t)
  nlinarith [sq_nonneg (‖circPt Rs a b t‖ - Rs), sq_nonneg (‖circPt Rs a b t‖ + Rs)]

theorem continuous_circPt (Rs : ℝ) (a b : R3) : Continuous (circPt Rs a b) := by
  unfold circPt; fun_prop

theorem circPt_zero (Rs : ℝ) (a b : R3) : circPt Rs a b 0 = Rs • a := by
  simp [circPt]

theorem cw_ofReal {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (Rs : ℝ) (y : R3) (t : ℝ) :
    cw Rs a b y t = ((‖circPt Rs a b t - y‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_circPt_sub_sq ha hb hab, cw]
  push_cast
  ring

theorem cr_ofReal {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (Rs : ℝ) (y : R3) (t : ℝ) :
    cr Rs a b y t = ((‖circPt Rs a b t - y‖ : ℝ) : ℂ) := by
  rw [cr, cw_ofReal ha hb hab, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

theorem cK_ofReal (k : ℝ) {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (Rs : ℝ) (y : R3) (t : ℝ) :
    cK k Rs a b y t = helmholtzGreen3D k (circPt Rs a b t - y) := by
  rw [cK, cr_ofReal ha hb hab, helmholtzGreen3D]
  push_cast
  ring_nf

theorem circF_ofReal (k : ℝ) (s : R3 → ℂ) {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (Rs : ℝ) (t : ℝ) :
    circF k s Rs a b t = ∫ y, helmholtzGreen3D k (circPt Rs a b t - y) * s y := by
  rw [circF]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; rw [cK_ofReal k ha hb hab])

/-! ### The strip -/

theorem re_cos (t : ℂ) : (Complex.cos t).re = Real.cos t.re * Real.cosh t.im := by
  rw [Complex.cos_eq]
  simp [Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_sinh]

theorem re_sin (t : ℂ) : (Complex.sin t).re = Real.sin t.re * Real.cosh t.im := by
  rw [Complex.sin_eq]
  simp [Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_sinh]

theorem re_cw (Rs : ℝ) (a b y : R3) (t : ℂ) :
    (cw Rs a b y t).re = Rs ^ 2 + ‖y‖ ^ 2 -
      2 * Rs * (Real.cosh t.im * (Real.cos t.re * ⟪a, y⟫ + Real.sin t.re * ⟪b, y⟫)) := by
  simp only [cw, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.add_re, re_cos,
    re_sin, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, Complex.mul_im]
  ring

theorem re_cw_pos {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) {Rs ρ : ℝ}
    (hRs : 0 < Rs) {y : R3} (hy : ‖y‖ ≤ ρ) {t : ℂ} (ht : 2 * ρ * Real.cosh t.im < Rs) :
    0 < (cw Rs a b y t).re := by
  rw [re_cw]
  set X := Real.cos t.re * ⟪a, y⟫ + Real.sin t.re * ⟪b, y⟫
  have hX2 : X ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 := inner_sq_add_inner_sq_le ha hb hab y
    have h2 := Real.cos_sq_add_sin_sq t.re
    nlinarith [sq_nonneg (Real.cos t.re * ⟪b, y⟫ - Real.sin t.re * ⟪a, y⟫)]
  have hX : X ≤ ρ := (abs_le_of_sq_le_sq' hX2 (norm_nonneg y)).2.trans hy
  have hc : 0 < Real.cosh t.im := Real.cosh_pos _
  nlinarith [mul_le_mul_of_nonneg_left hX (mul_nonneg hRs.le hc.le), sq_nonneg ‖y‖]

theorem cw_mem_slitPlane {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    {Rs ρ : ℝ} (hRs : 0 < Rs) {y : R3} (hy : ‖y‖ ≤ ρ) {t : ℂ}
    (ht : 2 * ρ * Real.cosh t.im < Rs) : cw Rs a b y t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (re_cw_pos ha hb hab hRs hy ht))

theorem cr_ne_zero {Rs : ℝ} {a b y : R3} {t : ℂ} (h : cw Rs a b y t ∈ Complex.slitPlane) :
    cr Rs a b y t ≠ 0 := by
  rw [cr, Ne, Complex.cpow_eq_zero_iff]
  exact fun h' => Complex.slitPlane_ne_zero h h'.1

theorem hasDerivAt_cw (Rs : ℝ) (a b y : R3) (t : ℂ) :
    HasDerivAt (cw Rs a b y) (cwd Rs a b y t) t := by
  have h1 := (((Complex.hasDerivAt_cos t).mul_const (⟪a, y⟫ : ℂ)).add
    ((Complex.hasDerivAt_sin t).mul_const (⟪b, y⟫ : ℂ))).const_mul (2 * (Rs : ℂ))
  have h2 := h1.const_sub (((Rs ^ 2 + ‖y‖ ^ 2 : ℝ)) : ℂ)
  exact h2.congr_deriv (by simp only [cwd])

theorem hasDerivAt_cK (k Rs : ℝ) {a b y : R3} {t : ℂ} (h : cw Rs a b y t ∈ Complex.slitPlane) :
    HasDerivAt (cK k Rs a b y) (cKd k Rs a b y t) t := by
  have hr : HasDerivAt (cr Rs a b y)
      ((1 / 2 : ℂ) * cw Rs a b y t ^ ((1 / 2 : ℂ) - 1) * cwd Rs a b y t) t :=
    (hasDerivAt_cw Rs a b y t).cpow_const h
  have hE := (hr.const_mul (Complex.I * (k : ℂ))).cexp
  have hD := hr.const_mul (4 * (Real.pi : ℂ))
  have hne : 4 * (Real.pi : ℂ) * cr Rs a b y t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (cr_ne_zero h)
  exact hE.div hD hne

theorem continuous_cw (Rs : ℝ) (a b : R3) : Continuous fun p : ℂ × R3 => cw Rs a b p.2 p.1 := by
  unfold cw; fun_prop

theorem continuous_cwd (Rs : ℝ) (a b : R3) :
    Continuous fun p : ℂ × R3 => cwd Rs a b p.2 p.1 := by
  unfold cwd; fun_prop

theorem continuousAt_cK_cKd (k Rs : ℝ) (a b : R3) {p : ℂ × R3}
    (hp : cw Rs a b p.2 p.1 ∈ Complex.slitPlane) :
    ContinuousAt (fun q : ℂ × R3 => cK k Rs a b q.2 q.1) p ∧
      ContinuousAt (fun q : ℂ × R3 => cKd k Rs a b q.2 q.1) p := by
  have hr : ContinuousAt (fun q : ℂ × R3 => cr Rs a b q.2 q.1) p :=
    ContinuousAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ))
      (f := fun q : ℂ × R3 => cw Rs a b q.2 q.1) (x := p) (continuousAt_cpow_const hp)
      (continuous_cw Rs a b).continuousAt
  have hr' : ContinuousAt (fun q : ℂ × R3 => cw Rs a b q.2 q.1 ^ ((1 / 2 : ℂ) - 1)) p :=
    ContinuousAt.comp (g := fun w : ℂ => w ^ ((1 / 2 : ℂ) - 1))
      (f := fun q : ℂ × R3 => cw Rs a b q.2 q.1) (x := p) (continuousAt_cpow_const hp)
      (continuous_cw Rs a b).continuousAt
  have hwd := (continuous_cwd Rs a b).continuousAt (x := p)
  have hne : 4 * (Real.pi : ℂ) * cr Rs a b p.2 p.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (cr_ne_zero hp)
  have hE : ContinuousAt (fun q : ℂ × R3 =>
      Complex.exp (Complex.I * (k : ℂ) * cr Rs a b q.2 q.1)) p :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hr)
  have hD : ContinuousAt (fun q : ℂ × R3 => 4 * (Real.pi : ℂ) * cr Rs a b q.2 q.1) p :=
    continuousAt_const.mul hr
  refine ⟨hE.div hD hne, ?_⟩
  have hd' : ContinuousAt (fun q : ℂ × R3 => (1 / 2 : ℂ) * cw Rs a b q.2 q.1 ^ ((1 / 2 : ℂ) - 1) *
      cwd Rs a b q.2 q.1) p :=
    (continuousAt_const.mul hr').mul hwd
  exact (((hE.mul (continuousAt_const.mul hd')).mul hD).sub
    (hE.mul (continuousAt_const.mul hd'))).div (hD.pow 2) (pow_ne_zero 2 hne)

theorem measurable_cK (k Rs : ℝ) (a b : R3) (t : ℂ) :
    Measurable fun y : R3 => cK k Rs a b y t := by
  unfold cK cr cw; fun_prop

theorem measurable_cKd (k Rs : ℝ) (a b : R3) (t : ℂ) :
    Measurable fun y : R3 => cKd k Rs a b y t := by
  unfold cKd cr cw cwd; fun_prop

/-- **Holomorphy on the strip.** If `s` is integrable and vanishes outside `closedBall 0 ρ`,
`0 ≤ ρ`, and `2ρ cosh η < R_s`, then `circF k s R_s a b` is holomorphic on `|Im t| < η`. -/
theorem differentiableOn_circF (k : ℝ) {s : R3 → ℂ} (hs : Integrable s) {a b : R3}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) {Rs ρ η : ℝ} (hRs : 0 < Rs) (hρ : 0 ≤ ρ)
    (hη : 2 * ρ * Real.cosh η < Rs) (hsupp : ∀ y : R3, s y ≠ 0 → ‖y‖ ≤ ρ) :
    DifferentiableOn ℂ (circF k s Rs a b) {t : ℂ | |t.im| < η} := by
  intro t₀ ht₀
  simp only [mem_ofPred_eq] at ht₀
  set r : ℝ := (η - |t₀.im|) / 2 with hr
  have hrpos : 0 < r := by rw [hr]; linarith
  set S : Set (ℂ × R3) := closedBall t₀ r ×ˢ closedBall (0 : R3) ρ
  have hScpt : IsCompact S := (isCompact_closedBall t₀ r).prod (isCompact_closedBall _ _)
  have him : ∀ t ∈ closedBall t₀ r, 2 * ρ * Real.cosh t.im < Rs := fun t ht => by
    have h1 : |t.im - t₀.im| ≤ r := by
      rw [mem_closedBall, dist_eq_norm] at ht
      have := Complex.abs_im_le_norm (t - t₀)
      rw [Complex.sub_im] at this
      linarith
    have h2 : |t.im| < η := by
      have := abs_sub_abs_le_abs_sub t.im t₀.im
      linarith
    have hηpos : 0 < η := lt_of_le_of_lt (abs_nonneg _) ht₀
    have h3 : Real.cosh t.im ≤ Real.cosh η :=
      Real.cosh_le_cosh.2 (by rw [abs_of_pos hηpos]; exact h2.le)
    nlinarith
  have hslit : ∀ p ∈ S, cw Rs a b p.2 p.1 ∈ Complex.slitPlane := fun p hp =>
    cw_mem_slitPlane ha hb hab hRs (by simpa using hp.2) (him p.1 hp.1)
  obtain ⟨C₀, hC₀⟩ := hScpt.exists_bound_of_continuousOn
    (f := fun q : ℂ × R3 => cK k Rs a b q.2 q.1)
    fun p hp => ((continuousAt_cK_cKd k Rs a b (hslit p hp)).1).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hScpt.exists_bound_of_continuousOn
    (f := fun q : ℂ × R3 => cKd k Rs a b q.2 q.1)
    fun p hp => ((continuousAt_cK_cKd k Rs a b (hslit p hp)).2).continuousWithinAt
  have hmemS : ∀ t ∈ closedBall t₀ r, ∀ y, s y ≠ 0 → ((t, y) : ℂ × R3) ∈ S := fun t ht y hy =>
    ⟨ht, by rw [mem_closedBall, dist_zero_right]; exact hsupp y hy⟩
  have hball : ball t₀ r ⊆ closedBall t₀ r := ball_subset_closedBall
  set F : ℂ → R3 → ℂ := fun t y => cK k Rs a b y t * s y
  set F' : ℂ → R3 → ℂ := fun t y => cKd k Rs a b y t * s y
  have hmeas : ∀ t, AEStronglyMeasurable (F t) volume := fun t =>
    (measurable_cK k Rs a b t).aestronglyMeasurable.mul hs.aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' t₀) volume :=
    (measurable_cKd k Rs a b t₀).aestronglyMeasurable.mul hs.aestronglyMeasurable
  have hFint : Integrable (F t₀) volume := by
    refine (hs.norm.const_mul C₀).mono' (hmeas t₀) (Eventually.of_forall fun y => ?_)
    by_cases hy : s y = 0
    · simp [F, hy]
    · simp only [F, norm_mul]
      have h := hC₀ (t₀, y) (hmemS t₀ (mem_closedBall_self hrpos.le) y hy)
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hbound : ∀ᵐ y ∂(volume : Measure R3), ∀ t ∈ ball t₀ r, ‖F' t y‖ ≤ C₁ * ‖s y‖ := by
    refine Eventually.of_forall fun y t ht => ?_
    by_cases hy : s y = 0
    · simp [F', hy]
    · simp only [F', norm_mul]
      have h := hC₁ (t, y) (hmemS t (hball ht) y hy)
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hderiv : ∀ᵐ y ∂(volume : Measure R3), ∀ t ∈ ball t₀ r,
      HasDerivAt (fun w => F w y) (F' t y) t := by
    refine Eventually.of_forall fun y t ht => ?_
    by_cases hy : s y = 0
    · simp only [F, F', hy, mul_zero]; exact hasDerivAt_const _ _
    · exact (hasDerivAt_cK k Rs (hslit _ (hmemS t (hball ht) y hy))).mul_const (s y)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ hrpos)
    (Eventually.of_forall hmeas) hFint hF'meas hbound (hs.norm.const_mul C₁) hderiv
  exact this.2.differentiableAt.differentiableWithinAt

/-- **Identity theorem on the strip.** A function holomorphic on `|Im t| < η` that vanishes at
every real `t` with `|t| < δ` (`δ > 0`) vanishes on the whole strip. -/
theorem eq_zero_of_eq_zero_near_zero {f : ℂ → ℂ} {η : ℝ}
    (hf : DifferentiableOn ℂ f {t : ℂ | |t.im| < η}) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t : ℝ, |t| < δ → f t = 0) {z : ℂ} (hz : |z.im| < η) : f z = 0 := by
  set U : Set ℂ := {t : ℂ | |t.im| < η}
  have hη : 0 < η := lt_of_le_of_lt (abs_nonneg _) hz
  have hUo : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hUo
  have h0U : (0 : ℂ) ∈ U := by simp [U, hη]
  have hpos : ∀ n : ℕ, 0 < δ / 2 / (n + 1) := fun n => by positivity
  have hlt : ∀ n : ℕ, δ / 2 / (n + 1) < δ := fun n => by
    have h1 : δ / 2 / (n + 1) ≤ δ / 2 := div_le_self (by positivity) (by
      have := n.cast_nonneg (α := ℝ); linarith)
    linarith
  have hseq : Tendsto (fun n : ℕ => ((δ / 2 / (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => δ / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2)
        rw [mul_zero] at h
        exact h.congr fun n => by rw [mul_one_div]
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (hpos n).ne'
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = 0 :=
    hseq.frequently (Eventually.of_forall fun n => h0 _ (by
      rw [abs_of_pos (hpos n)]; exact hlt n)).frequently
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_strip η).isPreconnected h0U
    hfreq hz

end MathlibExt.Analysis.Scattering.PhaselessCircleContinuation3D
