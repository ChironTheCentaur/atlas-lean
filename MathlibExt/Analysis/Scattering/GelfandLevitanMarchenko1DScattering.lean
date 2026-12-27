/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gelfand–Levitan–Marchenko inverse scattering on the line: the reflectionless case

Track M, rung M3. Exact content for the 1D Schrödinger operator `-∂ₓ² + q` on `ℝ`:

* **Marchenko equation** `K(x,y) + F(x+y) + ∫_x^∞ K(x,z) F(z+y) dz = 0`
  (`marchenkoResidual`), with reflectionless data `F(s) = ∑ⱼ mⱼ e^{-κⱼ s}` (`marchenkoF`).
* **Kay–Moses, any number of bound states** (`marchenkoResidual_kayMoses`): with
  `B_{lj}(x) = mⱼ e^{-(κ_l+κⱼ)x}/(κ_l+κⱼ)`, the system `(1 + B(x)) φ(x) = e^{-κ x}` is uniquely
  solvable (`kayMoses_det_ne_zero`, a Gram-matrix argument) and the degenerate kernel
  `K(x,y) = -∑ⱼ mⱼ e^{-κⱼ y} φⱼ(x)` solves the Marchenko equation for every `x, y`
  (`marchenkoResidual_degenerate`).
* **One soliton in closed form**: `K(x,y) = -m e^{-κ(x+y)}/(1 + (m/2κ) e^{-2κx})`
  (`marchenkoResidual_soliton`, and `degenerateKernel_one` shows it is the `n = 1` Kay–Moses
  kernel); `q = -2 d/dx K(x,x) = -2κ² sech²(κ(x - x₀))` with `x₀ = log(m/2κ)/(2κ)`
  (`solitonPotential_eq_neg_two_deriv`).
* **Jost solutions** `f(x,k) = e^{ikx}(k + iκ tanh(κ(x-x₀)))/(k + iκ)`: they solve
  `-f'' + q f = k² f` for every `k ∈ ℂ` (`jost_schrodinger_deriv`), equal the transformation
  operator `e^{ikx} + ∫_x^∞ K(x,y) e^{iky} dy` for `Im k > -κ` (`jost_eq_transform`), have
  `|T(k)| = 1` and no reflected wave (`jost_asymp_atTop`, `jost_asymp_atBot`); `f(·, iκ)` is a
  positive bound state with `∫ f(x,iκ)² dx = 1/m`, recovering the norming constant
  (`integral_boundState_sq_center`).

Capstone: `gelfandLevitanMarchenko1DScattering`.

**Scope.** General scattering data with `R ≠ 0` (Fredholm theory of the Marchenko operator) and
the general implication "Marchenko kernel ⇒ `-f'' + q f = k² f` with `q = -2 d/dx K(x,x)`" for an
arbitrary `C¹` kernel are not formalized; `q = -2 d/dx K(x,x)` is proved for the Kay–Moses
one-soliton kernel, and for `n ≥ 2` it is the definition `kayMosesPotential`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering

open Real Set MeasureTheory Filter Topology

/-- Residual of the Marchenko equation `K(x,y) + F(x+y) + ∫_x^∞ K(x,z) F(z+y) dz`. -/
def marchenkoResidual (F : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  K x y + F (x + y) + ∫ z in Ioi x, K x z * F (z + y)

/-- One bound state `(κ, m)`, no reflection: `F(s) = m e^{-κ s}`. -/
def solitonF (κ m : ℝ) (s : ℝ) : ℝ := m * exp (-(κ * s))

/-- `D(x) = 1 + (m / 2κ) e^{-2κx}`. -/
def solitonDen (κ m x : ℝ) : ℝ := 1 + m / (2 * κ) * exp (-(2 * κ * x))

/-- Kay–Moses one-soliton Marchenko kernel `K(x,y) = - m e^{-κ(x+y)} / D(x)`. -/
def solitonKernel (κ m x y : ℝ) : ℝ := -(m * exp (-(κ * (x + y)))) / solitonDen κ m x

theorem solitonDen_pos {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (x : ℝ) : 0 < solitonDen κ m x := by
  unfold solitonDen; positivity

theorem marchenkoResidual_soliton {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (x y : ℝ) :
    marchenkoResidual (solitonF κ m) (solitonKernel κ m) x y = 0 := by
  have hD := (solitonDen_pos hκ hm x).ne'
  have hint : ∫ z in Ioi x, solitonKernel κ m x z * solitonF κ m (z + y) =
      -(m ^ 2 * exp (-(κ * x)) * exp (-(κ * y)) / solitonDen κ m x) *
        (-exp ((-(2 * κ)) * x) / (-(2 * κ))) := by
    rw [← integral_exp_mul_Ioi (by linarith) x, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    simp only [solitonKernel, solitonF]
    rw [show -(κ * (z + y)) = (-(κ * z)) + (-(κ * y)) by ring,
      show -(κ * (x + z)) = (-(κ * x)) + (-(κ * z)) by ring,
      show (-(2 * κ)) * z = (-(κ * z)) + (-(κ * z)) by ring, exp_add, exp_add, exp_add]
    field_simp
  unfold marchenkoResidual
  rw [hint]
  simp only [solitonKernel, solitonF, solitonDen] at *
  rw [show -(κ * (x + y)) = (-(κ * x)) + (-(κ * y)) by ring,
    show (-(2 * κ)) * x = (-(κ * x)) + (-(κ * x)) by ring,
    show -(2 * κ * x) = (-(κ * x)) + (-(κ * x)) by ring, exp_add, exp_add] at *
  field_simp
  ring

/-- Soliton centre `x₀ = log(m / 2κ) / (2κ)`. -/
def solitonCenter (κ m : ℝ) : ℝ := log (m / (2 * κ)) / (2 * κ)

/-- `E(x) = e^{-2κ(x - x₀)}`. -/
def expE (κ x₀ x : ℝ) : ℝ := exp (-(2 * κ * (x - x₀)))

/-- The one-soliton potential `q(x) = -2κ² sech²(κ(x - x₀))`. -/
def solitonPotential (κ x₀ x : ℝ) : ℝ := -(2 * κ ^ 2) / cosh (κ * (x - x₀)) ^ 2

theorem expE_pos (κ x₀ x : ℝ) : 0 < expE κ x₀ x := exp_pos _

theorem expE_center {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (x : ℝ) :
    m / (2 * κ) * exp (-(2 * κ * x)) = expE κ (solitonCenter κ m) x := by
  unfold expE solitonCenter
  rw [show -(2 * κ * (x - log (m / (2 * κ)) / (2 * κ))) = -(2 * κ * x) + log (m / (2 * κ)) by
    field_simp; ring, exp_add, exp_log (by positivity)]
  ring

theorem solitonPotential_eq (κ x₀ x : ℝ) :
    solitonPotential κ x₀ x = -(8 * κ ^ 2 * expE κ x₀ x) / (1 + expE κ x₀ x) ^ 2 := by
  unfold solitonPotential expE
  set u := κ * (x - x₀)
  have hE : exp (-(2 * κ * (x - x₀))) = exp (-u) * exp (-u) := by
    rw [← exp_add]; congr 1; simp only [u]; ring
  have hab : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  rw [hE, cosh_eq]
  have h1 : 0 < exp u := exp_pos u
  have h2 : 0 < exp (-u) := exp_pos _
  have h3 : 1 + exp (-u) * exp (-u) = exp (-u) * (exp u + exp (-u)) := by
    linear_combination -hab
  rw [h3]
  field_simp
  ring

theorem hasDerivAt_expE (κ x₀ x : ℝ) :
    HasDerivAt (expE κ x₀) (-(2 * κ) * expE κ x₀ x) x := by
  unfold expE
  have h : HasDerivAt (fun y => -(2 * κ * (y - x₀))) (-(2 * κ)) x := by
    have := (((hasDerivAt_id x).sub_const x₀).const_mul (2 * κ)).neg
    convert this using 1
    · funext y; simp
    · ring
  simpa [mul_comm] using h.exp

theorem solitonKernel_diag {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) :
    (fun x => solitonKernel κ m x x) =
      fun x => -(2 * κ) * expE κ (solitonCenter κ m) x / (1 + expE κ (solitonCenter κ m) x) := by
  funext x
  rw [← expE_center hκ hm]
  unfold solitonKernel solitonDen
  rw [show -(κ * (x + x)) = -(2 * κ * x) by ring]
  have : 0 < exp (-(2 * κ * x)) := exp_pos _
  field_simp

theorem hasDerivAt_solitonKernel_diag {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun x => solitonKernel κ m x x)
      (4 * κ ^ 2 * expE κ (solitonCenter κ m) x / (1 + expE κ (solitonCenter κ m) x) ^ 2) x := by
  rw [solitonKernel_diag hκ hm]
  set x₀ := solitonCenter κ m
  have hE := hasDerivAt_expE κ x₀ x
  have h := (hE.const_mul (-(2 * κ))).div (hE.const_add 1)
    (ne_of_gt (by have := expE_pos κ x₀ x; positivity))
  convert h using 1
  have := expE_pos κ x₀ x
  field_simp; ring

/-- **Marchenko ⇒ potential**: `q = -2 d/dx K(x,x)` gives the `-2κ² sech²` soliton. -/
theorem solitonPotential_eq_neg_two_deriv {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (x : ℝ) :
    solitonPotential κ (solitonCenter κ m) x =
      -2 * deriv (fun x => solitonKernel κ m x x) x := by
  rw [(hasDerivAt_solitonKernel_diag hκ hm x).deriv, solitonPotential_eq]
  have := expE_pos κ (solitonCenter κ m) x
  field_simp; ring

/-- `tanh(κ(x - x₀)) = (1 - E)/(1 + E)`. -/
def tanhE (κ x₀ x : ℝ) : ℝ := (1 - expE κ x₀ x) / (1 + expE κ x₀ x)

/-- `d/dx tanh(κ(x - x₀)) = κ sech² = 4κE/(1 + E)²`. -/
def dtanhE (κ x₀ x : ℝ) : ℝ := 4 * κ * expE κ x₀ x / (1 + expE κ x₀ x) ^ 2

theorem tanhE_eq_tanh (κ x₀ x : ℝ) : tanhE κ x₀ x = tanh (κ * (x - x₀)) := by
  unfold tanhE expE
  set u := κ * (x - x₀)
  have hE : exp (-(2 * κ * (x - x₀))) = exp (-u) * exp (-u) := by
    rw [← exp_add]; congr 1; simp only [u]; ring
  have hab : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  rw [hE, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have h1 : 0 < exp u := exp_pos u
  have h2 : 0 < exp (-u) := exp_pos _
  have h3 : 1 + exp (-u) * exp (-u) = exp (-u) * (exp u + exp (-u)) := by
    linear_combination -hab
  have h4 : 1 - exp (-u) * exp (-u) = exp (-u) * (exp u - exp (-u)) := by
    linear_combination -hab
  rw [h3, h4]
  field_simp

theorem hasDerivAt_tanhE (κ x₀ x : ℝ) : HasDerivAt (tanhE κ x₀) (dtanhE κ x₀ x) x := by
  have hE := hasDerivAt_expE κ x₀ x
  have := expE_pos κ x₀ x
  have h := (hE.const_sub 1).div (hE.const_add 1) (ne_of_gt (by positivity))
  convert h using 1
  · funext y; simp [tanhE]
  unfold dtanhE
  field_simp; ring

theorem hasDerivAt_dtanhE (κ x₀ x : ℝ) :
    HasDerivAt (dtanhE κ x₀) (-(2 * κ) * tanhE κ x₀ x * dtanhE κ x₀ x) x := by
  have hE := hasDerivAt_expE κ x₀ x
  have := expE_pos κ x₀ x
  have h := (hE.const_mul (4 * κ)).div ((hE.const_add 1).pow 2)
    (ne_of_gt (by simp only [Pi.pow_apply]; positivity))
  convert h using 1
  · funext y; simp [dtanhE, mul_assoc]
  simp only [Pi.pow_apply]
  unfold dtanhE tanhE
  field_simp; ring

theorem solitonPotential_eq_dtanhE (κ x₀ x : ℝ) :
    solitonPotential κ x₀ x = -(2 * κ) * dtanhE κ x₀ x := by
  rw [solitonPotential_eq]; unfold dtanhE; ring

open Complex in
/-- The Jost solution `f(x,k) = e^{ikx} (k + iκ tanh(κ(x - x₀))) / (k + iκ)`. -/
def jost (κ x₀ : ℝ) (k : ℂ) (x : ℝ) : ℂ :=
  cexp (I * k * x) * (k + I * κ * tanhE κ x₀ x) / (k + I * κ)

open Complex in
/-- `∂ₓ f(x,k)`. -/
def jostD (κ x₀ : ℝ) (k : ℂ) (x : ℝ) : ℂ :=
  cexp (I * k * x) * (I * k * (k + I * κ * tanhE κ x₀ x) + I * κ * dtanhE κ x₀ x) / (k + I * κ)

open Complex in
/-- `∂ₓ² f(x,k)`. -/
def jostDD (κ x₀ : ℝ) (k : ℂ) (x : ℝ) : ℂ :=
  cexp (I * k * x) * (I * k * (I * k * (k + I * κ * tanhE κ x₀ x) + I * κ * dtanhE κ x₀ x) +
    (I * k * (I * κ * dtanhE κ x₀ x) +
      I * κ * (-(2 * κ) * tanhE κ x₀ x * dtanhE κ x₀ x))) / (k + I * κ)

open Complex in
theorem hasDerivAt_cexp_ikx (k : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (I * k * x)) (cexp (I * k * x) * (I * k)) x := by
  have h : HasDerivAt (fun x : ℝ => I * k * (x : ℂ)) (I * k) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (I * k)
  exact h.cexp

open Complex in
theorem hasDerivAt_jost (κ x₀ : ℝ) (k : ℂ) (x : ℝ) :
    HasDerivAt (jost κ x₀ k) (jostD κ x₀ k x) x := by
  have ht := (hasDerivAt_tanhE κ x₀ x).ofReal_comp
  have h := ((hasDerivAt_cexp_ikx k x).mul ((ht.const_mul (I * κ)).const_add k)).div_const
    (k + I * κ)
  convert h using 1
  · funext y; simp [jost]
  unfold jostD; ring

open Complex in
theorem hasDerivAt_jostD (κ x₀ : ℝ) (k : ℂ) (x : ℝ) :
    HasDerivAt (jostD κ x₀ k) (jostDD κ x₀ k x) x := by
  have ht := (hasDerivAt_tanhE κ x₀ x).ofReal_comp
  have hd := (hasDerivAt_dtanhE κ x₀ x).ofReal_comp
  have h := ((hasDerivAt_cexp_ikx k x).mul
    ((((ht.const_mul (I * κ)).const_add k).const_mul (I * k)).add (hd.const_mul (I * κ)))).div_const
    (k + I * κ)
  convert h using 1
  · funext y; simp [jostD]
  simp only [Pi.add_apply]
  unfold jostDD; push_cast; ring

open Complex in
/-- **Jost solution solves Schrödinger**: `-f'' + q f = k² f` for every `k ≠ -iκ`. -/
theorem jost_schrodinger (κ x₀ : ℝ) (k : ℂ) (x : ℝ) :
    -jostDD κ x₀ k x + (solitonPotential κ x₀ x : ℂ) * jost κ x₀ k x = k ^ 2 * jost κ x₀ k x := by
  rw [solitonPotential_eq_dtanhE]
  unfold jostDD jost
  push_cast
  ring_nf
  simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq]
  ring

theorem solitonDen_eq {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (x : ℝ) :
    solitonDen κ m x = 1 + expE κ (solitonCenter κ m) x := by
  rw [solitonDen, expE_center hκ hm]

open Complex in
/-- **Transformation operator**: `f(x,k) = e^{ikx} + ∫_x^∞ K(x,y) e^{iky} dy` for `Im k > -κ`. -/
theorem jost_eq_transform {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) {k : ℂ} (hk : -κ < k.im)
    (x : ℝ) :
    jost κ (solitonCenter κ m) k x =
      cexp (I * k * x) + ∫ y in Ioi x, (solitonKernel κ m x y : ℂ) * cexp (I * k * y) := by
  set x₀ := solitonCenter κ m
  set a : ℂ := I * k - κ
  have ha : a.re < 0 := by simp [a]; linarith
  have hD := solitonDen_pos hκ hm x
  have hint : ∫ y in Ioi x, (solitonKernel κ m x y : ℂ) * cexp (I * k * y) =
      (-(m * Real.exp (-(κ * x))) / solitonDen κ m x : ℝ) * (-cexp (a * x) / a) := by
    rw [← integral_exp_mul_complex_Ioi ha x, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [solitonKernel, a]
    rw [show -(κ * (x + y)) = -(κ * x) + -(κ * y) by ring, Real.exp_add]
    push_cast
    rw [show (I * k - κ) * (y : ℂ) = -(κ * y) + I * k * y by ring, Complex.exp_add]
    ring
  rw [hint]
  have hE := expE_center hκ hm x
  rw [solitonDen_eq hκ hm] at hD ⊢
  set E := expE κ x₀ x
  have hk0 : k + I * κ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have ha0 : a ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [ha]
  have hsq : Real.exp (-(κ * x)) * Real.exp (-(κ * x)) = Real.exp (-(2 * κ * x)) := by
    rw [← Real.exp_add]; ring_nf
  have hmE : m * Real.exp (-(κ * x)) * Real.exp (-(κ * x)) = 2 * κ * E := by
    rw [mul_assoc, hsq, ← hE]; field_simp
  have hmE' : (m : ℂ) * (Real.exp (-(κ * x)) : ℂ) * (Real.exp (-(κ * x)) : ℂ) = 2 * κ * E := by
    exact_mod_cast hmE
  have hax : cexp (a * x) = cexp (I * k * x) * (Real.exp (-(κ * x)) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; push_cast; congr 1; simp only [a]; ring
  rw [hax]
  have hE1 : (1 + E : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have key : ∀ (c r E' : ℂ), (m : ℂ) * r * r = 2 * κ * E' → 1 + E' ≠ 0 →
      c * (k + I * κ * ((1 - E') / (1 + E'))) / (k + I * κ) =
        c + (-(m * r) / (1 + E')) * (-(c * r) / (I * k - κ)) := by
    intro c r E' h h1
    have ha' : I * k - κ = I * (k + I * κ) := by ring_nf; rw [I_sq]; ring
    rw [show (-(m * r) / (1 + E')) * (-(c * r) / (I * k - κ)) =
      c * (m * r * r) / ((1 + E') * (I * k - κ)) by simp only [div_eq_mul_inv, mul_inv]; ring,
      h, ha']
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have := key (cexp (I * k * x)) (Real.exp (-(κ * x))) E hmE' hE1
  unfold jost tanhE
  simp only [a] at this ⊢
  push_cast at this ⊢
  exact this

theorem tendsto_expE_atTop {κ : ℝ} (hκ : 0 < κ) (x₀ : ℝ) :
    Tendsto (expE κ x₀) atTop (𝓝 0) := by
  unfold expE
  refine tendsto_exp_atBot.comp ?_
  refine tendsto_neg_atTop_atBot.comp ?_
  have h1 : Tendsto (fun x : ℝ => x + -x₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  exact (h1.const_mul_atTop (show 0 < 2 * κ by positivity)).congr fun x => by ring

theorem tendsto_inv_expE_atBot {κ : ℝ} (hκ : 0 < κ) (x₀ : ℝ) :
    Tendsto (fun x => (expE κ x₀ x)⁻¹) atBot (𝓝 0) := by
  have : (fun x => (expE κ x₀ x)⁻¹) = fun x => exp (2 * κ * (x - x₀)) := by
    funext x; unfold expE; rw [exp_neg, inv_inv]
  rw [this]
  refine tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun x : ℝ => x + -x₀) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  exact (h1.const_mul_atBot (show 0 < 2 * κ by positivity)).congr fun x => by ring

theorem tendsto_tanhE_atTop {κ : ℝ} (hκ : 0 < κ) (x₀ : ℝ) :
    Tendsto (tanhE κ x₀) atTop (𝓝 1) := by
  have h := tendsto_expE_atTop hκ x₀
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add h)
    (by norm_num)
  rw [show (1 : ℝ) = (1 - 0) / (1 + 0) by norm_num]
  exact this.congr fun x => by simp [tanhE]

theorem tendsto_tanhE_atBot {κ : ℝ} (hκ : 0 < κ) (x₀ : ℝ) :
    Tendsto (tanhE κ x₀) atBot (𝓝 (-1)) := by
  have h := tendsto_inv_expE_atBot hκ x₀
  have := (h.sub (tendsto_const_nhds (x := (1 : ℝ)))).div
    (h.add (tendsto_const_nhds (x := (1 : ℝ))))
    (by norm_num)
  rw [show (-1 : ℝ) = (0 - 1) / (0 + 1) by norm_num]
  refine this.congr fun x => ?_
  change ((expE κ x₀ x)⁻¹ - 1) / ((expE κ x₀ x)⁻¹ + 1) = tanhE κ x₀ x
  have := expE_pos κ x₀ x
  unfold tanhE; field_simp

open Complex in
/-- Transmission coefficient `T(k) = (k + iκ)/(k - iκ)`. -/
def transmission (κ : ℝ) (k : ℂ) : ℂ := (k + I * κ) / (k - I * κ)

open Complex in
theorem norm_transmission {κ : ℝ} (hκ : 0 < κ) (k : ℝ) : ‖transmission κ k‖ = 1 := by
  have h2 : k - I * κ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [transmission, norm_div, div_eq_one_iff_eq (by simpa using h2)]
  rw [show (k : ℂ) + I * κ = ⟨k, κ⟩ by apply Complex.ext <;> simp,
    show (k : ℂ) - I * κ = ⟨k, -κ⟩ by apply Complex.ext <;> simp, Complex.norm_def,
    Complex.norm_def]
  simp [Complex.normSq_mk]

open Complex in
theorem jost_sub (κ x₀ : ℝ) (k : ℂ) (x : ℝ) (L : ℝ) (hk : k + I * κ ≠ 0) :
    jost κ x₀ k x - cexp (I * k * x) * ((k + I * κ * L) / (k + I * κ)) =
      cexp (I * k * x) * (I * κ * ((tanhE κ x₀ x : ℂ) - L) / (k + I * κ)) := by
  unfold jost; field_simp; ring

open Complex in
theorem tendsto_cexp_mul_zero {g : ℝ → ℂ} {l : Filter ℝ} (k : ℝ) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x : ℝ => cexp (I * k * x) * g x) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  refine hg.congr fun x => ?_
  rw [norm_mul, show I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

open Complex in
/-- **No reflection, right**: `f(x,k) - e^{ikx} → 0` as `x → +∞` (real `k`). -/
theorem jost_asymp_atTop {κ : ℝ} (hκ : 0 < κ) (x₀ k : ℝ) :
    Tendsto (fun x => jost κ x₀ k x - cexp (I * k * x)) atTop (𝓝 0) := by
  have hk : (k : ℂ) + I * κ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e := fun x => jost_sub κ x₀ k x 1 hk
  simp only [ofReal_one, mul_one, div_self hk] at e
  simp only [e]
  refine tendsto_cexp_mul_zero k ?_
  have := ((continuous_ofReal.tendsto 1).comp (tendsto_tanhE_atTop hκ x₀)).sub_const (1 : ℂ)
  simpa using (this.const_mul (I * κ)).div_const (↑k + I * ↑κ)

open Complex in
/-- **No reflection, left**: `f(x,k) - e^{ikx}/T(k) → 0` as `x → -∞` (real `k`): the Jost
solution carries no `e^{-ikx}` component, i.e. the reflection coefficient vanishes. -/
theorem jost_asymp_atBot {κ : ℝ} (hκ : 0 < κ) (x₀ k : ℝ) :
    Tendsto (fun x => jost κ x₀ k x - cexp (I * k * x) / transmission κ k) atBot (𝓝 0) := by
  have hk : (k : ℂ) + I * κ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e := fun x => jost_sub κ x₀ k x (-1) hk
  have hT : ∀ x : ℝ, cexp (I * k * x) / transmission κ k =
      cexp (I * k * x) * ((k + I * κ * ((-1 : ℝ) : ℂ)) / (k + I * κ)) := by
    intro x; unfold transmission; push_cast; rw [div_div_eq_mul_div]; ring
  simp only [hT, e]
  refine tendsto_cexp_mul_zero k ?_
  have := ((continuous_ofReal.tendsto (-1)).comp (tendsto_tanhE_atBot hκ x₀)).sub_const
    ((-1 : ℝ) : ℂ)
  simpa using (this.const_mul (I * κ)).div_const (↑k + I * ↑κ)

/-- The bound state `ψ(x) = e^{-κx}/(1 + E(x)) = f(x, iκ)` (a multiple of `sech(κ(x - x₀))`). -/
def boundState (κ x₀ x : ℝ) : ℝ := exp (-(κ * x)) / (1 + expE κ x₀ x)

open Complex in
theorem jost_boundState {κ : ℝ} (hκ : 0 < κ) (x₀ x : ℝ) :
    jost κ x₀ (I * κ) x = boundState κ x₀ x := by
  have hE := expE_pos κ x₀ x
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h1 : (1 + expE κ x₀ x : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 1 + expE κ x₀ x ≠ 0)
  unfold jost boundState tanhE
  rw [show I * (I * κ) * (x : ℂ) = ((-(κ * x) : ℝ) : ℂ) by push_cast; ring_nf; rw [I_sq]; ring,
    ← ofReal_exp]
  push_cast
  field_simp
  ring

theorem boundState_pos (κ x₀ x : ℝ) : 0 < boundState κ x₀ x := by
  have := expE_pos κ x₀ x; unfold boundState; positivity

/-- Two-sided exponential decay of the bound state. -/
theorem boundState_le (κ x₀ x : ℝ) :
    boundState κ x₀ x ≤ exp (-(κ * x)) ∧ boundState κ x₀ x ≤ exp (κ * x - 2 * κ * x₀) := by
  have hE := expE_pos κ x₀ x
  constructor
  · unfold boundState
    exact div_le_self (exp_pos _).le (by linarith)
  · unfold boundState
    calc exp (-(κ * x)) / (1 + expE κ x₀ x) ≤ exp (-(κ * x)) / expE κ x₀ x :=
          div_le_div_of_nonneg_left (exp_pos _).le hE (by linarith)
      _ = exp (κ * x - 2 * κ * x₀) := by
          unfold expE; rw [← exp_sub]; congr 1; ring

theorem continuous_boundState (κ x₀ : ℝ) : Continuous (boundState κ x₀) := by
  unfold boundState expE
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity

theorem integrable_boundState_sq {κ : ℝ} (hκ : 0 < κ) (x₀ : ℝ) :
    Integrable fun x => boundState κ x₀ x ^ 2 := by
  have hc : Continuous fun x => boundState κ x₀ x ^ 2 := (continuous_boundState κ x₀).pow 2
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have hg := (integrableOn_exp_mul_Iic (show 0 < 2 * κ by positivity) 0).const_mul
      (exp (-(4 * κ * x₀)))
    refine Integrable.mono' hg hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h := (boundState_le κ x₀ x).2
    have h0 := boundState_pos κ x₀ x
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc boundState κ x₀ x ^ 2 ≤ exp (κ * x - 2 * κ * x₀) ^ 2 := by gcongr
      _ = exp (-(4 * κ * x₀)) * exp (2 * κ * x) := by rw [← exp_nat_mul, ← exp_add]; ring_nf
  · have hg := integrableOn_exp_mul_Ioi (show -(2 * κ) < 0 by linarith) 0
    refine Integrable.mono' hg hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h := (boundState_le κ x₀ x).1
    have h0 := boundState_pos κ x₀ x
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc boundState κ x₀ x ^ 2 ≤ exp (-(κ * x)) ^ 2 := by gcongr
      _ = exp (-(2 * κ) * x) := by rw [← exp_nat_mul]; ring_nf

/-- `∫ ψ² = e^{-2κx₀}/(2κ)`. -/
theorem integral_boundState_sq {κ : ℝ} (hκ : 0 < κ) (x₀ : ℝ) :
    ∫ x, boundState κ x₀ x ^ 2 = exp (-(2 * κ * x₀)) / (2 * κ) := by
  set C := exp (-(2 * κ * x₀)) / (2 * κ)
  have hderiv : ∀ x, HasDerivAt (fun x => C / (1 + expE κ x₀ x)) (boundState κ x₀ x ^ 2) x := by
    intro x
    have hE := expE_pos κ x₀ x
    have h := (hasDerivAt_const x C).div ((hasDerivAt_expE κ x₀ x).const_add 1)
      (ne_of_gt (by positivity))
    convert h using 1
    have hsq : exp (-(κ * x)) ^ 2 = exp (-(2 * κ * x₀)) * expE κ x₀ x := by
      unfold expE; rw [← exp_nat_mul, ← exp_add]; ring_nf
    unfold boundState
    rw [div_pow, hsq]
    simp only [C]
    field_simp
    ring
  have htop : Tendsto (fun x => C / (1 + expE κ x₀ x)) atTop (𝓝 C) := by
    have := (tendsto_const_nhds (x := C)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_expE_atTop hκ x₀)) (by norm_num)
    convert this using 2
    simp
  have hbot : Tendsto (fun x => C / (1 + expE κ x₀ x)) atBot (𝓝 0) := by
    have h := tendsto_inv_expE_atBot hκ x₀
    have := (h.const_mul C).div (h.const_add 1) (by norm_num)
    rw [show (0 : ℝ) = C * 0 / (1 + 0) by simp]
    refine this.congr fun x => ?_
    change C * (expE κ x₀ x)⁻¹ / (1 + (expE κ x₀ x)⁻¹) = C / (1 + expE κ x₀ x)
    have := expE_pos κ x₀ x
    field_simp
    ring
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_boundState_sq hκ x₀) hbot htop]
  simp [C]

/-- **Norming constant**: at the soliton centre, `∫ f(x, iκ)² dx = 1/m`. -/
theorem integral_boundState_sq_center {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) :
    ∫ x, boundState κ (solitonCenter κ m) x ^ 2 = 1 / m := by
  rw [integral_boundState_sq hκ]
  unfold solitonCenter
  rw [show -(2 * κ * (log (m / (2 * κ)) / (2 * κ))) = -log (m / (2 * κ)) by field_simp,
    exp_neg, exp_log (by positivity)]
  field_simp

section FiniteRank

open Matrix

variable {n : ℕ}

/-- Reflectionless Marchenko kernel of `n` bound states: `F(s) = ∑ⱼ mⱼ e^{-κⱼ s}`. -/
def marchenkoF (κ m : Fin n → ℝ) (s : ℝ) : ℝ := ∑ j, m j * exp (-(κ j * s))

/-- Kay–Moses matrix `B_{lj}(x) = mⱼ e^{-(κ_l+κⱼ)x}/(κ_l+κⱼ)`. -/
def kayMosesMatrix (κ m : Fin n → ℝ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l j => m j * exp (-((κ l + κ j) * x)) / (κ l + κ j)

/-- Right-hand side `e_l(x) = e^{-κ_l x}`. -/
def kayMosesRhs (κ : Fin n → ℝ) (x : ℝ) : Fin n → ℝ := fun l => exp (-(κ l * x))

/-- Degenerate (finite-rank) kernel `K(x,y) = -∑ⱼ mⱼ e^{-κⱼ y} φⱼ(x)`. -/
def degenerateKernel (κ m : Fin n → ℝ) (φ : ℝ → Fin n → ℝ) (x y : ℝ) : ℝ :=
  -∑ j, m j * exp (-(κ j * y)) * φ x j

theorem integral_Ioi_sum_exp {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) (c : Fin n → Fin n → ℝ)
    (x : ℝ) :
    ∫ z in Ioi x, ∑ l, ∑ j, c l j * exp (-((κ l + κ j) * z)) =
      ∑ l, ∑ j, c l j * (exp (-((κ l + κ j) * x)) / (κ l + κ j)) := by
  have hint : ∀ l j, IntegrableOn (fun z => c l j * exp (-((κ l + κ j) * z))) (Ioi x) := by
    intro l j
    have := (integrableOn_exp_mul_Ioi (show -(κ l + κ j) < 0 by linarith [hκ l, hκ j]) x)
    have h2 : IntegrableOn (fun z => c l j * exp (-(κ l + κ j) * z)) (Ioi x) := this.const_mul _
    exact h2.congr_fun (fun z _ => by ring_nf) measurableSet_Ioi
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => hint l j]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun j _ => hint l j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  have hpos : 0 < κ l + κ j := by linarith [hκ l, hκ j]
  have := integral_exp_mul_Ioi (show -(κ l + κ j) < 0 by linarith) x
  simp only [neg_mul] at this ⊢
  rw [this]
  field_simp

/-- **Finite-rank Marchenko ⇐ Kay–Moses system**: if `(1 + B(x)) φ(x) = e(x)` then the
degenerate kernel solves the Marchenko equation at `x`, for every `y`. -/
theorem marchenkoResidual_degenerate {κ m : Fin n → ℝ} (hκ : ∀ j, 0 < κ j)
    (φ : ℝ → Fin n → ℝ) (x : ℝ)
    (hφ : (1 + kayMosesMatrix κ m x) *ᵥ φ x = kayMosesRhs κ x) (y : ℝ) :
    marchenkoResidual (marchenkoF κ m) (degenerateKernel κ m φ) x y = 0 := by
  have hpt : ∀ z, degenerateKernel κ m φ x z * marchenkoF κ m (z + y) =
      ∑ l, ∑ j, (-(m l * exp (-(κ l * y)) * m j * φ x j)) * exp (-((κ l + κ j) * z)) := by
    intro z
    simp only [degenerateKernel, marchenkoF, neg_mul, Finset.sum_mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show -((κ l + κ j) * z) = -(κ j * z) + -(κ l * z) by ring,
      show -(κ l * (z + y)) = -(κ l * z) + -(κ l * y) by ring, exp_add, exp_add]
    ring
  have hl : ∀ l, φ x l + ∑ j, m j * exp (-((κ l + κ j) * x)) / (κ l + κ j) * φ x j =
      exp (-(κ l * x)) := by
    intro l
    have := congrFun hφ l
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at this
    simpa [kayMosesMatrix, kayMosesRhs, Matrix.mulVec, dotProduct] using this
  unfold marchenkoResidual
  simp_rw [hpt]
  rw [integral_Ioi_sum_exp hκ]
  simp only [degenerateKernel, marchenkoF]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [show -(κ l * (x + y)) = -(κ l * x) + -(κ l * y) by ring, exp_add, ← hl l]
  have hs : ∑ j, -(m l * exp (-(κ l * y)) * m j * φ x j) * (exp (-((κ l + κ j) * x)) /
      (κ l + κ j)) = -(m l * exp (-(κ l * y))) *
        ∑ j, m j * exp (-((κ l + κ j) * x)) / (κ l + κ j) * φ x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hs]
  ring

theorem kayMoses_row {κ m : Fin n → ℝ} (x : ℝ) (w : Fin n → ℝ) (l : Fin n) :
    ((1 + kayMosesMatrix κ m x) *ᵥ w) l =
      w l + ∑ j, m j * exp (-((κ l + κ j) * x)) / (κ l + κ j) * w j := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  simp [kayMosesMatrix, Matrix.mulVec, dotProduct]

/-- **Solvability**: `1 + B(x)` is invertible for all `x` (positive norming constants), because
`B = (Gram matrix of e^{-κ_l z} on (x,∞)) · diag(m)`. -/
theorem kayMoses_det_ne_zero {κ m : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j)
    (x : ℝ) : (1 + kayMosesMatrix κ m x).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq : ∀ l, w l + ∑ j, m j * exp (-((κ l + κ j) * x)) / (κ l + κ j) * w j = 0 := by
    intro l; rw [← kayMoses_row, hw]; rfl
  have hint : ∑ l, ∑ j, (m l * w l * (m j * w j)) * (exp (-((κ l + κ j) * x)) / (κ l + κ j)) =
      ∫ z in Ioi x, (∑ l, m l * w l * exp (-(κ l * z))) ^ 2 := by
    rw [← integral_Ioi_sum_exp hκ]
    congr 1; funext z
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show -((κ l + κ j) * z) = -(κ l * z) + -(κ j * z) by ring, exp_add]
    ring
  have hnn : 0 ≤ ∫ z in Ioi x, (∑ l, m l * w l * exp (-(κ l * z))) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun z _ => sq_nonneg _
  have hsplit : ∑ l, m l * w l ^ 2 +
      ∑ l, ∑ j, (m l * w l * (m j * w j)) * (exp (-((κ l + κ j) * x)) / (κ l + κ j)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := hq l
    have : ∑ j, m l * w l * (m j * w j) * (exp (-((κ l + κ j) * x)) / (κ l + κ j)) =
        m l * w l * ∑ j, m j * exp (-((κ l + κ j) * x)) / (κ l + κ j) * w j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this]
    linear_combination (m l * w l) * h
  have hle : ∑ l, m l * w l ^ 2 ≤ 0 := by linarith
  have hnn' : ∀ l ∈ Finset.univ, 0 ≤ m l * w l ^ 2 := fun l _ =>
    mul_nonneg (hm l).le (sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn').mp
    (le_antisymm hle (Finset.sum_nonneg hnn'))
  apply hw0
  funext l
  have := hz l (Finset.mem_univ _)
  simpa [(hm l).ne'] using this

/-- The Kay–Moses solution `φ(x) = (1 + B(x))⁻¹ e(x)`. -/
def kayMosesSol (κ m : Fin n → ℝ) (x : ℝ) : Fin n → ℝ :=
  (1 + kayMosesMatrix κ m x)⁻¹ *ᵥ kayMosesRhs κ x

theorem kayMosesSol_spec {κ m : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j) (x : ℝ) :
    (1 + kayMosesMatrix κ m x) *ᵥ kayMosesSol κ m x = kayMosesRhs κ x := by
  rw [kayMosesSol, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (kayMoses_det_ne_zero hκ hm x)),
    Matrix.one_mulVec]

theorem kayMosesSol_unique {κ m : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j) (x : ℝ)
    {ψ : Fin n → ℝ} (hψ : (1 + kayMosesMatrix κ m x) *ᵥ ψ = kayMosesRhs κ x) :
    ψ = kayMosesSol κ m x := by
  rw [kayMosesSol, ← hψ, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (kayMoses_det_ne_zero hκ hm x)),
    Matrix.one_mulVec]

/-- **Kay–Moses**: for any `n` bound states with positive norming constants the reflectionless
Marchenko equation has the explicit finite-rank solution, for every `x` and `y`. -/
theorem marchenkoResidual_kayMoses {κ m : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j)
    (x y : ℝ) :
    marchenkoResidual (marchenkoF κ m) (degenerateKernel κ m (kayMosesSol κ m)) x y = 0 :=
  marchenkoResidual_degenerate hκ _ x (kayMosesSol_spec hκ hm x) y

/-- Reflectionless `n`-soliton potential `q(x) = -2 d/dx K(x,x)` from the Kay–Moses kernel. -/
def kayMosesPotential (κ m : Fin n → ℝ) (x : ℝ) : ℝ :=
  -2 * deriv (fun x => degenerateKernel κ m (kayMosesSol κ m) x x) x

end FiniteRank

theorem marchenkoF_one (κ m : ℝ) : marchenkoF (fun _ : Fin 1 => κ) (fun _ => m) = solitonF κ m := by
  funext s; simp [marchenkoF, solitonF]

/-- The `n = 1` Kay–Moses kernel is the closed-form soliton kernel. -/
theorem degenerateKernel_one {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) :
    degenerateKernel (fun _ : Fin 1 => κ) (fun _ => m) (kayMosesSol (fun _ => κ) (fun _ => m)) =
      solitonKernel κ m := by
  have hsol : ∀ x, kayMosesSol (fun _ : Fin 1 => κ) (fun _ => m) x =
      fun _ => exp (-(κ * x)) / solitonDen κ m x := by
    intro x
    refine (kayMosesSol_unique (fun _ => hκ) (fun _ => hm) x ?_).symm
    funext l
    rw [kayMoses_row]
    have hD := (solitonDen_pos hκ hm x).ne'
    simp only [Fin.sum_univ_one, kayMosesRhs]
    unfold solitonDen at hD ⊢
    simp only [show -(2 * κ * x) = -(κ * x) + -(κ * x) by ring,
      show -((κ + κ) * x) = -(κ * x) + -(κ * x) by ring, exp_add] at hD ⊢
    field_simp
    ring
  funext x y
  simp only [degenerateKernel]
  rw [hsol x]
  simp only [Fin.sum_univ_one, solitonKernel]
  rw [show -(κ * (x + y)) = -(κ * y) + -(κ * x) by ring, exp_add]
  ring

theorem kayMosesPotential_one {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (x : ℝ) :
    kayMosesPotential (fun _ : Fin 1 => κ) (fun _ => m) x =
      solitonPotential κ (solitonCenter κ m) x := by
  rw [kayMosesPotential, degenerateKernel_one hκ hm, solitonPotential_eq_neg_two_deriv hκ hm]

open Complex in
/-- Schrödinger in `deriv` form: `-f'' + q f = k² f` for the Jost solution. -/
theorem jost_schrodinger_deriv (κ x₀ : ℝ) (k : ℂ) (x : ℝ) :
    -deriv (deriv (jost κ x₀ k)) x + (solitonPotential κ x₀ x : ℂ) * jost κ x₀ k x =
      k ^ 2 * jost κ x₀ k x := by
  have h1 : deriv (jost κ x₀ k) = jostD κ x₀ k := funext fun y => (hasDerivAt_jost κ x₀ k y).deriv
  rw [h1, (hasDerivAt_jostD κ x₀ k x).deriv]
  exact jost_schrodinger κ x₀ k x

open Complex in
/-- **Gelfand–Levitan–Marchenko on the line, reflectionless (Kay–Moses) case.**
(1) For every finite set of bound states `(κⱼ, mⱼ)` with `κⱼ, mⱼ > 0`, the Marchenko equation
with `F(s) = ∑ mⱼ e^{-κⱼ s}` has the explicit finite-rank solution at every `(x, y)`.
For one bound state `(κ, m)` and `x₀ = log(m/2κ)/(2κ)`:
(2) the closed-form kernel solves the Marchenko equation; (3) `q = -2 d/dx K(x,x)` is
`-2κ² sech²(κ(x - x₀))`; (4) the Jost solutions solve `-f'' + q f = k² f` for every `k ∈ ℂ` and
(5) are given by the transformation operator `e^{ikx} + ∫_x^∞ K(x,y) e^{iky} dy` for `Im k > -κ`;
(6) `|T(k)| = 1` and there is no reflection (`f ~ e^{ikx}` at `+∞`, `f ~ e^{ikx}/T` at `-∞`);
(7) `f(·, iκ)` is a positive bound state with `∫ f(x, iκ)² dx = 1/m`. -/
theorem gelfandLevitanMarchenko1DScattering :
    (∀ (n : ℕ) (κ m : Fin n → ℝ), (∀ j, 0 < κ j) → (∀ j, 0 < m j) → ∀ x y,
      marchenkoResidual (marchenkoF κ m) (degenerateKernel κ m (kayMosesSol κ m)) x y = 0) ∧
    ∀ κ m : ℝ, 0 < κ → 0 < m →
      (∀ x y, marchenkoResidual (solitonF κ m) (solitonKernel κ m) x y = 0) ∧
      (∀ x, -2 * deriv (fun x => solitonKernel κ m x x) x =
        -(2 * κ ^ 2) / Real.cosh (κ * (x - solitonCenter κ m)) ^ 2) ∧
      (∀ (k : ℂ) (x : ℝ), -deriv (deriv (jost κ (solitonCenter κ m) k)) x +
        (solitonPotential κ (solitonCenter κ m) x : ℂ) * jost κ (solitonCenter κ m) k x =
          k ^ 2 * jost κ (solitonCenter κ m) k x) ∧
      (∀ k : ℂ, -κ < k.im → ∀ x : ℝ, jost κ (solitonCenter κ m) k x =
        cexp (I * k * x) + ∫ y in Ioi x, (solitonKernel κ m x y : ℂ) * cexp (I * k * y)) ∧
      (∀ k : ℝ, ‖transmission κ k‖ = 1 ∧
        Tendsto (fun x => jost κ (solitonCenter κ m) k x - cexp (I * k * x)) atTop (𝓝 0) ∧
        Tendsto (fun x => jost κ (solitonCenter κ m) k x - cexp (I * k * x) / transmission κ k)
          atBot (𝓝 0)) ∧
      (∀ x : ℝ, jost κ (solitonCenter κ m) (I * κ) x = boundState κ (solitonCenter κ m) x ∧
        0 < boundState κ (solitonCenter κ m) x) ∧
      ∫ x, boundState κ (solitonCenter κ m) x ^ 2 = 1 / m := by
  refine ⟨fun n κ m hκ hm x y => marchenkoResidual_kayMoses hκ hm x y,
    fun κ m hκ hm => ⟨marchenkoResidual_soliton hκ hm, fun x => ?_,
      jost_schrodinger_deriv κ _, fun k hk x => jost_eq_transform hκ hm hk x,
      fun k => ⟨norm_transmission hκ k, jost_asymp_atTop hκ _ k, jost_asymp_atBot hκ _ k⟩,
      fun x => ⟨jost_boundState hκ _ x, boundState_pos κ _ x⟩,
      integral_boundState_sq_center hκ hm⟩⟩
  rw [← solitonPotential_eq_neg_two_deriv hκ hm, solitonPotential]

end MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering
