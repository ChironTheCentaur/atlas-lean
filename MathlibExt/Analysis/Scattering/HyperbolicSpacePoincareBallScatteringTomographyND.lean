/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Hyperbolic space `ℍⁿ` in the Poincaré ball: Laplace–Beltrami operator and horospherical waves

Track S, rung **S5** (`HyperbolicSpacePoincareBallScatteringTomographyND`). Model: the Poincaré ball
`𝔹ⁿ = {x ∈ ℝⁿ : |x| < 1}` with metric `g = c(x)² |dx|²`, `c(x) = 2/(1 - |x|²)`. All derivatives are
genuine derivatives: `pd i u x` is the derivative at `0` of `t ↦ u(x + t eᵢ)` (equal to the Fréchet
partial derivative when `u` is differentiable, `pd_eq_fderiv`).

## Main results

* `lapBeltrami_eq_hypLap`: the coordinate Laplace–Beltrami operator
  `|g|^{-1/2} ∂ᵢ(|g|^{1/2} gⁱʲ ∂ⱼ u)` of the ball metric equals
  `Δ_ℍ u = ((1-|x|²)/2)² Δu + (n-2) (1-|x|²)/2 · x·∇u` for every `C²` function `u`.
* `hypLap_comp_poissonKernel`: for the Poisson kernel `P(x,b) = (1-|x|²)/|x-b|²` (`|b| = 1`) and a
  twice differentiable profile `φ`, `Δ_ℍ (φ ∘ P) = P² φ''(P) + (2-n) P φ'(P)`.
* `hypLap_poissonKernel_cpow`: `Δ_ℍ P^s = s (s - (n-1)) P^s` for every complex `s`.
* `hypLap_horoWave` / `hypHelmholtz_horoWave`: the horospherical wave `P(·,b)^{(n-1)/2 + ik}` is an
  eigenfunction with eigenvalue `-((n-1)²/4 + k²)`, i.e. solves `Δ_ℍ u + ((n-1)²/4 + k²) u = 0`;
  `norm_horoWave`: `|P^{(n-1)/2+ik}| = P^{(n-1)/2} > 0`.
* `hypLap_coshDist`: radial witness, `Δ_ℍ cosh ρ = n cosh ρ` with `ρ = log((1+|x|)/(1-|x|))`.
* `hypEigenvalue_le`, `hypEigenvalue_eq_iff`, `freq_of_hypEigenvalue`: the spectral parameter lies
  below `-(n-1)²/4` and determines `|k|`.
* `hyperbolicSpacePoincareBallScatteringTomography`: capstone conjunction.

## Not attacked (honest scope)

* The Helgason–Fourier transform, its inversion formula and Plancherel theorem (not in Mathlib;
  multi-session). Consequently no Born-to-Helgason inversion is proved, not even conditionally.
* The resolvent `(Δ_ℍ + (n-1)²/4 + k²)⁻¹`, outgoing radiation conditions and the scattering
  matrix on `ℍⁿ`; the Born approximation of a potential scatterer on `ℍⁿ`.
* `L²` spectral theory of `Δ_ℍ` (the spectral bound here is the parameter identity
  `-((n-1)²/4 + k²) ≤ -(n-1)²/4`, not a theorem about the `L²` spectrum).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND

open Complex Filter Topology
open scoped RealInnerProductSpace

/-- Euclidean `ℝⁿ`; the Poincaré ball is its open unit ball. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The `i`-th standard basis vector `eᵢ`. -/
def ev (i : Fin n) : Rn n := EuclideanSpace.single i 1

/-- Partial derivative `∂ᵢu(x)`: the derivative at `0` of the restriction `t ↦ u(x + t eᵢ)`. -/
def pd (i : Fin n) (u : Rn n → ℂ) (x : Rn n) : ℂ := deriv (fun t : ℝ => u (x + t • ev i)) 0

/-- Euclidean Laplacian `Δu = ∑ᵢ ∂ᵢ∂ᵢu`. -/
def lap (u : Rn n → ℂ) (x : Rn n) : ℂ := ∑ i, pd i (pd i u) x

/-- Euler (radial) derivative `x·∇u = ∑ᵢ xᵢ ∂ᵢu`. -/
def eulerOp (u : Rn n → ℂ) (x : Rn n) : ℂ := ∑ i, (x i : ℂ) * pd i u x

/-- The hyperbolic Laplace–Beltrami operator of `g = (2/(1-|x|²))² |dx|²` in ball coordinates:
`Δ_ℍ u = ((1-|x|²)/2)² Δu + (n-2) (1-|x|²)/2 · x·∇u`. -/
def hypLap (n : ℕ) (u : Rn n → ℂ) (x : Rn n) : ℂ :=
  (((1 - ‖x‖ ^ 2) / 2) ^ 2 : ℝ) * lap u x + (((n : ℝ) - 2) * ((1 - ‖x‖ ^ 2) / 2) : ℝ) * eulerOp u x

/-- The Poisson kernel of the ball, `P(x, b) = (1 - |x|²)/|x - b|²`, `b ∈ Sⁿ⁻¹`. -/
def poissonKernel (x b : Rn n) : ℝ := (1 - ‖x‖ ^ 2) / ‖x - b‖ ^ 2

/-- The horospherical (Helgason plane) wave `P(x, b)^{(n-1)/2 + i k}`. -/
def horoWave (n : ℕ) (k : ℝ) (b x : Rn n) : ℂ :=
  (poissonKernel x b : ℂ) ^ ((((n : ℂ) - 1) / 2) + k * I)

/-- A real quadric `c₀ + ⟪v, y⟫ + c₂ |y|²`. -/
def quadric (c0 : ℝ) (v : Rn n) (c2 : ℝ) (y : Rn n) : ℝ := c0 + ⟪v, y⟫ + c2 * ‖y‖ ^ 2

theorem quadric_line (c0 : ℝ) (v : Rn n) (c2 : ℝ) (x : Rn n) (i : Fin n) (t : ℝ) :
    quadric c0 v c2 (x + t • ev i) =
      quadric c0 v c2 x + (v i + 2 * c2 * x i) * t + c2 * t ^ 2 := by
  unfold quadric ev
  rw [inner_add_right, norm_add_sq_real]
  simp [inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
  ring

/-- `∂ᵢ∂ᵢu(x)` is the second derivative at `0` of the coordinate-line restriction. -/
theorem pd_pd (i : Fin n) (u : Rn n → ℂ) (x : Rn n) :
    pd i (pd i u) x = deriv (deriv (fun t : ℝ => u (x + t • ev i))) 0 := by
  unfold pd
  congr 1
  funext t
  have h := deriv_comp_const_add (fun s : ℝ => u (x + s • ev i)) t 0
  simp only [add_zero] at h
  rw [← h]
  congr 1
  funext s
  rw [add_smul, add_assoc]

/-- One-variable chain rule to second order, for a complex profile of a real function. -/
theorem deriv2_comp {φ φ' : ℝ → ℂ} {φ2 : ℂ} {f f' : ℝ → ℝ} {f2 : ℝ}
    (hφ : ∀ᶠ y in 𝓝 (f 0), HasDerivAt φ (φ' y) y) (hφ' : HasDerivAt φ' φ2 (f 0))
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f2 0) :
    deriv (fun t => φ (f t)) 0 = φ' (f 0) * f' 0 ∧
      deriv (deriv (fun t => φ (f t))) 0 = φ2 * (f' 0 : ℂ) ^ 2 + φ' (f 0) * f2 := by
  have hcont : Tendsto f (𝓝 0) (𝓝 (f 0)) := hf.self_of_nhds.continuousAt.tendsto
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => φ (f t)) (φ' (f t) * f' t) t := by
    filter_upwards [hf, hcont.eventually hφ] with t h1 h2
    have := h2.scomp t h1
    convert this using 1 <;> first | rfl | (simp only [Complex.real_smul]; ring)
  have hD : deriv (fun t => φ (f t)) =ᶠ[𝓝 0] fun t => φ' (f t) * f' t := by
    filter_upwards [hev] with t ht using ht.deriv
  have h2 : HasDerivAt (fun t => φ' (f t) * f' t) (φ2 * (f' 0 : ℂ) ^ 2 + φ' (f 0) * f2) 0 := by
    have ha := hφ'.scomp 0 hf.self_of_nhds
    have hb := hf'.ofReal_comp
    have := ha.mul hb
    convert this using 1 <;>
      first | rfl | (simp only [Complex.real_smul, Function.comp_apply]; ring)
  exact ⟨hev.self_of_nhds.deriv, (h2.congr_of_eventuallyEq hD).deriv⟩

theorem hasDerivAt_quadPoly (a b c t : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) (b + 2 * c * t) t := by
  have := (((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)
  exact this.congr_deriv (by norm_num; ring)

/-- Derivative of the quotient of two quadratic polynomials. -/
def quotDeriv (A B C D E F t : ℝ) : ℝ :=
  ((B + 2 * C * t) * (D + E * t + F * t ^ 2) - (A + B * t + C * t ^ 2) * (E + 2 * F * t)) /
    (D + E * t + F * t ^ 2) ^ 2

theorem quotLine (A B C D E F : ℝ) (hD : D ≠ 0) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => (A + B * t + C * t ^ 2) / (D + E * t + F * t ^ 2))
      (quotDeriv A B C D E F t) t) ∧
    HasDerivAt (quotDeriv A B C D E F)
      ((2 * C * D - 2 * A * F) / D ^ 2 - 2 * E * (B * D - A * E) / D ^ 3) 0 := by
  have hc : Continuous fun t : ℝ => D + E * t + F * t ^ 2 := by fun_prop
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), D + E * t + F * t ^ 2 ≠ 0 :=
    hc.continuousAt.eventually_ne (by simpa using hD)
  refine ⟨?_, ?_⟩
  · filter_upwards [hne] with t ht
    exact (hasDerivAt_quadPoly A B C t).div (hasDerivAt_quadPoly D E F t) ht
  · have hN := ((hasDerivAt_quadPoly B (2 * C) 0 0).mul (hasDerivAt_quadPoly D E F 0)).sub
      ((hasDerivAt_quadPoly A B C 0).mul (hasDerivAt_quadPoly E (2 * F) 0 0))
    have hQ := (hasDerivAt_quadPoly D E F 0).pow 2
    have h0 : (D + E * 0 + F * 0 ^ 2) ^ 2 ≠ 0 := by simpa using hD
    have := hN.div hQ h0
    unfold quotDeriv
    convert this using 1
    · funext t; simp
    · simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      norm_num
      field_simp
      ring

theorem quotDeriv_zero (A B C D E F : ℝ) :
    quotDeriv A B C D E F 0 = (B * D - A * E) / D ^ 2 := by
  unfold quotDeriv; simp

/-- First and second partial derivatives of `y ↦ φ(N(y)/Q(y))` for quadrics `N`, `Q`. -/
theorem pd_quot {φ φ' : ℝ → ℂ} {φ2 : ℂ} (a0 : ℝ) (av : Rn n) (a2 q0 : ℝ) (qv : Rn n) (q2 : ℝ)
    (x : Rn n) (hQ : quadric q0 qv q2 x ≠ 0)
    (hφ : ∀ᶠ y in 𝓝 (quadric a0 av a2 x / quadric q0 qv q2 x), HasDerivAt φ (φ' y) y)
    (hφ' : HasDerivAt φ' φ2 (quadric a0 av a2 x / quadric q0 qv q2 x)) (i : Fin n) :
    pd i (fun y => φ (quadric a0 av a2 y / quadric q0 qv q2 y)) x =
        φ' (quadric a0 av a2 x / quadric q0 qv q2 x) *
          (((av i + 2 * a2 * x i) * quadric q0 qv q2 x -
            quadric a0 av a2 x * (qv i + 2 * q2 * x i)) / quadric q0 qv q2 x ^ 2 : ℝ) ∧
      pd i (pd i (fun y => φ (quadric a0 av a2 y / quadric q0 qv q2 y))) x =
        φ2 * ((((av i + 2 * a2 * x i) * quadric q0 qv q2 x -
            quadric a0 av a2 x * (qv i + 2 * q2 * x i)) / quadric q0 qv q2 x ^ 2 : ℝ) : ℂ) ^ 2 +
        φ' (quadric a0 av a2 x / quadric q0 qv q2 x) *
          (((2 * a2 * quadric q0 qv q2 x - 2 * quadric a0 av a2 x * q2) / quadric q0 qv q2 x ^ 2 -
            2 * (qv i + 2 * q2 * x i) * ((av i + 2 * a2 * x i) * quadric q0 qv q2 x -
              quadric a0 av a2 x * (qv i + 2 * q2 * x i)) / quadric q0 qv q2 x ^ 3 : ℝ) : ℂ) := by
  set A := quadric a0 av a2 x
  set D := quadric q0 qv q2 x
  set B := av i + 2 * a2 * x i
  set E := qv i + 2 * q2 * x i
  have hline : (fun t : ℝ => φ (quadric a0 av a2 (x + t • ev i) / quadric q0 qv q2 (x + t • ev i)))
      = fun t => φ ((A + B * t + a2 * t ^ 2) / (D + E * t + q2 * t ^ 2)) := by
    funext t
    rw [quadric_line, quadric_line]
  have h0 : (A + B * 0 + a2 * 0 ^ 2) / (D + E * 0 + q2 * 0 ^ 2) = A / D := by
    simp
  obtain ⟨hq1, hq2⟩ := quotLine A B a2 D E q2 hQ
  obtain ⟨r1, r2⟩ := deriv2_comp (φ := φ) (φ' := φ') (φ2 := φ2) (by rw [h0]; exact hφ)
    (by rw [h0]; exact hφ') hq1 hq2
  rw [pd_pd]
  unfold pd
  rw [hline, r1, r2, h0, quotDeriv_zero]
  exact ⟨rfl, rfl⟩

theorem sum_cast_two (c1 c2 : ℂ) (f g : Fin n → ℝ) :
    ∑ i, (c1 * ((f i : ℝ) : ℂ) ^ 2 + c2 * ((g i : ℝ) : ℂ)) =
      c1 * ((∑ i, f i ^ 2 : ℝ) : ℂ) + c2 * ((∑ i, g i : ℝ) : ℂ) := by
  push_cast
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem sum_cast_one (c : ℂ) (f g : Fin n → ℝ) :
    ∑ i, (((f i : ℝ) : ℂ) * (c * ((g i : ℝ) : ℂ))) = c * ((∑ i, f i * g i : ℝ) : ℂ) := by
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_quadratic (x b : Rn n) (γ p q r : ℝ) :
    ∑ i, (γ + p * x i ^ 2 + q * (x i * b i) + r * b i ^ 2) =
      n * γ + p * ‖x‖ ^ 2 + q * ⟪x, b⟫ + r * ‖b‖ ^ 2 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, Real.norm_eq_abs, sq_abs]
  simp [mul_comm]

/-- For `|b| = 1` the Poisson kernel is a quotient of two quadrics. -/
theorem poissonKernel_eq_quadric (b : Rn n) (hb : ‖b‖ = 1) (y : Rn n) :
    poissonKernel y b = quadric 1 0 (-1) y / quadric 1 ((-2 : ℝ) • b) 1 y := by
  unfold poissonKernel quadric
  rw [norm_sub_sq_real, hb, inner_smul_left, real_inner_comm]
  simp
  ring_nf

/-- Points of the open ball are not on the boundary sphere. -/
theorem norm_sub_sq_pos (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) : 0 < ‖x - b‖ ^ 2 := by
  have : x - b ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, hb] at hx
    exact lt_irrefl _ hx
  positivity

theorem poissonKernel_pos (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) : 0 < poissonKernel x b := by
  unfold poissonKernel
  have h1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  exact div_pos (by linarith) (norm_sub_sq_pos x b hx hb)

/-- **Δ_ℍ of a profile of the Poisson kernel.** For `|x| < 1`, `|b| = 1` and a twice
differentiable profile `φ`, `Δ_ℍ (φ ∘ P(·, b)) = P² φ''(P) + (2 - n) P φ'(P)`. -/
theorem hypLap_comp_poissonKernel {φ φ' : ℝ → ℂ} {φ2 : ℂ} (x b : Rn n) (hx : ‖x‖ < 1)
    (hb : ‖b‖ = 1) (hφ : ∀ᶠ y in 𝓝 (poissonKernel x b), HasDerivAt φ (φ' y) y)
    (hφ' : HasDerivAt φ' φ2 (poissonKernel x b)) :
    hypLap n (fun y => φ (poissonKernel y b)) x =
      (poissonKernel x b : ℂ) ^ 2 * φ2 +
        (2 - n) * poissonKernel x b * φ' (poissonKernel x b) := by
  have hfun : (fun y => φ (poissonKernel y b)) =
      fun y => φ (quadric 1 0 (-1) y / quadric 1 ((-2 : ℝ) • b) 1 y) := by
    funext y; rw [poissonKernel_eq_quadric b hb]
  have hA : quadric 1 0 (-1) x = 1 - ‖x‖ ^ 2 := by unfold quadric; simp; ring
  have hD : quadric 1 ((-2 : ℝ) • b) 1 x = ‖x - b‖ ^ 2 := by
    rw [norm_sub_sq_real, hb]; unfold quadric; rw [inner_smul_left, real_inner_comm]; simp; ring
  have hP : poissonKernel x b = quadric 1 0 (-1) x / quadric 1 ((-2 : ℝ) • b) 1 x :=
    poissonKernel_eq_quadric b hb x
  have hDpos : 0 < quadric 1 ((-2 : ℝ) • b) 1 x := hD ▸ norm_sub_sq_pos x b hx hb
  rw [hP] at hφ hφ' ⊢
  have key := fun i => pd_quot (φ := φ) (φ' := φ') (φ2 := φ2) 1 0 (-1) 1 ((-2 : ℝ) • b) 1 x
    hDpos.ne' hφ hφ' i
  set A := quadric 1 0 (-1) x with hAdef
  set D := quadric 1 ((-2 : ℝ) • b) 1 x with hDdef
  rw [hfun]
  unfold hypLap lap eulerOp
  simp only [fun i => (key i).1, fun i => (key i).2]
  simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
  -- the three real sums
  set α := (-2 * D - 2 * A) / D ^ 2
  set β := 2 * A / D ^ 2
  have ha : ∀ i, ((0 + 2 * -1 * x i) * D - A * (-2 * b i + 2 * 1 * x i)) / D ^ 2 =
      α * x i + β * b i := fun i => by simp only [α, β]; ring
  have hip : ⟪x, b⟫ = (‖x‖ ^ 2 + 1 - D) / 2 := by
    rw [hD, norm_sub_sq_real, hb]; ring
  have S1 : ∑ i, (α * x i + β * b i) ^ 2 = 4 / D ^ 2 := by
    rw [show ∑ i, (α * x i + β * b i) ^ 2 =
        ∑ i, (0 + α ^ 2 * x i ^ 2 + 2 * α * β * (x i * b i) + β ^ 2 * b i ^ 2) from
      Finset.sum_congr rfl fun i _ => by ring, sum_quadratic, hip, hb]
    simp only [α, β, hA]
    field_simp
    ring
  set γ := (-2 * D - 2 * A) / D ^ 2
  set p := (8 * D + 8 * A) / D ^ 3
  set q := (-8 * D - 16 * A) / D ^ 3
  set r := 8 * A / D ^ 3
  have hc : ∀ i, (2 * -1 * D - 2 * A * 1) / D ^ 2 -
      2 * (-2 * b i + 2 * 1 * x i) * ((0 + 2 * -1 * x i) * D - A * (-2 * b i + 2 * 1 * x i)) / D ^ 3
      = γ + p * x i ^ 2 + q * (x i * b i) + r * b i ^ 2 := fun i => by
    simp only [γ, p, q, r]; ring
  have S2 : ∑ i, (γ + p * x i ^ 2 + q * (x i * b i) + r * b i ^ 2) =
      n * γ + p * ‖x‖ ^ 2 + q * ((‖x‖ ^ 2 + 1 - D) / 2) + r := by
    rw [sum_quadratic, hip, hb]; ring
  have S3 : ∑ i, x i * (α * x i + β * b i) = α * ‖x‖ ^ 2 + β * ((‖x‖ ^ 2 + 1 - D) / 2) := by
    rw [show ∑ i, x i * (α * x i + β * b i) =
        ∑ i, (0 + α * x i ^ 2 + β * (x i * b i) + 0 * b i ^ 2) from
      Finset.sum_congr rfl fun i _ => by ring, sum_quadratic, hip]
    ring
  simp only [ha, hc, sum_cast_two, sum_cast_one]
  rw [S1, S2, S3]
  have R1 : ((1 - ‖x‖ ^ 2) / 2) ^ 2 * (4 / D ^ 2) = (A / D) ^ 2 := by
    rw [hA]; field_simp; ring
  have R2 : ((1 - ‖x‖ ^ 2) / 2) ^ 2 * (n * γ + p * ‖x‖ ^ 2 + q * ((‖x‖ ^ 2 + 1 - D) / 2) + r) +
      ((n : ℝ) - 2) * ((1 - ‖x‖ ^ 2) / 2) * (α * ‖x‖ ^ 2 + β * ((‖x‖ ^ 2 + 1 - D) / 2)) =
      (2 - n) * (A / D) := by
    simp only [γ, p, q, r, α, β, hA]
    field_simp
    ring
  have R1c := congrArg (fun t : ℝ => (t : ℂ)) R1
  have R2c := congrArg (fun t : ℝ => (t : ℂ)) R2
  push_cast at R1c R2c ⊢
  linear_combination φ2 * R1c + φ' (A / D) * R2c

theorem hasDerivAt_ofReal_cpow (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1)) y :=
  (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hy)).hasDerivAt.comp_ofReal

/-- **Poisson-kernel powers are Δ_ℍ-eigenfunctions:** `Δ_ℍ P(·, b)^s = s (s - (n - 1)) P(·, b)^s`
for every complex `s`, `|x| < 1`, `|b| = 1`. -/
theorem hypLap_poissonKernel_cpow (s : ℂ) (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) :
    hypLap n (fun y => (poissonKernel y b : ℂ) ^ s) x =
      s * (s - (n - 1)) * (poissonKernel x b : ℂ) ^ s := by
  set P := poissonKernel x b
  have hP : 0 < P := poissonKernel_pos x b hx hb
  have hφ : ∀ᶠ y in 𝓝 P, HasDerivAt (fun t : ℝ => (t : ℂ) ^ s)
      ((fun t : ℝ => s * (t : ℂ) ^ (s - 1)) y) y := by
    filter_upwards [Ioi_mem_nhds hP] with y hy using hasDerivAt_ofReal_cpow s hy
  have hφ' : HasDerivAt (fun t : ℝ => s * (t : ℂ) ^ (s - 1))
      (s * ((s - 1) * (P : ℂ) ^ (s - 2))) P := by
    have := (hasDerivAt_ofReal_cpow (s - 1) hP).const_mul s
    convert this using 3
    ring_nf
  rw [hypLap_comp_poissonKernel x b hx hb hφ hφ']
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [Complex.cpow_sub _ _ hP0, Complex.cpow_sub _ _ hP0, Complex.cpow_one]
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  field_simp
  ring

/-- Spectral parameter: `λ(k) = -((n-1)²/4 + k²)`. -/
def hypEigenvalue (n : ℕ) (k : ℝ) : ℝ := -((((n : ℝ) - 1) ^ 2) / 4 + k ^ 2)

/-- **Horospherical waves are eigenfunctions of Δ_ℍ:**
`Δ_ℍ P(·, b)^{(n-1)/2 + i k} = -((n-1)²/4 + k²) P(·, b)^{(n-1)/2 + i k}`. -/
theorem hypLap_horoWave (k : ℝ) (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) :
    hypLap n (horoWave n k b) x = (hypEigenvalue n k : ℂ) * horoWave n k b x := by
  have := hypLap_poissonKernel_cpow ((((n : ℂ) - 1) / 2) + k * I) x b hx hb
  unfold horoWave hypEigenvalue
  rw [this]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Horospherical waves solve the hyperbolic Helmholtz equation
`Δ_ℍ u + ((n-1)²/4 + k²) u = 0`. -/
theorem hypHelmholtz_horoWave (k : ℝ) (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) :
    hypLap n (horoWave n k b) x + (((((n : ℝ) - 1) ^ 2) / 4 + k ^ 2 : ℝ) : ℂ) * horoWave n k b x
      = 0 := by
  rw [hypLap_horoWave k x b hx hb]
  unfold hypEigenvalue
  push_cast
  ring

/-- The Poisson kernel itself: `Δ_ℍ P = (2 - n) P`. -/
theorem hypLap_poissonKernel (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) :
    hypLap n (fun y => (poissonKernel y b : ℂ)) x = (2 - n) * (poissonKernel x b : ℂ) := by
  have := hypLap_poissonKernel_cpow 1 x b hx hb
  simp only [Complex.cpow_one] at this
  rw [this]
  ring

/-- `P(·, b)^{n-1}` is Δ_ℍ-harmonic (the `s = n - 1` endpoint). -/
theorem hypLap_poissonKernel_harmonic (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) :
    hypLap n (fun y => (poissonKernel y b : ℂ) ^ ((n : ℂ) - 1)) x = 0 := by
  rw [hypLap_poissonKernel_cpow _ x b hx hb]
  ring

/-- `|P(x, b)^{(n-1)/2 + i k}| = P(x, b)^{(n-1)/2}`: horospherical waves never vanish. -/
theorem norm_horoWave (k : ℝ) (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) :
    ‖horoWave n k b x‖ = poissonKernel x b ^ (((n : ℝ) - 1) / 2) := by
  unfold horoWave
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (poissonKernel_pos x b hx hb)]
  congr 1
  simp

theorem horoWave_ne_zero (k : ℝ) (x b : Rn n) (hx : ‖x‖ < 1) (hb : ‖b‖ = 1) :
    horoWave n k b x ≠ 0 := by
  intro h
  have := norm_horoWave k x b hx hb
  rw [h, norm_zero] at this
  exact (Real.rpow_pos_of_pos (poissonKernel_pos x b hx hb) _).ne' this.symm

/-- `cosh` of the hyperbolic distance from the origin, `(1 + |x|²)/(1 - |x|²)` (radial witness). -/
def coshDist (x : Rn n) : ℝ := (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2)

/-- Hyperbolic distance from the origin in the ball, `ρ(x) = log((1 + |x|)/(1 - |x|))`. -/
def hypDistOrigin (x : Rn n) : ℝ := Real.log ((1 + ‖x‖) / (1 - ‖x‖))

theorem coshDist_eq_cosh (x : Rn n) (hx : ‖x‖ < 1) :
    coshDist x = Real.cosh (hypDistOrigin x) := by
  unfold coshDist hypDistOrigin
  have h1 : 0 < 1 - ‖x‖ := by linarith
  have h2 : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos h2 h1)]
  generalize ‖x‖ = r at h1 h2 ⊢
  have h3 : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **Radial witness:** `Δ_ℍ cosh ρ = n cosh ρ` on the ball. -/
theorem hypLap_coshDist (x : Rn n) (hx : ‖x‖ < 1) :
    hypLap n (fun y => (coshDist y : ℂ)) x = n * (coshDist x : ℂ) := by
  have hr : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hfun : (fun y : Rn n => (coshDist y : ℂ)) =
      fun y : Rn n => (fun t : ℝ => (t : ℂ)) (quadric 1 0 1 y / quadric 1 0 (-1) y) := by
    funext y; unfold coshDist quadric; simp; ring_nf
  have hA : quadric 1 0 1 x = 1 + ‖x‖ ^ 2 := by unfold quadric; simp
  have hD : quadric 1 0 (-1) x = 1 - ‖x‖ ^ 2 := by unfold quadric; simp; ring
  have hDpos : 0 < quadric 1 0 (-1) x := by rw [hD]; linarith
  have hφ : ∀ᶠ y in 𝓝 (quadric 1 0 1 x / quadric 1 0 (-1) x),
      HasDerivAt (fun t : ℝ => (t : ℂ)) ((fun _ : ℝ => (1 : ℂ)) y) y :=
    Eventually.of_forall fun y => (hasDerivAt_id y).ofReal_comp
  have hφ' : HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 (quadric 1 0 1 x / quadric 1 0 (-1) x) :=
    hasDerivAt_const _ _
  have key := fun i => pd_quot (φ := fun t : ℝ => (t : ℂ)) (φ' := fun _ => 1) (φ2 := 0)
    1 0 1 1 0 (-1) x hDpos.ne' hφ hφ' i
  set A := quadric 1 0 1 x
  set D := quadric 1 0 (-1) x
  rw [hfun]
  unfold hypLap lap eulerOp
  simp only [fun i => (key i).1, fun i => (key i).2]
  simp only [PiLp.zero_apply, zero_mul, zero_add, one_mul]
  have hc : ∀ i, (2 * 1 * D - 2 * A * -1) / D ^ 2 -
      2 * (2 * -1 * x i) * (2 * 1 * x i * D - A * (2 * -1 * x i)) / D ^ 3 =
      (2 * D + 2 * A) / D ^ 2 + (8 * D + 8 * A) / D ^ 3 * x i ^ 2 := fun i => by ring
  have ha : ∀ i, (2 * 1 * x i * D - A * (2 * -1 * x i)) / D ^ 2 =
      (2 * D + 2 * A) / D ^ 2 * x i := fun i => by ring
  simp only [hc, ha]
  have hsq : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have E1 : ∑ i, (((2 * D + 2 * A) / D ^ 2 + (8 * D + 8 * A) / D ^ 3 * x i ^ 2 : ℝ) : ℂ) =
      ((n * ((2 * D + 2 * A) / D ^ 2) + (8 * D + 8 * A) / D ^ 3 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsq]; push_cast; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have E2 : ∑ i, ((x i : ℝ) : ℂ) * (((2 * D + 2 * A) / D ^ 2 * x i : ℝ) : ℂ) =
      (((2 * D + 2 * A) / D ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsq]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [E1, E2]
  have R : ((1 - ‖x‖ ^ 2) / 2) ^ 2 * (n * ((2 * D + 2 * A) / D ^ 2) +
      (8 * D + 8 * A) / D ^ 3 * ‖x‖ ^ 2) +
      ((n : ℝ) - 2) * ((1 - ‖x‖ ^ 2) / 2) * ((2 * D + 2 * A) / D ^ 2 * ‖x‖ ^ 2) =
      n * coshDist x := by
    have hD0 : 1 - ‖x‖ ^ 2 ≠ 0 := by linarith
    unfold coshDist
    simp only [A, D, hA, hD]
    field_simp
    ring
  have Rc := congrArg (fun t : ℝ => (t : ℂ)) R
  push_cast at Rc ⊢
  linear_combination Rc

/-! ### Spectral bookkeeping -/

/-- The horospherical spectrum lies below the bottom `-(n-1)²/4` of the `L²` spectrum. -/
theorem hypEigenvalue_le (k : ℝ) : hypEigenvalue n k ≤ -((((n : ℝ) - 1) ^ 2) / 4) := by
  unfold hypEigenvalue; nlinarith [sq_nonneg k]

theorem hypEigenvalue_eq_bottom_iff (k : ℝ) :
    hypEigenvalue n k = -((((n : ℝ) - 1) ^ 2) / 4) ↔ k = 0 := by
  unfold hypEigenvalue
  constructor
  · intro h; nlinarith [sq_nonneg k]
  · rintro rfl; ring

/-- The eigenvalue determines the frequency up to sign. -/
theorem hypEigenvalue_eq_iff (k₁ k₂ : ℝ) :
    hypEigenvalue n k₁ = hypEigenvalue n k₂ ↔ |k₁| = |k₂| := by
  unfold hypEigenvalue
  rw [← sq_eq_sq_iff_abs_eq_abs]
  constructor <;> intro h <;> linarith

/-- Frequency recovery from the eigenvalue: `k = √(-λ - (n-1)²/4)` for `k ≥ 0`. -/
theorem freq_of_hypEigenvalue (k : ℝ) (hk : 0 ≤ k) :
    k = Real.sqrt (-hypEigenvalue n k - (((n : ℝ) - 1) ^ 2) / 4) := by
  unfold hypEigenvalue
  rw [show -(-((((n : ℝ) - 1) ^ 2) / 4 + k ^ 2)) - ((n : ℝ) - 1) ^ 2 / 4 = k ^ 2 by ring,
    Real.sqrt_sq hk]

/-! ### `pd` is the Fréchet partial derivative -/

theorem hasDerivAt_line (x : Rn n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • ev i) (ev i) t := by
  simpa using ((hasDerivAt_id t).smul_const (ev i)).const_add x

theorem pd_eq_fderiv (i : Fin n) (u : Rn n → ℂ) (x : Rn n) (hu : DifferentiableAt ℝ u x) :
    pd i u x = fderiv ℝ u x (ev i) := by
  unfold pd
  have h := hasDerivAt_line x i 0
  have hu' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • ev i) := by
    simpa using hu.hasFDerivAt
  exact (hu'.comp_hasDerivAt 0 h).deriv

/-! ### Δ_ℍ is the Laplace–Beltrami operator of the Poincaré metric -/

/-- Conformal factor of the Poincaré metric `g = c(x)² |dx|²`, `c(x) = 2/(1 - |x|²)`. -/
def conformalFactor (x : Rn n) : ℝ := 2 / (1 - ‖x‖ ^ 2)

/-- Laplace–Beltrami operator of `g = c² |dx|²` in coordinates,
`|g|^{-1/2} ∂ᵢ(|g|^{1/2} gⁱʲ ∂ⱼ u)` with `|g|^{1/2} = cⁿ` and `gⁱʲ = c⁻² δⁱʲ`. -/
def lapBeltrami (n : ℕ) (u : Rn n → ℂ) (x : Rn n) : ℂ :=
  ((conformalFactor x ^ n)⁻¹ : ℝ) * ∑ i, pd i (fun y =>
    ((conformalFactor y ^ n * (conformalFactor y ^ 2)⁻¹ : ℝ) : ℂ) * pd i u y) x

theorem norm_sq_line (x : Rn n) (i : Fin n) (t : ℝ) :
    ‖x + t • ev i‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * t + t ^ 2 := by
  have := quadric_line 0 0 1 x i t
  unfold quadric at this
  simpa using this

theorem natCast_mul_pow_pred (c : ℝ) (m : ℕ) : (m : ℝ) * c ^ (m - 1) * c = m * c ^ m := by
  cases m with
  | zero => simp
  | succ m => simp [pow_succ]; ring

theorem hasDerivAt_pow_mul_inv_sq {g : ℝ → ℝ} {c a : ℝ} (hg : HasDerivAt g (c ^ 2 * a) 0)
    (h0 : g 0 = c) (hc : c ≠ 0) :
    HasDerivAt (fun t => g t ^ n * (g t ^ 2)⁻¹)
      (((n : ℝ) - 2) * (c ^ n * (c ^ 2)⁻¹) * c * a) 0 := by
  have := (hg.pow n).mul ((hg.pow 2).inv (by simp [h0, hc]))
  convert this using 1
  simp only [Pi.pow_apply, Pi.inv_apply, h0]
  have key := natCast_mul_pow_pred c n
  field_simp
  norm_num
  linear_combination (-(a * c)) * key

/-- Derivative of the metric weight `cⁿ · c⁻²` along a coordinate line in the ball:
`∂ᵢ(cⁿ c⁻²) = (n - 2) cⁿ c⁻² · c · xᵢ`. -/
theorem hasDerivAt_metricWeight (x : Rn n) (hx : ‖x‖ < 1) (i : Fin n) :
    HasDerivAt (fun t : ℝ => conformalFactor (x + t • ev i) ^ n *
        (conformalFactor (x + t • ev i) ^ 2)⁻¹)
      (((n : ℝ) - 2) * (conformalFactor x ^ n * (conformalFactor x ^ 2)⁻¹) *
        conformalFactor x * x i) 0 := by
  have hr : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hD : 1 - ‖x‖ ^ 2 ≠ 0 := by linarith
  have hcl : (fun t : ℝ => conformalFactor (x + t • ev i)) =
      fun t => (2 + 0 * t + 0 * t ^ 2) / ((1 - ‖x‖ ^ 2) + (-2 * x i) * t + (-1) * t ^ 2) := by
    funext t; unfold conformalFactor; rw [norm_sq_line]; ring_nf
  obtain ⟨h1, -⟩ := quotLine 2 0 0 (1 - ‖x‖ ^ 2) (-2 * x i) (-1) hD
  have hc := h1.self_of_nhds
  rw [← hcl, quotDeriv_zero] at hc
  have hcne : conformalFactor x ≠ 0 := div_ne_zero two_ne_zero hD
  refine hasDerivAt_pow_mul_inv_sq (g := fun t : ℝ => conformalFactor (x + t • ev i))
    (hc.congr_deriv ?_) (by simp) hcne
  unfold conformalFactor
  field_simp
  ring

theorem differentiable_pd (i : Fin n) (u : Rn n → ℂ) (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (pd i u) := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hpd : pd i u = fun y => fderiv ℝ u y (ev i) :=
    funext fun y => pd_eq_fderiv i u y (hd y)
  rw [hpd]
  have h2 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact fun y => (h2 y).clm_apply (differentiableAt_const _)

/-- Product rule for `pd` with a real weight. -/
theorem pd_mul_weight (i : Fin n) (W : Rn n → ℝ) (v : Rn n → ℂ) (x : Rn n) {W' : ℝ}
    (hW : HasDerivAt (fun t : ℝ => W (x + t • ev i)) W' 0)
    (hv : DifferentiableAt ℝ (fun t : ℝ => v (x + t • ev i)) 0) :
    pd i (fun y => (W y : ℂ) * v y) x = (W' : ℂ) * v x + (W x : ℂ) * pd i v x := by
  unfold pd
  have := (hW.ofReal_comp.mul hv.hasDerivAt).deriv
  simp only [zero_smul, add_zero] at this
  exact this

/-- **The ball-coordinate operator is the Laplace–Beltrami operator** of the Poincaré metric
`g = (2/(1-|x|²))² |dx|²`: `|g|^{-1/2} ∂ᵢ(|g|^{1/2} gⁱʲ ∂ⱼ u) = Δ_ℍ u` for `C²` functions `u`. -/
theorem lapBeltrami_eq_hypLap (u : Rn n → ℂ) (hu : ContDiff ℝ 2 u) (x : Rn n) (hx : ‖x‖ < 1) :
    lapBeltrami n u x = hypLap n u x := by
  have hdv : ∀ i, DifferentiableAt ℝ (fun t : ℝ => pd i u (x + t • ev i)) 0 := fun i =>
    (differentiable_pd i u hu _).comp 0 (hasDerivAt_line x i 0).differentiableAt
  unfold lapBeltrami
  rw [Finset.sum_congr rfl fun i _ => pd_mul_weight i
    (fun y => conformalFactor y ^ n * (conformalFactor y ^ 2)⁻¹) (pd i u) x
    (hasDerivAt_metricWeight x hx i) (hdv i)]
  unfold hypLap lap eulerOp
  set c := conformalFactor x with hcdef
  set w := c ^ n * (c ^ 2)⁻¹
  rw [Finset.sum_add_distrib]
  have e1 : ∑ i, (((((n : ℝ) - 2) * w * c * x i : ℝ)) : ℂ) * pd i u x =
      ((((n : ℝ) - 2) * w * c : ℝ) : ℂ) * ∑ i, (x i : ℂ) * pd i u x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e1, ← Finset.mul_sum]
  have hr : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hD : 1 - ‖x‖ ^ 2 ≠ 0 := by linarith
  have hc : c ≠ 0 := div_ne_zero two_ne_zero hD
  have R1 : (c ^ n)⁻¹ * w = ((1 - ‖x‖ ^ 2) / 2) ^ 2 := by
    simp only [w, hcdef, conformalFactor]
    field_simp
  have R2 : (c ^ n)⁻¹ * (((n : ℝ) - 2) * w * c) = ((n : ℝ) - 2) * ((1 - ‖x‖ ^ 2) / 2) := by
    simp only [w, hcdef, conformalFactor]
    field_simp
  have R1c := congrArg (fun t : ℝ => (t : ℂ)) R1
  have R2c := congrArg (fun t : ℝ => (t : ℂ)) R2
  push_cast at R1c R2c ⊢
  linear_combination (∑ i, pd i (pd i u) x) * R1c + (∑ i, (x i : ℂ) * pd i u x) * R2c

/-! ### Capstone -/

/-- **Hyperbolic-space scattering core (Poincaré ball, `ℍⁿ`).** For `|x| < 1`, `|b| = 1`, `k ∈ ℝ`:
1. the ball-coordinate operator `Δ_ℍ` is the Laplace–Beltrami operator of `(2/(1-|x|²))²|dx|²`
   on `C²` functions;
2. the horospherical wave `P(·, b)^{(n-1)/2 + ik}` is a Δ_ℍ-eigenfunction with eigenvalue
   `-((n-1)²/4 + k²)`, i.e. it solves the hyperbolic Helmholtz equation, and it never vanishes;
3. the eigenvalue lies below `-(n-1)²/4` and determines `|k|`;
4. radial witness: `Δ_ℍ cosh ρ = n cosh ρ`, `ρ` the hyperbolic distance to the origin. -/
theorem hyperbolicSpacePoincareBallScatteringTomography (k : ℝ) (x b : Rn n) (hx : ‖x‖ < 1)
    (hb : ‖b‖ = 1) :
    (∀ u : Rn n → ℂ, ContDiff ℝ 2 u → lapBeltrami n u x = hypLap n u x) ∧
    hypLap n (horoWave n k b) x = (hypEigenvalue n k : ℂ) * horoWave n k b x ∧
    hypLap n (horoWave n k b) x + (((((n : ℝ) - 1) ^ 2) / 4 + k ^ 2 : ℝ) : ℂ) * horoWave n k b x
      = 0 ∧
    horoWave n k b x ≠ 0 ∧
    hypEigenvalue n k ≤ -((((n : ℝ) - 1) ^ 2) / 4) ∧
    (∀ k' : ℝ, hypEigenvalue n k' = hypEigenvalue n k ↔ |k'| = |k|) ∧
    hypLap n (fun y => (coshDist y : ℂ)) x = n * (coshDist x : ℂ) ∧
    coshDist x = Real.cosh (hypDistOrigin x) :=
  ⟨fun u hu => lapBeltrami_eq_hypLap u hu x hx, hypLap_horoWave k x b hx hb,
    hypHelmholtz_horoWave k x b hx hb, horoWave_ne_zero k x b hx hb, hypEigenvalue_le k,
    fun k' => hypEigenvalue_eq_iff k' k, hypLap_coshDist x hx, coshDist_eq_cosh x hx⟩

end MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND
