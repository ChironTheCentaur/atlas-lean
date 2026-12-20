/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Thermoelastic Coupled Wave Tomography in 3D (Lord–Shulman)

Track Q, rung Q3. A homogeneous isotropic thermoelastic solid with Lamé moduli `λ, μ`, density
`ρ`, specific heat `c_E`, conductivity `K`, coupling `γ = (3λ + 2μ) α_T`, reference temperature
`T₀` and the Lord–Shulman (1967) thermal relaxation time `τ₀ ≥ 0`.

## Model and sign convention (pinned)

Time factor `e^{−iωt}` (`timeSymbol_inertia`, `timeSymbol_heat`); plane waves `a e^{ik⟨d,x⟩}`.
In the time domain `ρü = μΔu + (λ+μ)∇(∇·u) − γ∇T` and
`KΔT = (∂ₜ + τ₀∂ₜ²)(ρ c_E T + γ T₀ ∇·u)`. In the frequency domain, with
`s(ω) = iω(1 − iωτ₀) = iω + τ₀ω²` (`sfac`):

* momentum: `μΔu + (λ+μ)∇(∇·u) − γ∇T + ρω²u = 0` (`elasticEq`),
* heat: `KΔT + s(ω)(ρ c_E T + γ T₀ ∇·u) = 0` (`heatEq`),

with derivatives along coordinate lines. `τ₀ = 0` is classical Fourier conduction.

## Main results

* `elasticEq_planeWave`, `heatEq_planeWave`: both operators act on plane waves by symbols.
* **Shear decouples** (`shear_iff`, `shear_decoupled`): a transverse wave never sees `T`; with
  zero temperature it solves the system iff `μk² = ρω²`.
* **Coupled P / thermal modes** (`longitudinal_iff`, `exists_longitudinal_iff`): a nonzero
  longitudinal wave exists iff `dispPoly ω (k²) = 0`, a **quadratic in `k²`** (`dispPoly_eq`):
  `MK ζ² − (ρω²K + s(ρ c_E M + γ²T₀)) ζ + ρ² c_E ω² s = 0`, `M = λ + 2μ`.
* **Attenuation** (`energy_identity`, `im_nonneg_of_dispPoly`, `im_pos_of_dispPoly`,
  `attenuated_mode`, `norm_phase`): `Im ζ · (T₀M|w|² + ρc_E|τ|²) = K|ζ|²|τ|² ω/|s|²`, so every
  mode has `Im k² ≥ 0`, and `> 0` when `γ ≠ 0`: both modes decay as `e^{−Im k ⟨d,x⟩}`.
  `dispPoly_uncoupled`: for `γ = 0` the elastic root `ρω²/M` is undamped.
* **Two modes and inversion** (`exists_roots`, `vieta`, `vieta_normalized`, `recover`,
  capstone `thermoelastic_tomography`): with `v² = M/ρ`, `κ = K/(ρc_E)`, `ε = γ²T₀/(ρc_E M)`,
  `ζ₁ + ζ₂ = ω²/v² + s(1+ε)/κ` and `ζ₁ζ₂ = ω²s/(v²κ)`; from the two complex P wavenumbers at
  one `ω > 0` the formulas `recTau`, `recV2`, `recKap`, `recEps` return `τ₀, v², κ, ε` exactly,
  and with `ρ, c_E` known (plus one shear wavenumber) the moduli `M, μ`, the conductivity `K`
  and `γ²T₀` follow.
* **Identifiability limits**: `scale_dispPoly`, `scale_shear` (a common rescaling of
  `(λ, μ, ρ, K, γ)` is invisible: only `M/ρ, μ/ρ, κ, ε, τ₀` are seen) and `dispPoly_neg_gam`
  (only `γ²` is seen).
* **Lord–Shulman finite wavefronts** (`dispPoly_slowness`, `tendsto_highFrequency`,
  `hfPoly_roots`): as `ω → ∞`, `k²/ω²` solves `hfPoly τ₀`, which for `τ₀ > 0` has two real roots
  `0 < z₁ ≤ z₂` (finite speeds); `hfPoly_fourier`: for `τ₀ = 0` one root is `z = 0`
  (infinite thermal speed).
* **Classical limit `τ₀ → 0`** (separate theorems): `dispPoly_fourier` (the classical coupled
  relation), `tendsto_fourier` (joint continuity in `(τ₀, ω, ζ)`), `tendsto_vieta_fourier`.
* **Low frequency** `tendsto_lowFrequency` (any root pair ordered by modulus, any `τ₀ ≥ 0`):
  the thermal mode is diffusive, `k_T²/(iω) → (1+ε)/κ`, and the P mode has the adiabatic speed,
  `k_P²/ω² → 1/(v²(1+ε))`.

## Scope (honest)

Homogeneous medium, plane waves and the exact dispersion relation; "tomography" is the
local-parameter level (as in the Biot rung O5): the data are the complex P-mode wavenumbers at
one frequency and one shear wavenumber. Not attacked: heterogeneous (ray, Born, full-waveform)
thermoelastic inversion, Green tensors, boundary/interface problems (Rayleigh, Lamb), Green–Lindsay
or Green–Naghdi models, continuity of the individual roots as `τ₀ → 0` (only the polynomial and its
Vieta data are shown to converge).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D

open Complex Filter Topology

/-! ## The model -/

/-- A homogeneous isotropic Lord–Shulman thermoelastic medium: Lamé moduli `lam = λ`, `mu = μ`,
density `rho = ρ`, specific heat `ce = c_E`, thermal conductivity `K`, thermoelastic coupling
`gam = γ = (3λ + 2μ) α_T`, reference temperature `T0 = T₀` and thermal relaxation time
`tau0 = τ₀`. -/
structure TEMedium where
  /-- Lamé modulus `λ`. -/
  lam : ℝ
  /-- Shear modulus `μ`. -/
  mu : ℝ
  /-- Density `ρ`. -/
  rho : ℝ
  /-- Specific heat at constant strain `c_E`. -/
  ce : ℝ
  /-- Thermal conductivity `K`. -/
  K : ℝ
  /-- Thermoelastic coupling `γ`. -/
  gam : ℝ
  /-- Reference temperature `T₀`. -/
  T0 : ℝ
  /-- Lord–Shulman relaxation time `τ₀` (`τ₀ = 0`: classical Fourier conduction). -/
  tau0 : ℝ

namespace TEMedium

variable (m : TEMedium)

/-- Admissibility: `μ > 0`, `λ + 2μ > 0`, `ρ, c_E, K, T₀ > 0`, `τ₀ ≥ 0`. -/
def IsAdmissible : Prop :=
  0 < m.mu ∧ 0 < m.lam + 2 * m.mu ∧ 0 < m.rho ∧ 0 < m.ce ∧ 0 < m.K ∧ 0 < m.T0 ∧ 0 ≤ m.tau0

/-- P-wave modulus `M = λ + 2μ`. -/
def M : ℝ := m.lam + 2 * m.mu

/-- Isothermal P speed squared `v² = M/ρ`. -/
def vP2 : ℝ := m.M / m.rho

/-- Shear speed squared `v_S² = μ/ρ`. -/
def vS2 : ℝ := m.mu / m.rho

/-- Thermal diffusivity `κ = K/(ρ c_E)`. -/
def kap : ℝ := m.K / (m.rho * m.ce)

/-- Dimensionless thermoelastic coupling constant `ε = γ² T₀ / (ρ c_E M)`. -/
def eps : ℝ := m.gam ^ 2 * m.T0 / (m.rho * m.ce * m.M)

/-- Lord–Shulman heat-operator symbol `s(ω) = iω (1 − iωτ₀) = iω + τ₀ω²`: with the time factor
`e^{−iωt}`, `∂ₜ + τ₀ ∂ₜ²` acts as multiplication by `−s(ω)` (`timeSymbol_heat`). -/
def sfac (ω : ℝ) : ℂ := I * ω + (m.tau0 : ℂ) * (ω : ℂ) ^ 2

/-- **Coupled P-wave dispersion function** in `ζ = k²`:
`(ρω² − Mζ)(s ρ c_E − Kζ) − s γ² T₀ ζ`. -/
def dispPoly (ω : ℝ) (ζ : ℂ) : ℂ :=
  ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * ζ) * (m.sfac ω * (m.rho * m.ce : ℝ) - m.K * ζ) -
    m.sfac ω * (m.gam ^ 2 * m.T0 : ℝ) * ζ

/-- The dispersion function is a **quadratic in `k²`**:
`MK ζ² − (ρω²K + s(ρ c_E M + γ² T₀)) ζ + ρ² c_E ω² s`. -/
theorem dispPoly_eq (ω : ℝ) (ζ : ℂ) :
    m.dispPoly ω ζ = (m.M * m.K : ℝ) * ζ ^ 2 -
      ((m.rho * m.K : ℝ) * (ω : ℂ) ^ 2 +
        m.sfac ω * (m.rho * m.ce * m.M + m.gam ^ 2 * m.T0 : ℝ)) * ζ +
      (m.rho ^ 2 * m.ce : ℝ) * (ω : ℂ) ^ 2 * m.sfac ω := by
  simp only [dispPoly]; push_cast; ring

theorem sfac_im (ω : ℝ) : (m.sfac ω).im = ω := by
  simp [sfac, pow_two]

theorem sfac_re (ω : ℝ) : (m.sfac ω).re = m.tau0 * ω ^ 2 := by
  simp [sfac, pow_two]

theorem sfac_ne_zero {ω : ℝ} (hω : ω ≠ 0) : m.sfac ω ≠ 0 := by
  intro h; apply hω; have := congrArg Complex.im h; rwa [sfac_im, zero_im] at this

theorem M_pos (h : m.IsAdmissible) : 0 < m.M := h.2.1

end TEMedium

/-! ## Time-harmonic convention -/

/-- **Sign convention** `e^{−iωt}`: `∂ₜ² e^{−iωt} = −ω² e^{−iωt}` (elastic inertia `ρü ↦ −ρω²u`). -/
theorem timeSymbol_inertia (ω t : ℝ) :
    deriv (deriv fun t : ℝ => exp (-(I * ω * t))) t = -((ω : ℂ) ^ 2) * exp (-(I * ω * t)) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (-(I * ω * t)))
      (exp (-(I * ω * t)) * (-(I * ω))) t := by
    intro t
    have := ((hasDerivAt_id t).ofReal_comp.const_mul (-(I * ω))).cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hd : deriv (fun t : ℝ => exp (-(I * ω * t))) =
      fun t : ℝ => exp (-(I * ω * t)) * (-(I * ω)) := funext fun t => (h1 t).deriv
  rw [hd, ((h1 t).mul_const (-(I * ω))).deriv]
  ring_nf; rw [I_sq]; ring

/-- **Sign convention** `e^{−iωt}`: the Lord–Shulman operator `∂ₜ + τ₀∂ₜ²` acts on `e^{−iωt}`
as multiplication by `−s(ω)`. -/
theorem timeSymbol_heat (m : TEMedium) (ω t : ℝ) :
    deriv (fun t : ℝ => exp (-(I * ω * t))) t +
        (m.tau0 : ℂ) * deriv (deriv fun t : ℝ => exp (-(I * ω * t))) t =
      -m.sfac ω * exp (-(I * ω * t)) := by
  have h1 : HasDerivAt (fun t : ℝ => exp (-(I * ω * t))) (exp (-(I * ω * t)) * (-(I * ω))) t := by
    have := ((hasDerivAt_id t).ofReal_comp.const_mul (-(I * ω))).cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  rw [timeSymbol_inertia, h1.deriv, TEMedium.sfac]
  ring

/-! ## The coupled equations on plane waves -/

/-- Physical space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate partial derivative `∂_l f(x)`, defined along the coordinate line. -/
def pd (l : Fin 3) (f : E3 → ℂ) (x : E3) : ℂ :=
  deriv (fun t : ℝ => f (x + t • EuclideanSpace.single l (1 : ℝ))) 0

/-- Phase factor `e^{i k ⟨d, x⟩}`. -/
def phase (k : ℂ) (d x : E3) : ℂ := exp (I * k * (inner ℝ d x : ℝ))

/-- Vector plane wave with complex amplitude `a`: `x ↦ a e^{i k ⟨d, x⟩}`. -/
def planeWave (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (x : E3) : Fin 3 → ℂ :=
  fun j => a j * phase k d x

/-- Scalar plane wave `x ↦ τ e^{i k ⟨d, x⟩}` (temperature). -/
def scalarWave (k : ℂ) (d : E3) (τ : ℂ) (x : E3) : ℂ := τ * phase k d x

/-- `∑_l ∂_l∂_l f_j` (Laplacian of the `j`-th component). -/
def lap (f : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  ∑ l, pd l (fun y => pd l (fun z => f z j) y) x

/-- `∂_j (∇·f)`. -/
def gradDiv (f : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  ∑ l, pd j (fun y => pd l (fun z => f z l) y) x

/-- Divergence `∇·f`. -/
def divg (f : E3 → Fin 3 → ℂ) (x : E3) : ℂ := ∑ l, pd l (fun z => f z l) x

/-- Scalar Laplacian `ΔT`. -/
def slap (T : E3 → ℂ) (x : E3) : ℂ := ∑ l, pd l (fun y => pd l T y) x

/-- Frequency-domain **thermoelastic momentum equation**
`μΔu + (λ + μ)∇(∇·u) − γ∇T + ρω²u` (time domain: `ρü = μΔu + (λ+μ)∇∇·u − γ∇T`). -/
def elasticEq (m : TEMedium) (ω : ℝ) (u : E3 → Fin 3 → ℂ) (T : E3 → ℂ) (x : E3) (j : Fin 3) :
    ℂ :=
  m.mu * lap u x j + (m.lam + m.mu) * gradDiv u x j - m.gam * pd j T x +
    (m.rho : ℂ) * (ω : ℂ) ^ 2 * u x j

/-- Frequency-domain **Lord–Shulman heat equation** `KΔT + s(ω)(ρ c_E T + γ T₀ ∇·u)`
(time domain: `KΔT = (∂ₜ + τ₀∂ₜ²)(ρ c_E T + γ T₀ ∇·u)`). -/
def heatEq (m : TEMedium) (ω : ℝ) (u : E3 → Fin 3 → ℂ) (T : E3 → ℂ) (x : E3) : ℂ :=
  m.K * slap T x + m.sfac ω * ((m.rho * m.ce : ℝ) * T x + (m.gam * m.T0 : ℝ) * divg u x)

/-- `∂_l (c e^{ik⟨d,x⟩}) = i k d_l c e^{ik⟨d,x⟩}`. -/
theorem pd_phase (l : Fin 3) (c k : ℂ) (d x : E3) :
    pd l (fun y => c * phase k d y) x = I * k * (d l : ℂ) * (c * phase k d x) := by
  have hfun : (fun t : ℝ => c * phase k d (x + t • EuclideanSpace.single l (1 : ℝ))) =
      fun t : ℝ => c * exp (I * k * (inner ℝ d x : ℝ) + I * k * (d l : ℂ) * (t : ℂ)) := by
    funext t
    simp only [phase, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial]
    push_cast; ring_nf
  have hd : HasDerivAt
      (fun t : ℝ => c * exp (I * k * (inner ℝ d x : ℝ) + I * k * (d l : ℂ) * (t : ℂ)))
      (c * (exp (I * k * (inner ℝ d x : ℝ) + I * k * (d l : ℂ) * ((0 : ℝ) : ℂ)) *
        (I * k * (d l : ℂ) * ((1 : ℝ) : ℂ)))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (I * k * (d l : ℂ))).const_add
      (I * k * (inner ℝ d x : ℝ))).cexp.const_mul c
  unfold pd
  rw [hfun, hd.deriv, phase]
  push_cast; ring_nf

/-- `∂_n ∂_l (c e^{ik⟨d,x⟩}) = -k² d_n d_l c e^{ik⟨d,x⟩}`. -/
theorem pd_pd_phase (l n : Fin 3) (c k : ℂ) (d x : E3) :
    pd n (fun y => pd l (fun z => c * phase k d z) y) x =
      -(k ^ 2 * (d n : ℂ) * (d l : ℂ)) * (c * phase k d x) := by
  have : (fun y => pd l (fun z => c * phase k d z) y) =
      fun y => (I * k * (d l : ℂ) * c) * phase k d y := by
    funext y; rw [pd_phase]; ring
  rw [this, pd_phase]
  ring_nf; rw [I_sq]; ring

/-- Dot product with the (real) propagation direction. -/
def dotDir (d : E3) (a : Fin 3 → ℂ) : ℂ := ∑ l, (d l : ℂ) * a l

/-- A unit direction has `Σ d_l² = 1`. -/
theorem sum_sq_eq_one {d : E3} (hd : ‖d‖ = 1) : (∑ l, (d l : ℂ) ^ 2) = 1 := by
  have h : ∑ l, d l ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq d
    rw [hd] at this
    have h2 : (1 : ℝ) = Real.sqrt (∑ l, ‖d l‖ ^ 2) := this
    have h3 := congrArg (· ^ 2) h2
    simp only [one_pow, Real.norm_eq_abs, sq_abs] at h3
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h3
    exact h3.symm
  exact_mod_cast h

/-- `Δ` on a vector plane wave (unit `d`): `-k² a e^{ik⟨d,x⟩}`. -/
theorem lap_planeWave {d : E3} (hd : ‖d‖ = 1) (k : ℂ) (a : Fin 3 → ℂ) (x : E3) (j : Fin 3) :
    lap (planeWave k d a) x j = -(k ^ 2) * a j * phase k d x := by
  have h := sum_sq_eq_one hd
  simp only [Fin.sum_univ_three] at h
  unfold lap planeWave
  simp only [pd_pd_phase, Fin.sum_univ_three]
  linear_combination (-(k ^ 2) * a j * phase k d x) * h

/-- `∇(∇·)` on a plane wave: `-k² (d·a) d_j e^{ik⟨d,x⟩}`. -/
theorem gradDiv_planeWave (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (x : E3) (j : Fin 3) :
    gradDiv (planeWave k d a) x j = -(k ^ 2) * dotDir d a * (d j : ℂ) * phase k d x := by
  unfold gradDiv planeWave dotDir
  simp only [pd_pd_phase, Fin.sum_univ_three]
  ring

/-- `∇·` on a plane wave: `i k (d·a) e^{ik⟨d,x⟩}`. -/
theorem divg_planeWave (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (x : E3) :
    divg (planeWave k d a) x = I * k * dotDir d a * phase k d x := by
  unfold divg planeWave dotDir
  simp only [pd_phase, Fin.sum_univ_three]
  ring

/-- `ΔT` on a scalar plane wave (unit `d`): `-k² τ e^{ik⟨d,x⟩}`. -/
theorem slap_scalarWave {d : E3} (hd : ‖d‖ = 1) (k τ : ℂ) (x : E3) :
    slap (scalarWave k d τ) x = -(k ^ 2) * τ * phase k d x := by
  have h := sum_sq_eq_one hd
  simp only [Fin.sum_univ_three] at h
  unfold slap scalarWave
  simp only [pd_pd_phase, Fin.sum_univ_three]
  linear_combination (-(k ^ 2) * τ * phase k d x) * h

/-- Symbol of the momentum equation on `(a e^{ik⟨d,x⟩}, τ e^{ik⟨d,x⟩})`. -/
def elasticSymbol (m : TEMedium) (ω : ℝ) (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (τ : ℂ) (j : Fin 3) :
    ℂ :=
  -(k ^ 2) * (m.mu * a j + (m.lam + m.mu) * dotDir d a * (d j : ℂ)) -
    m.gam * (I * k * (d j : ℂ) * τ) + (m.rho : ℂ) * (ω : ℂ) ^ 2 * a j

/-- Symbol of the heat equation on `(a e^{ik⟨d,x⟩}, τ e^{ik⟨d,x⟩})`. -/
def heatSymbol (m : TEMedium) (ω : ℝ) (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (τ : ℂ) : ℂ :=
  -(m.K * k ^ 2 * τ) +
    m.sfac ω * ((m.rho * m.ce : ℝ) * τ + (m.gam * m.T0 : ℝ) * (I * k * dotDir d a))

/-- **Plane-wave reduction** of the momentum equation. -/
theorem elasticEq_planeWave (m : TEMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ)
    (a : Fin 3 → ℂ) (τ : ℂ) (x : E3) (j : Fin 3) :
    elasticEq m ω (planeWave k d a) (scalarWave k d τ) x j =
      elasticSymbol m ω k d a τ j * phase k d x := by
  unfold elasticEq elasticSymbol
  have hsw : scalarWave k d τ = fun y => τ * phase k d y := rfl
  rw [lap_planeWave hd, gradDiv_planeWave, hsw, pd_phase]
  simp only [planeWave]; ring

/-- **Plane-wave reduction** of the heat equation. -/
theorem heatEq_planeWave (m : TEMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ)
    (a : Fin 3 → ℂ) (τ : ℂ) (x : E3) :
    heatEq m ω (planeWave k d a) (scalarWave k d τ) x = heatSymbol m ω k d a τ * phase k d x := by
  unfold heatEq heatSymbol
  rw [slap_scalarWave hd, divg_planeWave]
  simp only [scalarWave]; ring

/-- The phase factor never vanishes. -/
theorem phase_ne_zero (k : ℂ) (d x : E3) : phase k d x ≠ 0 := exp_ne_zero _

/-- **Attenuation**: `|e^{ik⟨d,x⟩}| = e^{−Im k ⟨d,x⟩}`, so a wave with `Im k > 0` decays along
`d`. -/
theorem norm_phase (k : ℂ) (d x : E3) :
    ‖phase k d x‖ = Real.exp (-(k.im * inner ℝ d x)) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [mul_comm]

/-- Longitudinal amplitude `α d`. -/
def dirAmp (d : E3) (α : ℂ) : Fin 3 → ℂ := fun j => α * (d j : ℂ)

theorem dotDir_dirAmp {d : E3} (hd : ‖d‖ = 1) (α : ℂ) : dotDir d (dirAmp d α) = α := by
  have h := sum_sq_eq_one hd
  simp only [Fin.sum_univ_three] at h
  simp only [dotDir, dirAmp, Fin.sum_univ_three]
  linear_combination α * h

theorem exists_ne_zero_coord {d : E3} (hd : ‖d‖ = 1) : ∃ j, (d j : ℂ) ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have h := sum_sq_eq_one hd
  simp [hc] at h

/-- The coupled longitudinal 2×2 system for `(α, τ)`:
`(ρω² − Mk²) α − iγk τ = 0`, `i s γ T₀ k α + (s ρ c_E − Kk²) τ = 0`. -/
def LongSystem (m : TEMedium) (ω : ℝ) (k α τ : ℂ) : Prop :=
  ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * k ^ 2) * α + (-(I * m.gam * k)) * τ = 0 ∧
    (I * m.sfac ω * (m.gam * m.T0 : ℝ) * k) * α +
      (m.sfac ω * (m.rho * m.ce : ℝ) - m.K * k ^ 2) * τ = 0

/-- **Longitudinal (P / thermal) waves**: `(α d e^{ik⟨d,x⟩}, τ e^{ik⟨d,x⟩})` solves both
equations iff `(α, τ)` solves the coupled 2×2 system. -/
theorem longitudinal_iff (m : TEMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k α τ : ℂ) :
    (∀ x j, elasticEq m ω (planeWave k d (dirAmp d α)) (scalarWave k d τ) x j = 0 ∧
      heatEq m ω (planeWave k d (dirAmp d α)) (scalarWave k d τ) x = 0) ↔
      LongSystem m ω k α τ := by
  simp only [elasticEq_planeWave m ω hd, heatEq_planeWave m ω hd, mul_eq_zero, phase_ne_zero,
    or_false]
  have hs : ∀ j, elasticSymbol m ω k d (dirAmp d α) τ j =
      (((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * k ^ 2) * α + (-(I * m.gam * k)) * τ) * (d j : ℂ) := by
    intro j; unfold elasticSymbol; rw [dotDir_dirAmp hd]; simp only [dirAmp, TEMedium.M]
    push_cast; ring
  have hf : heatSymbol m ω k d (dirAmp d α) τ =
      (I * m.sfac ω * (m.gam * m.T0 : ℝ) * k) * α +
        (m.sfac ω * (m.rho * m.ce : ℝ) - m.K * k ^ 2) * τ := by
    unfold heatSymbol; rw [dotDir_dirAmp hd]; ring
  simp only [hs, hf]
  obtain ⟨j₀, hj₀⟩ := exists_ne_zero_coord hd
  constructor
  · intro h
    exact ⟨(mul_eq_zero.1 (h 0 j₀).1).resolve_right hj₀, (h 0 j₀).2⟩
  · rintro ⟨h1, h2⟩ x j
    exact ⟨by rw [h1]; simp, h2⟩

/-- A 2×2 complex system has a nonzero kernel vector iff its determinant vanishes. -/
theorem exists_ne_zero_iff_det {p q r t : ℂ} :
    (∃ α τ : ℂ, (α ≠ 0 ∨ τ ≠ 0) ∧ p * α + q * τ = 0 ∧ r * α + t * τ = 0) ↔
      p * t - q * r = 0 := by
  constructor
  · rintro ⟨α, τ, hne, h1, h2⟩
    rcases hne with hα | hτ
    · have : (p * t - q * r) * α = 0 := by linear_combination t * h1 - q * h2
      exact (mul_eq_zero.1 this).resolve_right hα
    · have : (p * t - q * r) * τ = 0 := by linear_combination p * h2 - r * h1
      exact (mul_eq_zero.1 this).resolve_right hτ
  · intro hd
    by_cases hpq : q ≠ 0 ∨ p ≠ 0
    · refine ⟨q, -p, ?_, by ring, by linear_combination -hd⟩
      rcases hpq with h | h
      · exact Or.inl h
      · exact Or.inr (neg_ne_zero.2 h)
    · push Not at hpq
      obtain ⟨hq, hp⟩ := hpq
      by_cases hrt : t ≠ 0 ∨ r ≠ 0
      · refine ⟨t, -r, ?_, by simp [hp, hq], by ring⟩
        rcases hrt with h | h
        · exact Or.inl h
        · exact Or.inr (neg_ne_zero.2 h)
      · push Not at hrt
        exact ⟨1, 0, Or.inl one_ne_zero, by simp [hp], by simp [hrt.2]⟩

/-- **Coupled dispersion relation**: a nonzero longitudinal thermoelastic plane wave with
wavenumber `k` exists iff `dispPoly ω (k²) = 0`. -/
theorem exists_longitudinal_iff (m : TEMedium) (ω : ℝ) (k : ℂ) :
    (∃ α τ : ℂ, (α ≠ 0 ∨ τ ≠ 0) ∧ LongSystem m ω k α τ) ↔ m.dispPoly ω (k ^ 2) = 0 := by
  simp only [LongSystem]
  rw [exists_ne_zero_iff_det]
  have : ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * k ^ 2) *
        (m.sfac ω * (m.rho * m.ce : ℝ) - m.K * k ^ 2) -
      (-(I * m.gam * k)) * (I * m.sfac ω * (m.gam * m.T0 : ℝ) * k) = m.dispPoly ω (k ^ 2) := by
    simp only [TEMedium.dispPoly]; push_cast
    linear_combination (m.sfac ω * (m.gam : ℂ) ^ 2 * m.T0 * k ^ 2) * I_sq
  rw [this]

/-! ## Shear waves decouple from temperature -/

/-- **Shear decoupling**: for a transverse amplitude `a ⊥ d` and any temperature amplitude `τ`,
the pair `(a e^{ik⟨d,x⟩}, τ e^{ik⟨d,x⟩})` solves both equations iff `(ρω² − μk²) a = 0`,
`γ k τ = 0` and `(s ρ c_E − Kk²) τ = 0`: the transverse displacement never sees `T`. -/
theorem shear_iff (m : TEMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k τ : ℂ) {a : Fin 3 → ℂ}
    (ha : dotDir d a = 0) :
    (∀ x j, elasticEq m ω (planeWave k d a) (scalarWave k d τ) x j = 0 ∧
      heatEq m ω (planeWave k d a) (scalarWave k d τ) x = 0) ↔
      (∀ j, ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.mu * k ^ 2) * a j = 0) ∧ (m.gam : ℂ) * k * τ = 0 ∧
        (m.sfac ω * (m.rho * m.ce : ℝ) - m.K * k ^ 2) * τ = 0 := by
  simp only [elasticEq_planeWave m ω hd, heatEq_planeWave m ω hd, mul_eq_zero (b := phase k d _),
    phase_ne_zero, or_false]
  have hs : ∀ j, elasticSymbol m ω k d a τ j =
      ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.mu * k ^ 2) * a j - I * (d j : ℂ) * ((m.gam : ℂ) * k * τ) := by
    intro j; unfold elasticSymbol; rw [ha]; ring
  have hf : heatSymbol m ω k d a τ = (m.sfac ω * (m.rho * m.ce : ℝ) - m.K * k ^ 2) * τ := by
    unfold heatSymbol; rw [ha]; ring
  simp only [hs, hf]
  have h1 := sum_sq_eq_one hd
  simp only [Fin.sum_univ_three] at h1
  have ha' := ha
  simp only [dotDir, Fin.sum_univ_three] at ha'
  constructor
  · intro h
    have e : ∀ j, ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.mu * k ^ 2) * a j -
        I * (d j : ℂ) * ((m.gam : ℂ) * k * τ) = 0 := fun j => (h 0 j).1
    have hg : (m.gam : ℂ) * k * τ = 0 := by
      have : I * ((m.gam : ℂ) * k * τ) = 0 := by
        linear_combination (-(d 0 : ℂ)) * e 0 - (d 1 : ℂ) * e 1 - (d 2 : ℂ) * e 2 +
          ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.mu * k ^ 2) * ha' - (I * ((m.gam : ℂ) * k * τ)) * h1
      exact (mul_eq_zero.1 this).resolve_left I_ne_zero
    refine ⟨fun j => ?_, hg, (h 0 0).2⟩
    have := e j; rw [hg, mul_zero, sub_zero] at this; exact this
  · rintro ⟨h1, h2, h3⟩ x j
    exact ⟨by rw [h1 j, h2]; ring, h3⟩

/-- **Pure shear waves**: a nonzero transverse wave with zero temperature solves the coupled
system iff `μ k² = ρ ω²` (the classical elastic shear dispersion, independent of `γ, K, τ₀`). -/
theorem shear_decoupled (m : TEMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ)
    {a : Fin 3 → ℂ} (ha : dotDir d a = 0) (ha0 : a ≠ 0) :
    (∀ x j, elasticEq m ω (planeWave k d a) (scalarWave k d 0) x j = 0 ∧
      heatEq m ω (planeWave k d a) (scalarWave k d 0) x = 0) ↔
      (m.mu : ℂ) * k ^ 2 = m.rho * (ω : ℂ) ^ 2 := by
  rw [shear_iff m ω hd k 0 ha]
  simp only [mul_zero, and_true]
  obtain ⟨j₀, hj₀⟩ : ∃ j, a j ≠ 0 := by
    by_contra h; push Not at h; exact ha0 (funext h)
  constructor
  · intro h
    have := (mul_eq_zero.1 (h j₀)).resolve_right hj₀
    linear_combination -this
  · intro h j
    rw [show (m.rho : ℂ) * (ω : ℂ) ^ 2 - m.mu * k ^ 2 = 0 by linear_combination -h, zero_mul]

/-! ## Passivity: every coupled mode is attenuated -/

/-- The coupled system in `ζ = k²` for the dilatation amplitude `w = ikα` and the temperature
amplitude `τ`: `(ρω² − Mζ) w + γζ τ = 0`, `s γ T₀ w + (s ρ c_E − Kζ) τ = 0`. -/
def ZSystem (m : TEMedium) (ω : ℝ) (ζ w τ : ℂ) : Prop :=
  ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * ζ) * w + ((m.gam : ℂ) * ζ) * τ = 0 ∧
    (m.sfac ω * (m.gam * m.T0 : ℝ)) * w + (m.sfac ω * (m.rho * m.ce : ℝ) - m.K * ζ) * τ = 0

/-- `LongSystem` at `k` gives `ZSystem` at `ζ = k²` with `w = ikα`. -/
theorem zsystem_of_longSystem (m : TEMedium) (ω : ℝ) {k α τ : ℂ} (h : LongSystem m ω k α τ) :
    ZSystem m ω (k ^ 2) (I * k * α) τ := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · linear_combination (I * k) * h1 + (m.gam * k ^ 2 * τ) * I_sq
  · linear_combination h2

theorem exists_zsystem_iff (m : TEMedium) (ω : ℝ) (ζ : ℂ) :
    (∃ w τ : ℂ, (w ≠ 0 ∨ τ ≠ 0) ∧ ZSystem m ω ζ w τ) ↔ m.dispPoly ω ζ = 0 := by
  simp only [ZSystem]
  rw [exists_ne_zero_iff_det]
  have : ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * ζ) * (m.sfac ω * (m.rho * m.ce : ℝ) - m.K * ζ) -
      ((m.gam : ℂ) * ζ) * (m.sfac ω * (m.gam * m.T0 : ℝ)) = m.dispPoly ω ζ := by
    simp only [TEMedium.dispPoly]; push_cast; ring
  rw [this]

/-- **Energy identity** for the coupled modes:
`Im ζ · (T₀ M |w|² + ρ c_E |τ|²) = K |ζ|² |τ|² ω / |s(ω)|²`. -/
theorem energy_identity (m : TEMedium) {ω : ℝ} (hω : ω ≠ 0) {ζ w τ : ℂ}
    (h : ZSystem m ω ζ w τ) :
    ζ.im * (m.T0 * m.M * normSq w + m.rho * m.ce * normSq τ) =
      m.K * normSq ζ * normSq τ * ω / normSq (m.sfac ω) := by
  obtain ⟨h1, h2⟩ := h
  set S := m.sfac ω with hS
  have hS0 : S ≠ 0 := m.sfac_ne_zero hω
  have hcS : (starRingEnd ℂ) S ≠ 0 := by simpa using hS0
  have h2c := congrArg (starRingEnd ℂ) h2
  simp only [map_add, map_mul, map_sub, conj_ofReal, map_zero] at h2c
  have keyS : (starRingEnd ℂ) S * ((m.T0 : ℂ) * ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * ζ) *
        (w * (starRingEnd ℂ) w) - ζ * ((m.rho : ℂ) * m.ce) * (τ * (starRingEnd ℂ) τ)) +
      m.K * (ζ * (starRingEnd ℂ) ζ) * (τ * (starRingEnd ℂ) τ) = 0 := by
    push_cast at h2c ⊢
    linear_combination ((starRingEnd ℂ) S * m.T0 * (starRingEnd ℂ) w) * h1 - (ζ * τ) * h2c
  have key : (m.T0 : ℂ) * ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * ζ) * (normSq w : ℂ) -
      ζ * (m.rho * m.ce : ℝ) * (normSq τ : ℂ) +
      ((m.K * normSq ζ * normSq τ : ℝ) : ℂ) * ((starRingEnd ℂ) S)⁻¹ = 0 := by
    push_cast
    rw [← mul_conj w, ← mul_conj τ, ← mul_conj ζ]
    field_simp
    linear_combination keyS
  have hi := congrArg Complex.im key
  simp only [add_im, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, mul_zero,
    zero_add, add_zero, inv_im, conj_im, normSq_conj, zero_im, pow_two] at hi
  have hSi : S.im = ω := by rw [hS]; exact m.sfac_im ω
  rw [hSi] at hi
  have hn : normSq S ≠ 0 := by rwa [Ne, normSq_eq_zero]
  field_simp at hi ⊢
  linear_combination (-1) * hi

/-- `ζ = 0` is never a root for `ω ≠ 0`: `dispPoly ω 0 = ρ² c_E ω² s(ω) ≠ 0`. -/
theorem dispPoly_zero_ne (m : TEMedium) (h : m.IsAdmissible) {ω : ℝ} (hω : ω ≠ 0) :
    m.dispPoly ω 0 ≠ 0 := by
  rw [m.dispPoly_eq]
  have hr : (m.rho ^ 2 * m.ce : ℝ) ≠ 0 := by
    have := h.2.2.1; have := h.2.2.2.1; positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    zero_add]
  exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr) (pow_ne_zero _ (ofReal_ne_zero.2 hω)))
    (m.sfac_ne_zero hω)

/-- **Passivity**: for `ω > 0` every root `ζ = k²` of the coupled dispersion relation has
`Im ζ ≥ 0` (any `τ₀ ≥ 0`, any coupling `γ`). -/
theorem im_nonneg_of_dispPoly (m : TEMedium) (h : m.IsAdmissible) {ω : ℝ} (hω : 0 < ω) {ζ : ℂ}
    (hζ : m.dispPoly ω ζ = 0) : 0 ≤ ζ.im := by
  obtain ⟨w, τ, hne, hs⟩ := (exists_zsystem_iff m ω ζ).2 hζ
  have he := energy_identity m hω.ne' hs
  obtain ⟨-, hM, hr, hc, hK, hT, -⟩ := h
  have hb : 0 < m.T0 * m.M * normSq w + m.rho * m.ce * normSq τ := by
    have h1 : 0 ≤ normSq w := normSq_nonneg w
    have h2 : 0 ≤ normSq τ := normSq_nonneg τ
    have hM' : 0 < m.M := hM
    rcases hne with hw | hτ
    · have := normSq_pos.2 hw; positivity
    · have := normSq_pos.2 hτ; positivity
  have hrhs : 0 ≤ m.K * normSq ζ * normSq τ * ω / normSq (m.sfac ω) := by
    have := normSq_nonneg ζ; have := normSq_nonneg τ; have := normSq_nonneg (m.sfac ω)
    positivity
  by_contra hneg
  push Not at hneg
  nlinarith

/-- **Strict attenuation**: with `γ ≠ 0` and `ω > 0`, every coupled root has `Im ζ > 0`, so both
the quasi-elastic P mode and the thermal mode decay (for every `τ₀ ≥ 0`). -/
theorem im_pos_of_dispPoly (m : TEMedium) (h : m.IsAdmissible) (hγ : m.gam ≠ 0) {ω : ℝ}
    (hω : 0 < ω) {ζ : ℂ} (hζ : m.dispPoly ω ζ = 0) : 0 < ζ.im := by
  obtain ⟨w, τ, hne, hs⟩ := (exists_zsystem_iff m ω ζ).2 hζ
  have he := energy_identity m hω.ne' hs
  have hζ0 : ζ ≠ 0 := by rintro rfl; exact dispPoly_zero_ne m h hω.ne' hζ
  have hτ : τ ≠ 0 := by
    rintro rfl
    have h2 := hs.2
    simp only [mul_zero, add_zero] at h2
    have hc : (m.sfac ω * (m.gam * m.T0 : ℝ)) ≠ 0 :=
      mul_ne_zero (m.sfac_ne_zero hω.ne') (ofReal_ne_zero.2 (mul_ne_zero hγ h.2.2.2.2.2.1.ne'))
    have hw : w = 0 := (mul_eq_zero.1 h2).resolve_left hc
    simp [hw] at hne
  obtain ⟨-, hM, hr, hc, hK, hT, -⟩ := h
  have hM' : 0 < m.M := hM
  have hb : 0 < m.T0 * m.M * normSq w + m.rho * m.ce * normSq τ := by
    have := normSq_nonneg w; have := normSq_pos.2 hτ; positivity
  have hrhs : 0 < m.K * normSq ζ * normSq τ * ω / normSq (m.sfac ω) := by
    have := normSq_pos.2 hζ0; have := normSq_pos.2 hτ
    have := normSq_pos.2 (m.sfac_ne_zero hω.ne')
    positivity
  by_contra hneg
  push Not at hneg
  nlinarith

/-- **Uncoupled limit** `γ = 0`: the roots are the undamped elastic `ζ = ρω²/M` and the thermal
`ζ = s(ω) ρ c_E / K` (diffusive for `τ₀ = 0`, damped wave for `τ₀ > 0`). -/
theorem dispPoly_uncoupled (m : TEMedium) (h : m.IsAdmissible) (hγ : m.gam = 0) (ω : ℝ)
    (ζ : ℂ) :
    m.dispPoly ω ζ = 0 ↔ ζ = (m.rho : ℂ) * (ω : ℂ) ^ 2 / m.M ∨
      ζ = m.sfac ω * (m.rho * m.ce : ℝ) / m.K := by
  have hM : (m.M : ℂ) ≠ 0 := ofReal_ne_zero.2 (m.M_pos h).ne'
  have hK : (m.K : ℂ) ≠ 0 := ofReal_ne_zero.2 h.2.2.2.2.1.ne'
  simp only [TEMedium.dispPoly, hγ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, ofReal_zero, mul_zero, sub_zero, mul_eq_zero]
  constructor
  · rintro (h1 | h1)
    · left; field_simp; linear_combination -h1
    · right; field_simp; linear_combination -h1
  · rintro (h1 | h1)
    · left; rw [h1]; field_simp; ring
    · right; rw [h1]; field_simp; ring

/-- Every `ζ` with `Im ζ > 0` has a square root `k` with `Re k > 0` and `Im k > 0`. -/
theorem exists_sqrt_re_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∃ k : ℂ, k ^ 2 = ζ ∧ 0 < k.re ∧ 0 < k.im := by
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k ^ 2 = ζ := ⟨_, cpow_ofNat_inv_pow ζ 2⟩
  have him : ζ.im = 2 * k.re * k.im := by rw [← hk]; simp [pow_two]; ring
  rcases lt_or_gt_of_ne (show k.re ≠ 0 by intro h0; rw [h0] at him; linarith) with hr | hr
  · refine ⟨-k, by rw [neg_sq, hk], by simp; linarith, ?_⟩
    simp only [neg_im, Left.neg_pos_iff]; nlinarith
  · exact ⟨k, hk, hr, by nlinarith⟩

/-- **Attenuated coupled P modes**: for `γ ≠ 0`, `ω > 0`, every root `ζ` of the dispersion
relation gives a nonzero longitudinal thermoelastic wave with wavenumber `k`, `k² = ζ`,
`Re k > 0`, `Im k > 0`, whose amplitude decays as `e^{−Im k ⟨d,x⟩}` along `d`. -/
theorem attenuated_mode (m : TEMedium) (h : m.IsAdmissible) (hγ : m.gam ≠ 0) {ω : ℝ}
    (hω : 0 < ω) {d : E3} (hd : ‖d‖ = 1) {ζ : ℂ} (hζ : m.dispPoly ω ζ = 0) :
    ∃ k α τ : ℂ, k ^ 2 = ζ ∧ 0 < k.re ∧ 0 < k.im ∧ (α ≠ 0 ∨ τ ≠ 0) ∧
      (∀ x j, elasticEq m ω (planeWave k d (dirAmp d α)) (scalarWave k d τ) x j = 0 ∧
        heatEq m ω (planeWave k d (dirAmp d α)) (scalarWave k d τ) x = 0) ∧
      ∀ x, ‖phase k d x‖ = Real.exp (-(k.im * inner ℝ d x)) := by
  obtain ⟨k, hk, hre, him⟩ := exists_sqrt_re_im_pos (im_pos_of_dispPoly m h hγ hω hζ)
  obtain ⟨α, τ, hne, hs⟩ := (exists_longitudinal_iff m ω k).2 (by rw [hk]; exact hζ)
  exact ⟨k, α, τ, hk, hre, him, hne, (longitudinal_iff m ω hd k α τ).2 hs,
    fun x => norm_phase k d x⟩

/-! ## The two coupled modes and Vieta's relations -/

/-- Factorization of a complex quadratic through a square root of its discriminant. -/
theorem quadratic_factor {A B C r : ℂ} (hA : A ≠ 0) (hr : r ^ 2 = B ^ 2 - 4 * A * C) (ζ : ℂ) :
    A * ζ ^ 2 - B * ζ + C = A * (ζ - (B + r) / (2 * A)) * (ζ - (B - r) / (2 * A)) := by
  field_simp
  linear_combination hr

/-- The coupled dispersion relation always has exactly two roots (with multiplicity):
`dispPoly ω ζ = MK (ζ − ζ₁)(ζ − ζ₂)`. -/
theorem exists_roots (m : TEMedium) (h : m.IsAdmissible) (ω : ℝ) :
    ∃ ζ₁ ζ₂ : ℂ, ∀ ζ, m.dispPoly ω ζ = (m.M * m.K : ℝ) * (ζ - ζ₁) * (ζ - ζ₂) := by
  have ha : ((m.M * m.K : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos (m.M_pos h) h.2.2.2.2.1).ne'
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ 2 = (((m.rho * m.K : ℝ) : ℂ) * (ω : ℂ) ^ 2 +
      m.sfac ω * (m.rho * m.ce * m.M + m.gam ^ 2 * m.T0 : ℝ)) ^ 2 -
      4 * ((m.M * m.K : ℝ) : ℂ) * ((m.rho ^ 2 * m.ce : ℝ) * (ω : ℂ) ^ 2 * m.sfac ω) :=
    ⟨_, cpow_ofNat_inv_pow _ 2⟩
  refine ⟨((((m.rho * m.K : ℝ) : ℂ) * (ω : ℂ) ^ 2 +
      m.sfac ω * (m.rho * m.ce * m.M + m.gam ^ 2 * m.T0 : ℝ)) + r) / (2 * ((m.M * m.K : ℝ) : ℂ)),
    ((((m.rho * m.K : ℝ) : ℂ) * (ω : ℂ) ^ 2 +
      m.sfac ω * (m.rho * m.ce * m.M + m.gam ^ 2 * m.T0 : ℝ)) - r) / (2 * ((m.M * m.K : ℝ) : ℂ)),
    fun ζ => ?_⟩
  rw [m.dispPoly_eq]
  exact quadratic_factor ha hr ζ

/-- **Vieta's relations** for the two coupled modes. -/
theorem vieta (m : TEMedium) (h : m.IsAdmissible) (ω : ℝ) {ζ₁ ζ₂ : ℂ}
    (hf : ∀ ζ, m.dispPoly ω ζ = (m.M * m.K : ℝ) * (ζ - ζ₁) * (ζ - ζ₂)) :
    ζ₁ + ζ₂ = ((m.rho * m.K : ℝ) * (ω : ℂ) ^ 2 +
        m.sfac ω * (m.rho * m.ce * m.M + m.gam ^ 2 * m.T0 : ℝ)) / (m.M * m.K : ℝ) ∧
      ζ₁ * ζ₂ = (m.rho ^ 2 * m.ce : ℝ) * (ω : ℂ) ^ 2 * m.sfac ω / (m.M * m.K : ℝ) := by
  have ha : ((m.M * m.K : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos (m.M_pos h) h.2.2.2.2.1).ne'
  have h0 := hf 0
  have h1 := hf 1
  rw [m.dispPoly_eq] at h0 h1
  constructor
  · rw [eq_div_iff ha]; linear_combination h1 - h0
  · rw [eq_div_iff ha]; linear_combination -h0

/-- **Normalized Vieta relations**: with `v² = M/ρ`, `κ = K/(ρ c_E)`, `ε = γ²T₀/(ρ c_E M)`,
`ζ₁ + ζ₂ = ω²/v² + s(ω)(1 + ε)/κ` and `ζ₁ ζ₂ = ω² s(ω)/(v² κ)`. -/
theorem vieta_normalized (m : TEMedium) (h : m.IsAdmissible) (ω : ℝ) {ζ₁ ζ₂ : ℂ}
    (hf : ∀ ζ, m.dispPoly ω ζ = (m.M * m.K : ℝ) * (ζ - ζ₁) * (ζ - ζ₂)) :
    ζ₁ + ζ₂ = (ω : ℂ) ^ 2 / m.vP2 + m.sfac ω * (1 + m.eps) / m.kap ∧
      ζ₁ * ζ₂ = (ω : ℂ) ^ 2 * m.sfac ω / (m.vP2 * m.kap) := by
  obtain ⟨hs, hp⟩ := vieta m h ω hf
  obtain ⟨-, hM, hr, hc, hK, -, -⟩ := h
  have hM' : (m.M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have hr' : (m.rho : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hc' : (m.ce : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hK' : (m.K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  rw [hs, hp]
  simp only [TEMedium.vP2, TEMedium.kap, TEMedium.eps]
  push_cast
  constructor <;> field_simp

/-! ## Inversion: diffusivity, modulus, coupling and relaxation time -/

/-- Recovered relaxation time `τ₀ = Re P / (ω Im P)` from the product `P = ζ₁ζ₂`. -/
def recTau (ω : ℝ) (P : ℂ) : ℝ := P.re / (ω * P.im)

/-- `Re S − τ₀ ω Im S = ω²/v²` (`S = ζ₁ + ζ₂`). -/
def recElastic (ω : ℝ) (S P : ℂ) : ℝ := S.re - recTau ω P * ω * S.im

/-- Recovered isothermal P speed squared `v² = ω²/(Re S − τ₀ ω Im S)`. -/
def recV2 (ω : ℝ) (S P : ℂ) : ℝ := ω ^ 2 / recElastic ω S P

/-- Recovered thermal diffusivity `κ = ω (Re S − τ₀ ω Im S) / Im P`. -/
def recKap (ω : ℝ) (S P : ℂ) : ℝ := ω * recElastic ω S P / P.im

/-- Recovered coupling constant `ε = κ Im S / ω − 1`. -/
def recEps (ω : ℝ) (S P : ℂ) : ℝ := recKap ω S P * S.im / ω - 1

/-- **Inversion of the coupled P data at one frequency**: the two complex P-mode wavenumbers
(through `S = ζ₁ + ζ₂`, `P = ζ₁ ζ₂`) at any single `ω > 0` determine the relaxation time `τ₀`,
the isothermal P speed `v² = M/ρ`, the thermal diffusivity `κ = K/(ρ c_E)` and the coupling
constant `ε = γ² T₀/(ρ c_E M)` exactly. -/
theorem recover (m : TEMedium) (h : m.IsAdmissible) {ω : ℝ} (hω : 0 < ω) {ζ₁ ζ₂ : ℂ}
    (hf : ∀ ζ, m.dispPoly ω ζ = (m.M * m.K : ℝ) * (ζ - ζ₁) * (ζ - ζ₂)) :
    recTau ω (ζ₁ * ζ₂) = m.tau0 ∧ recV2 ω (ζ₁ + ζ₂) (ζ₁ * ζ₂) = m.vP2 ∧
      recKap ω (ζ₁ + ζ₂) (ζ₁ * ζ₂) = m.kap ∧ recEps ω (ζ₁ + ζ₂) (ζ₁ * ζ₂) = m.eps := by
  obtain ⟨hs, hp⟩ := vieta_normalized m h ω hf
  obtain ⟨-, hM, hr, hc, hK, -, -⟩ := h
  have hv : 0 < m.vP2 := div_pos hM hr
  have hk : 0 < m.kap := div_pos hK (mul_pos hr hc)
  have hS : ζ₁ + ζ₂ = ((ω ^ 2 / m.vP2 + m.tau0 * ω ^ 2 * (1 + m.eps) / m.kap : ℝ) : ℂ) +
      ((ω * (1 + m.eps) / m.kap : ℝ) : ℂ) * I := by
    rw [hs, TEMedium.sfac]; push_cast; field_simp; ring
  have hP : ζ₁ * ζ₂ = ((m.tau0 * ω ^ 4 / (m.vP2 * m.kap) : ℝ) : ℂ) +
      ((ω ^ 3 / (m.vP2 * m.kap) : ℝ) : ℂ) * I := by
    rw [hp, TEMedium.sfac]; push_cast; field_simp; ring
  have hSre : (ζ₁ + ζ₂).re = ω ^ 2 / m.vP2 + m.tau0 * ω ^ 2 * (1 + m.eps) / m.kap := by
    rw [hS]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      add_zero]
  have hSim : (ζ₁ + ζ₂).im = ω * (1 + m.eps) / m.kap := by
    rw [hS]
    simp only [add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
      zero_add]
  have hPre : (ζ₁ * ζ₂).re = m.tau0 * ω ^ 4 / (m.vP2 * m.kap) := by
    rw [hP]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      add_zero]
  have hPim : (ζ₁ * ζ₂).im = ω ^ 3 / (m.vP2 * m.kap) := by
    rw [hP]
    simp only [add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
      zero_add]
  have hτ : recTau ω (ζ₁ * ζ₂) = m.tau0 := by
    rw [recTau, hPre, hPim]; field_simp
  have hE : recElastic ω (ζ₁ + ζ₂) (ζ₁ * ζ₂) = ω ^ 2 / m.vP2 := by
    rw [recElastic, hτ, hSre, hSim]; field_simp; ring
  have hK2 : recKap ω (ζ₁ + ζ₂) (ζ₁ * ζ₂) = m.kap := by
    rw [recKap, hE, hPim]; field_simp
  refine ⟨hτ, ?_, hK2, ?_⟩
  · rw [recV2, hE]; field_simp
  · rw [recEps, hK2, hSim]; field_simp; ring

/-- **Capstone (thermoelastic tomography at the local-parameter level).** From one frequency
`ω > 0`, the two coupled P-mode roots `ζ₁, ζ₂` and one shear wavenumber `k_S` (`μ k_S² = ρω²`),
with the density `ρ` and specific heat `c_E` known, the relaxation time, the P modulus
`M = λ + 2μ`, the shear modulus `μ`, the conductivity `K` and `γ² T₀` are recovered exactly. -/
theorem thermoelastic_tomography (m : TEMedium) (h : m.IsAdmissible) {ω : ℝ} (hω : 0 < ω)
    {ζ₁ ζ₂ kS : ℂ} (hf : ∀ ζ, m.dispPoly ω ζ = (m.M * m.K : ℝ) * (ζ - ζ₁) * (ζ - ζ₂))
    (hS : (m.mu : ℂ) * kS ^ 2 = m.rho * (ω : ℂ) ^ 2) :
    m.tau0 = recTau ω (ζ₁ * ζ₂) ∧ m.M = m.rho * recV2 ω (ζ₁ + ζ₂) (ζ₁ * ζ₂) ∧
      m.mu = m.rho * ((ω : ℂ) ^ 2 / kS ^ 2).re ∧
      m.K = m.rho * m.ce * recKap ω (ζ₁ + ζ₂) (ζ₁ * ζ₂) ∧
      m.gam ^ 2 * m.T0 = recEps ω (ζ₁ + ζ₂) (ζ₁ * ζ₂) * (m.rho * m.ce * m.M) := by
  obtain ⟨h1, h2, h3, h4⟩ := recover m h hω hf
  obtain ⟨hmu, hM, hr, hc, hK, -, -⟩ := h
  have hM' : 0 < m.M := hM
  have hk0 : kS ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hS
    have : (m.rho : ℂ) * (ω : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 hr.ne') (pow_ne_zero _ (ofReal_ne_zero.2 hω.ne'))
    exact this hS.symm
  have hshear : (ω : ℂ) ^ 2 / kS ^ 2 = ((m.mu / m.rho : ℝ) : ℂ) := by
    have hr' : (m.rho : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    rw [div_eq_iff hk0]; push_cast
    field_simp
    linear_combination -hS
  refine ⟨h1.symm, ?_, ?_, ?_, ?_⟩
  · rw [h2, TEMedium.vP2]; field_simp
  · rw [hshear, ofReal_re]; field_simp
  · rw [h3, TEMedium.kap]; field_simp
  · rw [h4, TEMedium.eps]; field_simp

/-! ## What the P/S dispersion data cannot see -/

/-- Common rescaling `(λ, μ, ρ, K, γ) ↦ (tλ, tμ, tρ, tK, tγ)`. -/
def TEMedium.scale (m : TEMedium) (t : ℝ) : TEMedium :=
  { m with lam := t * m.lam, mu := t * m.mu, rho := t * m.rho, K := t * m.K, gam := t * m.gam }

/-- **Scaling obstruction**: the rescaled medium has dispersion function `t² · dispPoly`, hence
the same coupled roots, and the same shear relation; so without a density datum only the ratios
`(M/ρ, μ/ρ, κ, ε, τ₀)` are identifiable. -/
theorem scale_dispPoly (m : TEMedium) (t ω : ℝ) (ζ : ℂ) :
    (m.scale t).dispPoly ω ζ = (t : ℂ) ^ 2 * m.dispPoly ω ζ := by
  simp only [TEMedium.dispPoly, TEMedium.scale, TEMedium.M, TEMedium.sfac]; push_cast; ring

theorem scale_shear (m : TEMedium) {t : ℝ} (ht : t ≠ 0) (ω : ℝ) (k : ℂ) :
    ((m.scale t).mu : ℂ) * k ^ 2 = (m.scale t).rho * (ω : ℂ) ^ 2 ↔
      (m.mu : ℂ) * k ^ 2 = m.rho * (ω : ℂ) ^ 2 := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  simp only [TEMedium.scale]; push_cast
  constructor
  · intro h; apply mul_left_cancel₀ ht'; linear_combination h
  · intro h; linear_combination (t : ℂ) * h

/-- **Sign obstruction**: the dispersion relation depends on `γ` only through `γ²`, so the sign
of the thermoelastic coupling (equivalently of the expansion coefficient) is invisible. -/
theorem dispPoly_neg_gam (m : TEMedium) (ω : ℝ) (ζ : ℂ) :
    ({ m with gam := -m.gam } : TEMedium).dispPoly ω ζ = m.dispPoly ω ζ := by
  simp only [TEMedium.dispPoly, TEMedium.M, TEMedium.sfac, neg_sq]

/-! ## Lord–Shulman: finite wavefront speeds at high frequency -/

/-- High-frequency slowness polynomial with relaxation parameter `t`:
`MK z² − (ρK + t(ρ c_E M + γ² T₀)) z + ρ² c_E t`. -/
def TEMedium.hfPoly (m : TEMedium) (t z : ℂ) : ℂ :=
  (m.M * m.K : ℝ) * z ^ 2 -
    ((m.rho * m.K : ℝ) + t * (m.rho * m.ce * m.M + m.gam ^ 2 * m.T0 : ℝ)) * z +
    (m.rho ^ 2 * m.ce : ℝ) * t

/-- Exact scaling identity: in the squared slowness `z = ζ/ω²`,
`dispPoly ω (ω² z) = ω⁴ · hfPoly (τ₀ + i/ω) z`. -/
theorem dispPoly_slowness (m : TEMedium) {ω : ℝ} (hω : ω ≠ 0) (z : ℂ) :
    m.dispPoly ω ((ω : ℂ) ^ 2 * z) = (ω : ℂ) ^ 4 * m.hfPoly (m.tau0 + I / ω) z := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  rw [m.dispPoly_eq, TEMedium.hfPoly, TEMedium.sfac]
  field_simp
  ring

/-- **High-frequency limit**: `dispPoly ω (ω² z)/ω⁴ → hfPoly τ₀ z` as `ω → ∞`. -/
theorem tendsto_highFrequency (m : TEMedium) (z : ℂ) :
    Tendsto (fun ω : ℝ => m.dispPoly ω ((ω : ℂ) ^ 2 * z) / (ω : ℂ) ^ 4) atTop
      (𝓝 (m.hfPoly m.tau0 z)) := by
  have hI : Tendsto (fun ω : ℝ => (m.tau0 : ℂ) + I / (ω : ℂ)) atTop (𝓝 ((m.tau0 : ℂ) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h1 : Tendsto (fun ω : ℝ => ((ω⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have h2 := h1.const_mul I
    simp only [ofReal_zero, mul_zero] at h2
    refine h2.congr fun ω => ?_
    push_cast; ring
  rw [add_zero] at hI
  have hc : Continuous fun t : ℂ => m.hfPoly t z := by
    unfold TEMedium.hfPoly; fun_prop
  refine ((hc.tendsto _).comp hI).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with ω hω
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  simp only [Function.comp, dispPoly_slowness m hω]
  field_simp

/-- **Lord–Shulman wavefronts are finite**: for `τ₀ > 0` the high-frequency slowness polynomial
has two real roots `0 < z₁ ≤ z₂`, i.e. both the quasi-elastic and the thermal wavefront travel at
finite speeds `1/√z₁ ≥ 1/√z₂`. -/
theorem hfPoly_roots (m : TEMedium) (h : m.IsAdmissible) (hτ : 0 < m.tau0) :
    ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ z₁ ≤ z₂ ∧
      ∀ z, m.hfPoly m.tau0 z = (m.M * m.K : ℝ) * (z - z₁) * (z - z₂) := by
  obtain ⟨hmu, hM, hr, hc, hK, hT, -⟩ := h
  have hM' : 0 < m.M := hM
  set A := m.M * m.K with hA
  set B := m.rho * m.K + m.tau0 * (m.rho * m.ce * m.M + m.gam ^ 2 * m.T0) with hB
  set C := m.rho ^ 2 * m.ce * m.tau0 with hC
  have hA0 : 0 < A := mul_pos hM' hK
  have hBp : 0 < B := by have := sq_nonneg m.gam; positivity
  have hCp : 0 < C := by positivity
  have hdisc : 0 ≤ B ^ 2 - 4 * A * C := by
    have : B ^ 2 - 4 * A * C ≥ (m.rho * m.K - m.tau0 * m.rho * m.ce * m.M) ^ 2 := by
      have hg : 0 ≤ m.tau0 * m.gam ^ 2 * m.T0 := by positivity
      have hb1 : 0 ≤ m.rho * m.K + m.tau0 * m.rho * m.ce * m.M := by positivity
      simp only [hA, hB, hC]
      nlinarith [mul_nonneg hb1 hg]
    linarith [sq_nonneg (m.rho * m.K - m.tau0 * m.rho * m.ce * m.M)]
  set q := Real.sqrt (B ^ 2 - 4 * A * C) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hdisc
  have hqB : q < B := by nlinarith
  refine ⟨(B - q) / (2 * A), (B + q) / (2 * A), by apply div_pos <;> linarith,
    by apply div_le_div_of_nonneg_right <;> linarith, fun z => ?_⟩
  have hfac := quadratic_factor (A := (A : ℂ)) (B := (B : ℂ)) (C := (C : ℂ)) (r := (q : ℂ))
    (ofReal_ne_zero.2 hA0.ne') (by exact_mod_cast hqq) z
  rw [TEMedium.hfPoly]
  have e1 : ((m.rho * m.K : ℝ) : ℂ) +
      (m.tau0 : ℂ) * ((m.rho * m.ce * m.M + m.gam ^ 2 * m.T0 : ℝ) : ℂ)
      = (B : ℂ) := by rw [hB]; push_cast; ring
  have e2 : ((m.rho ^ 2 * m.ce : ℝ) : ℂ) * (m.tau0 : ℂ) = (C : ℂ) := by rw [hC]; push_cast; ring
  rw [e1, e2, hfac]
  push_cast; ring

/-- **Fourier limit of the wavefronts** (`τ₀ = 0`): the slowness polynomial has the roots
`z = ρ/M` and `z = 0`; the thermal front has infinite speed (diffusion). -/
theorem hfPoly_fourier (m : TEMedium) (h : m.IsAdmissible) (z : ℂ) :
    m.hfPoly 0 z = 0 ↔ z = 0 ∨ z = (m.rho : ℂ) / m.M := by
  have hM : (m.M : ℂ) ≠ 0 := ofReal_ne_zero.2 (m.M_pos h).ne'
  have hK : (m.K : ℂ) ≠ 0 := ofReal_ne_zero.2 h.2.2.2.2.1.ne'
  have e : m.hfPoly 0 z = (m.K : ℂ) * z * ((m.M : ℂ) * z - m.rho) := by
    rw [TEMedium.hfPoly]; push_cast; ring
  rw [e, mul_eq_zero, mul_eq_zero, eq_div_iff hM]
  constructor
  · rintro ((h1 | h1) | h1)
    · exact absurd h1 hK
    · exact Or.inl h1
    · right; linear_combination h1
  · rintro (h1 | h1)
    · exact Or.inl (Or.inr h1)
    · right; linear_combination h1

/-! ## Classical (Fourier) limit `τ₀ → 0` -/

/-- The medium with relaxation time replaced by `t`. -/
def TEMedium.withTau (m : TEMedium) (t : ℝ) : TEMedium := { m with tau0 := t }

/-- At `τ₀ = 0` the Lord–Shulman relation is the classical coupled (Biot–Chadwick) relation
`(ρω² − Mζ)(iωρ c_E − Kζ) − iω γ² T₀ ζ = 0`. -/
theorem dispPoly_fourier (m : TEMedium) (ω : ℝ) (ζ : ℂ) :
    (m.withTau 0).dispPoly ω ζ = ((m.rho : ℂ) * (ω : ℂ) ^ 2 - m.M * ζ) *
      (I * ω * (m.rho * m.ce : ℝ) - m.K * ζ) - I * ω * (m.gam ^ 2 * m.T0 : ℝ) * ζ := by
  simp only [TEMedium.dispPoly, TEMedium.withTau, TEMedium.sfac, TEMedium.M]
  push_cast; ring

/-- **Classical limit**: as `τ₀ → 0`, the Lord–Shulman dispersion function converges to the
classical one, locally uniformly in `(ω, ζ)` (here: jointly continuous in `(τ₀, ω, ζ)`). -/
theorem tendsto_fourier (m : TEMedium) (ω : ℝ) (ζ : ℂ) :
    Tendsto (fun p : ℝ × ℝ × ℂ => (m.withTau p.1).dispPoly p.2.1 p.2.2) (𝓝 (0, ω, ζ))
      (𝓝 ((m.withTau 0).dispPoly ω ζ)) := by
  have hc : Continuous fun p : ℝ × ℝ × ℂ => (m.withTau p.1).dispPoly p.2.1 p.2.2 := by
    simp only [TEMedium.dispPoly, TEMedium.withTau, TEMedium.sfac, TEMedium.M]
    fun_prop
  exact hc.tendsto _

/-- In the classical limit the Vieta data are continuous in `τ₀`: the recovered sum and product
of the two modes converge to the Fourier values. -/
theorem tendsto_vieta_fourier (m : TEMedium) (ω : ℝ) :
    Tendsto (fun t : ℝ => ((ω : ℂ) ^ 2 / (m.withTau t).vP2 +
        (m.withTau t).sfac ω * (1 + (m.withTau t).eps) / (m.withTau t).kap,
        (ω : ℂ) ^ 2 * (m.withTau t).sfac ω / ((m.withTau t).vP2 * (m.withTau t).kap)))
      (𝓝 0) (𝓝 ((ω : ℂ) ^ 2 / m.vP2 + I * ω * (1 + m.eps) / m.kap,
        (ω : ℂ) ^ 2 * (I * ω) / (m.vP2 * m.kap))) := by
  have hs : Tendsto (fun t : ℝ => (m.withTau t).sfac ω) (𝓝 0) (𝓝 (I * ω)) := by
    have : Continuous fun t : ℝ => (m.withTau t).sfac ω := by
      simp only [TEMedium.withTau, TEMedium.sfac]; fun_prop
    simpa [TEMedium.withTau, TEMedium.sfac] using this.tendsto 0
  simp only [TEMedium.withTau] at hs ⊢
  exact ((tendsto_const_nhds.add ((hs.mul tendsto_const_nhds).div_const _)).prodMk_nhds
    ((tendsto_const_nhds.mul hs).div_const _))

/-! ## Low-frequency regime: diffusive thermal mode, adiabatic P speed -/

/-- **Low-frequency limits** (any `τ₀ ≥ 0`): for any root pair ordered by modulus
(`|ζ₁| ≤ |ζ₂|`), as `ω → 0⁺` the thermal mode is **diffusive**, `k_T²/(iω) → (1 + ε)/κ`, and the
quasi-elastic mode travels at the **adiabatic** speed, `k_P²/ω² → 1/(v²(1 + ε))`, i.e.
`v_ad² = (M + γ²T₀/(ρ c_E))/ρ`. -/
theorem tendsto_lowFrequency (m : TEMedium) (h : m.IsAdmissible) (ζ₁ ζ₂ : ℝ → ℂ)
    (hf : ∀ ω, 0 < ω → ∀ ζ, m.dispPoly ω ζ = (m.M * m.K : ℝ) * (ζ - ζ₁ ω) * (ζ - ζ₂ ω))
    (hord : ∀ ω, 0 < ω → ‖ζ₁ ω‖ ≤ ‖ζ₂ ω‖) :
    Tendsto (fun ω : ℝ => ζ₂ ω / (I * ω)) (𝓝[>] 0) (𝓝 ((1 + m.eps) / m.kap : ℝ)) ∧
      Tendsto (fun ω : ℝ => ζ₁ ω / (ω : ℂ) ^ 2) (𝓝[>] 0)
        (𝓝 (1 / (m.vP2 * (1 + m.eps)) : ℝ)) := by
  obtain ⟨-, hM, hr, hc, hK, hT, -⟩ := id h
  have hv : 0 < m.vP2 := div_pos hM hr
  have hk : 0 < m.kap := div_pos hK (mul_pos hr hc)
  have heps : 0 ≤ m.eps := by
    have hM' : 0 < m.M := hM
    unfold TEMedium.eps; have := sq_nonneg m.gam; positivity
  set a : ℝ → ℂ := fun ω => ζ₂ ω / (I * ω) with ha
  set b : ℝ → ℂ := fun ω => ζ₁ ω / (ω : ℂ) ^ 2 with hb
  set R : ℝ → ℂ := fun ω => -(I * ω) / m.vP2 + (1 - I * m.tau0 * ω) * (1 + m.eps) / m.kap with hR
  set c : ℝ → ℂ := fun ω => (1 - I * m.tau0 * ω) / (m.vP2 * m.kap) with hcdef
  have hv' : (m.vP2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hv.ne'
  have hk' : (m.kap : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have key : ∀ ω, 0 < ω → a ω = R ω + I * ((ω : ℂ) * b ω) ∧ a ω * b ω = c ω ∧
      ‖(ω : ℂ) * b ω‖ ≤ ‖a ω‖ := by
    intro ω hω
    have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω.ne'
    obtain ⟨hs, hp⟩ := vieta_normalized m h ω (hf ω hω)
    simp only [TEMedium.sfac] at hs hp
    refine ⟨?_, ?_, ?_⟩
    · simp only [ha, hb, hR]
      have e2 : ζ₂ ω = (ω : ℂ) ^ 2 / m.vP2 + (I * ω + m.tau0 * (ω : ℂ) ^ 2) * (1 + m.eps) / m.kap
          - ζ₁ ω := by linear_combination hs
      rw [e2]; field_simp; ring_nf; rw [I_sq]; ring
    · have hI3 : I * (ω : ℂ) ^ 3 ≠ 0 := mul_ne_zero I_ne_zero (pow_ne_zero _ hω')
      apply mul_right_cancel₀ hI3
      have e1 : a ω * b ω * (I * (ω : ℂ) ^ 3) = ζ₁ ω * ζ₂ ω := by
        simp only [ha, hb]; field_simp
      rw [e1, hp]; simp only [hcdef]; field_simp
      linear_combination ((ω : ℂ) * m.tau0) * I_sq
    · have h1 := hord ω hω
      simp only [ha, hb, norm_mul, norm_div, norm_pow, norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hω] at h1 ⊢
      rw [show ω * (‖ζ₁ ω‖ / ω ^ 2) = ‖ζ₁ ω‖ / ω by field_simp]
      exact div_le_div_of_nonneg_right h1 hω.le
  have hRt : Tendsto R (𝓝[>] 0) (𝓝 (((1 + m.eps) / m.kap : ℝ) : ℂ)) := by
    have hcR : Continuous R := by simp only [hR]; fun_prop
    have := (hcR.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hR] using this
  have hct : Tendsto c (𝓝[>] 0) (𝓝 (1 / (m.vP2 * m.kap) : ℂ)) := by
    have hcc : Continuous c := by simp only [hcdef]; fun_prop
    have := (hcc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hcdef] using this
  have he : Tendsto (fun ω : ℝ => (ω : ℂ) * b ω) (𝓝[>] 0) (𝓝 0) := by
    have hbd : Tendsto (fun ω : ℝ => Real.sqrt (ω * ‖c ω‖)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ω : ℝ => ω * ‖c ω‖) (𝓝[>] 0) (𝓝 (0 * ‖(1 / (m.vP2 * m.kap) : ℂ)‖)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hct.norm
      rw [zero_mul] at h0
      simpa using h0.sqrt
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    obtain ⟨-, hab, hle⟩ := key ω hω
    apply Real.le_sqrt_of_sq_le
    calc ‖(ω : ℂ) * b ω‖ ^ 2 = ‖(ω : ℂ) * b ω‖ * ‖(ω : ℂ) * b ω‖ := sq _
      _ ≤ ‖(ω : ℂ) * b ω‖ * ‖a ω‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ω * ‖c ω‖ := by
        rw [← hab, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hω]; ring
  have hat : Tendsto a (𝓝[>] 0) (𝓝 (((1 + m.eps) / m.kap : ℝ) : ℂ)) := by
    have := hRt.add (he.const_mul I)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    exact (key ω hω).1.symm
  refine ⟨hat, ?_⟩
  have hne : (((1 + m.eps) / m.kap : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (div_pos (by linarith) hk).ne'
  have := hct.div hat hne
  have hlim : (1 / (m.vP2 * m.kap) : ℂ) / (((1 + m.eps) / m.kap : ℝ) : ℂ) =
      ((1 / (m.vP2 * (1 + m.eps)) : ℝ) : ℂ) := by
    have h1e : (1 + (m.eps : ℂ)) ≠ 0 := by
      have : (1 + m.eps : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    push_cast; field_simp
  rw [hlim] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  obtain ⟨-, hab, -⟩ := key ω hω
  have ha0 : a ω ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hab
    have : c ω ≠ 0 := by
      simp only [hcdef]
      refine div_ne_zero ?_ (mul_ne_zero hv' hk')
      intro h1; have := congrArg Complex.re h1; simp at this
    exact this hab.symm
  rw [Pi.div_apply, ← hab]; field_simp

end MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D
