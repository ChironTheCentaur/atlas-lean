/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Acoustic–Elastodynamic Fluid–Solid Tomography in 3D

Track O, rung O2. An inviscid compressible fluid (density `ρf`, bulk modulus `κf`) fills
`x₂ < 0`; an isotropic elastic solid (density `ρ`, Lamé moduli `λ`, `μ`) fills `x₂ > 0`. A unit
plane pressure wave with horizontal wavenumber `ξ` (incidence plane `x₀x₂`; any incidence
direction is rotated into it) hits the interface `x₂ = 0`.

## Conventions (pinned)

Time factor `e^{-iωt}`; plane waves `e^{i K·x}` with complex wave vectors. Vertical wavenumbers
are principal square roots `q = (k² − ξ²)^{1/2}` (`csqrt`), so post-critical waves are
evanescent away from the interface. Fluid displacement `u = ∇p/(ρf ω²)`; solid displacement from
Helmholtz potentials `u = ∇Φ + ∇×(Ψ e₁)` with `Φ = A e^{iK_P·x}`, `Ψ = B e^{iK_S·x}`. All
derivatives are genuine coordinate derivatives along lines (`pd`), in all three coordinates.

## Main results

* `helmholtz_pressure`, `navier_solidDisp`: the fluid field solves `Δp + k_f² p = 0`, the solid
  field solves the 3D Navier equation `μΔu + (λ+μ)∇(∇·u) + ρω²u = 0` everywhere.
* `interface_iff`: **well-posedness of the transmission problem.** Continuity of normal
  displacement, `σ₂₂ = −p` and `σ₂₀ = σ₂₁ = 0` on the whole plane `x₂ = 0` hold iff
  `(R, A, B) = (refl, transP, transS)`, with
  `R = (μ D q_f − ρf ω² k_S² q_P)/Δ`, `A = 2 q_f (k_S² − 2ξ²)/Δ`, `B = 4 ξ q_P q_f/Δ`,
  `D = (k_S² − 2ξ²)² + 4ξ² q_P q_S` (Rayleigh function), `Δ = μ D q_f + ρf ω² k_S² q_P ≠ 0`.
* `transS_eq_zero_iff`: P→SV **mode conversion** happens exactly at oblique incidence (`q_P ≠ 0`).
* `energy_balance`: at pre-critical incidence
  `|R|² + (ρf ω² μ k_S²/q_f)(q_P |A|² + q_S |B|²) = 1` (`energy_identity` holds at all angles in
  the complex-bilinear form).
* `normal_incidence_shear_invisible`, `normal_incidence_not_identifiable`: at normal incidence
  `(R, A, B)` depend on `(λ, μ)` only through `λ + 2μ`, so `μ` (hence `λ`) is **not
  identifiable**; `normal_reflection_impedance_only`: `R` alone sees only the impedance `ρ c_P`.
* `recovery`, `lame_density_unique`: from **one oblique experiment** the probe `(ω, ρf, κf, ξ)`
  and the data `(R, A, B)` give `μ`, `ρ`, `λ` in closed form (`recMu`, `recRho`, `recLam`), when
  `Δ ≠ 0`, `A ≠ 0`, `B ≠ 0`, `1 + R ≠ 0`; `recoverable_of_precritical` shows these hold at every
  pre-critical oblique angle with `k_S² ≠ 2ξ²`, and `exists_recoverable` that such angles exist.
* `fluid_solid_tomography`: capstone.

## Scope (honest)

Identifiability needs the **transmitted** amplitudes `A`, `B` (solid-side receivers): fluid-side
reflection data at a single angle is one complex number and cannot give three moduli (at normal
incidence it gives only `ρ c_P`, proved). Not attacked: recovery from reflection data `R(ξ)` over
many angles alone; heterogeneous media and the volumetric (Born) P/S mode-conversion amplitude;
the fluid–solid Green function and layer potentials; non-planar interfaces; Scholte/Stoneley
interface waves (zeros of `Δ`); stability estimates.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D

open Complex

/-- Euclidean 3-space; coordinates `x 0`, `x 1` horizontal, `x 2` vertical. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate derivative along the line `t ↦ x + t eₗ`. -/
def pd (l : Fin 3) (f : E3 → ℂ) (x : E3) : ℂ :=
  deriv (fun t : ℝ => f (x + t • EuclideanSpace.single l (1 : ℝ))) 0

/-- Complex plane-wave phase `e^{i K·x}` (complex bilinear, `K` may be complex). -/
def cphase (K : Fin 3 → ℂ) (x : E3) : ℂ := exp (I * ∑ l, K l * (x l : ℂ))

theorem hasDerivAt_cphase_line (l : Fin 3) (c : ℂ) (K : Fin 3 → ℂ) (x : E3) :
    HasDerivAt (fun t : ℝ => c * cphase K (x + t • EuclideanSpace.single l (1 : ℝ)))
      (I * K l * c * cphase K x) 0 := by
  have hfun : (fun t : ℝ => c * cphase K (x + t • EuclideanSpace.single l (1 : ℝ))) =
      fun t : ℝ => c * exp (I * ∑ m, K m * (x m : ℂ) + I * K l * (t : ℂ)) := by
    funext t
    fin_cases l <;> simp [cphase, Fin.sum_univ_three, EuclideanSpace.single] <;> ring_nf <;> simp
  have hd : HasDerivAt
      (fun t : ℝ => c * exp (I * ∑ m, K m * (x m : ℂ) + I * K l * (t : ℂ)))
      (c * (exp (I * ∑ m, K m * (x m : ℂ) + I * K l * ((0 : ℝ) : ℂ)) *
        (I * K l * ((1 : ℝ) : ℂ)))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (I * K l)).const_add
      (I * ∑ m, K m * (x m : ℂ))).cexp.const_mul c
  rw [hfun]
  convert hd using 1
  simp [cphase]; ring

/-- `∂ₗ (c₁ e^{iK₁·x} + c₂ e^{iK₂·x}) = i K₁ₗ c₁ e^{iK₁·x} + i K₂ₗ c₂ e^{iK₂·x}`. -/
theorem pd_two (l : Fin 3) (c₁ c₂ : ℂ) (K₁ K₂ : Fin 3 → ℂ) (x : E3) :
    pd l (fun y => c₁ * cphase K₁ y + c₂ * cphase K₂ y) x =
      (I * K₁ l * c₁) * cphase K₁ x + (I * K₂ l * c₂) * cphase K₂ x :=
  ((hasDerivAt_cphase_line l c₁ K₁ x).add (hasDerivAt_cphase_line l c₂ K₂ x)).deriv

/-- First derivative of a superposition with an explicit factor `i` (no `i²` left over). -/
theorem pd_two_I (l : Fin 3) (a₁ a₂ : ℂ) (K₁ K₂ : Fin 3 → ℂ) (x : E3) :
    pd l (fun y => (I * a₁) * cphase K₁ y + (I * a₂) * cphase K₂ y) x =
      (-(K₁ l * a₁)) * cphase K₁ x + (-(K₂ l * a₂)) * cphase K₂ x := by
  rw [pd_two]; ring_nf; rw [I_sq]; ring

/-- Second derivative of a superposition of two complex plane waves. -/
theorem pd_pd_two (m l : Fin 3) (c₁ c₂ : ℂ) (K₁ K₂ : Fin 3 → ℂ) (x : E3) :
    pd m (fun y => pd l (fun z => c₁ * cphase K₁ z + c₂ * cphase K₂ z) y) x =
      (-(K₁ m * K₁ l * c₁)) * cphase K₁ x + (-(K₂ m * K₂ l * c₂)) * cphase K₂ x := by
  have : (fun y => pd l (fun z => c₁ * cphase K₁ z + c₂ * cphase K₂ z) y) =
      fun y => (I * (K₁ l * c₁)) * cphase K₁ y + (I * (K₂ l * c₂)) * cphase K₂ y := by
    funext y; rw [pd_two]; ring
  rw [this, pd_two_I]; ring

/-! ### The configuration -/

/-- Fluid–solid configuration: angular frequency `ω`, fluid density `ρf` and bulk modulus `κf`
(fluid in `x₂ < 0`), solid density `ρ` and Lamé moduli `lam`, `mu` (solid in `x₂ > 0`), and the
horizontal wavenumber `ξ` (Snell invariant; the incidence plane is the `x₀x₂`-plane). -/
structure Config where
  /-- angular frequency -/
  ω : ℝ
  /-- fluid density -/
  ρf : ℝ
  /-- fluid bulk modulus -/
  κf : ℝ
  /-- solid density -/
  ρ : ℝ
  /-- first Lamé modulus -/
  lam : ℝ
  /-- shear modulus -/
  mu : ℝ
  /-- horizontal wavenumber -/
  ξ : ℝ

/-- Physical (lossless, strongly elliptic) parameters. -/
def Config.Physical (S : Config) : Prop :=
  0 < S.ω ∧ 0 < S.ρf ∧ 0 < S.κf ∧ 0 < S.ρ ∧ 0 < S.mu ∧ 0 < S.lam + 2 * S.mu

/-- Principal square root `z^{1/2}` (`Re ≥ 0`; `Im > 0` on the negative axis, so the
post-critical waves below decay away from the interface). -/
def csqrt (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

theorem sq_csqrt (z : ℂ) : csqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp [csqrt]
  · rw [csqrt, sq, ← cpow_add _ _ hz]; norm_num

/-- Fluid wavenumber squared `k_f² = ρf ω² / κf`. -/
def kf2 (S : Config) : ℝ := S.ρf * S.ω ^ 2 / S.κf
/-- P wavenumber squared `k_P² = ρ ω² / (λ + 2μ)`. -/
def kP2 (S : Config) : ℝ := S.ρ * S.ω ^ 2 / (S.lam + 2 * S.mu)
/-- S wavenumber squared `k_S² = ρ ω² / μ`. -/
def kS2 (S : Config) : ℝ := S.ρ * S.ω ^ 2 / S.mu

/-- Vertical fluid wavenumber `q_f = (k_f² − ξ²)^{1/2}`. -/
def qf (S : Config) : ℂ := csqrt ((kf2 S - S.ξ ^ 2 : ℝ) : ℂ)
/-- Vertical P wavenumber `q_P = (k_P² − ξ²)^{1/2}`. -/
def qP (S : Config) : ℂ := csqrt ((kP2 S - S.ξ ^ 2 : ℝ) : ℂ)
/-- Vertical S wavenumber `q_S = (k_S² − ξ²)^{1/2}`. -/
def qS (S : Config) : ℂ := csqrt ((kS2 S - S.ξ ^ 2 : ℝ) : ℂ)

theorem qf_sq (S : Config) : qf S ^ 2 = (kf2 S : ℂ) - (S.ξ : ℂ) ^ 2 := by
  rw [qf, sq_csqrt]; push_cast; ring

theorem qP_sq (S : Config) : qP S ^ 2 = (kP2 S : ℂ) - (S.ξ : ℂ) ^ 2 := by
  rw [qP, sq_csqrt]; push_cast; ring

theorem qS_sq (S : Config) : qS S ^ 2 = (kS2 S : ℂ) - (S.ξ : ℂ) ^ 2 := by
  rw [qS, sq_csqrt]; push_cast; ring

/-- P dispersion: `(λ + 2μ)(ξ² + q_P²) = ρω²`. -/
theorem dispersion_P (S : Config) (h : S.lam + 2 * S.mu ≠ 0) :
    ((S.lam : ℂ) + 2 * S.mu) * ((S.ξ : ℂ) ^ 2 + qP S ^ 2) = S.ρ * S.ω ^ 2 := by
  have h' : ((S.lam : ℂ) + 2 * S.mu) ≠ 0 := by exact_mod_cast h
  rw [qP_sq, kP2]; push_cast; field_simp; ring

/-- S dispersion: `μ (ξ² + q_S²) = ρω²`. -/
theorem dispersion_S (S : Config) (h : S.mu ≠ 0) :
    (S.mu : ℂ) * ((S.ξ : ℂ) ^ 2 + qS S ^ 2) = S.ρ * S.ω ^ 2 := by
  have h' : (S.mu : ℂ) ≠ 0 := by exact_mod_cast h
  rw [qS_sq, kS2]; push_cast; field_simp; ring

/-- `μ k_S² = ρω²`. -/
theorem mu_kS2 (S : Config) (h : S.mu ≠ 0) : (S.mu : ℂ) * kS2 S = S.ρ * S.ω ^ 2 := by
  have h' : (S.mu : ℂ) ≠ 0 := by exact_mod_cast h
  rw [kS2]; push_cast; field_simp

/-! ### The fields -/

/-- Incident wave vector `(ξ, 0, q_f)` (up-going in the fluid). -/
def Kin (S : Config) : Fin 3 → ℂ := ![(S.ξ : ℂ), 0, qf S]
/-- Reflected wave vector `(ξ, 0, −q_f)`. -/
def Kref (S : Config) : Fin 3 → ℂ := ![(S.ξ : ℂ), 0, -qf S]
/-- Transmitted P wave vector `(ξ, 0, q_P)`. -/
def KP (S : Config) : Fin 3 → ℂ := ![(S.ξ : ℂ), 0, qP S]
/-- Transmitted S wave vector `(ξ, 0, q_S)`. -/
def KS (S : Config) : Fin 3 → ℂ := ![(S.ξ : ℂ), 0, qS S]
/-- SV polarization `(−q_S, 0, ξ)`, orthogonal to `KS` (the in-plane shear wave). -/
def svPol (S : Config) : Fin 3 → ℂ := ![-qS S, 0, (S.ξ : ℂ)]

/-- Fluid pressure: unit incident wave plus reflected wave of amplitude `R`. -/
def pressure (S : Config) (R : ℂ) (x : E3) : ℂ :=
  1 * cphase (Kin S) x + R * cphase (Kref S) x

/-- Fluid displacement `u = ∇p / (ρf ω²)` (Euler's equation `−ρf ω² u = −∇p`). -/
def fluidDisp (S : Config) (R : ℂ) (x : E3) (j : Fin 3) : ℂ :=
  pd j (pressure S R) x / ((S.ρf : ℂ) * (S.ω : ℂ) ^ 2)

/-- Solid displacement `u = ∇Φ + ∇×(Ψ e₁)` with `Φ = A e^{iK_P·x}`, `Ψ = B e^{iK_S·x}`:
`u = i A K_P e^{iK_P·x} + i B (−q_S, 0, ξ) e^{iK_S·x}`. -/
def solidDisp (S : Config) (A B : ℂ) (x : E3) (j : Fin 3) : ℂ :=
  (I * (A * KP S j)) * cphase (KP S) x + (I * (B * svPol S j)) * cphase (KS S) x

/-- Helmholtz operator `Δp + k² p`. -/
def helmholtz (k2 : ℂ) (p : E3 → ℂ) (x : E3) : ℂ :=
  ∑ l, pd l (fun y => pd l p y) x + k2 * p x

/-- Frequency-domain (time factor `e^{-iωt}`) Navier operator
`(L u)_j = μ Δu_j + (λ+μ) ∂_j (∇·u) + ρω² u_j`. -/
def navier (S : Config) (u : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  (S.mu : ℂ) * ∑ l, pd l (fun y => pd l (fun z => u z j) y) x +
    ((S.lam : ℂ) + S.mu) * ∑ l, pd j (fun y => pd l (fun z => u z l) y) x +
      (S.ρ : ℂ) * (S.ω : ℂ) ^ 2 * u x j

/-- Isotropic Hooke stress `σ_jl = λ (∇·u) δ_jl + μ (∂_j u_l + ∂_l u_j)`. -/
def stress (S : Config) (u : E3 → Fin 3 → ℂ) (x : E3) (j l : Fin 3) : ℂ :=
  (S.lam : ℂ) * (∑ m, pd m (fun y => u y m) x) * (if j = l then 1 else 0) +
    (S.mu : ℂ) * (pd j (fun y => u y l) x + pd l (fun y => u y j) x)

theorem pd_pressure (S : Config) (R : ℂ) (l : Fin 3) (x : E3) :
    pd l (pressure S R) x =
      (I * Kin S l * 1) * cphase (Kin S) x + (I * Kref S l * R) * cphase (Kref S) x :=
  pd_two l 1 R (Kin S) (Kref S) x

theorem pd_pd_pressure (S : Config) (R : ℂ) (l : Fin 3) (x : E3) :
    pd l (fun y => pd l (pressure S R) y) x =
      (-(Kin S l * Kin S l * 1)) * cphase (Kin S) x +
        (-(Kref S l * Kref S l * R)) * cphase (Kref S) x :=
  pd_pd_two l l 1 R (Kin S) (Kref S) x

/-- The fluid pressure solves the Helmholtz equation `Δp + k_f² p = 0` in all of `ℝ³`. -/
theorem helmholtz_pressure (S : Config) (R : ℂ) (x : E3) :
    helmholtz (kf2 S) (pressure S R) x = 0 := by
  have h := qf_sq S
  simp only [helmholtz, pd_pd_pressure, Fin.sum_univ_three, pressure]
  set e₁ := cphase (Kin S) x
  set e₂ := cphase (Kref S) x
  simp only [Kin, Kref, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-(e₁ + R * e₂)) * h

/-- The solid displacement solves the Navier equation `L u = 0` in all of `ℝ³`, for every pair
of potential amplitudes `(A, B)`. -/
theorem navier_solidDisp (S : Config) (hM : S.lam + 2 * S.mu ≠ 0) (hmu : S.mu ≠ 0)
    (A B : ℂ) (x : E3) (j : Fin 3) : navier S (solidDisp S A B) x j = 0 := by
  have hP := dispersion_P S hM
  have hS := dispersion_S S hmu
  simp only [navier, solidDisp, pd_two_I, pd_two, Fin.sum_univ_three]
  set eP := cphase (KP S) x
  set eS := cphase (KS S) x
  fin_cases j <;>
  simp only [KP, KS, svPol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (-(I * A * S.ξ * eP)) * hP + (-(I * B * (-qS S) * eS)) * hS
  · ring
  · linear_combination (-(I * A * qP S * eP)) * hP + (-(I * B * S.ξ * eS)) * hS

/-! ### Interface conditions and the transmission system -/

/-- Fluid–solid interface conditions on the plane `x₂ = 0`: the normal displacement is
continuous, the normal traction balances the fluid pressure, and both tangential tractions of
the solid vanish (an inviscid fluid carries no shear). -/
def InterfaceConditions (S : Config) (R A B : ℂ) : Prop :=
  ∀ x : E3, x 2 = 0 →
    solidDisp S A B x 2 = fluidDisp S R x 2 ∧
    stress S (solidDisp S A B) x 2 2 = -pressure S R x ∧
    stress S (solidDisp S A B) x 2 0 = 0 ∧
    stress S (solidDisp S A B) x 2 1 = 0

/-- The reduced `3 × 3` transmission system for `(R, A, B)`. -/
def TransmissionSystem (S : Config) (R A B : ℂ) : Prop :=
  (S.ρf : ℂ) * S.ω ^ 2 * (qP S * A + S.ξ * B) = qf S * (1 - R) ∧
  (S.mu : ℂ) * (((kS2 S : ℂ) - 2 * S.ξ ^ 2) * A + 2 * S.ξ * qS S * B) = 1 + R ∧
  2 * S.ξ * qP S * A = ((kS2 S : ℂ) - 2 * S.ξ ^ 2) * B

/-- On the interface every phase `(a, 0, q)` reduces to `e^{i a x₀}`. -/
theorem cphase_plane (a q : ℂ) (x : E3) (hx : x 2 = 0) :
    cphase ![a, 0, q] x = exp (I * (a * x 0)) := by
  simp [cphase, Fin.sum_univ_three, hx]

theorem interface_point_iff (S : Config) (hρf : S.ρf ≠ 0) (hω : S.ω ≠ 0) (hmu : S.mu ≠ 0)
    (hM : S.lam + 2 * S.mu ≠ 0) (R A B : ℂ) (x : E3) (hx : x 2 = 0) :
    (solidDisp S A B x 2 = fluidDisp S R x 2 ∧
      stress S (solidDisp S A B) x 2 2 = -pressure S R x ∧
      stress S (solidDisp S A B) x 2 0 = 0 ∧
      stress S (solidDisp S A B) x 2 1 = 0) ↔ TransmissionSystem S R A B := by
  have hP := dispersion_P S hM
  have hS := qS_sq S
  have hk := mu_kS2 S hmu
  simp only [solidDisp, fluidDisp, stress, pressure, pd_two_I, pd_pressure, Fin.sum_univ_three]
  simp only [Kin, Kref, KP, KS, svPol, cphase_plane _ _ x hx, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  set e := exp (I * ((S.ξ : ℂ) * (x 0 : ℂ)))
  have he : e ≠ 0 := exp_ne_zero _
  have hd : (S.ρf : ℂ) * (S.ω : ℂ) ^ 2 ≠ 0 := by
    have : (S.ρf : ℂ) ≠ 0 := by exact_mod_cast hρf
    have : (S.ω : ℂ) ≠ 0 := by exact_mod_cast hω
    positivity
  have hIe : I * e ≠ 0 := mul_ne_zero I_ne_zero he
  simp only [TransmissionSystem, mul_one, mul_neg, neg_mul, neg_neg, mul_zero, neg_zero, zero_mul,
    add_zero, ↓reduceIte, one_mul, neg_add_rev, Fin.isValue, Fin.reduceEq, zero_add, mul_eq_zero,
    ofReal_eq_zero, and_true]
  rw [or_iff_right hmu, eq_div_iff hd]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mul_left_cancel₀ hIe ?_, mul_left_cancel₀ he ?_, mul_left_cancel₀ he ?_⟩
    · linear_combination h1
    · linear_combination (-1 : ℂ) * h2 - (A * e) * hP + (A * e) * hk
    · linear_combination (-1 : ℂ) * h3 + (B * e) * hS
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (I * e) * h1
    · linear_combination (-e) * h2 - (A * e) * hP + (A * e) * hk
    · linear_combination (-e) * h3 + (B * e) * hS

/-- The interface conditions hold (on the whole plane) iff the reduced system holds. -/
theorem interface_iff_system (S : Config) (hρf : S.ρf ≠ 0) (hω : S.ω ≠ 0) (hmu : S.mu ≠ 0)
    (hM : S.lam + 2 * S.mu ≠ 0) (R A B : ℂ) :
    InterfaceConditions S R A B ↔ TransmissionSystem S R A B := by
  constructor
  · intro h
    exact (interface_point_iff S hρf hω hmu hM R A B 0 (by simp)).1 (h 0 (by simp))
  · intro h x hx
    exact (interface_point_iff S hρf hω hmu hM R A B x hx).2 h

/-! ### The explicit solution -/

/-- `k_S² − 2ξ²`. -/
def shearFactor (S : Config) : ℂ := (kS2 S : ℂ) - 2 * (S.ξ : ℂ) ^ 2

/-- Rayleigh function `D = (k_S² − 2ξ²)² + 4ξ² q_P q_S`. -/
def rayleighD (S : Config) : ℂ := shearFactor S ^ 2 + 4 * (S.ξ : ℂ) ^ 2 * qP S * qS S

/-- Determinant of the transmission system (up to the factor `−1`):
`Δ = μ D q_f + ρf ω² k_S² q_P`. -/
def transDet (S : Config) : ℂ :=
  (S.mu : ℂ) * rayleighD S * qf S + S.ρf * S.ω ^ 2 * kS2 S * qP S

/-- Pressure reflection coefficient `R = (μ D q_f − ρf ω² k_S² q_P) / Δ`. -/
def refl (S : Config) : ℂ :=
  ((S.mu : ℂ) * rayleighD S * qf S - S.ρf * S.ω ^ 2 * kS2 S * qP S) / transDet S

/-- Transmitted P potential amplitude `A = 2 q_f (k_S² − 2ξ²) / Δ`. -/
def transP (S : Config) : ℂ := 2 * qf S * shearFactor S / transDet S

/-- Transmitted (mode-converted) SV potential amplitude `B = 4 ξ q_P q_f / Δ`. -/
def transS (S : Config) : ℂ := 4 * S.ξ * qP S * qf S / transDet S

/-- The reduced system has the unique solution `(refl, transP, transS)` when `Δ ≠ 0`. -/
theorem system_iff (S : Config) (hΔ : transDet S ≠ 0) (R A B : ℂ) :
    TransmissionSystem S R A B ↔ R = refl S ∧ A = transP S ∧ B = transS S := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [refl, eq_div_iff hΔ]
      simp only [transDet, rayleighD, shearFactor]
      linear_combination ((kS2 S : ℂ) ^ 2 * S.mu - 4 * kS2 S * S.mu * S.ξ ^ 2 +
          4 * qP S * qS S * S.mu * S.ξ ^ 2 + 4 * S.mu * S.ξ ^ 4) * h1 +
        (-(kS2 S : ℂ) * qP S * S.ρf * S.ω ^ 2) * h2 +
        ((kS2 S : ℂ) * S.mu * S.ξ * S.ρf * S.ω ^ 2 - 2 * qP S * qS S * S.mu * S.ξ * S.ρf * S.ω ^ 2 -
          2 * S.mu * S.ξ ^ 3 * S.ρf * S.ω ^ 2) * h3
    · rw [transP, eq_div_iff hΔ]
      simp only [transDet, rayleighD, shearFactor]
      linear_combination ((kS2 S : ℂ) - 2 * S.ξ ^ 2) * h1 +
        ((kS2 S : ℂ) * qf S - 2 * qf S * S.ξ ^ 2) * h2 +
        (2 * qS S * qf S * S.mu * S.ξ + S.ξ * S.ρf * S.ω ^ 2) * h3
    · rw [transS, eq_div_iff hΔ]
      simp only [transDet, rayleighD, shearFactor]
      linear_combination (2 * qP S * S.ξ) * h1 + (2 * qP S * qf S * S.ξ) * h2 +
        (-(kS2 S : ℂ) * qf S * S.mu - qP S * S.ρf * S.ω ^ 2 + 2 * qf S * S.mu * S.ξ ^ 2) * h3
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [refl, transP, transS]
      field_simp
      simp only [transDet, rayleighD, shearFactor]
      ring
    · simp only [refl, transP, transS]
      field_simp
      simp only [transDet, rayleighD, shearFactor]
      ring
    · simp only [transP, transS]
      field_simp
      simp only [shearFactor]
      ring

/-- **Well-posedness of the plane-wave fluid–solid transmission problem.** For physical
parameters and `Δ ≠ 0`, the interface conditions on `x₂ = 0` hold iff
`(R, A, B) = (refl, transP, transS)`. -/
theorem interface_iff (S : Config) (hS : S.Physical) (hΔ : transDet S ≠ 0) (R A B : ℂ) :
    InterfaceConditions S R A B ↔ R = refl S ∧ A = transP S ∧ B = transS S := by
  obtain ⟨hω, hρf, -, -, hmu, hM⟩ := hS
  rw [interface_iff_system S hρf.ne' hω.ne' hmu.ne' hM.ne', system_iff S hΔ]

/-! ### Mode conversion -/

/-- **P→SV mode conversion.** The transmitted shear amplitude vanishes iff the incidence is
normal (`ξ = 0`) or `q_P = 0` (grazing P incidence). -/
theorem transS_eq_zero_iff (S : Config) (hΔ : transDet S ≠ 0) (hqf : qf S ≠ 0) :
    transS S = 0 ↔ S.ξ = 0 ∨ qP S = 0 := by
  simp [transS, hΔ, hqf]

/-- `1 + R = 2 μ D q_f / Δ`. -/
theorem one_add_refl (S : Config) (hΔ : transDet S ≠ 0) :
    1 + refl S = 2 * S.mu * rayleighD S * qf S / transDet S := by
  rw [refl, eq_div_iff hΔ, add_mul, div_mul_cancel₀ _ hΔ, transDet]; ring

/-! ### Pre-critical incidence: real amplitudes and energy balance -/

theorem csqrt_ofReal {r : ℝ} (hr : 0 ≤ r) : csqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [csqrt, Real.sqrt_eq_rpow, ofReal_cpow hr]; push_cast; ring_nf

/-- Pre-critical incidence: `ξ²` below all three squared wavenumbers (all waves propagate). -/
def Config.Precritical (S : Config) : Prop :=
  S.ξ ^ 2 < kf2 S ∧ S.ξ ^ 2 < kP2 S ∧ S.ξ ^ 2 < kS2 S

/-- Energy identity (all incidences): `q_f (1 − R²) = ρf ω² μ k_S² (q_P A² + q_S B²)`. -/
theorem energy_identity (S : Config) (hΔ : transDet S ≠ 0) :
    qf S * (1 - refl S ^ 2) =
      S.ρf * S.ω ^ 2 * S.mu * kS2 S * (qP S * transP S ^ 2 + qS S * transS S ^ 2) := by
  simp only [refl, transP, transS]
  field_simp
  simp only [transDet, rayleighD, shearFactor]
  ring

theorem transDet_pos_of_precritical (S : Config) (hS : S.Physical) (hpre : S.Precritical) :
    0 < (transDet S).re ∧ (transDet S).im = 0 := by
  obtain ⟨hω, hρf, -, -, hmu, -⟩ := hS
  obtain ⟨hf, hP, hS⟩ := hpre
  have ef : qf S = (Real.sqrt (kf2 S - S.ξ ^ 2) : ℂ) := by
    rw [qf, csqrt_ofReal (by linarith)]
  have eP : qP S = (Real.sqrt (kP2 S - S.ξ ^ 2) : ℂ) := by
    rw [qP, csqrt_ofReal (by linarith)]
  have eS : qS S = (Real.sqrt (kS2 S - S.ξ ^ 2) : ℂ) := by
    rw [qS, csqrt_ofReal (by linarith)]
  have a := Real.sqrt_pos.2 (by linarith : 0 < kf2 S - S.ξ ^ 2)
  have b := Real.sqrt_pos.2 (by linarith : 0 < kP2 S - S.ξ ^ 2)
  have c := Real.sqrt_pos.2 (by linarith : 0 < kS2 S - S.ξ ^ 2)
  have hk : 0 < kS2 S := by nlinarith
  set ra := Real.sqrt (kf2 S - S.ξ ^ 2)
  set rb := Real.sqrt (kP2 S - S.ξ ^ 2)
  set rc := Real.sqrt (kS2 S - S.ξ ^ 2)
  have e : transDet S = ((S.mu * ((kS2 S - 2 * S.ξ ^ 2) ^ 2 + 4 * S.ξ ^ 2 * rb * rc) * ra +
      S.ρf * S.ω ^ 2 * kS2 S * rb : ℝ) : ℂ) := by
    simp only [transDet, rayleighD, shearFactor, ef, eP, eS]; push_cast; ring
  rw [e, ofReal_re, ofReal_im]
  refine ⟨?_, rfl⟩
  have hD : 0 ≤ (kS2 S - 2 * S.ξ ^ 2) ^ 2 + 4 * S.ξ ^ 2 * rb * rc := by positivity
  have h2 : 0 < S.ρf * S.ω ^ 2 * kS2 S * rb := by positivity
  nlinarith [mul_nonneg (mul_nonneg hmu.le hD) a.le]

/-- In the pre-critical regime the three vertical wavenumbers are positive reals. -/
theorem precritical_q (S : Config) (hpre : S.Precritical) :
    qf S = (Real.sqrt (kf2 S - S.ξ ^ 2) : ℂ) ∧ qP S = (Real.sqrt (kP2 S - S.ξ ^ 2) : ℂ) ∧
      qS S = (Real.sqrt (kS2 S - S.ξ ^ 2) : ℂ) := by
  obtain ⟨hf, hP, hS⟩ := hpre
  exact ⟨by rw [qf, csqrt_ofReal (by linarith)], by rw [qP, csqrt_ofReal (by linarith)],
    by rw [qS, csqrt_ofReal (by linarith)]⟩

/-- **Energy balance at pre-critical incidence.** The reflected energy fraction `|R|²` and the
transmitted P and SV normal energy fluxes add up to the incident flux:
`|R|² + (ρf ω² μ k_S² / q_f) (q_P |A|² + q_S |B|²) = 1`. -/
theorem energy_balance (S : Config) (hS : S.Physical) (hpre : S.Precritical) :
    normSq (refl S) + S.ρf * S.ω ^ 2 * S.mu * kS2 S / (qf S).re *
      ((qP S).re * normSq (transP S) + (qS S).re * normSq (transS S)) = 1 := by
  have hΔ := transDet_pos_of_precritical S hS hpre
  have hΔ0 : transDet S ≠ 0 := fun h => by simp [h] at hΔ
  have hE := energy_identity S hΔ0
  obtain ⟨ef, eP, eS⟩ := precritical_q S hpre
  have ha := Real.sqrt_pos.2 (by linarith [hpre.1] : 0 < kf2 S - S.ξ ^ 2)
  set ra := Real.sqrt (kf2 S - S.ξ ^ 2)
  set rb := Real.sqrt (kP2 S - S.ξ ^ 2)
  set rc := Real.sqrt (kS2 S - S.ξ ^ 2)
  set d := S.mu * ((kS2 S - 2 * S.ξ ^ 2) ^ 2 + 4 * S.ξ ^ 2 * rb * rc) * ra +
      S.ρf * S.ω ^ 2 * kS2 S * rb
  have ed : transDet S = (d : ℂ) := by
    simp only [d, transDet, rayleighD, shearFactor, ef, eP, eS]; push_cast; ring
  have eR : refl S = ((S.mu * ((kS2 S - 2 * S.ξ ^ 2) ^ 2 + 4 * S.ξ ^ 2 * rb * rc) * ra -
      S.ρf * S.ω ^ 2 * kS2 S * rb) / d : ℝ) := by
    rw [refl, ed]; simp only [rayleighD, shearFactor, ef, eP, eS]; push_cast; ring
  have eA : transP S = ((2 * ra * (kS2 S - 2 * S.ξ ^ 2)) / d : ℝ) := by
    rw [transP, ed]; simp only [shearFactor, ef]; push_cast; ring
  have eB : transS S = ((4 * S.ξ * rb * ra) / d : ℝ) := by
    rw [transS, ed]; simp only [eP, ef]; push_cast; ring
  rw [eR, eA, eB, ef, eP, eS] at hE
  rw [eR, eA, eB, ef, eP, eS, normSq_ofReal, normSq_ofReal, normSq_ofReal, ofReal_re, ofReal_re,
    ofReal_re]
  have hr : ra * (1 - ((S.mu * ((kS2 S - 2 * S.ξ ^ 2) ^ 2 + 4 * S.ξ ^ 2 * rb * rc) * ra -
      S.ρf * S.ω ^ 2 * kS2 S * rb) / d) ^ 2) = S.ρf * S.ω ^ 2 * S.mu * kS2 S *
      (rb * ((2 * ra * (kS2 S - 2 * S.ξ ^ 2)) / d) ^ 2 + rc * ((4 * S.ξ * rb * ra) / d) ^ 2) := by
    exact_mod_cast hE
  have key : ∀ r t u K : ℝ, ra * (1 - r ^ 2) = K * (rb * t ^ 2 + rc * u ^ 2) →
      r * r + K / ra * (rb * (t * t) + rc * (u * u)) = 1 := by
    intro r t u K h
    have ha' := ha.ne'
    field_simp
    linear_combination -h
  exact key _ _ _ _ hr

/-! ### Normal incidence: what the data cannot see -/

theorem kS2_ne_zero (S : Config) (hS : S.Physical) : kS2 S ≠ 0 := by
  obtain ⟨hω, -, -, hρ, hmu, -⟩ := hS
  exact (div_pos (by positivity) hmu).ne'

/-- At normal incidence `R = (ρω² q_f − ρf ω² q_P) / (ρω² q_f + ρf ω² q_P)`: the shear
modulus drops out. -/
theorem refl_normal (S : Config) (hS : S.Physical) (h0 : S.ξ = 0) :
    refl S = (S.ρ * S.ω ^ 2 * qf S - S.ρf * S.ω ^ 2 * qP S) /
      (S.ρ * S.ω ^ 2 * qf S + S.ρf * S.ω ^ 2 * qP S) := by
  have hk := mu_kS2 S hS.2.2.2.2.1.ne'
  have hk0 : (kS2 S : ℂ) ≠ 0 := by exact_mod_cast kS2_ne_zero S hS
  rw [← mul_div_mul_left _ _ hk0, refl, transDet]
  simp only [rayleighD, shearFactor, h0, ofReal_zero]
  congr 1 <;> linear_combination (kS2 S * qf S : ℂ) * hk

/-- At normal incidence `A = 2 q_f / (ρω² q_f + ρf ω² q_P)`. -/
theorem transP_normal (S : Config) (hS : S.Physical) (h0 : S.ξ = 0) :
    transP S = 2 * qf S / (S.ρ * S.ω ^ 2 * qf S + S.ρf * S.ω ^ 2 * qP S) := by
  have hk := mu_kS2 S hS.2.2.2.2.1.ne'
  have hk0 : (kS2 S : ℂ) ≠ 0 := by exact_mod_cast kS2_ne_zero S hS
  rw [← mul_div_mul_left _ _ hk0, transP, transDet]
  simp only [rayleighD, shearFactor, h0, ofReal_zero]
  congr 1
  · ring
  · linear_combination (kS2 S * qf S : ℂ) * hk

/-- At normal incidence there is no mode conversion: `B = 0`. -/
theorem transS_normal (S : Config) (h0 : S.ξ = 0) : transS S = 0 := by
  simp [transS, h0]

/-- **Normal-incidence obstruction (shear).** Changing `(λ, μ)` while keeping the P modulus
`λ + 2μ` fixed leaves all three plane-wave data `(R, A, B)` at normal incidence unchanged. -/
theorem normal_incidence_shear_invisible (S : Config) (lam' mu' : ℝ) (hS : S.Physical)
    (hmu' : 0 < mu') (h0 : S.ξ = 0) (hM : lam' + 2 * mu' = S.lam + 2 * S.mu) :
    refl { S with lam := lam', mu := mu' } = refl S ∧
      transP { S with lam := lam', mu := mu' } = transP S ∧
      transS { S with lam := lam', mu := mu' } = transS S := by
  have hS' : Config.Physical { S with lam := lam', mu := mu' } := by
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := hS
    exact ⟨h1, h2, h3, h4, hmu', by simp only; linarith⟩
  have hqP : qP { S with lam := lam', mu := mu' } = qP S := by
    simp only [qP, kP2, hM]
  refine ⟨?_, ?_, ?_⟩
  · rw [refl_normal _ hS' h0, refl_normal _ hS h0, hqP]; rfl
  · rw [transP_normal _ hS' h0, transP_normal _ hS h0, hqP]; rfl
  · simp [transS, h0]

/-- Hence `(λ, μ)` is **not identifiable** from normal-incidence data, even with the transmitted
amplitudes: doubling `μ` (and lowering `λ` by `2μ`) is invisible. -/
theorem normal_incidence_not_identifiable (S : Config) (hS : S.Physical) (h0 : S.ξ = 0) :
    ∃ S' : Config, S'.Physical ∧ S'.mu ≠ S.mu ∧ S'.ω = S.ω ∧ S'.ρf = S.ρf ∧ S'.κf = S.κf ∧
      S'.ξ = S.ξ ∧ S'.ρ = S.ρ ∧
      refl S' = refl S ∧ transP S' = transP S ∧ transS S' = transS S := by
  have hmu := hS.2.2.2.2.1
  refine ⟨{ S with lam := S.lam - 2 * S.mu, mu := 2 * S.mu }, ?_, ?_, rfl, rfl, rfl, rfl, rfl,
    normal_incidence_shear_invisible S _ _ hS (by linarith) h0 (by ring)⟩
  · obtain ⟨h1, h2, h3, h4, -, h6⟩ := hS
    exact ⟨h1, h2, h3, h4, by simp only; linarith, by simp only; linarith⟩
  · simp only; intro h; linarith

/-- **Normal-incidence obstruction (reflection only).** The reflection coefficient at normal
incidence sees only the P impedance `ρ c_P`: `(ρ, λ, μ) ↦ (tρ, λ/t, μ/t)` leaves it unchanged. -/
theorem normal_reflection_impedance_only (S : Config) (hS : S.Physical) (h0 : S.ξ = 0)
    {t : ℝ} (ht : 0 < t) :
    refl { S with ρ := t * S.ρ, lam := S.lam / t, mu := S.mu / t } = refl S := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have hS' : Config.Physical { S with ρ := t * S.ρ, lam := S.lam / t, mu := S.mu / t } := by
    refine ⟨h1, h2, h3, by simp only; positivity, by simp only; positivity, ?_⟩
    simp only
    have : S.lam / t + 2 * (S.mu / t) = (S.lam + 2 * S.mu) / t := by ring
    rw [this]; positivity
  have hk : 0 ≤ kP2 S := by unfold kP2; positivity
  have hqP : qP { S with ρ := t * S.ρ, lam := S.lam / t, mu := S.mu / t } = t * qP S := by
    have e : kP2 { S with ρ := t * S.ρ, lam := S.lam / t, mu := S.mu / t } - S.ξ ^ 2 =
        t ^ 2 * (kP2 S - S.ξ ^ 2) := by
      simp only [kP2, h0]
      field_simp
      ring
    simp only [qP]
    rw [show (S.ξ : ℝ) = { S with ρ := t * S.ρ, lam := S.lam / t, mu := S.mu / t }.ξ from rfl, e,
      csqrt_ofReal (by rw [h0]; exact mul_nonneg (sq_nonneg t) (by simpa using hk)),
      csqrt_ofReal (by rw [h0]; simpa using hk),
      Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
    push_cast; ring
  rw [refl_normal _ hS' h0, refl_normal _ ⟨h1, h2, h3, h4, h5, h6⟩ h0, hqP]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [qf, kf2]
  push_cast
  conv_rhs => rw [← mul_div_mul_left _ _ ht']
  congr 1 <;> ring

/-! ### Oblique incidence: closed-form recovery of `(ρ, λ, μ)`

The recovery maps below take only the **known probe** (frequency `ω`, fluid `ρf`, `κf`,
horizontal wavenumber `ξ`) and the **measured data** `(R, A, B)`; no solid parameter enters. -/

/-- Fluid vertical wavenumber from the probe alone. -/
def qfOf (ω ρf κf ξ : ℝ) : ℂ := csqrt ((ρf * ω ^ 2 / κf - ξ ^ 2 : ℝ) : ℂ)

/-- `q_P = (q_f (1 − R) / (ρf ω²) − ξ B) / A` (normal-displacement continuity). -/
def recQP (ω ρf κf ξ : ℝ) (R A B : ℂ) : ℂ :=
  (qfOf ω ρf κf ξ * (1 - R) / ((ρf : ℂ) * (ω : ℂ) ^ 2) - ξ * B) / A

/-- `k_P² = q_P² + ξ²`. -/
def recKP2 (ω ρf κf ξ : ℝ) (R A B : ℂ) : ℂ := recQP ω ρf κf ξ R A B ^ 2 + (ξ : ℂ) ^ 2

/-- `k_S² = 2ξ² + 2ξ q_P A / B` (vanishing shear traction; needs mode conversion `B ≠ 0`). -/
def recKS2 (ω ρf κf ξ : ℝ) (R A B : ℂ) : ℂ :=
  2 * (ξ : ℂ) ^ 2 + 2 * ξ * recQP ω ρf κf ξ R A B * A / B

/-- `q_S = (k_S² − ξ²)^{1/2}`. -/
def recQS (ω ρf κf ξ : ℝ) (R A B : ℂ) : ℂ := csqrt (recKS2 ω ρf κf ξ R A B - (ξ : ℂ) ^ 2)

/-- `μ = (1 + R) / ((k_S² − 2ξ²) A + 2ξ q_S B)` (normal-traction balance). -/
def recMu (ω ρf κf ξ : ℝ) (R A B : ℂ) : ℂ :=
  (1 + R) / ((recKS2 ω ρf κf ξ R A B - 2 * (ξ : ℂ) ^ 2) * A +
    2 * ξ * recQS ω ρf κf ξ R A B * B)

/-- `ρ = μ k_S² / ω²`. -/
def recRho (ω ρf κf ξ : ℝ) (R A B : ℂ) : ℂ :=
  recMu ω ρf κf ξ R A B * recKS2 ω ρf κf ξ R A B / (ω : ℂ) ^ 2

/-- `λ = ρ ω² / k_P² − 2μ`. -/
def recLam (ω ρf κf ξ : ℝ) (R A B : ℂ) : ℂ :=
  recRho ω ρf κf ξ R A B * (ω : ℂ) ^ 2 / recKP2 ω ρf κf ξ R A B - 2 * recMu ω ρf κf ξ R A B

/-- **Closed-form Lamé/density recovery from one oblique plane-wave experiment.** If the
transmission problem is non-degenerate (`Δ ≠ 0`), both transmitted amplitudes are nonzero and
`1 + R ≠ 0` (all checkable on the data), then the probe and the data `(R, A, B)` determine `μ`,
`ρ` and `λ` exactly. `B ≠ 0` forces oblique incidence (`transS_eq_zero_iff`): the recovery runs
on the mode-converted SV wave. -/
theorem recovery (S : Config) (hS : S.Physical) (hΔ : transDet S ≠ 0)
    (hA : transP S ≠ 0) (hB : transS S ≠ 0) (hR : 1 + refl S ≠ 0) :
    recMu S.ω S.ρf S.κf S.ξ (refl S) (transP S) (transS S) = S.mu ∧
      recRho S.ω S.ρf S.κf S.ξ (refl S) (transP S) (transS S) = S.ρ ∧
      recLam S.ω S.ρf S.κf S.ξ (refl S) (transP S) (transS S) = S.lam := by
  obtain ⟨hω, hρf, -, hρ, hmu, hM⟩ := hS
  obtain ⟨h1, h2, h3⟩ := (system_iff S hΔ _ _ _).2 ⟨rfl, rfl, rfl⟩
  have hd : (S.ρf : ℂ) * (S.ω : ℂ) ^ 2 ≠ 0 := by
    have : (S.ρf : ℂ) ≠ 0 := by exact_mod_cast hρf.ne'
    have : (S.ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    positivity
  have hω' : (S.ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hM' : ((S.lam : ℂ) + 2 * S.mu) ≠ 0 := by exact_mod_cast hM.ne'
  have hk := mu_kS2 S hmu.ne'
  have hqf : qfOf S.ω S.ρf S.κf S.ξ = qf S := by simp only [qfOf, qf, kf2]
  set R := refl S
  set A := transP S
  set B := transS S
  have eqP : recQP S.ω S.ρf S.κf S.ξ R A B = qP S := by
    rw [recQP, hqf, div_eq_iff hA, div_sub' hd, div_eq_iff hd]
    linear_combination -h1
  have eKP : recKP2 S.ω S.ρf S.κf S.ξ R A B = kP2 S := by
    rw [recKP2, eqP, qP_sq]; ring
  have eKS : recKS2 S.ω S.ρf S.κf S.ξ R A B = kS2 S := by
    rw [recKS2, eqP]
    field_simp
    linear_combination h3
  have eQS : recQS S.ω S.ρf S.κf S.ξ R A B = qS S := by
    rw [recQS, eKS, qS]; push_cast; rfl
  have eMu : recMu S.ω S.ρf S.κf S.ξ R A B = S.mu := by
    have hX : ((kS2 S : ℂ) - 2 * S.ξ ^ 2) * A + 2 * S.ξ * qS S * B ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h2; exact hR h2.symm
    rw [recMu, eKS, eQS, div_eq_iff hX]
    linear_combination -h2
  have eRho : recRho S.ω S.ρf S.κf S.ξ R A B = S.ρ := by
    rw [recRho, eMu, eKS, hk]; field_simp
  refine ⟨eMu, eRho, ?_⟩
  rw [recLam, eRho, eMu, eKP, kP2]
  have hρ' : (S.ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  push_cast
  field_simp
  ring

/-- **Uniqueness.** Two physical solids probed by the same fluid, frequency and oblique angle,
that produce the same non-degenerate data `(R, A, B)`, are equal. -/
theorem lame_density_unique (S S' : Config) (hS : S.Physical) (hS' : S'.Physical)
    (hΔ : transDet S ≠ 0) (hΔ' : transDet S' ≠ 0) (hA : transP S ≠ 0)
    (hB : transS S ≠ 0) (hR : 1 + refl S ≠ 0)
    (hω : S'.ω = S.ω) (hρf : S'.ρf = S.ρf) (hκf : S'.κf = S.κf) (hξ' : S'.ξ = S.ξ)
    (hRd : refl S' = refl S) (hAd : transP S' = transP S) (hBd : transS S' = transS S) :
    S'.ρ = S.ρ ∧ S'.lam = S.lam ∧ S'.mu = S.mu := by
  have r := recovery S hS hΔ hA hB hR
  have r' := recovery S' hS' hΔ' (hAd ▸ hA) (hBd ▸ hB) (hRd ▸ hR)
  rw [hω, hρf, hκf, hξ', hRd, hAd, hBd, r.1, r.2.1, r.2.2] at r'
  exact ⟨by exact_mod_cast r'.2.1.symm, by exact_mod_cast r'.2.2.symm,
    by exact_mod_cast r'.1.symm⟩

/-! ### The data are non-degenerate at pre-critical oblique incidence -/

/-- At pre-critical oblique incidence away from `k_S² = 2ξ²`, every hypothesis of `recovery`
holds. -/
theorem recoverable_of_precritical (S : Config) (hS : S.Physical) (hpre : S.Precritical)
    (hξ : S.ξ ≠ 0) (ha : shearFactor S ≠ 0) :
    transDet S ≠ 0 ∧ transP S ≠ 0 ∧ transS S ≠ 0 ∧ 1 + refl S ≠ 0 := by
  have hΔ := transDet_pos_of_precritical S hS hpre
  have hΔ0 : transDet S ≠ 0 := fun h => by simp [h] at hΔ
  obtain ⟨ef, eP, eS⟩ := precritical_q S hpre
  obtain ⟨hf, hP, hSS⟩ := hpre
  have a := Real.sqrt_pos.2 (by linarith : 0 < kf2 S - S.ξ ^ 2)
  have b := Real.sqrt_pos.2 (by linarith : 0 < kP2 S - S.ξ ^ 2)
  have c := Real.sqrt_pos.2 (by linarith : 0 < kS2 S - S.ξ ^ 2)
  have hqf : qf S ≠ 0 := by rw [ef]; exact_mod_cast a.ne'
  have hqP : qP S ≠ 0 := by rw [eP]; exact_mod_cast b.ne'
  have hξ' : (S.ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have hmu : (S.mu : ℂ) ≠ 0 := by exact_mod_cast hS.2.2.2.2.1.ne'
  have hD : rayleighD S ≠ 0 := by
    have e : rayleighD S = (((kS2 S - 2 * S.ξ ^ 2) ^ 2 +
        4 * S.ξ ^ 2 * Real.sqrt (kP2 S - S.ξ ^ 2) * Real.sqrt (kS2 S - S.ξ ^ 2) : ℝ) : ℂ) := by
      rw [rayleighD, shearFactor, eP, eS]; push_cast; ring
    rw [e]
    have : 0 < S.ξ ^ 2 := by positivity
    exact_mod_cast (by positivity : (0 : ℝ) < _).ne'
  refine ⟨hΔ0, ?_, ?_, ?_⟩
  · rw [transP]; exact div_ne_zero (by simp [hqf, ha]) hΔ0
  · rw [transS]; exact div_ne_zero (by simp [hqf, hqP, hξ']) hΔ0
  · rw [one_add_refl S hΔ0]; exact div_ne_zero (by simp [hqf, hmu, hD]) hΔ0

/-- The hypotheses are satisfiable: `ω = ρf = κf = ρ = λ = μ = 1`, `ξ = 1/2`
(`k_f² = 1`, `k_P² = 1/3`, `k_S² = 1`). -/
theorem exists_recoverable : ∃ S : Config, S.Physical ∧ S.Precritical ∧ S.ξ ≠ 0 ∧
    shearFactor S ≠ 0 := by
  refine ⟨⟨1, 1, 1, 1, 1, 1, 1 / 2⟩, ?_, ?_, ?_, ?_⟩
  · norm_num [Config.Physical]
  · norm_num [Config.Precritical, kf2, kP2, kS2]
  · norm_num
  · norm_num [shearFactor, kS2]

/-! ### Capstone -/

/-- **Acoustic–elastodynamic fluid–solid tomography (plane-wave, half-space core).** For a
physical fluid/solid pair probed at pre-critical oblique incidence (`k_S² ≠ 2ξ²`):
the fluid pressure solves Helmholtz, the solid displacement solves Navier, the interface
conditions hold exactly for `(refl, transP, transS)` and for nothing else, the SV wave is
mode-converted (`B ≠ 0`), energy is conserved, and `(μ, ρ, λ)` are recovered in closed form
from the probe and `(R, A, B)`. -/
theorem fluid_solid_tomography (S : Config) (hS : S.Physical) (hpre : S.Precritical)
    (hξ : S.ξ ≠ 0) (ha : shearFactor S ≠ 0) :
    (∀ x, helmholtz (kf2 S) (pressure S (refl S)) x = 0) ∧
    (∀ x j, navier S (solidDisp S (transP S) (transS S)) x j = 0) ∧
    (∀ R A B, InterfaceConditions S R A B ↔ R = refl S ∧ A = transP S ∧ B = transS S) ∧
    transS S ≠ 0 ∧
    normSq (refl S) + S.ρf * S.ω ^ 2 * S.mu * kS2 S / (qf S).re *
      ((qP S).re * normSq (transP S) + (qS S).re * normSq (transS S)) = 1 ∧
    recMu S.ω S.ρf S.κf S.ξ (refl S) (transP S) (transS S) = S.mu ∧
    recRho S.ω S.ρf S.κf S.ξ (refl S) (transP S) (transS S) = S.ρ ∧
    recLam S.ω S.ρf S.κf S.ξ (refl S) (transP S) (transS S) = S.lam := by
  obtain ⟨hΔ, hA, hB, hR⟩ := recoverable_of_precritical S hS hpre hξ ha
  have hS' := hS
  obtain ⟨-, -, -, -, hmu, hM⟩ := hS'
  exact ⟨helmholtz_pressure S _, navier_solidDisp S hM.ne' hmu.ne' _ _,
    interface_iff S hS hΔ, hB, energy_balance S hS hpre, recovery S hS hΔ hA hB hR⟩

end MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D
