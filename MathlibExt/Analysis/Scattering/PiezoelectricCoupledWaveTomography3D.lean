/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Piezoelectric Coupled Wave Tomography in 3D (quasi-static)

Track S, rung S1. A piezoelectric solid in the **quasi-static** approximation (`E = −∇φ`,
`∇·D = 0`; magnetic effects and the full Maxwell coupling are neglected), time factor `e^{−iωt}`.

## Model (pinned)

* **Vector model** (`PZMedium`, `mechEq`, `gaussEq`): isotropic Lamé moduli `λ, μ`, density `ρ`,
  a uniaxial piezoelectric tensor `e_kij = e n_k n_i n_j` along the poling axis `n`, isotropic
  permittivity `κ`. Momentum `μΔu + (λ+μ)∇(∇·u) + e n (n·∇)²φ + ρω²u = 0` and Gauss law
  `e (n·∇)²(n·u) − κΔφ = 0` (derivatives along coordinate lines). Open circuit: both equations
  (`Solves`); short circuit: electrodes hold `φ ≡ 0`, only the momentum equation (`ShortSolves`).
* **Scalar heterogeneous model** (`hetMech`, `hetGauss`): `∇·(c∇u + e∇φ) + ρω²u = 0`,
  `∇·(e∇u − κ∇φ) = 0` (antiplane type), with the coupled block energy density `weakDensity`
  and the **Born block form** `bornForm` of a perturbation `(δc, δe, δκ)`:
  `∫ δc ∇u₁·∇u₂ + δe (∇u₁·∇φ₂ + ∇φ₁·∇u₂) − δκ ∇φ₁·∇φ₂`.

## Main results

* **Stiffening** (`mechEq_planeWave`, `gaussEq_planeWave`, `solves_planeWave_iff`): on plane
  waves the Gauss law slaves the potential, `ψ = e(n·d)²(n·a)/κ`, and the displacement solves
  the stiffened Christoffel equation with the extra term `(e²/κ)(n·d)⁴(n·a) n`.
  Along the axis (`axis_longitudinal`) the P wave has `ρω² = k² c̄`, **`c̄ = c + e²/κ`**,
  `c = λ + 2μ`; shear waves are not stiffened (`axis_transverse`), nor is anything perpendicular to
  the axis (`perp_unstiffened`); short circuit gives the unstiffened `ρω² = k² c`
  (`short_axis_longitudinal`). Scalar model: `scalar_planeWave_iff` (`c̄ = c + e²/κ` in every
  direction).
* **Obstruction** (mechanical data alone): `mech_obstruction` (all directions see `e, κ` only via
  `e²/κ`), `scale_invisible` (`(e, κ) ↦ (te, t²κ)`, incl. `e ↦ −e`), `axis_obstruction` (along
  the axis only `c̄` is seen, so `(c, e, κ)` are not separately identifiable), `axis_witness` (a
  piezoelectric and a non-piezoelectric medium with the same axis data),
  `kap_invisible_of_e_zero`.
* **Separation with the extra datum** (`piezo_separation`): open-circuit wave **plus its measured
  potential ratio** `ψ/α = e/κ`, a short-circuit wave and a shear wave at one `ω` give
  `c̄, c, μ, λ, e = (c̄ − c)/r, κ = (c̄ − c)/r²` exactly (`e ≠ 0`, `ρ` known).
* **Born block operator** (`weakDensity_perturb`, `bornForm_symm`, `bornForm_planeWave`): the
  block form is linear in the coefficients, reciprocal, and on coupled plane waves equals
  `−k₁k₂⟨d₁,d₂⟩ (α₁α₂ 𝓕δc + (α₁ψ₂+ψ₁α₂) 𝓕δe − ψ₁ψ₂ 𝓕δκ)(ξ)`, `ξ = −(k₁d₁+k₂d₂)/(2π)`.
* **Born obstruction** (`bornForm_natural`, `bornForm_natural_invisible`, `hasDerivAt_cbar`):
  open-circuit incidence `φ = ru`, `r = e/κ`, sees only `δc + 2rδe − r²δκ`, the linearisation of
  `c̄`; a two-dimensional family of perturbations is invisible.
* **Born separation** (`born_separation`, `born_unique_fourier`, `born_unique`, capstone
  `piezoelectric_born_tomography`): open–open, open–short and short–short Born data recover the
  three Fourier samples exactly, and over all `ω > 0` and directions determine `(δc, δe, δκ)`.

## Scope (honest)

Quasi-static coupling only (no dynamic Maxwell coupling). The vector model uses isotropic
elasticity and permittivity with a uniaxial piezoelectric tensor (not a general 6mm crystal).
The Born part is for the scalar (antiplane-type) model and is stated for the Born block form
itself, evaluated on background plane waves: the derivation of the Born approximation from the
heterogeneous equations (Green function, integration by parts, remainder bounds), perturbations of
the density, and stability estimates are NOT ATTACKED. The electrical datum is modelled as the
measured potential amplitude ratio and the second configuration as short-circuit electrodes.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D

open Complex Filter Topology
open scoped FourierTransform

/-! ## Differential calculus on plane waves -/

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


/-! ## The poled piezoelectric medium -/

/-- A homogeneous piezoelectric medium in the **quasi-static** approximation (`E = −∇φ`,
`∇·D = 0`): isotropic Lamé moduli `lam = λ`, `mu = μ`, density `rho = ρ`, a uniaxial
piezoelectric tensor `e_kij = e n_k n_i n_j` along the poling axis `n`, and isotropic
(clamped) permittivity `kap = κ`. -/
structure PZMedium where
  /-- Lamé modulus `λ`. -/
  lam : ℝ
  /-- Shear modulus `μ`. -/
  mu : ℝ
  /-- Density `ρ`. -/
  rho : ℝ
  /-- Piezoelectric constant `e`. -/
  e : ℝ
  /-- Permittivity `κ`. -/
  kap : ℝ
  /-- Poling axis `n`. -/
  n : E3

namespace PZMedium

variable (m : PZMedium)

/-- Admissibility: `μ > 0`, `λ + 2μ > 0`, `ρ > 0`, `κ > 0`, `‖n‖ = 1`. -/
def IsAdmissible : Prop :=
  0 < m.mu ∧ 0 < m.lam + 2 * m.mu ∧ 0 < m.rho ∧ 0 < m.kap ∧ ‖m.n‖ = 1

/-- Unstiffened (short-circuit) P-wave modulus `c = M = λ + 2μ`. -/
def M : ℝ := m.lam + 2 * m.mu

/-- **Stiffened modulus** `c̄ = c + e²/κ` along the poling axis. -/
def cbar : ℝ := m.M + m.e ^ 2 / m.kap

/-- The stiffening `c̄ − c = e²/κ`. -/
theorem cbar_sub_M : m.cbar - m.M = m.e ^ 2 / m.kap := by
  unfold cbar; ring

/-- Piezoelectric stiffening never softens: `c ≤ c̄` for `κ > 0`, strictly iff `e ≠ 0`. -/
theorem M_le_cbar (hκ : 0 < m.kap) : m.M ≤ m.cbar ∧ (m.M < m.cbar ↔ m.e ≠ 0) := by
  have h := m.cbar_sub_M
  refine ⟨by nlinarith [div_nonneg (sq_nonneg m.e) hκ.le], ?_⟩
  constructor
  · intro hlt he; rw [he] at h; simp at h; linarith
  · intro he
    have : 0 < m.e ^ 2 / m.kap := div_pos (by positivity) hκ
    linarith

end PZMedium

/-- `n·d` (cosine of the angle between poling axis and propagation direction for unit vectors). -/
def nd (n d : E3) : ℂ := ∑ l, (n l : ℂ) * (d l : ℂ)

/-- Derivative along the poling axis, `(n·∇) f`. -/
def ndir (n : E3) (f : E3 → ℂ) (x : E3) : ℂ := ∑ l, (n l : ℂ) * pd l f x

/-- `(n·∇)(c e^{ik⟨d,x⟩}) = i k (n·d) c e^{ik⟨d,x⟩}`. -/
theorem ndir_phase (n : E3) (c k : ℂ) (d x : E3) :
    ndir n (fun y => c * phase k d y) x = I * k * nd n d * (c * phase k d x) := by
  simp only [ndir, nd, pd_phase, Fin.sum_univ_three]; ring

/-- `(n·∇)²(c e^{ik⟨d,x⟩}) = −k² (n·d)² c e^{ik⟨d,x⟩}`. -/
theorem ndir_ndir_phase (n : E3) (c k : ℂ) (d x : E3) :
    ndir n (fun y => ndir n (fun z => c * phase k d z) y) x =
      -(k ^ 2 * nd n d ^ 2) * (c * phase k d x) := by
  have : (fun y => ndir n (fun z => c * phase k d z) y) =
      fun y => (I * k * nd n d * c) * phase k d y := by
    funext y; rw [ndir_phase]; ring
  rw [this, ndir_phase]
  ring_nf; rw [I_sq]; ring

/-- Quasi-static **momentum equation** (time factor `e^{−iωt}`), component `j`:
`μΔu_j + (λ+μ)∂_j(∇·u) + e n_j (n·∇)²φ + ρω²u_j`, i.e. `∂_i σ_ji + ρω² u_j` with
`σ_ji = λ δ_ji ∇·u + μ(∂_i u_j + ∂_j u_i) + e_kji ∂_k φ`. -/
def mechEq (m : PZMedium) (ω : ℝ) (u : E3 → Fin 3 → ℂ) (φ : E3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  m.mu * lap u x j + (m.lam + m.mu) * gradDiv u x j +
    m.e * (m.n j : ℂ) * ndir m.n (fun y => ndir m.n φ y) x + (m.rho : ℂ) * (ω : ℂ) ^ 2 * u x j

/-- Quasi-static **Gauss law** `∇·D = e (n·∇)²(n·u) − κΔφ` with
`D_i = e_ikl ∂_l u_k − κ ∂_i φ`. -/
def gaussEq (m : PZMedium) (u : E3 → Fin 3 → ℂ) (φ : E3 → ℂ) (x : E3) : ℂ :=
  m.e * ndir m.n (fun y => ndir m.n (fun z => dotDir m.n (u z)) y) x - m.kap * slap φ x

/-- The open-circuit (no free charge) coupled system. -/
def Solves (m : PZMedium) (ω : ℝ) (u : E3 → Fin 3 → ℂ) (φ : E3 → ℂ) : Prop :=
  (∀ x j, mechEq m ω u φ x j = 0) ∧ ∀ x, gaussEq m u φ x = 0

/-- The **short-circuit** configuration: electrodes hold `φ ≡ 0`; only the momentum equation
is imposed (the Gauss law is balanced by free charge on the electrodes). -/
def ShortSolves (m : PZMedium) (ω : ℝ) (u : E3 → Fin 3 → ℂ) : Prop :=
  ∀ x j, mechEq m ω u (fun _ => 0) x j = 0

/-- Symbol of the momentum equation on `(a e^{ik⟨d,x⟩}, ψ e^{ik⟨d,x⟩})`. -/
def mechSymbol (m : PZMedium) (ω : ℝ) (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (ψ : ℂ) (j : Fin 3) : ℂ :=
  -(k ^ 2) * (m.mu * a j + (m.lam + m.mu) * dotDir d a * (d j : ℂ)) -
    k ^ 2 * m.e * nd m.n d ^ 2 * ψ * (m.n j : ℂ) + (m.rho : ℂ) * (ω : ℂ) ^ 2 * a j

/-- Symbol of the Gauss law on `(a e^{ik⟨d,x⟩}, ψ e^{ik⟨d,x⟩})`. -/
def gaussSymbol (m : PZMedium) (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (ψ : ℂ) : ℂ :=
  -(k ^ 2) * m.e * nd m.n d ^ 2 * dotDir m.n a + m.kap * k ^ 2 * ψ

/-- **Plane-wave reduction** of the momentum equation. -/
theorem mechEq_planeWave (m : PZMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ)
    (a : Fin 3 → ℂ) (ψ : ℂ) (x : E3) (j : Fin 3) :
    mechEq m ω (planeWave k d a) (scalarWave k d ψ) x j =
      mechSymbol m ω k d a ψ j * phase k d x := by
  unfold mechEq mechSymbol
  have hsw : scalarWave k d ψ = fun y => ψ * phase k d y := rfl
  rw [lap_planeWave hd, gradDiv_planeWave, hsw, ndir_ndir_phase]
  simp only [planeWave]; ring

/-- `n·(a e^{ik⟨d,x⟩}) = (n·a) e^{ik⟨d,x⟩}`. -/
theorem dotDir_planeWave (n d : E3) (k : ℂ) (a : Fin 3 → ℂ) :
    (fun z => dotDir n (planeWave k d a z)) = fun z => dotDir n a * phase k d z := by
  funext z; simp only [dotDir, planeWave, Fin.sum_univ_three]; ring

/-- **Plane-wave reduction** of the Gauss law. -/
theorem gaussEq_planeWave (m : PZMedium) {d : E3} (hd : ‖d‖ = 1) (k : ℂ)
    (a : Fin 3 → ℂ) (ψ : ℂ) (x : E3) :
    gaussEq m (planeWave k d a) (scalarWave k d ψ) x = gaussSymbol m k d a ψ * phase k d x := by
  unfold gaussEq gaussSymbol
  rw [dotDir_planeWave, ndir_ndir_phase, slap_scalarWave hd]
  ring

/-- **Stiffened Christoffel operator** (component `j`), obtained by eliminating the potential:
`−k²(μ a + (λ+μ)(d·a) d + (e²/κ)(n·d)⁴ (n·a) n) + ρω² a`. -/
def christoffel (m : PZMedium) (ω : ℝ) (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  -(k ^ 2) * (m.mu * a j + (m.lam + m.mu) * dotDir d a * (d j : ℂ) +
    (m.e ^ 2 / m.kap : ℝ) * nd m.n d ^ 4 * dotDir m.n a * (m.n j : ℂ)) +
    (m.rho : ℂ) * (ω : ℂ) ^ 2 * a j

/-- **Quasi-static elimination of the potential.** For `k ≠ 0`, `κ ≠ 0`, the coupled plane wave
`(a e^{ik⟨d,x⟩}, ψ e^{ik⟨d,x⟩})` solves the open-circuit system iff the potential is slaved,
`ψ = e (n·d)² (n·a)/κ`, and the displacement solves the stiffened Christoffel equation. -/
theorem solves_planeWave_iff (m : PZMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) {k : ℂ}
    (hk : k ≠ 0) (hκ : m.kap ≠ 0) (a : Fin 3 → ℂ) (ψ : ℂ) :
    Solves m ω (planeWave k d a) (scalarWave k d ψ) ↔
      ψ = m.e * nd m.n d ^ 2 * dotDir m.n a / m.kap ∧ ∀ j, christoffel m ω k d a j = 0 := by
  have hκc : (m.kap : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  unfold Solves
  simp only [mechEq_planeWave m ω hd, gaussEq_planeWave m hd, mul_eq_zero, phase_ne_zero,
    or_false]
  have hg : gaussSymbol m k d a ψ = 0 ↔ ψ = m.e * nd m.n d ^ 2 * dotDir m.n a / m.kap := by
    unfold gaussSymbol
    constructor
    · intro h
      field_simp
      have : k ^ 2 * (m.kap * ψ - m.e * nd m.n d ^ 2 * dotDir m.n a) = 0 := by
        linear_combination h
      linear_combination (mul_eq_zero.1 this).resolve_left hk2
    · intro h; rw [h]; field_simp; ring
  have hs : ∀ j, ψ = m.e * nd m.n d ^ 2 * dotDir m.n a / m.kap →
      mechSymbol m ω k d a ψ j = christoffel m ω k d a j := by
    intro j h; rw [h]; unfold mechSymbol christoffel; push_cast; field_simp; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hψ := hg.1 (h2 0)
    exact ⟨hψ, fun j => (hs j hψ) ▸ h1 0 j⟩
  · rintro ⟨hψ, hc⟩
    exact ⟨fun _ j => (hs j hψ).symm ▸ hc j, fun _ => hg.2 hψ⟩

/-- `n·n = 1` for a unit axis. -/
theorem nd_self {n : E3} (hn : ‖n‖ = 1) : nd n n = 1 := by
  have := sum_sq_eq_one hn
  simpa [nd, pow_two] using this

theorem exists_ne_zero_of_ne_zero {a : Fin 3 → ℂ} (ha : a ≠ 0) : ∃ j, a j ≠ 0 := by
  by_contra h
  push Not at h
  exact ha (funext h)

/-- **Stiffened longitudinal wave along the poling axis**: `(α n e^{ik⟨n,x⟩}, ψ e^{ik⟨n,x⟩})`
with `α ≠ 0` solves the open-circuit system iff `ψ = (e/κ) α` and `ρω² = k² c̄`,
`c̄ = c + e²/κ`. -/
theorem axis_longitudinal (m : PZMedium) (ω : ℝ) (hn : ‖m.n‖ = 1) {k α : ℂ} (hk : k ≠ 0)
    (hκ : m.kap ≠ 0) (hα : α ≠ 0) (ψ : ℂ) :
    Solves m ω (planeWave k m.n (dirAmp m.n α)) (scalarWave k m.n ψ) ↔
      ψ = m.e / m.kap * α ∧ (m.rho : ℂ) * (ω : ℂ) ^ 2 = k ^ 2 * m.cbar := by
  rw [solves_planeWave_iff m ω hn hk hκ, dotDir_dirAmp hn, nd_self hn]
  have hc : ∀ j, christoffel m ω k m.n (dirAmp m.n α) j =
      α * (m.n j : ℂ) * ((m.rho : ℂ) * (ω : ℂ) ^ 2 - k ^ 2 * m.cbar) := by
    intro j
    unfold christoffel PZMedium.cbar PZMedium.M
    rw [dotDir_dirAmp hn, nd_self hn]
    simp only [dirAmp]; push_cast; ring
  simp only [hc]
  obtain ⟨j₀, hj₀⟩ := exists_ne_zero_coord hn
  constructor
  · rintro ⟨hψ, h⟩
    refine ⟨by rw [hψ]; ring, ?_⟩
    have := h j₀
    rw [mul_eq_zero] at this
    have := this.resolve_left (mul_ne_zero hα hj₀)
    linear_combination this
  · rintro ⟨hψ, h⟩
    refine ⟨by rw [hψ]; ring, fun j => ?_⟩
    rw [h]; ring

/-- **Transverse (shear) waves along the axis are not stiffened**: for `n·a = 0`, `a ≠ 0`, the
open-circuit system holds iff `ψ = 0` and `ρω² = k² μ`. -/
theorem axis_transverse (m : PZMedium) (ω : ℝ) (hn : ‖m.n‖ = 1) {k : ℂ} (hk : k ≠ 0)
    (hκ : m.kap ≠ 0) {a : Fin 3 → ℂ} (hna : dotDir m.n a = 0) (ha : a ≠ 0) (ψ : ℂ) :
    Solves m ω (planeWave k m.n a) (scalarWave k m.n ψ) ↔
      ψ = 0 ∧ (m.rho : ℂ) * (ω : ℂ) ^ 2 = k ^ 2 * m.mu := by
  rw [solves_planeWave_iff m ω hn hk hκ, hna]
  have hc : ∀ j, christoffel m ω k m.n a j = a j * ((m.rho : ℂ) * (ω : ℂ) ^ 2 - k ^ 2 * m.mu) := by
    intro j; unfold christoffel; rw [hna]; ring
  simp only [hc, mul_zero, zero_div]
  obtain ⟨j₀, hj₀⟩ := exists_ne_zero_of_ne_zero ha
  constructor
  · rintro ⟨hψ, h⟩
    refine ⟨hψ, ?_⟩
    have := (mul_eq_zero.1 (h j₀)).resolve_left hj₀
    linear_combination this
  · rintro ⟨hψ, h⟩
    exact ⟨hψ, fun j => by rw [h]; ring⟩

/-- **No stiffening perpendicular to the poling axis**: if `n·d = 0` the potential vanishes and
the displacement solves the purely elastic Christoffel equation (no `e`, no `κ`). -/
theorem perp_unstiffened (m : PZMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) {k : ℂ} (hk : k ≠ 0)
    (hκ : m.kap ≠ 0) (hnd : nd m.n d = 0) (a : Fin 3 → ℂ) (ψ : ℂ) :
    Solves m ω (planeWave k d a) (scalarWave k d ψ) ↔
      ψ = 0 ∧ ∀ j, -(k ^ 2) * (m.mu * a j + (m.lam + m.mu) * dotDir d a * (d j : ℂ)) +
        (m.rho : ℂ) * (ω : ℂ) ^ 2 * a j = 0 := by
  rw [solves_planeWave_iff m ω hd hk hκ, hnd]
  simp only [christoffel, hnd]
  simp

/-- Short-circuit plane waves: `φ ≡ 0` is the zero scalar wave. -/
theorem zero_eq_scalarWave (k : ℂ) (d : E3) : (fun _ : E3 => (0 : ℂ)) = scalarWave k d 0 := by
  funext x; simp [scalarWave]

/-- **Short-circuit longitudinal wave along the axis**: `α n e^{ik⟨n,x⟩}`, `α ≠ 0`, solves the
short-circuit system iff `ρω² = k² c` with the **unstiffened** `c = λ + 2μ`. -/
theorem short_axis_longitudinal (m : PZMedium) (ω : ℝ) (hn : ‖m.n‖ = 1) {k α : ℂ}
    (hα : α ≠ 0) :
    ShortSolves m ω (planeWave k m.n (dirAmp m.n α)) ↔
      (m.rho : ℂ) * (ω : ℂ) ^ 2 = k ^ 2 * m.M := by
  unfold ShortSolves
  rw [zero_eq_scalarWave k m.n]
  simp only [mechEq_planeWave m ω hn, mul_eq_zero, phase_ne_zero, or_false]
  have hc : ∀ j, mechSymbol m ω k m.n (dirAmp m.n α) 0 j =
      α * (m.n j : ℂ) * ((m.rho : ℂ) * (ω : ℂ) ^ 2 - k ^ 2 * m.M) := by
    intro j; unfold mechSymbol PZMedium.M; rw [dotDir_dirAmp hn]
    simp only [dirAmp]; push_cast; ring
  simp only [hc]
  obtain ⟨j₀, hj₀⟩ := exists_ne_zero_coord hn
  constructor
  · intro h
    have := (mul_eq_zero.1 (h 0 j₀)).resolve_left (mul_ne_zero hα hj₀)
    linear_combination this
  · intro h _ j; rw [h]; ring

/-! ## What mechanical data see: the obstruction -/

/-- Mechanical (displacement-only) data: the displacement plane wave `a e^{ik⟨d,x⟩}` is the
displacement of an open-circuit solution for some (unobserved) potential amplitude. -/
def MechVisible (m : PZMedium) (ω : ℝ) (k : ℂ) (d : E3) (a : Fin 3 → ℂ) : Prop :=
  ∃ ψ, Solves m ω (planeWave k d a) (scalarWave k d ψ)

theorem mechVisible_iff (m : PZMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) {k : ℂ} (hk : k ≠ 0)
    (hκ : m.kap ≠ 0) (a : Fin 3 → ℂ) :
    MechVisible m ω k d a ↔ ∀ j, christoffel m ω k d a j = 0 := by
  unfold MechVisible
  simp only [solves_planeWave_iff m ω hd hk hκ]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩

/-- **Obstruction (all directions).** Two media with the same `λ, μ, ρ, n` and the same
`e²/κ` have identical mechanical plane-wave data in every direction and at every frequency:
mechanical data see `e` and `κ` only through `e²/κ`. -/
theorem mech_obstruction (m m' : PZMedium) (hl : m'.lam = m.lam) (hmu : m'.mu = m.mu)
    (hrho : m'.rho = m.rho) (hn : m'.n = m.n) (hs : m'.e ^ 2 / m'.kap = m.e ^ 2 / m.kap)
    (hκ : m.kap ≠ 0) (hκ' : m'.kap ≠ 0) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) {k : ℂ} (hk : k ≠ 0)
    (a : Fin 3 → ℂ) :
    MechVisible m ω k d a ↔ MechVisible m' ω k d a := by
  rw [mechVisible_iff m ω hd hk hκ, mechVisible_iff m' ω hd hk hκ']
  have : ∀ j, christoffel m' ω k d a j = christoffel m ω k d a j := by
    intro j; unfold christoffel; rw [hl, hmu, hrho, hn, hs]
  simp only [this]

/-- The rescaling `(e, κ) ↦ (t e, t² κ)`, `t ≠ 0` (in particular the sign flip `e ↦ −e`), is
invisible to mechanical data. -/
theorem scale_invisible (m : PZMedium) (hκ : m.kap ≠ 0) {t : ℝ} (ht : t ≠ 0) (ω : ℝ) {d : E3}
    (hd : ‖d‖ = 1) {k : ℂ} (hk : k ≠ 0) (a : Fin 3 → ℂ) :
    MechVisible m ω k d a ↔ MechVisible { m with e := t * m.e, kap := t ^ 2 * m.kap } ω k d a :=
  mech_obstruction m { m with e := t * m.e, kap := t ^ 2 * m.kap } rfl rfl rfl rfl
    (by change (t * m.e) ^ 2 / (t ^ 2 * m.kap) = _; field_simp) hκ
    (mul_ne_zero (pow_ne_zero 2 ht) hκ) ω hd hk a

/-- The stiffened Christoffel operator along the poling axis depends on `(λ, e, κ)` only through
`c̄ = λ + 2μ + e²/κ`: `−k²(μ a + (c̄ − μ)(n·a) n) + ρω² a`. -/
theorem christoffel_axis (m : PZMedium) (hn : ‖m.n‖ = 1) (ω : ℝ) (k : ℂ) (a : Fin 3 → ℂ)
    (j : Fin 3) :
    christoffel m ω k m.n a j = -(k ^ 2) * (m.mu * a j + (m.cbar - m.mu) * dotDir m.n a *
      (m.n j : ℂ)) + (m.rho : ℂ) * (ω : ℂ) ^ 2 * a j := by
  unfold christoffel PZMedium.cbar PZMedium.M
  rw [nd_self hn]; push_cast; ring

/-- **Obstruction along the poling axis.** In the bulk along `n` the mechanical data see only
`c̄ = c + e²/κ` (and `μ, ρ`): media with equal `c̄` are indistinguishable, so `(c, e, κ)` are
not separately identifiable from them. -/
theorem axis_obstruction (m m' : PZMedium) (hmu : m'.mu = m.mu) (hrho : m'.rho = m.rho)
    (hnn : m'.n = m.n) (hc : m'.cbar = m.cbar) (hn : ‖m.n‖ = 1) (hκ : m.kap ≠ 0)
    (hκ' : m'.kap ≠ 0) (ω : ℝ) {k : ℂ} (hk : k ≠ 0) (a : Fin 3 → ℂ) :
    MechVisible m ω k m.n a ↔ MechVisible m' ω k m.n a := by
  have hn' : ‖m'.n‖ = 1 := hnn ▸ hn
  rw [mechVisible_iff m ω hn hk hκ, mechVisible_iff m' ω (hnn ▸ hn') hk hκ']
  have : ∀ j, christoffel m' ω k m.n a j = christoffel m ω k m.n a j := by
    intro j
    have h' := christoffel_axis m' hn' ω k a j
    rw [hnn] at h'
    rw [h', christoffel_axis m hn, hmu, hrho, hc]
  simp only [this]

/-- **Explicit witness**: the piezoelectric medium `(λ, μ, ρ, e, κ) = (0, 1, 1, 1, 1)` and the
**non-piezoelectric** medium `(1, 1, 1, 0, 1)` (both `c̄ = 3`, but `c = 2` vs `c = 3`) have the same
mechanical data along the axis; the short-circuit wave tells them apart. -/
theorem axis_witness (n : E3) (hn : ‖n‖ = 1) (ω : ℝ) {k : ℂ} (hk : k ≠ 0) (a : Fin 3 → ℂ) :
    (MechVisible ⟨0, 1, 1, 1, 1, n⟩ ω k n a ↔ MechVisible ⟨1, 1, 1, 0, 1, n⟩ ω k n a) ∧
      PZMedium.M ⟨0, 1, 1, 1, 1, n⟩ ≠ PZMedium.M ⟨1, 1, 1, 0, 1, n⟩ ∧
      PZMedium.cbar ⟨0, 1, 1, 1, 1, n⟩ = PZMedium.cbar ⟨1, 1, 1, 0, 1, n⟩ := by
  have hc : PZMedium.cbar ⟨0, 1, 1, 1, 1, n⟩ = PZMedium.cbar ⟨1, 1, 1, 0, 1, n⟩ := by
    simp only [PZMedium.cbar, PZMedium.M]; norm_num
  refine ⟨(axis_obstruction ⟨0, 1, 1, 1, 1, n⟩ ⟨1, 1, 1, 0, 1, n⟩ rfl rfl rfl hc.symm hn
    one_ne_zero one_ne_zero ω hk a), ?_, hc⟩
  simp only [PZMedium.M]; norm_num

/-- Without piezoelectricity (`e = 0`) the permittivity is invisible to every open-circuit and
short-circuit plane wave: `κ` needs a purely electrical measurement. -/
theorem kap_invisible_of_e_zero (m : PZMedium) (he : m.e = 0) (hκ : m.kap ≠ 0) {κ' : ℝ}
    (hκ' : κ' ≠ 0) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) {k : ℂ} (hk : k ≠ 0) (a : Fin 3 → ℂ)
    (ψ : ℂ) :
    (Solves m ω (planeWave k d a) (scalarWave k d ψ) ↔
      Solves { m with kap := κ' } ω (planeWave k d a) (scalarWave k d ψ)) ∧
    (ShortSolves m ω (planeWave k d a) ↔ ShortSolves { m with kap := κ' } ω (planeWave k d a)) := by
  refine ⟨?_, Iff.rfl⟩
  rw [solves_planeWave_iff m ω hd hk hκ, solves_planeWave_iff _ ω hd hk hκ']
  simp only [christoffel, he]
  simp

/-! ## Separation with the extra (electrical / short-circuit) data -/

/-- A modulus read off a dispersion relation `ρω² = k² c`: `c = ρω²/k²`. -/
def recModulus (rho ω : ℝ) (k : ℂ) : ℂ := (rho : ℂ) * (ω : ℂ) ^ 2 / k ^ 2

/-- Recovered piezoelectric constant `e = (c̄ − c)/r`, `r = ψ/α` the measured potential ratio. -/
def recE (rho ω : ℝ) (kO kS r : ℂ) : ℂ := (recModulus rho ω kO - recModulus rho ω kS) / r

/-- Recovered permittivity `κ = (c̄ − c)/r²`. -/
def recKap (rho ω : ℝ) (kO kS r : ℂ) : ℂ := (recModulus rho ω kO - recModulus rho ω kS) / r ^ 2

/-- **Separation of `(c, e, κ)` along the poling axis.** With the density known, an open-circuit
longitudinal wave (wavenumber `kO`, with its **potential** amplitude `ψ` measured), a
short-circuit longitudinal wave (`kS`) and a transverse wave (`kT`) at the same `ω` determine
`c̄, c = λ + 2μ, μ, λ, e, κ` exactly (for `e ≠ 0`). -/
theorem piezo_separation (m : PZMedium) (h : m.IsAdmissible) (he : m.e ≠ 0) (ω : ℝ)
    {kO kS kT α ψ ψT : ℂ} {a : Fin 3 → ℂ} (hkO : kO ≠ 0) (hkS : kS ≠ 0) (hkT : kT ≠ 0)
    (hα : α ≠ 0) (hna : dotDir m.n a = 0) (ha : a ≠ 0)
    (hO : Solves m ω (planeWave kO m.n (dirAmp m.n α)) (scalarWave kO m.n ψ))
    (hS : ShortSolves m ω (planeWave kS m.n (dirAmp m.n α)))
    (hT : Solves m ω (planeWave kT m.n a) (scalarWave kT m.n ψT)) :
    (m.cbar : ℂ) = recModulus m.rho ω kO ∧ (m.M : ℂ) = recModulus m.rho ω kS ∧
      (m.mu : ℂ) = recModulus m.rho ω kT ∧
      (m.lam : ℂ) = recModulus m.rho ω kS - 2 * recModulus m.rho ω kT ∧
      (m.e : ℂ) = recE m.rho ω kO kS (ψ / α) ∧ (m.kap : ℂ) = recKap m.rho ω kO kS (ψ / α) := by
  obtain ⟨_, _, _, hκpos, hn⟩ := h
  have hκ : m.kap ≠ 0 := hκpos.ne'
  have hκc : (m.kap : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hec : (m.e : ℂ) ≠ 0 := by exact_mod_cast he
  obtain ⟨hψ, hOd⟩ := (axis_longitudinal m ω hn hkO hκ hα ψ).1 hO
  have hSd := (short_axis_longitudinal m ω hn hα).1 hS
  obtain ⟨-, hTd⟩ := (axis_transverse m ω hn hkT hκ hna ha ψT).1 hT
  have h1 : (m.cbar : ℂ) = recModulus m.rho ω kO := by
    unfold recModulus; rw [hOd]; field_simp
  have h2 : (m.M : ℂ) = recModulus m.rho ω kS := by
    unfold recModulus; rw [hSd]; field_simp
  have h3 : (m.mu : ℂ) = recModulus m.rho ω kT := by
    unfold recModulus; rw [hTd]; field_simp
  have hr : ψ / α = m.e / m.kap := by rw [hψ]; field_simp
  have hdiff : recModulus m.rho ω kO - recModulus m.rho ω kS = (m.e : ℂ) ^ 2 / m.kap := by
    rw [← h1, ← h2, ← ofReal_sub, m.cbar_sub_M]; push_cast; ring
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [← h2, ← h3]; unfold PZMedium.M; push_cast; ring
  · unfold recE; rw [hdiff, hr]; field_simp
  · unfold recKap; rw [hdiff, hr]; field_simp

/-! ## Heterogeneous scalar model and the coupled Born block form

The scalar (antiplane-type) quasi-static piezoelectric system with variable coefficients:
`∇·(c∇u + e∇φ) + ρω²u = 0`, `∇·(e∇u − κ∇φ) = 0`. Its energy (weak-form) density is the block
form `c ∇u₁·∇u₂ + e(∇u₁·∇φ₂ + ∇φ₁·∇u₂) − κ ∇φ₁·∇φ₂`, which is linear in the coefficients; the
Born (first-order) data of a coefficient perturbation `(δc, δe, δκ)` are its integral against
incident and outgoing coupled plane waves. -/

/-- Heterogeneous scalar momentum equation `∇·(c∇u + e∇φ) + ρω²u`. -/
def hetMech (c e : E3 → ℂ) (rho ω : ℝ) (u φ : E3 → ℂ) (x : E3) : ℂ :=
  ∑ l, pd l (fun y => c y * pd l u y + e y * pd l φ y) x + (rho : ℂ) * (ω : ℂ) ^ 2 * u x

/-- Heterogeneous scalar Gauss law `∇·(e∇u − κ∇φ)`. -/
def hetGauss (e κ : E3 → ℂ) (u φ : E3 → ℂ) (x : E3) : ℂ :=
  ∑ l, pd l (fun y => e y * pd l u y - κ y * pd l φ y) x

theorem pd_flux_scalarWave (l : Fin 3) (c e k α ψ : ℂ) (d x : E3) :
    pd l (fun y => c * pd l (scalarWave k d α) y + e * pd l (scalarWave k d ψ) y) x =
      -(k ^ 2 * (d l : ℂ) ^ 2) * (c * α + e * ψ) * phase k d x := by
  have hsw : ∀ β, scalarWave k d β = fun y => β * phase k d y := fun _ => rfl
  have : (fun y => c * pd l (scalarWave k d α) y + e * pd l (scalarWave k d ψ) y) =
      fun y => (I * k * (d l : ℂ) * (c * α + e * ψ)) * phase k d y := by
    funext y; rw [hsw α, hsw ψ, pd_phase, pd_phase]; ring
  rw [this, pd_phase]
  ring_nf; rw [I_sq]; ring

/-- **Stiffening in the homogeneous scalar model**: for `k ≠ 0`, `κ ≠ 0` a coupled plane wave
`(α, ψ) e^{ik⟨d,x⟩}` solves both equations iff `ψ = (e/κ) α` and `ρω² α = k² (c + e²/κ) α`. -/
theorem scalar_planeWave_iff {d : E3} (hd : ‖d‖ = 1) {k : ℂ} (hk : k ≠ 0) (c e κ : ℂ)
    (hκ : κ ≠ 0) (rho ω : ℝ) (α ψ : ℂ) :
    (∀ x, hetMech (fun _ => c) (fun _ => e) rho ω (scalarWave k d α) (scalarWave k d ψ) x = 0 ∧
        hetGauss (fun _ => e) (fun _ => κ) (scalarWave k d α) (scalarWave k d ψ) x = 0) ↔
      ψ = e / κ * α ∧ (rho : ℂ) * (ω : ℂ) ^ 2 * α = k ^ 2 * (c + e ^ 2 / κ) * α := by
  have h := sum_sq_eq_one hd
  simp only [Fin.sum_univ_three] at h
  have hm : ∀ x, hetMech (fun _ => c) (fun _ => e) rho ω (scalarWave k d α) (scalarWave k d ψ) x
      = (-(k ^ 2) * (c * α + e * ψ) + (rho : ℂ) * (ω : ℂ) ^ 2 * α) * phase k d x := by
    intro x
    simp only [hetMech, pd_flux_scalarWave, Fin.sum_univ_three, scalarWave]
    linear_combination (-(k ^ 2) * (c * α + e * ψ) * phase k d x) * h
  have hg : ∀ x, hetGauss (fun _ => e) (fun _ => κ) (scalarWave k d α) (scalarWave k d ψ) x
      = (-(k ^ 2) * (e * α - κ * ψ)) * phase k d x := by
    intro x
    simp only [hetGauss, sub_eq_add_neg, ← neg_mul]
    simp only [pd_flux_scalarWave, Fin.sum_univ_three]
    linear_combination (-(k ^ 2) * (e * α + -κ * ψ) * phase k d x) * h
  simp only [hm, hg, mul_eq_zero, phase_ne_zero, or_false]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := hx 0
    have hge : e * α - κ * ψ = 0 := by
      rcases h2 with h2 | h2
      · exact absurd h2 (neg_ne_zero.2 hk2)
      · exact h2
    have hψ : ψ = e / κ * α := by field_simp; linear_combination -hge
    refine ⟨hψ, ?_⟩
    rw [hψ] at h1
    linear_combination h1
  · rintro ⟨hψ, h1⟩ _
    refine ⟨?_, Or.inr (by rw [hψ]; field_simp; ring)⟩
    rw [hψ]
    linear_combination h1

/-- `∇f · ∇g` (bilinear, no conjugation). -/
def gradDot (f g : E3 → ℂ) (x : E3) : ℂ := ∑ l, pd l f x * pd l g x

/-- The coupled **block energy density** of coefficients `(c, e, κ)` on the field pairs
`(u₁, φ₁)`, `(u₂, φ₂)`. -/
def weakDensity (c e κ : E3 → ℂ) (u₁ φ₁ u₂ φ₂ : E3 → ℂ) (x : E3) : ℂ :=
  c x * gradDot u₁ u₂ x + e x * (gradDot u₁ φ₂ x + gradDot φ₁ u₂ x) - κ x * gradDot φ₁ φ₂ x

/-- The block density is **linear in the coefficients**: perturbing `(c, e, κ)` by
`t (δc, δe, δκ)` adds exactly `t` times the density of the perturbation (so the Born term is
exact at first order and has no higher-order part at the level of the form). -/
theorem weakDensity_perturb (c e κ δc δe δκ : E3 → ℂ) (t : ℂ) (u₁ φ₁ u₂ φ₂ : E3 → ℂ)
    (x : E3) :
    weakDensity (fun y => c y + t * δc y) (fun y => e y + t * δe y) (fun y => κ y + t * δκ y)
        u₁ φ₁ u₂ φ₂ x =
      weakDensity c e κ u₁ φ₁ u₂ φ₂ x + t * weakDensity δc δe δκ u₁ φ₁ u₂ φ₂ x := by
  unfold weakDensity; ring

/-- The coupled **Born block form** of the perturbation `(δc, δe, δκ)`. -/
def bornForm (δc δe δκ : E3 → ℂ) (u₁ φ₁ u₂ φ₂ : E3 → ℂ) : ℂ :=
  ∫ x, weakDensity δc δe δκ u₁ φ₁ u₂ φ₂ x

/-- **Reciprocity**: the Born block form is symmetric in the two field pairs. -/
theorem bornForm_symm (δc δe δκ : E3 → ℂ) (u₁ φ₁ u₂ φ₂ : E3 → ℂ) :
    bornForm δc δe δκ u₁ φ₁ u₂ φ₂ = bornForm δc δe δκ u₂ φ₂ u₁ φ₁ := by
  unfold bornForm
  congr 1; funext x
  simp only [weakDensity, gradDot, Fin.sum_univ_three]; ring

theorem pd_const_mul (l : Fin 3) (r : ℂ) (u : E3 → ℂ) (x : E3) :
    pd l (fun y => r * u y) x = r * pd l u x := by
  unfold pd
  exact congrFun (deriv_const_mul_field' (𝕜 := ℝ) r) 0

/-- **Natural (open-circuit) incidence** `φ = r u` (`r = e/κ` of the background,
`scalar_planeWave_iff`): the Born block form sees only `δc + 2r δe − r² δκ`, for **any** fields. -/
theorem bornForm_natural (δc δe δκ : E3 → ℂ) (r : ℂ) (u₁ u₂ : E3 → ℂ) :
    bornForm δc δe δκ u₁ (fun x => r * u₁ x) u₂ (fun x => r * u₂ x) =
      ∫ x, (δc x + 2 * r * δe x - r ^ 2 * δκ x) * gradDot u₁ u₂ x := by
  unfold bornForm
  congr 1; funext x
  simp only [weakDensity, gradDot, pd_const_mul, Fin.sum_univ_three]; ring

/-- **Born-level obstruction**: any perturbation with `δc + 2r δe − r² δκ = 0` (a
two-dimensional family, e.g. `(−2r g, g, 0)` or `(r² g, 0, g)` for an arbitrary `g`) is
invisible to all natural-incidence Born data. -/
theorem bornForm_natural_invisible (δc δe δκ : E3 → ℂ) (r : ℂ)
    (h : ∀ x, δc x + 2 * r * δe x - r ^ 2 * δκ x = 0) (u₁ u₂ : E3 → ℂ) :
    bornForm δc δe δκ u₁ (fun x => r * u₁ x) u₂ (fun x => r * u₂ x) = 0 := by
  rw [bornForm_natural]; simp [h]

/-- The natural-incidence combination is the **linearisation of `c̄ = c + e²/κ`**:
`d/dt (c + tδc + (e + tδe)²/(κ + tδκ)) |₀ = δc + 2(e/κ) δe − (e/κ)² δκ`. -/
theorem hasDerivAt_cbar (c e κ δc δe δκ : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (fun t : ℝ => c + t * δc + (e + t * δe) ^ 2 / (κ + t * δκ))
      (δc + 2 * (e / κ) * δe - (e / κ) ^ 2 * δκ) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => c + t * δc) δc 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δc).const_add c
  have h2 : HasDerivAt (fun t : ℝ => e + t * δe) δe 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δe).const_add e
  have h3 : HasDerivAt (fun t : ℝ => κ + t * δκ) δκ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δκ).const_add κ
  have h4 := h1.add ((h2.pow 2).div h3 (by simpa using hκ))
  convert h4 using 1
  simp only [Pi.pow_apply, zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-! ### Born data of plane waves: Fourier samples -/

/-- Born frequency `ξ = −(k₁d₁ + k₂d₂)/(2π)` (Mathlib's `e^{−2πi⟨x,ξ⟩}` convention). -/
def bornFreq (k₁ : ℝ) (d₁ : E3) (k₂ : ℝ) (d₂ : E3) : E3 := -(2 * Real.pi)⁻¹ • (k₁ • d₁ + k₂ • d₂)

theorem phase_mul_phase (k₁ k₂ : ℝ) (d₁ d₂ x : E3) :
    phase k₁ d₁ x * phase k₂ d₂ x =
      exp (((-2 * Real.pi * inner ℝ x (bornFreq k₁ d₁ k₂ d₂) : ℝ) : ℂ) * I) := by
  unfold phase bornFreq
  rw [← exp_add]
  congr 1
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  simp only [inner_smul_right, inner_add_right, real_inner_comm x d₁, real_inner_comm x d₂]
  push_cast
  field_simp

theorem gradDot_scalarWave (k₁ k₂ : ℝ) (d₁ d₂ : E3) (α₁ α₂ : ℂ) (x : E3) :
    gradDot (scalarWave k₁ d₁ α₁) (scalarWave k₂ d₂ α₂) x =
      -((k₁ * k₂ * inner ℝ d₁ d₂ : ℝ) : ℂ) * (α₁ * α₂) * (phase k₁ d₁ x * phase k₂ d₂ x) := by
  have hsw : ∀ (k : ℝ) d β, scalarWave k d β = fun y => β * phase k d y := fun _ _ _ => rfl
  simp only [gradDot, hsw, pd_phase, Fin.sum_univ_three]
  have : (inner ℝ d₁ d₂ : ℝ) = d₁ 0 * d₂ 0 + d₁ 1 * d₂ 1 + d₁ 2 * d₂ 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [this]; push_cast
  ring_nf; rw [I_sq]; ring

/-- Born data at frequency `ξ` multiply an integrable perturbation by the Fourier kernel. -/
theorem integrable_kernel_mul {f : E3 → ℂ} (hf : MeasureTheory.Integrable f) (ξ : E3) :
    MeasureTheory.Integrable (fun x => exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * I) * f x) := by
  refine hf.bdd_mul (c := 1) ?_ (MeasureTheory.ae_of_all _ fun x => ?_)
  · exact (Continuous.cexp (by fun_prop)).aestronglyMeasurable
  · rw [norm_exp_ofReal_mul_I]

/-- **Born block data of coupled plane waves are Fourier samples**: for incident
`(α₁, ψ₁) e^{ik₁⟨d₁,x⟩}` and outgoing `(α₂, ψ₂) e^{ik₂⟨d₂,x⟩}`,
`B = −k₁k₂⟨d₁,d₂⟩ (α₁α₂ 𝓕δc(ξ) + (α₁ψ₂ + ψ₁α₂) 𝓕δe(ξ) − ψ₁ψ₂ 𝓕δκ(ξ))`, `ξ = bornFreq`. -/
theorem bornForm_planeWave {δc δe δκ : E3 → ℂ} (hc : MeasureTheory.Integrable δc)
    (he : MeasureTheory.Integrable δe) (hκ : MeasureTheory.Integrable δκ) (k₁ k₂ : ℝ)
    (d₁ d₂ : E3) (α₁ ψ₁ α₂ ψ₂ : ℂ) :
    bornForm δc δe δκ (scalarWave k₁ d₁ α₁) (scalarWave k₁ d₁ ψ₁) (scalarWave k₂ d₂ α₂)
        (scalarWave k₂ d₂ ψ₂) =
      -((k₁ * k₂ * inner ℝ d₁ d₂ : ℝ) : ℂ) *
        (α₁ * α₂ * 𝓕 δc (bornFreq k₁ d₁ k₂ d₂) +
          (α₁ * ψ₂ + ψ₁ * α₂) * 𝓕 δe (bornFreq k₁ d₁ k₂ d₂) -
          ψ₁ * ψ₂ * 𝓕 δκ (bornFreq k₁ d₁ k₂ d₂)) := by
  set ξ := bornFreq k₁ d₁ k₂ d₂
  set K : ℂ := -((k₁ * k₂ * inner ℝ d₁ d₂ : ℝ) : ℂ)
  set E : E3 → ℂ := fun x => exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * I)
  have hpt : ∀ x, weakDensity δc δe δκ (scalarWave k₁ d₁ α₁) (scalarWave k₁ d₁ ψ₁)
      (scalarWave k₂ d₂ α₂) (scalarWave k₂ d₂ ψ₂) x =
      K * (α₁ * α₂ * (E x * δc x) + (α₁ * ψ₂ + ψ₁ * α₂) * (E x * δe x) -
        ψ₁ * ψ₂ * (E x * δκ x)) := by
    intro x
    simp only [weakDensity, gradDot_scalarWave, phase_mul_phase, K, E, ξ]; ring
  unfold bornForm
  simp only [hpt]
  have ic : MeasureTheory.Integrable (fun x => E x * δc x) := integrable_kernel_mul hc ξ
  have ie : MeasureTheory.Integrable (fun x => E x * δe x) := integrable_kernel_mul he ξ
  have ik : MeasureTheory.Integrable (fun x => E x * δκ x) := integrable_kernel_mul hκ ξ
  have hsum : MeasureTheory.Integrable (fun x => α₁ * α₂ * (E x * δc x) +
      (α₁ * ψ₂ + ψ₁ * α₂) * (E x * δe x)) := (ic.const_mul _).add (ie.const_mul _)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hsum (ik.const_mul _),
    MeasureTheory.integral_add (ic.const_mul _) (ie.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  simp only [Real.fourier_eq', smul_eq_mul, E]

/-! ### Separation of `(δc, δe, δκ)` with open- and short-circuit configurations -/

/-- Open–open data: open-circuit incident and outgoing waves `(1, r) e^{ik⟨d,x⟩}`. -/
def bornOO (δc δe δκ : E3 → ℂ) (r : ℂ) (k₁ : ℝ) (d₁ : E3) (k₂ : ℝ) (d₂ : E3) : ℂ :=
  bornForm δc δe δκ (scalarWave k₁ d₁ 1) (scalarWave k₁ d₁ r) (scalarWave k₂ d₂ 1)
    (scalarWave k₂ d₂ r)

/-- Open–short data: open-circuit incident wave `(1, r)`, short-circuit outgoing wave `(1, 0)`. -/
def bornOS (δc δe δκ : E3 → ℂ) (r : ℂ) (k₁ : ℝ) (d₁ : E3) (k₂ : ℝ) (d₂ : E3) : ℂ :=
  bornForm δc δe δκ (scalarWave k₁ d₁ 1) (scalarWave k₁ d₁ r) (scalarWave k₂ d₂ 1)
    (scalarWave k₂ d₂ 0)

/-- Short–short data: short-circuit waves `(1, 0)` (electrodes hold `φ = 0`). -/
def bornSS (δc δe δκ : E3 → ℂ) (k₁ : ℝ) (d₁ : E3) (k₂ : ℝ) (d₂ : E3) : ℂ :=
  bornForm δc δe δκ (scalarWave k₁ d₁ 1) (scalarWave k₁ d₁ 0) (scalarWave k₂ d₂ 1)
    (scalarWave k₂ d₂ 0)

/-- Recovered `𝓕δc(ξ) = −SS/K`. -/
def recFc (K SS : ℂ) : ℂ := -SS / K

/-- Recovered `𝓕δe(ξ) = −(OS − SS)/(rK)`. -/
def recFe (K r OS SS : ℂ) : ℂ := -(OS - SS) / (r * K)

/-- Recovered `𝓕δκ(ξ) = (OO − 2 OS + SS)/(r²K)`. -/
def recFk (K r OO OS SS : ℂ) : ℂ := (OO - 2 * OS + SS) / (r ^ 2 * K)

/-- **Born separation formulas.** If the three configurations hit the same Born frequency `ξ`
with nonzero factors `K = k₁k₂⟨d₁,d₂⟩` and the coupling ratio `r = e/κ ≠ 0`, the three Fourier
samples `𝓕δc(ξ), 𝓕δe(ξ), 𝓕δκ(ξ)` are given exactly by `recFc, recFe, recFk`. -/
theorem born_separation {δc δe δκ : E3 → ℂ} (hc : MeasureTheory.Integrable δc)
    (he : MeasureTheory.Integrable δe) (hκ : MeasureTheory.Integrable δκ) {r : ℂ} (hr : r ≠ 0)
    {ξ : E3} {a₁ b₁ a₂ b₂ c₁ c₂ : ℝ} {p₁ q₁ p₂ q₂ s₁ s₂ : E3}
    (hOO : bornFreq a₁ p₁ a₂ p₂ = ξ) (hOS : bornFreq b₁ q₁ b₂ q₂ = ξ)
    (hSS : bornFreq c₁ s₁ c₂ s₂ = ξ) (hKO : a₁ * a₂ * inner ℝ p₁ p₂ ≠ 0)
    (hKOS : b₁ * b₂ * inner ℝ q₁ q₂ ≠ 0) (hKS : c₁ * c₂ * inner ℝ s₁ s₂ ≠ 0) :
    𝓕 δc ξ = recFc (c₁ * c₂ * inner ℝ s₁ s₂ : ℝ) (bornSS δc δe δκ c₁ s₁ c₂ s₂) ∧
      𝓕 δe ξ = (recFe (b₁ * b₂ * inner ℝ q₁ q₂ : ℝ) r (bornOS δc δe δκ r b₁ q₁ b₂ q₂) 0 +
        (bornSS δc δe δκ c₁ s₁ c₂ s₂) / (c₁ * c₂ * inner ℝ s₁ s₂ : ℝ) / r) ∧
      𝓕 δκ ξ = (bornOO δc δe δκ r a₁ p₁ a₂ p₂ / (a₁ * a₂ * inner ℝ p₁ p₂ : ℝ) -
        2 * bornOS δc δe δκ r b₁ q₁ b₂ q₂ / (b₁ * b₂ * inner ℝ q₁ q₂ : ℝ) +
        bornSS δc δe δκ c₁ s₁ c₂ s₂ / (c₁ * c₂ * inner ℝ s₁ s₂ : ℝ)) / r ^ 2 := by
  have hKO' : ((a₁ * a₂ * inner ℝ p₁ p₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hKO
  have hKOS' : ((b₁ * b₂ * inner ℝ q₁ q₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hKOS
  have hKS' : ((c₁ * c₂ * inner ℝ s₁ s₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hKS
  simp only [bornOO, bornOS, bornSS, bornForm_planeWave hc he hκ, hOO, hOS, hSS, recFc, recFe]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- The unit vector `−ξ/‖ξ‖` and the parallel probe: if `k₁ + k₂ = 2π‖ξ‖` then
`bornFreq k₁ u k₂ u = ξ`. -/
theorem bornFreq_parallel {ξ : E3} (hξ : ξ ≠ 0) {k₁ k₂ : ℝ}
    (hk : k₁ + k₂ = 2 * Real.pi * ‖ξ‖) :
    bornFreq k₁ (-‖ξ‖⁻¹ • ξ) k₂ (-‖ξ‖⁻¹ • ξ) = ξ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  unfold bornFreq
  rw [← add_smul, smul_smul, smul_smul, hk]
  have : -(2 * Real.pi)⁻¹ * (2 * Real.pi * ‖ξ‖) * -‖ξ‖⁻¹ = 1 := by field_simp
  rw [this, one_smul]

theorem inner_parallel {ξ : E3} (hξ : ξ ≠ 0) :
    inner ℝ (-‖ξ‖⁻¹ • ξ) (-‖ξ‖⁻¹ • ξ) = (1 : ℝ) := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  rw [real_inner_self_eq_norm_sq, norm_smul, norm_neg, norm_inv, norm_norm]
  field_simp

theorem continuous_fourier_of_integrable {f : E3 → ℂ} (hf : MeasureTheory.Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simpa using continuous_inner) hf

/-- **Born uniqueness (Fourier level)** for one frequency family: with open-circuit and
short-circuit slownesses `sO, sS > 0` (`k = ω s`) and coupling ratio `r ≠ 0`, if two
integrable perturbation triples give the same open–open, open–short and short–short Born data
for every `ω > 0` and all unit directions, their Fourier transforms coincide everywhere. -/
theorem born_unique_fourier {δc δe δκ δc' δe' δκ' : E3 → ℂ}
    (hc : MeasureTheory.Integrable δc) (he : MeasureTheory.Integrable δe)
    (hκ : MeasureTheory.Integrable δκ) (hc' : MeasureTheory.Integrable δc')
    (he' : MeasureTheory.Integrable δe') (hκ' : MeasureTheory.Integrable δκ')
    {r : ℂ} (hr : r ≠ 0) {sO sS : ℝ} (hsO : 0 < sO) (hsS : 0 < sS)
    (hOO : ∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
      bornOO δc δe δκ r (ω * sO) d₁ (ω * sO) d₂ = bornOO δc' δe' δκ' r (ω * sO) d₁ (ω * sO) d₂)
    (hOS : ∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
      bornOS δc δe δκ r (ω * sO) d₁ (ω * sS) d₂ = bornOS δc' δe' δκ' r (ω * sO) d₁ (ω * sS) d₂)
    (hSS : ∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
      bornSS δc δe δκ (ω * sS) d₁ (ω * sS) d₂ = bornSS δc' δe' δκ' (ω * sS) d₁ (ω * sS) d₂) :
    𝓕 δc = 𝓕 δc' ∧ 𝓕 δe = 𝓕 δe' ∧ 𝓕 δκ = 𝓕 δκ' := by
  have hπ : 0 < Real.pi := Real.pi_pos
  -- equality on `ξ ≠ 0`
  have key : ∀ ξ : E3, ξ ≠ 0 → 𝓕 δc ξ = 𝓕 δc' ξ ∧ 𝓕 δe ξ = 𝓕 δe' ξ ∧ 𝓕 δκ ξ = 𝓕 δκ' ξ := by
    intro ξ hξ
    have hnpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    set u : E3 := -‖ξ‖⁻¹ • ξ
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_neg, norm_inv, norm_norm]; field_simp
    have huu := inner_parallel hξ
    -- the three frequencies
    set ωS := Real.pi * ‖ξ‖ / sS
    set ωO := Real.pi * ‖ξ‖ / sO
    set ωM := 2 * Real.pi * ‖ξ‖ / (sO + sS)
    have hωS : 0 < ωS := by positivity
    have hωO : 0 < ωO := by positivity
    have hωM : 0 < ωM := by positivity
    have fS : bornFreq (ωS * sS) u (ωS * sS) u = ξ :=
      bornFreq_parallel hξ (by simp only [ωS]; field_simp; ring)
    have fO : bornFreq (ωO * sO) u (ωO * sO) u = ξ :=
      bornFreq_parallel hξ (by simp only [ωO]; field_simp; ring)
    have fM : bornFreq (ωM * sO) u (ωM * sS) u = ξ :=
      bornFreq_parallel hξ (by simp only [ωM]; field_simp)
    have KS : ((ωS * sS * (ωS * sS) * inner ℝ u u : ℝ) : ℂ) ≠ 0 := by
      rw [huu]; exact_mod_cast (by positivity : (0:ℝ) < ωS * sS * (ωS * sS) * 1).ne'
    have KO : ((ωO * sO * (ωO * sO) * inner ℝ u u : ℝ) : ℂ) ≠ 0 := by
      rw [huu]; exact_mod_cast (by positivity : (0:ℝ) < ωO * sO * (ωO * sO) * 1).ne'
    have KM : ((ωM * sO * (ωM * sS) * inner ℝ u u : ℝ) : ℂ) ≠ 0 := by
      rw [huu]; exact_mod_cast (by positivity : (0:ℝ) < ωM * sO * (ωM * sS) * 1).ne'
    have eS := hSS ωS hωS u u hu hu
    have eO := hOO ωO hωO u u hu hu
    have eM := hOS ωM hωM u u hu hu
    simp only [bornOO, bornOS, bornSS, bornForm_planeWave hc he hκ,
      bornForm_planeWave hc' he' hκ', fS, fO, fM] at eS eO eM
    have hC : 𝓕 δc ξ = 𝓕 δc' ξ := by
      have := mul_left_cancel₀ (neg_ne_zero.2 KS) eS
      simpa using this
    have hE : 𝓕 δe ξ = 𝓕 δe' ξ := by
      have := mul_left_cancel₀ (neg_ne_zero.2 KM) eM
      rw [hC] at this
      have h2 : r * (𝓕 δe ξ - 𝓕 δe' ξ) = 0 := by linear_combination this
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hr)
    refine ⟨hC, hE, ?_⟩
    have := mul_left_cancel₀ (neg_ne_zero.2 KO) eO
    rw [hC, hE] at this
    have h2 : r ^ 2 * (𝓕 δκ ξ - 𝓕 δκ' ξ) = 0 := by linear_combination -this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hr))
  -- extend to `ξ = 0` by continuity of the Fourier transform of `L¹` functions
  have hd : Dense ({0}ᶜ : Set E3) := dense_compl_singleton 0
  refine ⟨?_, ?_, ?_⟩
  · exact Continuous.ext_on hd (continuous_fourier_of_integrable hc)
      (continuous_fourier_of_integrable hc') fun ξ hξ => (key ξ hξ).1
  · exact Continuous.ext_on hd (continuous_fourier_of_integrable he)
      (continuous_fourier_of_integrable he') fun ξ hξ => (key ξ hξ).2.1
  · exact Continuous.ext_on hd (continuous_fourier_of_integrable hκ)
      (continuous_fourier_of_integrable hκ') fun ξ hξ => (key ξ hξ).2.2

/-- **Born uniqueness (function level)**: under the hypotheses of `born_unique_fourier`, if the
perturbations are moreover continuous with integrable Fourier transforms, then
`(δc, δe, δκ) = (δc', δe', δκ')`. -/
theorem born_unique {δc δe δκ δc' δe' δκ' : E3 → ℂ}
    (hc : MeasureTheory.Integrable δc) (he : MeasureTheory.Integrable δe)
    (hκ : MeasureTheory.Integrable δκ) (hc' : MeasureTheory.Integrable δc')
    (he' : MeasureTheory.Integrable δe') (hκ' : MeasureTheory.Integrable δκ')
    (cc : Continuous δc) (ce : Continuous δe) (cκ : Continuous δκ) (cc' : Continuous δc')
    (ce' : Continuous δe') (cκ' : Continuous δκ')
    (fc : MeasureTheory.Integrable (𝓕 δc)) (fe : MeasureTheory.Integrable (𝓕 δe))
    (fκ : MeasureTheory.Integrable (𝓕 δκ)) (fc' : MeasureTheory.Integrable (𝓕 δc'))
    (fe' : MeasureTheory.Integrable (𝓕 δe')) (fκ' : MeasureTheory.Integrable (𝓕 δκ'))
    {r : ℂ} (hr : r ≠ 0) {sO sS : ℝ} (hsO : 0 < sO) (hsS : 0 < sS)
    (hOO : ∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
      bornOO δc δe δκ r (ω * sO) d₁ (ω * sO) d₂ = bornOO δc' δe' δκ' r (ω * sO) d₁ (ω * sO) d₂)
    (hOS : ∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
      bornOS δc δe δκ r (ω * sO) d₁ (ω * sS) d₂ = bornOS δc' δe' δκ' r (ω * sO) d₁ (ω * sS) d₂)
    (hSS : ∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
      bornSS δc δe δκ (ω * sS) d₁ (ω * sS) d₂ = bornSS δc' δe' δκ' (ω * sS) d₁ (ω * sS) d₂) :
    δc = δc' ∧ δe = δe' ∧ δκ = δκ' := by
  obtain ⟨h1, h2, h3⟩ :=
    born_unique_fourier hc he hκ hc' he' hκ' hr hsO hsS hOO hOS hSS
  refine ⟨?_, ?_, ?_⟩
  · rw [← cc.fourierInv_fourier_eq hc fc, ← cc'.fourierInv_fourier_eq hc' fc', h1]
  · rw [← ce.fourierInv_fourier_eq he fe, ← ce'.fourierInv_fourier_eq he' fe', h2]
  · rw [← cκ.fourierInv_fourier_eq hκ fκ, ← cκ'.fourierInv_fourier_eq hκ' fκ', h3]

/-- **Capstone (Born level).** For the coupling ratio `r = e/κ ≠ 0` of the background:
(1) natural (open-circuit) incidence alone cannot separate the perturbations: for every `g` the
nonzero-in-general triples `(−2r g, g, 0)` and `(r² g, 0, g)` give zero open-circuit Born data
for all fields, the visible combination being the linearised `δc̄ = δc + 2rδe − r²δκ`;
(2) adding the short-circuit configuration, the open–open, open–short and short–short Born data
over all frequencies and directions determine `(δc, δe, δκ)` (for continuous integrable
perturbations with integrable Fourier transforms). -/
theorem piezoelectric_born_tomography {r : ℂ} (hr : r ≠ 0) {sO sS : ℝ} (hsO : 0 < sO)
    (hsS : 0 < sS) :
    (∀ (g : E3 → ℂ) (u₁ u₂ : E3 → ℂ),
      bornForm (fun x => -2 * r * g x) g (fun _ => 0) u₁ (fun x => r * u₁ x) u₂
          (fun x => r * u₂ x) = 0 ∧
        bornForm (fun x => r ^ 2 * g x) (fun _ => 0) g u₁ (fun x => r * u₁ x) u₂
          (fun x => r * u₂ x) = 0) ∧
    ∀ {δc δe δκ δc' δe' δκ' : E3 → ℂ},
      MeasureTheory.Integrable δc → MeasureTheory.Integrable δe →
      MeasureTheory.Integrable δκ → MeasureTheory.Integrable δc' →
      MeasureTheory.Integrable δe' → MeasureTheory.Integrable δκ' →
      (∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
        bornOO δc δe δκ r (ω * sO) d₁ (ω * sO) d₂ =
          bornOO δc' δe' δκ' r (ω * sO) d₁ (ω * sO) d₂) →
      (∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
        bornOS δc δe δκ r (ω * sO) d₁ (ω * sS) d₂ =
          bornOS δc' δe' δκ' r (ω * sO) d₁ (ω * sS) d₂) →
      (∀ ω : ℝ, 0 < ω → ∀ d₁ d₂ : E3, ‖d₁‖ = 1 → ‖d₂‖ = 1 →
        bornSS δc δe δκ (ω * sS) d₁ (ω * sS) d₂ = bornSS δc' δe' δκ' (ω * sS) d₁ (ω * sS) d₂) →
      𝓕 δc = 𝓕 δc' ∧ 𝓕 δe = 𝓕 δe' ∧ 𝓕 δκ = 𝓕 δκ' := by
  refine ⟨fun g u₁ u₂ => ⟨?_, ?_⟩, fun hc he hκ hc' he' hκ' hOO hOS hSS =>
    born_unique_fourier hc he hκ hc' he' hκ' hr hsO hsS hOO hOS hSS⟩
  · exact bornForm_natural_invisible _ _ _ r (fun x => by ring) u₁ u₂
  · exact bornForm_natural_invisible _ _ _ r (fun x => by ring) u₁ u₂

end MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D
