/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Cosserat (Micropolar) Elastic Tomography in 3D

Track W, rung W1. A homogeneous isotropic **Cosserat (micropolar) elastic solid** in Eringen's
notation: Lamé moduli `λ, μ`, micropolar coupling modulus `κ`, couple-stress moduli `α, β, γ`,
density `ρ` and micro-inertia `j`. The unknowns are the displacement `u` and the
microrotation `φ`.

## Model and sign convention (pinned)

Time factor `e^{−iωt}` (`timeSymbol_inertia`); plane waves `a e^{ik⟨d,x⟩}`, `‖d‖ = 1`.
In the frequency domain (derivatives along coordinate lines, `curl` componentwise):

* momentum: `(λ + 2μ + κ)∇(∇·u) − (μ + κ)∇×∇×u + κ∇×φ + ρω²u = 0` (`momEq`),
* moment of momentum: `(α + β + γ)∇(∇·φ) − γ∇×∇×φ + κ∇×u − 2κφ + ρjω²φ = 0` (`micEq`).

`κ = 0` is classical Navier–Lamé elasticity plus decoupled rotations (`kap_zero_decouple`).

## Main results

* **Exact splitting** (`solves_planeWave_iff`): a plane wave solves the system iff its
  longitudinal displacement obeys the P relation `ρω² = (λ + 2μ + κ)k²` (`pDisp`), its
  longitudinal microrotation obeys `ρjω² − 2κ = (α + β + γ)k²` (`lDisp`), and its transverse
  parts obey a coupled `2 × 2` system. `pWave_iff`, `lWave_iff`: P waves never excite `φ`,
  longitudinal microrotation waves never excite `u`. `exists_transverse_iff`: a nonzero
  transverse wave exists iff `tDisp ω k² = (ρω² − (μ + κ)k²)(ρjω² − 2κ − γk²) − κ²k² = 0`.
* **Roots and cutoff** (`tDisp_eq`, `tDisc_eq`, `transverse_roots`, `transverse_root_real`,
  `tDisp_zero_iff`, `below_cutoff`, `above_cutoff`, `lDisp_root`, `lRoot_pos_iff`,
  `pDisp_root`): the transverse quadratic has real roots (its discriminant is a sum of squares);
  at `k = 0` the coupled branches start at `ω = 0` and at the **optical cutoff**
  `ω₀² = 2κ/(ρj)`; below it one transverse branch propagates and one is evanescent, above it
  both propagate; the longitudinal microrotation propagates iff `ω² > ω₀²`.
* **Classical limit** (`tendsto_acousticRoot`): the acoustic shear branch has
  `k²/ω² → ρ/(μ + κ/2)` as `ω → 0` (classical shear modulus `μ + κ/2`, matching the P modulus
  `λ + 2(μ + κ/2)`).
* **Decoupling of Lamé vs couple-stress parameters** (`pDisp_indep`, `lDisp_indep`,
  `tDisp_indep`, `pRoot_hasDerivAt`): the P branch sees only `(λ + 2μ + κ, ρ)`, the
  longitudinal microrotation only `(ρj, κ, α + β + γ)`, the transverse pair only
  `(ρ, j, μ + κ, κ, γ)`; first-order (Born) P sensitivity is `ω²(δρ M − ρ δM)/M²` with no
  couple-stress term.
* **Identifiability limits**: `alpha_beta_only_sum` (only `α + β` enters the equations),
  `scale_disp` (a common rescaling of moduli and `ρ` is invisible) and `twin_spec`: if
  `μ + κ/2 < γ/j < 2μ + κ`, an explicit different admissible medium (`twin`, swapping the
  transverse pair `(μ + κ)/ρ ↔ γ/(ρj)`) has exactly the same wavenumbers on all three branches
  at every frequency, so `j` is not determined by dispersion data.
* **Recovery** (`cosserat_tomography`): with `ρ` and `j` known, one P root, two
  microrotation roots and the two transverse roots at two frequencies return
  `λ, μ, κ, γ, α + β + γ` exactly by explicit formulas.

## Scope (honest)

Homogeneous medium, plane waves and exact dispersion relations; "tomography" is the
local-parameter level (as in the thermoelastic rung Q3 and the viscoelastic rung M5): the data are
the wavenumbers of the three branches. The Born statement is the exact parameter dependence of
each branch and its first-order sensitivity, not a heterogeneous scattering amplitude. Not
attacked: heterogeneous (ray / Born / full-waveform) Cosserat inversion, the Cosserat Green
tensor, boundary and interface waves, Eringen's energy-positivity conditions on `α, β`
individually, and separating `α` from `β` (impossible for homogeneous data).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D

open Complex Filter Topology

/-! ## The isotropic Cosserat medium -/

/-- A homogeneous isotropic **Cosserat (micropolar) elastic medium** in Eringen's notation:
Lamé moduli `lam = λ`, `mu = μ`, the micropolar coupling modulus `kap = κ`, the couple-stress
moduli `alpha = α`, `beta = β`, `gam = γ`, the density `rho = ρ` and the micro-inertia `jm = j`. -/
structure CMedium where
  /-- Lamé modulus `λ`. -/
  lam : ℝ
  /-- Lamé modulus `μ`. -/
  mu : ℝ
  /-- Micropolar coupling modulus `κ` (`κ = 0`: classical elasticity + decoupled rotations). -/
  kap : ℝ
  /-- Couple-stress modulus `α`. -/
  alpha : ℝ
  /-- Couple-stress modulus `β`. -/
  beta : ℝ
  /-- Couple-stress modulus `γ`. -/
  gam : ℝ
  /-- Mass density `ρ`. -/
  rho : ℝ
  /-- Micro-inertia `j`. -/
  jm : ℝ

namespace CMedium

variable (m : CMedium)

/-- Admissibility used for wave propagation: `μ, κ, γ, ρ, j > 0`, `λ + 2μ + κ > 0`,
`α + β + γ > 0` (the three branch moduli are positive). -/
def IsAdmissible : Prop :=
  0 < m.mu ∧ 0 < m.kap ∧ 0 < m.gam ∧ 0 < m.rho ∧ 0 < m.jm ∧ 0 < m.lam + 2 * m.mu + m.kap ∧
    0 < m.alpha + m.beta + m.gam

/-- P-wave modulus `λ + 2μ + κ`. -/
def PM : ℝ := m.lam + 2 * m.mu + m.kap

/-- Longitudinal microrotation modulus `α + β + γ`. -/
def GM : ℝ := m.alpha + m.beta + m.gam

/-- **Optical cutoff** `ω₀² = 2κ/(ρj)`. -/
def cutoff2 : ℝ := 2 * m.kap / (m.rho * m.jm)

/-- **P-wave dispersion function** in `ζ = k²`: `ρω² − (λ + 2μ + κ)ζ`. -/
def pDisp (ω : ℝ) (ζ : ℂ) : ℂ := (m.rho : ℂ) * (ω : ℂ) ^ 2 - (m.PM : ℂ) * ζ

/-- **Longitudinal microrotation dispersion function**: `ρjω² − 2κ − (α + β + γ)ζ`. -/
def lDisp (ω : ℝ) (ζ : ℂ) : ℂ :=
  ((m.rho * m.jm : ℝ) : ℂ) * (ω : ℂ) ^ 2 - (2 * m.kap : ℝ) - (m.GM : ℂ) * ζ

/-- **Transverse coupled (displacement / microrotation) dispersion function**, the
determinant of the `2 × 2` transverse system:
`(ρω² − (μ + κ)ζ)(ρjω² − 2κ − γζ) − κ²ζ`. -/
def tDisp (ω : ℝ) (ζ : ℂ) : ℂ :=
  ((m.rho : ℂ) * (ω : ℂ) ^ 2 - ((m.mu + m.kap : ℝ) : ℂ) * ζ) *
      (((m.rho * m.jm : ℝ) : ℂ) * (ω : ℂ) ^ 2 - (2 * m.kap : ℝ) - (m.gam : ℂ) * ζ) -
    ((m.kap ^ 2 : ℝ) : ℂ) * ζ

/-- Leading coefficient `(μ + κ)γ` of the transverse dispersion quadratic. -/
def tA : ℝ := (m.mu + m.kap) * m.gam

/-- Middle coefficient `ρω²γ + (μ + κ)(ρjω² − 2κ) + κ²` of the transverse quadratic. -/
def tB (ω : ℝ) : ℝ :=
  m.rho * ω ^ 2 * m.gam + (m.mu + m.kap) * (m.rho * m.jm * ω ^ 2 - 2 * m.kap) + m.kap ^ 2

/-- Constant coefficient `ρω²(ρjω² − 2κ)` of the transverse quadratic. -/
def tC (ω : ℝ) : ℝ := m.rho * ω ^ 2 * (m.rho * m.jm * ω ^ 2 - 2 * m.kap)

/-- The transverse dispersion function is a **quadratic in `k²`**:
`(μ + κ)γ ζ² − (ρω²γ + (μ + κ)(ρjω² − 2κ) + κ²) ζ + ρω²(ρjω² − 2κ)`. -/
theorem tDisp_eq (ω : ℝ) (ζ : ℂ) :
    m.tDisp ω ζ = (m.tA : ℂ) * ζ ^ 2 - (m.tB ω : ℂ) * ζ + (m.tC ω : ℂ) := by
  simp only [tDisp, tA, tB, tC]; push_cast; ring

/-- The transverse discriminant is a sum of squares:
`B² − 4AC = ((μ + κ)(ρjω² − 2κ) − ρω²γ + κ²)² + 4ρω²γκ²`. -/
theorem tDisc_eq (ω : ℝ) :
    discrim m.tA (-m.tB ω) (m.tC ω) =
      ((m.mu + m.kap) * (m.rho * m.jm * ω ^ 2 - 2 * m.kap) - m.rho * ω ^ 2 * m.gam +
          m.kap ^ 2) ^ 2 + 4 * (m.rho * ω ^ 2 * m.gam) * m.kap ^ 2 := by
  simp only [discrim, tA, tB, tC]; ring

theorem tDisc_nonneg (h : m.IsAdmissible) (ω : ℝ) : 0 ≤ discrim m.tA (-m.tB ω) (m.tC ω) := by
  rw [tDisc_eq]
  have := h.2.2.1; have := h.2.2.2.1
  positivity

theorem tA_pos (h : m.IsAdmissible) : 0 < m.tA := by
  have := h.1; have := h.2.1; have := h.2.2.1
  unfold tA; positivity

end CMedium

/-! ## Time-harmonic convention -/

/-- **Sign convention** `e^{−iωt}`: `∂ₜ² e^{−iωt} = −ω² e^{−iωt}`, so the inertia terms
`ρü` and `ρjφ̈` become `−ρω²u` and `−ρjω²φ`. -/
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

/-! ## The field equations -/

/-- Physical space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate partial derivative `∂_l f(x)`, defined along the coordinate line. -/
def pd (l : Fin 3) (f : E3 → ℂ) (x : E3) : ℂ :=
  deriv (fun t : ℝ => f (x + t • EuclideanSpace.single l (1 : ℝ))) 0

/-- `∂_j (∇·f)`. -/
def gradDiv (f : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  ∑ l, pd j (fun y => pd l (fun z => f z l) y) x

/-- Curl `(∇ × f)_j = ∂_{j+1} f_{j+2} − ∂_{j+2} f_{j+1}` (indices mod 3). -/
def curl (f : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  pd (j + 1) (fun z => f z (j + 2)) x - pd (j + 2) (fun z => f z (j + 1)) x

/-- Frequency-domain **Cosserat momentum equation** (Eringen)
`(λ + 2μ + κ)∇(∇·u) − (μ + κ)∇×∇×u + κ∇×φ + ρω²u`
(time domain: `ρü = (λ + 2μ + κ)∇∇·u − (μ + κ)∇×∇×u + κ∇×φ`). -/
def momEq (m : CMedium) (ω : ℝ) (u φ : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  (m.PM : ℂ) * gradDiv u x j - ((m.mu + m.kap : ℝ) : ℂ) * curl (curl u) x j +
    (m.kap : ℂ) * curl φ x j + (m.rho : ℂ) * (ω : ℂ) ^ 2 * u x j

/-- Frequency-domain **Cosserat moment-of-momentum equation** (Eringen)
`(α + β + γ)∇(∇·φ) − γ∇×∇×φ + κ∇×u − 2κφ + ρjω²φ`
(time domain: `ρjφ̈ = (α + β + γ)∇∇·φ − γ∇×∇×φ + κ∇×u − 2κφ`). -/
def micEq (m : CMedium) (ω : ℝ) (u φ : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  (m.GM : ℂ) * gradDiv φ x j - (m.gam : ℂ) * curl (curl φ) x j + (m.kap : ℂ) * curl u x j -
    ((2 * m.kap : ℝ) : ℂ) * φ x j + ((m.rho * m.jm : ℝ) : ℂ) * (ω : ℂ) ^ 2 * φ x j

/-- `(u, φ)` solves the time-harmonic Cosserat system. -/
def Solves (m : CMedium) (ω : ℝ) (u φ : E3 → Fin 3 → ℂ) : Prop :=
  ∀ x j, momEq m ω u φ x j = 0 ∧ micEq m ω u φ x j = 0

/-! ## Plane waves -/

/-- Phase factor `e^{i k ⟨d, x⟩}`. -/
def phase (k : ℂ) (d x : E3) : ℂ := exp (I * k * (inner ℝ d x : ℝ))

/-- Vector plane wave with complex amplitude `a`: `x ↦ a e^{i k ⟨d, x⟩}`. -/
def planeWave (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (x : E3) : Fin 3 → ℂ :=
  fun j => a j * phase k d x

/-- Dot product with the (real) propagation direction. -/
def dotDir (d : E3) (a : Fin 3 → ℂ) : ℂ := ∑ l, (d l : ℂ) * a l

/-- Cross product `(d × a)_j = d_{j+1} a_{j+2} − d_{j+2} a_{j+1}` with the real direction. -/
def cross (d : E3) (a : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  (d (j + 1) : ℂ) * a (j + 2) - (d (j + 2) : ℂ) * a (j + 1)

/-- Longitudinal amplitude `c d`. -/
def dirAmp (d : E3) (c : ℂ) : Fin 3 → ℂ := fun j => c * (d j : ℂ)

/-- Transverse part `a − (d·a) d`. -/
def tPart (d : E3) (a : Fin 3 → ℂ) : Fin 3 → ℂ := fun j => a j - dotDir d a * (d j : ℂ)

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

/-- `∇(∇·)` on a plane wave: `-k² (d·a) d_j e^{ik⟨d,x⟩}`. -/
theorem gradDiv_planeWave (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (x : E3) (j : Fin 3) :
    gradDiv (planeWave k d a) x j = -(k ^ 2) * dotDir d a * (d j : ℂ) * phase k d x := by
  unfold gradDiv planeWave dotDir
  simp only [pd_pd_phase, Fin.sum_univ_three]
  ring

/-- `∇×` on a plane wave: `i k (d × a) e^{ik⟨d,x⟩}`, i.e. again a plane wave. -/
theorem curl_planeWave (k : ℂ) (d : E3) (a : Fin 3 → ℂ) :
    curl (planeWave k d a) = planeWave k d (fun j => I * k * cross d a j) := by
  funext x j
  unfold curl planeWave cross
  simp only [pd_phase]
  ring

/-- `∇×∇×` on a plane wave: `-k² d × (d × a) e^{ik⟨d,x⟩}`. -/
theorem curl_curl_planeWave (k : ℂ) (d : E3) (a : Fin 3 → ℂ) (x : E3) (j : Fin 3) :
    curl (curl (planeWave k d a)) x j = -(k ^ 2) * cross d (cross d a) j * phase k d x := by
  rw [curl_planeWave, curl_planeWave]
  simp only [planeWave, cross]
  ring_nf; rw [I_sq]; ring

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

/-- `d × (d × a) = (d·a) d − a` for a unit direction. -/
theorem cross_cross {d : E3} (hd : ‖d‖ = 1) (a : Fin 3 → ℂ) (j : Fin 3) :
    cross d (cross d a) j = dotDir d a * (d j : ℂ) - a j := by
  have h := sum_sq_eq_one hd
  simp only [Fin.sum_univ_three] at h
  fin_cases j <;> simp [cross, dotDir, Fin.sum_univ_three]
  · linear_combination (-a 0) * h
  · linear_combination (-a 1) * h
  · linear_combination (-a 2) * h

/-! ## Plane-wave symbols and the exact splitting -/

/-- Symbol of the momentum equation on `(a e^{ik⟨d,x⟩}, b e^{ik⟨d,x⟩})`. -/
def momSym (m : CMedium) (ω : ℝ) (k : ℂ) (d : E3) (a b : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  (m.PM : ℂ) * (-(k ^ 2) * dotDir d a * (d j : ℂ)) -
      ((m.mu + m.kap : ℝ) : ℂ) * (-(k ^ 2) * cross d (cross d a) j) +
    (m.kap : ℂ) * (I * k * cross d b j) + (m.rho : ℂ) * (ω : ℂ) ^ 2 * a j

/-- Symbol of the moment-of-momentum equation on `(a e^{ik⟨d,x⟩}, b e^{ik⟨d,x⟩})`. -/
def micSym (m : CMedium) (ω : ℝ) (k : ℂ) (d : E3) (a b : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  (m.GM : ℂ) * (-(k ^ 2) * dotDir d b * (d j : ℂ)) -
      (m.gam : ℂ) * (-(k ^ 2) * cross d (cross d b) j) +
    (m.kap : ℂ) * (I * k * cross d a j) - ((2 * m.kap : ℝ) : ℂ) * b j +
      ((m.rho * m.jm : ℝ) : ℂ) * (ω : ℂ) ^ 2 * b j

/-- **Plane-wave reduction** of the momentum equation. -/
theorem momEq_planeWave (m : CMedium) (ω : ℝ) (k : ℂ) (d : E3) (a b : Fin 3 → ℂ) (x : E3)
    (j : Fin 3) :
    momEq m ω (planeWave k d a) (planeWave k d b) x j = momSym m ω k d a b j * phase k d x := by
  unfold momEq momSym
  rw [gradDiv_planeWave, curl_curl_planeWave, curl_planeWave]
  simp only [planeWave]; ring

/-- **Plane-wave reduction** of the moment-of-momentum equation. -/
theorem micEq_planeWave (m : CMedium) (ω : ℝ) (k : ℂ) (d : E3) (a b : Fin 3 → ℂ) (x : E3)
    (j : Fin 3) :
    micEq m ω (planeWave k d a) (planeWave k d b) x j = micSym m ω k d a b j * phase k d x := by
  unfold micEq micSym
  rw [gradDiv_planeWave, curl_curl_planeWave, curl_planeWave]
  simp only [planeWave]; ring

/-- The phase factor never vanishes. -/
theorem phase_ne_zero (k : ℂ) (d x : E3) : phase k d x ≠ 0 := exp_ne_zero _

/-- **Attenuation**: `|e^{ik⟨d,x⟩}| = e^{−Im k ⟨d,x⟩}`; real `k` (`k² > 0`) propagates without
decay, imaginary `k` (`k² < 0`) is evanescent. -/
theorem norm_phase (k : ℂ) (d x : E3) :
    ‖phase k d x‖ = Real.exp (-(k.im * inner ℝ d x)) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [mul_comm]

/-- Transverse momentum residual `(ρω² − (μ + κ)k²) a_T + iκk (d × b)`. -/
def tMom (m : CMedium) (ω : ℝ) (k : ℂ) (d : E3) (a b : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  ((m.rho : ℂ) * (ω : ℂ) ^ 2 - ((m.mu + m.kap : ℝ) : ℂ) * k ^ 2) * tPart d a j +
    I * k * (m.kap : ℂ) * cross d b j

/-- Transverse moment residual `(ρjω² − 2κ − γk²) b_T + iκk (d × a)`. -/
def tMic (m : CMedium) (ω : ℝ) (k : ℂ) (d : E3) (a b : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  (((m.rho * m.jm : ℝ) : ℂ) * (ω : ℂ) ^ 2 - ((2 * m.kap : ℝ) : ℂ) - (m.gam : ℂ) * k ^ 2) *
      tPart d b j +
    I * k * (m.kap : ℂ) * cross d a j

/-- Momentum symbol = **P part** (along `d`) + transverse part. -/
theorem momSym_split (m : CMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ)
    (a b : Fin 3 → ℂ) (j : Fin 3) :
    momSym m ω k d a b j =
      m.pDisp ω (k ^ 2) * dotDir d a * (d j : ℂ) + tMom m ω k d a b j := by
  unfold momSym tMom CMedium.pDisp tPart
  rw [cross_cross hd]; simp only [CMedium.PM]; push_cast; ring

/-- Moment symbol = **longitudinal microrotation part** (along `d`) + transverse part. -/
theorem micSym_split (m : CMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ)
    (a b : Fin 3 → ℂ) (j : Fin 3) :
    micSym m ω k d a b j =
      m.lDisp ω (k ^ 2) * dotDir d b * (d j : ℂ) + tMic m ω k d a b j := by
  unfold micSym tMic CMedium.lDisp tPart
  rw [cross_cross hd]; ring

theorem dot_tPart_cross {d : E3} (hd : ‖d‖ = 1) (c e : ℂ) (a b : Fin 3 → ℂ) :
    ∑ j, (d j : ℂ) * (c * tPart d a j + e * cross d b j) = 0 := by
  have h := sum_sq_eq_one hd
  simp only [Fin.sum_univ_three] at h
  simp only [tPart, cross, dotDir, Fin.sum_univ_three]
  simp
  linear_combination (-c * ((d 0 : ℂ) * a 0 + (d 1 : ℂ) * a 1 + (d 2 : ℂ) * a 2)) * h

/-- If `P d_j + T_j = 0` for all `j`, with `T ⊥ d`, then `P = 0` and `T = 0`. -/
theorem split_zero {d : E3} (hd : ‖d‖ = 1) {P : ℂ} {T : Fin 3 → ℂ}
    (hT : ∑ j, (d j : ℂ) * T j = 0) (h : ∀ j, P * (d j : ℂ) + T j = 0) :
    P = 0 ∧ ∀ j, T j = 0 := by
  have hs := sum_sq_eq_one hd
  have hP : P = 0 := by
    have h0 : ∑ j, (d j : ℂ) * (P * (d j : ℂ) + T j) = 0 := by simp [h]
    simp only [Fin.sum_univ_three] at hs hT h0
    linear_combination h0 - hT - P * hs
  refine ⟨hP, fun j => ?_⟩
  have := h j; rwa [hP, zero_mul, zero_add] at this

/-- **Exact splitting of Cosserat plane waves.** For a unit direction `d`,
`(a e^{ik⟨d,x⟩}, b e^{ik⟨d,x⟩})` solves the Cosserat system iff
* the **P wave** `(d·a)` satisfies `(ρω² − (λ + 2μ + κ)k²)(d·a) = 0` (no coupling to `φ`),
* the **longitudinal microrotation** `(d·b)` satisfies `(ρjω² − 2κ − (α + β + γ)k²)(d·b) = 0`
  (no coupling to `u`),
* the **transverse parts** satisfy the coupled `2 × 2` system `tMom = 0`, `tMic = 0`. -/
theorem solves_planeWave_iff (m : CMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ)
    (a b : Fin 3 → ℂ) :
    Solves m ω (planeWave k d a) (planeWave k d b) ↔
      m.pDisp ω (k ^ 2) * dotDir d a = 0 ∧ m.lDisp ω (k ^ 2) * dotDir d b = 0 ∧
        ∀ j, tMom m ω k d a b j = 0 ∧ tMic m ω k d a b j = 0 := by
  have hph : ∀ (z : ℂ) x, z * phase k d x = 0 ↔ z = 0 := fun z x =>
    mul_eq_zero_iff_right (phase_ne_zero k d x)
  simp only [Solves, momEq_planeWave, micEq_planeWave, hph, momSym_split m ω hd,
    micSym_split m ω hd]
  have hTm : ∑ j, (d j : ℂ) * tMom m ω k d a b j = 0 := dot_tPart_cross hd _ _ a b
  have hTi : ∑ j, (d j : ℂ) * tMic m ω k d a b j = 0 := dot_tPart_cross hd _ _ b a
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := split_zero hd hTm (fun j => (h 0 j).1)
    obtain ⟨h3, h4⟩ := split_zero hd hTi (fun j => (h 0 j).2)
    exact ⟨h1, h3, fun j => ⟨h2 j, h4 j⟩⟩
  · rintro ⟨h1, h3, h⟩ x j
    exact ⟨by rw [h1, (h j).1]; ring, by rw [h3, (h j).2]; ring⟩

theorem dotDir_dirAmp {d : E3} (hd : ‖d‖ = 1) (c : ℂ) : dotDir d (dirAmp d c) = c := by
  have h := sum_sq_eq_one hd
  simp only [Fin.sum_univ_three] at h
  simp only [dotDir, dirAmp, Fin.sum_univ_three]
  linear_combination c * h

theorem tPart_dirAmp {d : E3} (hd : ‖d‖ = 1) (c : ℂ) (j : Fin 3) : tPart d (dirAmp d c) j = 0 := by
  simp only [tPart, dotDir_dirAmp hd, dirAmp, sub_self]

theorem cross_dirAmp (d : E3) (c : ℂ) (j : Fin 3) : cross d (dirAmp d c) j = 0 := by
  simp only [cross, dirAmp]; ring

theorem cross_zero (d : E3) (j : Fin 3) : cross d (fun _ => 0) j = 0 := by simp [cross]

theorem tPart_zero (d : E3) (j : Fin 3) : tPart d (fun _ => 0) j = 0 := by simp [tPart, dotDir]

theorem dotDir_zero (d : E3) : dotDir d (fun _ => 0) = 0 := by simp [dotDir]

/-- **P wave (unchanged from Lamé):** a longitudinal displacement wave `A d e^{ik⟨d,x⟩}`
(`A ≠ 0`) with no microrotation solves the Cosserat system iff `ρω² = (λ + 2μ + κ)k²`. It never
excites `φ`. -/
theorem pWave_iff (m : CMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ) {A : ℂ} (hA : A ≠ 0) :
    Solves m ω (planeWave k d (dirAmp d A)) (planeWave k d fun _ => 0) ↔
      m.pDisp ω (k ^ 2) = 0 := by
  rw [solves_planeWave_iff m ω hd]
  simp [tMom, tMic, dotDir_dirAmp hd, tPart_dirAmp hd, cross_dirAmp, cross_zero, tPart_zero,
    dotDir_zero, hA]

/-- **Longitudinal microrotation wave:** `B d e^{ik⟨d,x⟩}` (`B ≠ 0`) with no displacement solves
the Cosserat system iff `ρjω² − 2κ = (α + β + γ)k²`. It never excites `u`. -/
theorem lWave_iff (m : CMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ) {B : ℂ} (hB : B ≠ 0) :
    Solves m ω (planeWave k d fun _ => 0) (planeWave k d (dirAmp d B)) ↔
      m.lDisp ω (k ^ 2) = 0 := by
  rw [solves_planeWave_iff m ω hd]
  simp [tMom, tMic, dotDir_dirAmp hd, tPart_dirAmp hd, cross_dirAmp, cross_zero, tPart_zero,
    dotDir_zero, hB]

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

/-- A fixed nonzero vector orthogonal to `d`. -/
def perpDir (d : E3) : Fin 3 → ℂ :=
  if d 0 = 0 ∧ d 1 = 0 then ![1, 0, 0] else ![-(d 1 : ℂ), (d 0 : ℂ), 0]

theorem dotDir_perpDir (d : E3) : dotDir d (perpDir d) = 0 := by
  unfold perpDir
  split_ifs with h
  · simp [dotDir, Fin.sum_univ_three, h.1]
  · simp [dotDir, Fin.sum_univ_three]; ring

theorem perpDir_ne_zero (d : E3) : ∃ j, perpDir d j ≠ 0 := by
  unfold perpDir
  split_ifs with h
  · exact ⟨0, by simp⟩
  · rw [not_and_or] at h
    rcases h with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨0, by simpa using h⟩

theorem cross_lin (d : E3) (u v : ℂ) (f g : Fin 3 → ℂ) (j : Fin 3) :
    cross d (fun i => u * f i + v * g i) j = u * cross d f j + v * cross d g j := by
  simp only [cross]; ring

theorem cross_smul (d : E3) (u : ℂ) (f : Fin 3 → ℂ) (j : Fin 3) :
    cross d (fun i => u * f i) j = u * cross d f j := by
  simp only [cross]; ring

/-- The scalar transverse residuals: for a transverse pair the `2 × 2` matrix
`[[ρω² − (μ + κ)k², iκk], [−iκk, ρjω² − 2κ − γk²]]` acting on `(a_j, (d × b)_j)` has
determinant `tDisp ω k²`. -/
theorem tDet (m : CMedium) (ω : ℝ) (k : ℂ) :
    ((m.rho : ℂ) * (ω : ℂ) ^ 2 - ((m.mu + m.kap : ℝ) : ℂ) * k ^ 2) *
        (((m.rho * m.jm : ℝ) : ℂ) * (ω : ℂ) ^ 2 - ((2 * m.kap : ℝ) : ℂ) - (m.gam : ℂ) * k ^ 2) -
      (I * k * (m.kap : ℂ)) * (-(I * k * (m.kap : ℂ))) = m.tDisp ω (k ^ 2) := by
  unfold CMedium.tDisp; push_cast; linear_combination ((k : ℂ) ^ 2 * (m.kap : ℂ) ^ 2) * I_sq

/-- **Transverse coupled waves:** for a unit direction `d`, a nonzero transverse plane wave
`(a, b) ⊥ d` solving the Cosserat system with wavenumber `k` exists iff
`tDisp ω k² = (ρω² − (μ + κ)k²)(ρjω² − 2κ − γk²) − κ²k² = 0`. -/
theorem exists_transverse_iff (m : CMedium) (ω : ℝ) {d : E3} (hd : ‖d‖ = 1) (k : ℂ) :
    (∃ a b : Fin 3 → ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ dotDir d a = 0 ∧ dotDir d b = 0 ∧
      Solves m ω (planeWave k d a) (planeWave k d b)) ↔ m.tDisp ω (k ^ 2) = 0 := by
  set P : ℂ := (m.rho : ℂ) * (ω : ℂ) ^ 2 - ((m.mu + m.kap : ℝ) : ℂ) * k ^ 2
  set Q : ℂ := ((m.rho * m.jm : ℝ) : ℂ) * (ω : ℂ) ^ 2 - ((2 * m.kap : ℝ) : ℂ) - (m.gam : ℂ) * k ^ 2
  set e : ℂ := I * k * (m.kap : ℂ)
  rw [← tDet m ω k]
  constructor
  · rintro ⟨a, b, hne, ha, hb, hs⟩
    rw [solves_planeWave_iff m ω hd] at hs
    obtain ⟨-, -, hs⟩ := hs
    have hta : ∀ j, tPart d a j = a j := fun j => by simp [tPart, ha]
    have htb : ∀ j, tPart d b j = b j := fun j => by simp [tPart, hb]
    have h1 : ∀ j, P * a j + e * cross d b j = 0 := fun j => by
      have := (hs j).1; simp only [tMom, hta] at this; exact this
    have h2 : ∀ j, Q * b j + e * cross d a j = 0 := fun j => by
      have := (hs j).2; simp only [tMic, htb] at this; exact this
    -- apply `d ×` to the moment equation
    have h2' : ∀ j, (-e) * a j + Q * cross d b j = 0 := fun j => by
      have hz : cross d (fun i => Q * b i + e * cross d a i) j = 0 := by
        have : (fun i => Q * b i + e * cross d a i) = fun _ => 0 := funext h2
        rw [this, cross_zero]
      rw [cross_lin, cross_cross hd, ha] at hz
      linear_combination hz
    -- some component of `(a, d × b)` is nonzero
    have hc : ∃ j, a j ≠ 0 ∨ cross d b j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have ha0 : a = 0 := funext fun j => (hcon j).1
      have hb0 : b = 0 := by
        funext j
        have : cross d (cross d b) j = 0 := by
          have : cross d b = fun _ => 0 := funext fun i => (hcon i).2
          rw [this, cross_zero]
        rw [cross_cross hd, hb] at this
        simpa using this
      rcases hne with h | h <;> contradiction
    obtain ⟨j, hj⟩ := hc
    exact exists_ne_zero_iff_det.1 ⟨a j, cross d b j, hj, h1 j, h2' j⟩
  · intro hdet
    have hdet' : P * Q - (-e) * e = 0 := by linear_combination hdet
    obtain ⟨α, β, hne, h1, h2⟩ := exists_ne_zero_iff_det.2 hdet'
    set f := perpDir d
    refine ⟨fun i => α * f i, fun i => β * cross d f i, ?_, ?_, ?_, ?_⟩
    · obtain ⟨j₀, hj₀⟩ := perpDir_ne_zero d
      rcases hne with h | h
      · left; intro h0
        have := congrFun h0 j₀; simp only [Pi.zero_apply, mul_eq_zero] at this
        tauto
      · right; intro h0
        have h3 : cross d (fun i => β * cross d f i) j₀ = 0 := by rw [h0]; exact cross_zero d j₀
        rw [cross_smul, cross_cross hd, dotDir_perpDir] at h3
        simp only [zero_mul, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at h3
        tauto
    · simp only [dotDir]
      have := dotDir_perpDir d; simp only [dotDir] at this
      rw [show (∑ l, (d l : ℂ) * (α * f l)) = α * ∑ l, (d l : ℂ) * f l by
        rw [Finset.mul_sum]; congr 1; funext l; ring, this, mul_zero]
    · have : dotDir d (cross d f) = 0 := by
        simp [dotDir, cross, Fin.sum_univ_three]; ring
      simp only [dotDir] at this ⊢
      rw [show (∑ l, (d l : ℂ) * (β * cross d f l)) = β * ∑ l, (d l : ℂ) * cross d f l by
        rw [Finset.mul_sum]; congr 1; funext l; ring, this, mul_zero]
    · rw [solves_planeWave_iff m ω hd]
      have hda : dotDir d (fun i => α * f i) = 0 := by
        simp only [dotDir]
        rw [show (∑ l, (d l : ℂ) * (α * f l)) = α * ∑ l, (d l : ℂ) * f l by
          rw [Finset.mul_sum]; congr 1; funext l; ring]
        have := dotDir_perpDir d; simp only [dotDir] at this; rw [this, mul_zero]
      have hdb : dotDir d (fun i => β * cross d f i) = 0 := by
        simp only [dotDir]
        rw [show (∑ l, (d l : ℂ) * (β * cross d f l)) = β * ∑ l, (d l : ℂ) * cross d f l by
          rw [Finset.mul_sum]; congr 1; funext l; ring]
        have : dotDir d (cross d f) = 0 := by
          simp [dotDir, cross, Fin.sum_univ_three]; ring
        simp only [dotDir] at this; rw [this, mul_zero]
      refine ⟨by rw [hda, mul_zero], by rw [hdb, mul_zero], fun j => ⟨?_, ?_⟩⟩
      · simp only [tMom, tPart, hda, zero_mul, sub_zero]
        rw [cross_smul, cross_cross hd, dotDir_perpDir]
        linear_combination f j * h1
      · simp only [tMic, tPart, hdb, zero_mul, sub_zero]
        rw [cross_smul]
        linear_combination cross d f j * h2

/-! ## Roots of the three branches and the optical cutoff -/

namespace CMedium

variable (m : CMedium)

/-- Real form of the transverse dispersion quadratic. -/
def tDispR (ω ζ : ℝ) : ℝ := m.tA * ζ ^ 2 - m.tB ω * ζ + m.tC ω

/-- Real form of the P dispersion function. -/
def pDispR (ω ζ : ℝ) : ℝ := m.rho * ω ^ 2 - m.PM * ζ

/-- Real form of the longitudinal microrotation dispersion function. -/
def lDispR (ω ζ : ℝ) : ℝ := m.rho * m.jm * ω ^ 2 - 2 * m.kap - m.GM * ζ

theorem tDisp_ofReal (ω ζ : ℝ) : m.tDisp ω (ζ : ℂ) = (m.tDispR ω ζ : ℂ) := by
  rw [tDisp_eq, tDispR]; push_cast; ring

theorem pDisp_ofReal (ω ζ : ℝ) : m.pDisp ω (ζ : ℂ) = (m.pDispR ω ζ : ℂ) := by
  simp only [pDisp, pDispR]; push_cast; ring

theorem lDisp_ofReal (ω ζ : ℝ) : m.lDisp ω (ζ : ℂ) = (m.lDispR ω ζ : ℂ) := by
  simp only [lDisp, lDispR]; push_cast; ring

/-- **The two transverse branches.** For an admissible medium and every real `ω` the
transverse dispersion quadratic has two **real** roots `ζ₁, ζ₂` (`k² = ζ`), with Vieta data
`ζ₁ + ζ₂ = B/A`, `ζ₁ ζ₂ = C/A`. -/
theorem transverse_roots (h : m.IsAdmissible) (ω : ℝ) :
    ∃ ζ₁ ζ₂ : ℝ, (∀ ζ : ℂ, m.tDisp ω ζ = (m.tA : ℂ) * (ζ - ζ₁) * (ζ - ζ₂)) ∧
      ζ₁ + ζ₂ = m.tB ω / m.tA ∧ ζ₁ * ζ₂ = m.tC ω / m.tA := by
  have hA := m.tA_pos h
  set s := Real.sqrt (discrim m.tA (-m.tB ω) (m.tC ω))
  have hs : s * s = discrim m.tA (-m.tB ω) (m.tC ω) := Real.mul_self_sqrt (m.tDisc_nonneg h ω)
  simp only [discrim] at hs
  have hsum : (m.tB ω + s) / (2 * m.tA) + (m.tB ω - s) / (2 * m.tA) = m.tB ω / m.tA := by
    field_simp; ring
  have hprod : (m.tB ω + s) / (2 * m.tA) * ((m.tB ω - s) / (2 * m.tA)) = m.tC ω / m.tA := by
    field_simp; linear_combination (-1 : ℝ) * hs
  refine ⟨(m.tB ω + s) / (2 * m.tA), (m.tB ω - s) / (2 * m.tA), fun ζ => ?_, hsum, hprod⟩
  rw [tDisp_eq]
  have hA' : (m.tA : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have e1 : ((m.tB ω : ℂ) + s) / (2 * m.tA) + ((m.tB ω : ℂ) - s) / (2 * m.tA) =
      m.tB ω / m.tA := by exact_mod_cast hsum
  have e2 : ((m.tB ω : ℂ) + s) / (2 * m.tA) * (((m.tB ω : ℂ) - s) / (2 * m.tA)) =
      m.tC ω / m.tA := by exact_mod_cast hprod
  push_cast
  have : (m.tA : ℂ) * (ζ - ((m.tB ω : ℂ) + s) / (2 * m.tA)) * (ζ - ((m.tB ω : ℂ) - s) /
      (2 * m.tA)) = m.tA * ζ ^ 2 - m.tA * (((m.tB ω : ℂ) + s) / (2 * m.tA) +
        ((m.tB ω : ℂ) - s) / (2 * m.tA)) * ζ +
      m.tA * (((m.tB ω : ℂ) + s) / (2 * m.tA) * (((m.tB ω : ℂ) - s) / (2 * m.tA))) := by ring
  rw [this, e1, e2]; field_simp

/-- Every transverse wavenumber squared is **real**: `tDisp ω ζ = 0 → Im ζ = 0`. -/
theorem transverse_root_real (h : m.IsAdmissible) (ω : ℝ) {ζ : ℂ} (hz : m.tDisp ω ζ = 0) :
    ζ.im = 0 := by
  obtain ⟨ζ₁, ζ₂, hf, -, -⟩ := m.transverse_roots h ω
  rw [hf] at hz
  have hA : (m.tA : ℂ) ≠ 0 := by exact_mod_cast (m.tA_pos h).ne'
  rcases mul_eq_zero.1 hz with h1 | h2
  · rcases mul_eq_zero.1 h1 with h0 | h1
    · exact absurd h0 hA
    · rw [sub_eq_zero.1 h1]; simp
  · rw [sub_eq_zero.1 h2]; simp

/-- **Optical cutoff.** At `k = 0` the transverse determinant is `ρω²(ρjω² − 2κ)`: the coupled
branches start at `ω = 0` (acoustic) and at `ω² = ω₀² = 2κ/(ρj)` (optical). -/
theorem tDisp_zero_iff (h : m.IsAdmissible) (ω : ℝ) :
    m.tDisp ω 0 = 0 ↔ ω = 0 ∨ ω ^ 2 = m.cutoff2 := by
  have hr := h.2.2.2.1; have hj := h.2.2.2.2.1
  rw [tDisp_eq, tC]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, zero_add]
  rw [show ((m.rho * ω ^ 2 * (m.rho * m.jm * ω ^ 2 - 2 * m.kap) : ℝ) : ℂ) = 0 ↔
    m.rho * ω ^ 2 * (m.rho * m.jm * ω ^ 2 - 2 * m.kap) = 0 from by exact_mod_cast Iff.rfl]
  rw [cutoff2, eq_div_iff (by positivity)]
  constructor
  · intro h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · left; rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hr.ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
    · right; linear_combination h1
  · rintro (h0 | h0)
    · simp [h0]
    · have : m.rho * m.jm * ω ^ 2 - 2 * m.kap = 0 := by linear_combination h0
      rw [this, mul_zero]

/-- **Below the cutoff** (`0 < ω² < ω₀²`) the two transverse roots have opposite signs: one
propagating branch (`k² > 0`) and one evanescent branch (`k² < 0`). -/
theorem below_cutoff (h : m.IsAdmissible) {ω : ℝ} (hω : ω ≠ 0) (hc : ω ^ 2 < m.cutoff2) :
    ∃ ζ₁ ζ₂ : ℝ, (∀ ζ : ℂ, m.tDisp ω ζ = (m.tA : ℂ) * (ζ - ζ₁) * (ζ - ζ₂)) ∧
      ζ₁ * ζ₂ < 0 := by
  obtain ⟨ζ₁, ζ₂, hf, -, hp⟩ := m.transverse_roots h ω
  refine ⟨ζ₁, ζ₂, hf, ?_⟩
  have hr := h.2.2.2.1; have hj := h.2.2.2.2.1
  rw [hp]
  apply div_neg_of_neg_of_pos _ (m.tA_pos h)
  rw [cutoff2, lt_div_iff₀ (by positivity)] at hc
  have : 0 < ω ^ 2 := by positivity
  unfold tC; nlinarith [mul_pos hr this]

/-- **Above the cutoff** (`ω² > ω₀²`) both transverse branches propagate: both roots are
positive. -/
theorem above_cutoff (h : m.IsAdmissible) {ω : ℝ} (hc : m.cutoff2 < ω ^ 2) :
    ∃ ζ₁ ζ₂ : ℝ, (∀ ζ : ℂ, m.tDisp ω ζ = (m.tA : ℂ) * (ζ - ζ₁) * (ζ - ζ₂)) ∧
      0 < ζ₁ ∧ 0 < ζ₂ := by
  obtain ⟨ζ₁, ζ₂, hf, hs, hp⟩ := m.transverse_roots h ω
  refine ⟨ζ₁, ζ₂, hf, ?_⟩
  have hr := h.2.2.2.1; have hj := h.2.2.2.2.1
  have hμ := h.1; have hκ := h.2.1; have hγ := h.2.2.1
  rw [cutoff2, div_lt_iff₀ (by positivity)] at hc
  have hω : 0 < ω ^ 2 := by
    by_contra hneg; push Not at hneg; nlinarith [mul_pos hr hj]
  have hd : 0 < m.rho * m.jm * ω ^ 2 - 2 * m.kap := by linarith
  have hC : 0 < m.tC ω := by unfold tC; positivity
  have hB : 0 < m.tB ω := by unfold tB; positivity
  have hP : 0 < ζ₁ * ζ₂ := by rw [hp]; exact div_pos hC (m.tA_pos h)
  have hS : 0 < ζ₁ + ζ₂ := by rw [hs]; exact div_pos hB (m.tA_pos h)
  rcases lt_or_gt_of_ne (show ζ₁ ≠ 0 by rintro rfl; simp at hP) with h1 | h1
  · exfalso
    have : ζ₂ < 0 := by
      by_contra h2; push Not at h2; nlinarith
    linarith
  · exact ⟨h1, by by_contra h2; push Not at h2; nlinarith⟩

/-- **Longitudinal microrotation cutoff:** the root is `k² = (ρjω² − 2κ)/(α + β + γ)`, which
propagates (`k² > 0`) iff `ω² > ω₀² = 2κ/(ρj)` — the same cutoff as the optical branch. -/
theorem lDisp_root (h : m.IsAdmissible) (ω : ℝ) (ζ : ℂ) :
    m.lDisp ω ζ = 0 ↔ ζ = ((m.rho * m.jm * ω ^ 2 - 2 * m.kap) / m.GM : ℝ) := by
  have hG : (m.GM : ℂ) ≠ 0 := by exact_mod_cast h.2.2.2.2.2.2.ne'
  simp only [lDisp]; push_cast
  constructor
  · intro h0; field_simp; linear_combination -h0
  · intro h0; rw [h0]; field_simp; ring

theorem lRoot_pos_iff (h : m.IsAdmissible) (ω : ℝ) :
    0 < (m.rho * m.jm * ω ^ 2 - 2 * m.kap) / m.GM ↔ m.cutoff2 < ω ^ 2 := by
  have hr := h.2.2.2.1; have hj := h.2.2.2.2.1
  rw [div_pos_iff_of_pos_right (show 0 < m.GM from h.2.2.2.2.2.2), cutoff2,
    div_lt_iff₀ (by positivity)]
  constructor <;> intro h0 <;> linarith

/-- **P root** `k² = ρω²/(λ + 2μ + κ)`. -/
theorem pDisp_root (h : m.IsAdmissible) (ω : ℝ) (ζ : ℂ) :
    m.pDisp ω ζ = 0 ↔ ζ = ((m.rho * ω ^ 2) / m.PM : ℝ) := by
  have hP : (m.PM : ℂ) ≠ 0 := by exact_mod_cast h.2.2.2.2.2.1.ne'
  simp only [pDisp]; push_cast
  constructor
  · intro h0; field_simp; linear_combination -h0
  · intro h0; rw [h0]; field_simp; ring

end CMedium

/-! ## Decoupling of Lamé and couple-stress parameters -/

/-- **Classical limit `κ = 0`:** the momentum equation no longer sees `φ` (it is the Navier–Lamé
operator `(λ + 2μ)∇∇· − μ∇×∇× + ρω²`) and the moment equation no longer sees `u`. -/
theorem kap_zero_decouple (m : CMedium) (hκ : m.kap = 0) (ω : ℝ) (u u' φ φ' : E3 → Fin 3 → ℂ)
    (x : E3) (j : Fin 3) :
    momEq m ω u φ x j = momEq m ω u φ' x j ∧ micEq m ω u φ x j = micEq m ω u' φ x j ∧
      momEq m ω u φ x j = ((m.lam + 2 * m.mu : ℝ) : ℂ) * gradDiv u x j -
        (m.mu : ℂ) * curl (curl u) x j + (m.rho : ℂ) * (ω : ℂ) ^ 2 * u x j := by
  simp only [momEq, micEq, CMedium.PM, hκ]; push_cast
  refine ⟨by ring, by ring, by ring⟩

/-- **Only `α + β` is seen.** Changing `(α, β)` with `α + β` fixed leaves both field equations
unchanged (so no homogeneous-medium datum separates `α` from `β`). -/
theorem alpha_beta_only_sum (m : CMedium) (a b : ℝ) (hab : a + b = m.alpha + m.beta) (ω : ℝ) :
    momEq { m with alpha := a, beta := b } ω = momEq m ω ∧
      micEq { m with alpha := a, beta := b } ω = micEq m ω := by
  refine ⟨rfl, ?_⟩
  funext u φ x j
  simp only [micEq, CMedium.GM]
  rw [show a + b + m.gam = m.alpha + m.beta + m.gam by rw [hab]]

/-- **P branch is pure Lamé:** `pDisp` depends only on `(λ + 2μ + κ, ρ)`, never on the
couple-stress moduli `α, β, γ` or on `j`. -/
theorem pDisp_indep (m m' : CMedium) (hP : m.PM = m'.PM) (hr : m.rho = m'.rho) :
    m.pDisp = m'.pDisp := by
  funext ω ζ; simp only [CMedium.pDisp, hP, hr]

/-- **Longitudinal microrotation branch is pure couple-stress:** `lDisp` depends only on
`(ρj, κ, α + β + γ)`, never on `λ` or `μ`. -/
theorem lDisp_indep (m m' : CMedium) (hj : m.rho * m.jm = m'.rho * m'.jm) (hk : m.kap = m'.kap)
    (hG : m.GM = m'.GM) : m.lDisp = m'.lDisp := by
  funext ω ζ; simp only [CMedium.lDisp, hj, hk, hG]

/-- The transverse branch depends only on `(ρ, j, μ + κ, κ, γ)`: never on `λ`, `α` or `β`. -/
theorem tDisp_indep (m m' : CMedium) (hr : m.rho = m'.rho) (hj : m.jm = m'.jm)
    (hm : m.mu + m.kap = m'.mu + m'.kap) (hk : m.kap = m'.kap) (hg : m.gam = m'.gam) :
    m.tDisp = m'.tDisp := by
  funext ω ζ; simp only [CMedium.tDisp, hm]; simp only [hr, hj, hk, hg]

/-- **Born (first-order) P sensitivity.** Along a contrast `(δρ, δλ, δμ, δκ, δα, δβ, δγ, δj)`,
`k_P²(ε) = (ρ + εδρ)ω²/((λ + 2μ + κ) + ε(δλ + 2δμ + δκ))` has derivative
`ω²(δρ M − ρ δM)/M²` at `ε = 0`, `M = λ + 2μ + κ`, `δM = δλ + 2δμ + δκ`: the couple-stress
contrasts `δα, δβ, δγ, δj` do not enter. -/
theorem pRoot_hasDerivAt (m : CMedium) (h : m.IsAdmissible) (ω drho dlam dmu dkap : ℝ) :
    HasDerivAt (fun ε : ℝ => (m.rho + ε * drho) * ω ^ 2 /
        (m.PM + ε * (dlam + 2 * dmu + dkap)))
      (ω ^ 2 * (drho * m.PM - m.rho * (dlam + 2 * dmu + dkap)) / m.PM ^ 2) 0 := by
  have hP : m.PM ≠ 0 := h.2.2.2.2.2.1.ne'
  have h1 : HasDerivAt (fun ε : ℝ => (m.rho + ε * drho) * ω ^ 2) (drho * ω ^ 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const drho).const_add m.rho).mul_const (ω ^ 2)
  have h2 : HasDerivAt (fun ε : ℝ => m.PM + ε * (dlam + 2 * dmu + dkap))
      (dlam + 2 * dmu + dkap) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dlam + 2 * dmu + dkap)).const_add m.PM
  have := h1.div h2 (by simpa using hP)
  convert this using 1
  simp only [zero_mul, add_zero]
  field_simp

/-! ## Identifiability: what the plane-wave data see -/

namespace CMedium

/-- Common rescaling of all moduli and the density by `c` (`j` fixed). -/
def scale (m : CMedium) (c : ℝ) : CMedium :=
  ⟨c * m.lam, c * m.mu, c * m.kap, c * m.alpha, c * m.beta, c * m.gam, c * m.rho, m.jm⟩

/-- **Scaling obstruction:** a common rescaling of `(λ, μ, κ, α, β, γ, ρ)` multiplies the three
dispersion functions by `c, c, c²`, so all wavenumbers are unchanged: the density (hence the
absolute moduli) is invisible to plane-wave dispersion data. -/
theorem scale_disp (m : CMedium) (c ω : ℝ) (ζ : ℂ) :
    (m.scale c).pDisp ω ζ = c * m.pDisp ω ζ ∧ (m.scale c).lDisp ω ζ = c * m.lDisp ω ζ ∧
      (m.scale c).tDisp ω ζ = c ^ 2 * m.tDisp ω ζ := by
  simp only [scale, pDisp, lDisp, tDisp, PM, GM]; push_cast
  refine ⟨by ring, by ring, by ring⟩

/-- The **twin medium**: the transverse branch only sees the unordered pair
`{(μ + κ)/ρ, γ/(ρj)}`; `twin` swaps the two entries while keeping
`λ + 2μ + κ`, `ω₀²`, `(α + β + γ)/(ρj)` and `ρ`. With `g = γ/j`:
`κ' = 2g − 2μ − κ`, `μ' = 2μ + κ − g`, `j' = jκ'/κ`, `γ' = (μ + κ)j'`,
`λ' = λ + 2μ + κ − 2μ' − κ'`, `α' = (α + β + γ)j'/j − γ'`, `β' = 0`. -/
def twin (m : CMedium) : CMedium :=
  let g := m.gam / m.jm
  let k' := 2 * g - 2 * m.mu - m.kap
  let mu' := 2 * m.mu + m.kap - g
  let j' := m.jm * k' / m.kap
  let gam' := (m.mu + m.kap) * j'
  ⟨m.PM - 2 * mu' - k', mu', k', m.GM * j' / m.jm - gam', 0, gam', m.rho, j'⟩

/-- **Non-identifiability of `j` (twin theorem).** If `μ + κ/2 < γ/j < 2μ + κ`, the twin
medium is admissible, has the same P, longitudinal-microrotation and transverse dispersion
relations (the latter two up to the nonzero factor `j'/j`), hence exactly the same plane-wave
wavenumbers at every frequency; and it differs from `m` (its `κ` differs) unless
`γ/j = μ + κ`. -/
theorem twin_spec (m : CMedium) (h : m.IsAdmissible)
    (hlo : m.mu + m.kap / 2 < m.gam / m.jm) (hhi : m.gam / m.jm < 2 * m.mu + m.kap) :
    m.twin.IsAdmissible ∧ m.twin.pDisp = m.pDisp ∧
      (∀ ω ζ, m.twin.lDisp ω ζ = ((m.twin.jm / m.jm : ℝ) : ℂ) * m.lDisp ω ζ) ∧
      (∀ ω ζ, m.twin.tDisp ω ζ = ((m.twin.jm / m.jm : ℝ) : ℂ) * m.tDisp ω ζ) ∧
      (m.gam / m.jm ≠ m.mu + m.kap → m.twin.kap ≠ m.kap) := by
  obtain ⟨hμ, hκ, hγ, hr, hj, hP, hG⟩ := h
  have hk' : 0 < 2 * (m.gam / m.jm) - 2 * m.mu - m.kap := by linarith
  have hj' : 0 < m.jm * (2 * (m.gam / m.jm) - 2 * m.mu - m.kap) / m.kap := by positivity
  refine ⟨⟨?_, hk', ?_, hr, hj', ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [twin]; linarith
  · simp only [twin]; positivity
  · simp only [twin, PM]; linarith
  · simp only [twin, GM]
    rw [show ∀ x y : ℝ, x - y + 0 + y = x from fun x y => by ring]
    exact div_pos (mul_pos hG hj') hj
  · funext ω ζ; simp only [pDisp, twin, PM]; push_cast; ring
  · intro ω ζ
    have hj0 : (m.jm : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    have hk0 : (m.kap : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    simp only [lDisp, twin, GM]; push_cast
    field_simp; ring
  · intro ω ζ
    have hj0 : (m.jm : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    have hk0 : (m.kap : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    simp only [tDisp, twin]; push_cast
    field_simp; ring
  · intro hne heq
    apply hne; simp only [twin] at heq; linarith

end CMedium

/-! ## Recovery (`ρ` and `j` known) -/

/-- Plane-wave dispersion data: a P root `zP` at `ω0`; longitudinal-microrotation roots `z1, z2`
at `ω1, ω2`; the two transverse roots `a3, b3` at `ω3` and `a4, b4` at `ω4` (all as `k²`). -/
structure CData where
  /-- Frequency of the P datum. -/
  ω0 : ℝ
  /-- P root `k_P²`. -/
  zP : ℝ
  /-- First microrotation frequency. -/
  ω1 : ℝ
  /-- Second microrotation frequency. -/
  ω2 : ℝ
  /-- Microrotation root at `ω1`. -/
  z1 : ℝ
  /-- Microrotation root at `ω2`. -/
  z2 : ℝ
  /-- First transverse frequency. -/
  ω3 : ℝ
  /-- Second transverse frequency. -/
  ω4 : ℝ
  /-- First transverse root at `ω3`. -/
  a3 : ℝ
  /-- Second transverse root at `ω3`. -/
  b3 : ℝ
  /-- First transverse root at `ω4`. -/
  a4 : ℝ
  /-- Second transverse root at `ω4`. -/
  b4 : ℝ

namespace CData

variable (D : CData) (rho jm : ℝ)

/-- `(α + β + γ)/(ρj)` from the microrotation slope. -/
def recS : ℝ := (D.ω1 ^ 2 - D.ω2 ^ 2) / (D.z1 - D.z2)

/-- Cutoff `ω₀² = 2κ/(ρj)` from the microrotation data. -/
def recW : ℝ := D.ω1 ^ 2 - D.recS * D.z1

/-- `pq = (μ + κ)γ/(ρ²j)` from the transverse product at `ω3`. -/
def recPQ : ℝ := D.ω3 ^ 2 * (D.ω3 ^ 2 - D.recW) / (D.a3 * D.b3)

/-- `p + q` from the transverse sums at `ω3, ω4`. -/
def recSum : ℝ := ((D.a3 + D.b3) - (D.a4 + D.b4)) * D.recPQ / (D.ω3 ^ 2 - D.ω4 ^ 2)

/-- Recovered `κ = ρjω₀²/2`. -/
def recKap : ℝ := rho * jm * D.recW / 2

/-- Recovered `p = (μ + κ)/ρ`. -/
def recP : ℝ :=
  (D.ω3 ^ 2 * D.recSum + jm * D.recW ^ 2 / 4 - (D.a3 + D.b3) * D.recPQ) / D.recW

/-- Recovered `μ`. -/
def recMu : ℝ := rho * D.recP jm - D.recKap rho jm

/-- Recovered `γ`. -/
def recGam : ℝ := rho * jm * (D.recSum - D.recP jm)

/-- Recovered `λ`. -/
def recLam : ℝ := rho * D.ω0 ^ 2 / D.zP - 2 * D.recMu rho jm - D.recKap rho jm

/-- Recovered `α + β + γ`. -/
def recGM : ℝ := rho * jm * D.recS

end CData

/-- Two distinct roots of a quadratic: Vieta. -/
theorem vieta_of_distinct {A B C a b : ℝ} (hA : A ≠ 0) (ha : A * a ^ 2 - B * a + C = 0)
    (hb : A * b ^ 2 - B * b + C = 0) (hab : a ≠ b) : a + b = B / A ∧ a * b = C / A := by
  have hs : A * (a + b) = B := by
    have : (A * (a + b) - B) * (a - b) = 0 := by linear_combination ha - hb
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab))
  refine ⟨by field_simp; linarith, ?_⟩
  field_simp
  linear_combination -ha + a * hs

/-- **Cosserat plane-wave tomography (capstone).** With `ρ` and `j` known, one P root, two
longitudinal-microrotation roots at frequencies with `ω1² ≠ ω2²`, and the two (distinct, nonzero)
transverse roots at two frequencies with `ω3² ≠ ω4²` determine `λ, μ, κ, γ` and `α + β + γ`
exactly, by the explicit formulas `recLam, recMu, recKap, recGam, recGM`. -/
theorem cosserat_tomography (m : CMedium) (h : m.IsAdmissible) (D : CData)
    (hP : m.pDispR D.ω0 D.zP = 0) (hzP : D.zP ≠ 0)
    (hL1 : m.lDispR D.ω1 D.z1 = 0) (hL2 : m.lDispR D.ω2 D.z2 = 0) (h12 : D.ω1 ^ 2 ≠ D.ω2 ^ 2)
    (ha3 : m.tDispR D.ω3 D.a3 = 0) (hb3 : m.tDispR D.ω3 D.b3 = 0) (hab3 : D.a3 ≠ D.b3)
    (ha4 : m.tDispR D.ω4 D.a4 = 0) (hb4 : m.tDispR D.ω4 D.b4 = 0) (hab4 : D.a4 ≠ D.b4)
    (hprod : D.a3 * D.b3 ≠ 0) (h34 : D.ω3 ^ 2 ≠ D.ω4 ^ 2) :
    D.recKap m.rho m.jm = m.kap ∧ D.recMu m.rho m.jm = m.mu ∧ D.recGam m.rho m.jm = m.gam ∧
      D.recLam m.rho m.jm = m.lam ∧ D.recGM m.rho m.jm = m.alpha + m.beta + m.gam := by
  obtain ⟨hμ, hκ, hγ, hr, hj, hPM, hG⟩ := h
  simp only [CMedium.pDispR, CMedium.lDispR, CMedium.tDispR, CMedium.PM, CMedium.GM] at *
  -- microrotation data
  have hz12 : D.z1 ≠ D.z2 := by
    intro he; apply h12
    have : m.rho * m.jm * (D.ω1 ^ 2 - D.ω2 ^ 2) = 0 := by
      rw [he] at hL1; linear_combination hL1 - hL2
    have := (mul_eq_zero.1 this).resolve_left (by positivity); linarith
  have hS : D.recS = (m.alpha + m.beta + m.gam) / (m.rho * m.jm) := by
    simp only [CData.recS]
    rw [div_eq_div_iff (sub_ne_zero.2 hz12) (by positivity)]
    linear_combination hL1 - hL2
  have hW : D.recW = 2 * m.kap / (m.rho * m.jm) := by
    simp only [CData.recW, hS]; field_simp; linear_combination hL1
  have hW0 : D.recW ≠ 0 := by rw [hW]; positivity
  -- transverse Vieta
  have hA : m.tA ≠ 0 := by unfold CMedium.tA; positivity
  obtain ⟨hs3, hp3⟩ := vieta_of_distinct hA ha3 hb3 hab3
  obtain ⟨hs4, -⟩ := vieta_of_distinct hA ha4 hb4 hab4
  have hC3 : m.tC D.ω3 ≠ 0 := by
    intro h0; apply hprod; rw [hp3, h0, zero_div]
  have hPQ : D.recPQ = (m.mu + m.kap) * m.gam / (m.rho ^ 2 * m.jm) := by
    simp only [CData.recPQ, hp3, hW]
    have : m.tC D.ω3 = m.rho * D.ω3 ^ 2 * (m.rho * m.jm * D.ω3 ^ 2 - 2 * m.kap) := rfl
    rw [this] at hC3 ⊢
    have hω3 : D.ω3 ≠ 0 := by rintro h0; apply hC3; rw [h0]; ring
    have hf3 : m.rho * m.jm * D.ω3 ^ 2 - 2 * m.kap ≠ 0 := by
      intro h0; apply hC3; rw [h0]; ring
    have hrj : m.rho * m.jm ≠ 0 := by positivity
    rw [show D.ω3 ^ 2 - 2 * m.kap / (m.rho * m.jm) =
        (m.rho * m.jm * D.ω3 ^ 2 - 2 * m.kap) / (m.rho * m.jm) by field_simp]
    generalize m.rho * m.jm * D.ω3 ^ 2 - 2 * m.kap = f at hf3 ⊢
    simp only [CMedium.tA]
    field_simp
  have hSum : D.recSum = (m.mu + m.kap) / m.rho + m.gam / (m.rho * m.jm) := by
    simp only [CData.recSum, hPQ, hs3, hs4, CMedium.tB, CMedium.tA]
    rw [div_eq_iff (sub_ne_zero.2 h34)]
    field_simp
    ring
  have hPp : D.recP m.jm = (m.mu + m.kap) / m.rho := by
    simp only [CData.recP, hSum, hPQ, hs3, hW, CMedium.tB, CMedium.tA]
    field_simp
    ring
  have hK : D.recKap m.rho m.jm = m.kap := by
    simp only [CData.recKap, hW]; field_simp
  have hM : D.recMu m.rho m.jm = m.mu := by
    simp only [CData.recMu, hPp, hK]; field_simp; ring
  refine ⟨hK, hM, ?_, ?_, ?_⟩
  · simp only [CData.recGam, hSum, hPp]; field_simp; ring
  · simp only [CData.recLam, hM, hK]
    rw [show m.rho * D.ω0 ^ 2 / D.zP = m.lam + 2 * m.mu + m.kap by
      rw [div_eq_iff hzP]; linear_combination hP]
    ring
  · simp only [CData.recGM, hS]; field_simp

/-! ## Low-frequency (classical) limit of the acoustic transverse branch -/

namespace CMedium

/-- The **acoustic transverse root** `(B + √(B² − 4AC))/(2A)` (the larger root). -/
def acousticRoot (m : CMedium) (ω : ℝ) : ℝ :=
  (m.tB ω + Real.sqrt (discrim m.tA (-m.tB ω) (m.tC ω))) / (2 * m.tA)

theorem acousticRoot_isRoot (m : CMedium) (h : m.IsAdmissible) (ω : ℝ) :
    m.tDispR ω (m.acousticRoot ω) = 0 := by
  have hA := (m.tA_pos h).ne'
  have hs := Real.mul_self_sqrt (m.tDisc_nonneg h ω)
  simp only [tDispR, acousticRoot]
  generalize Real.sqrt (discrim m.tA (-m.tB ω) (m.tC ω)) = s at hs ⊢
  simp only [discrim] at hs
  rw [show m.tA * ((m.tB ω + s) / (2 * m.tA)) ^ 2 - m.tB ω * ((m.tB ω + s) / (2 * m.tA)) +
      m.tC ω = (s * s - ((-m.tB ω) ^ 2 - 4 * m.tA * m.tC ω)) / (4 * m.tA) by
    field_simp; ring, hs, sub_self, zero_div]

/-- **Classical (Lamé) limit of the acoustic shear branch:** as `ω → 0`,
`k_S²/ω² → ρ/(μ + κ/2)`: at low frequency the Cosserat shear wave travels with the classical
shear modulus `μ + κ/2`, just as the P wave has the classical modulus
`λ + 2(μ + κ/2) = λ + 2μ + κ`. -/
theorem tendsto_acousticRoot (m : CMedium) (h : m.IsAdmissible) :
    Tendsto (fun ω => m.acousticRoot ω / ω ^ 2) (𝓝[≠] 0) (𝓝 (m.rho / (m.mu + m.kap / 2))) := by
  obtain ⟨hμ, hκ, hγ, hr, hj, -, -⟩ := h
  have hA : 0 < m.tA := by unfold tA; positivity
  have hc : 0 < m.cutoff2 := by unfold cutoff2; positivity
  set D : ℝ → ℝ := fun ω => discrim m.tA (-m.tB ω) (m.tC ω)
  -- the closed form valid near 0
  set g : ℝ → ℝ := fun ω =>
    2 * m.rho * (2 * m.kap - m.rho * m.jm * ω ^ 2) / (Real.sqrt (D ω) - m.tB ω)
  have hcont : ContinuousAt g 0 := by
    have hB0 : m.tB 0 = -(m.kap * (2 * m.mu + m.kap)) := by unfold tB; ring
    have hD0 : D 0 = (m.kap * (2 * m.mu + m.kap)) ^ 2 := by
      simp only [D, discrim, tC, hB0]; ring
    have hden : Real.sqrt (D 0) - m.tB 0 ≠ 0 := by
      rw [hD0, hB0, Real.sqrt_sq (by positivity)]
      have := mul_pos hκ (show 0 < 2 * m.mu + m.kap by positivity); linarith
    apply ContinuousAt.div (f := fun ω => 2 * m.rho * (2 * m.kap - m.rho * m.jm * ω ^ 2))
      (g := fun ω => Real.sqrt (D ω) - m.tB ω) _ _ hden
    · fun_prop
    · have : Continuous D := by simp only [D, discrim, tB, tC]; fun_prop
      have hB : Continuous m.tB := by unfold tB; fun_prop
      exact (this.sqrt.sub hB).continuousAt
  have hg0 : g 0 = m.rho / (m.mu + m.kap / 2) := by
    have hB0 : m.tB 0 = -(m.kap * (2 * m.mu + m.kap)) := by unfold tB; ring
    have hD0 : D 0 = (m.kap * (2 * m.mu + m.kap)) ^ 2 := by
      simp only [D, discrim, tC, hB0]; ring
    simp only [g, hD0, hB0, Real.sqrt_sq (by positivity : 0 ≤ m.kap * (2 * m.mu + m.kap))]
    field_simp; ring
  rw [← hg0]
  apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hev : ∀ᶠ ω in 𝓝[≠] (0 : ℝ), ω ≠ 0 ∧ ω ^ 2 < m.cutoff2 := by
    refine (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds ?_)
    have : Tendsto (fun ω : ℝ => ω ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ))
    exact this.eventually (gt_mem_nhds hc)
  filter_upwards [hev] with ω ⟨hω, hlt⟩
  have hω : ω ≠ 0 := hω
  have hω2 : 0 < ω ^ 2 := by positivity
  have hcut : m.rho * m.jm * ω ^ 2 < 2 * m.kap := by
    rw [cutoff2, lt_div_iff₀ (by positivity)] at hlt; linarith
  have hC : m.tC ω < 0 := by unfold tC; nlinarith [mul_pos hr hω2]
  have hs := Real.mul_self_sqrt (show 0 ≤ D ω by
    simp only [D, discrim]; nlinarith [sq_nonneg (m.tB ω), mul_pos hA (neg_pos.2 hC)])
  have hsn := Real.sqrt_nonneg (D ω)
  have hgt : m.tB ω < Real.sqrt (D ω) := by
    have hlt2 : m.tB ω ^ 2 < Real.sqrt (D ω) ^ 2 := by
      rw [sq (Real.sqrt _), hs]; simp only [D, discrim]; nlinarith [mul_pos hA (neg_pos.2 hC)]
    exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq hlt2 hsn)
  have hne : Real.sqrt (D ω) - m.tB ω ≠ 0 := (sub_pos.2 hgt).ne'
  simp only [g, acousticRoot]
  rw [div_div, div_eq_div_iff hne (by positivity)]
  simp only [D] at hs hne ⊢
  generalize Real.sqrt (discrim m.tA (-m.tB ω) (m.tC ω)) = s at hs hne ⊢
  simp only [discrim] at hs
  unfold tC at hs
  linear_combination (-1 : ℝ) * hs

end CMedium

end MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D
