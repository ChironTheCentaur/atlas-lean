/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Seismic surface waves: Rayleigh root, Love dispersion, group velocity, depth kernel

Track AA rung AA1 (`SeismicSurfaceRayleighLoveWaveTomography3D`). Everything is stated for the
classical isotropic elastic half-space / layer models in plane-wave (depth-profile) form.

## Rayleigh waves (homogeneous half-space)

With `γ = β²/α² = μ/(λ + 2μ)` and `s = c²/β²`, the secular function is
`R_γ(s) = (2 - s)² - 4√(1 - γs)√(1 - s)`.

* `psvTraction_eq`, `rayleigh_mode_iff`: from the potentials `φ = A e^{-pz}`, `ψ = B e^{-qz}`
  (`p = k√(1-γs)`, `q = k√(1-s)`) and Lamé's law, the free-surface tractions are `μ M (A, B)` and
  a nonzero traction-free mode exists iff `R_γ(s) = 0` (`det M = -k⁴ R_γ(s)`).
* `rayleigh_rationalized`: `(2-s)⁴ - 16(1-γs)(1-s) = s Q_γ(s)` with the cubic
  `Q_γ(s) = s³ - 8s² + (24 - 16γ)s - 16(1 - γ)`; `rayleighSecular_eq_zero_iff` on `(0, 1]`.
* `rayleigh_existsUnique`: **exactly one root in `(0, 1)` for every `0 ≤ γ < 1`** (this covers
  the brief's `γ ∈ (0, 1/2]` and every Poisson ratio `ν ∈ (-1, 1/2)`). Uniqueness is by the exact
  chord identity `rayleighCubic_chord` (concavity of `Q_γ` on `[0, 1]`), not by monotonicity.
* `rayleighRoot_bounds` (`3/4 < s_R < 23/25` for `0 ≤ γ ≤ 1/2`), `rayleighRoot_strictAnti`,
  exact values `rayleighRoot_poisson` (`2 - 2/√3`, Rayleigh 1885) and `rayleighRoot_half`
  (`3 - √5`), and `rayleighSpeed_lt` (`0 < c_R < β < α`).

## Love waves (layer `0 ≤ z ≤ H` over a faster half-space, `β₁ < β₂`)

* `love_mode_iff`: SH profiles `C cos(kaz)` / `E e^{-kb(z-H)}` (stress-free top automatically,
  `loveLayer_free_surface`) are welded at `z = H` iff `μ₁ a sin(kaH) = μ₂ b cos(kaH)`.
* `love_fundamental_existsUnique`: for every `k, H > 0` exactly one fundamental-branch root
  (`0 < kaH < π/2`, `β₁ < c < β₂`), via strict monotonicity `loveD_strictMonoOn` and the IVT.
* Explicit branch parametrisation `loveK` (`k(a) = arctan(μ₂ b/(μ₁ a))/(aH)`), inverse to the
  root map (`loveRoot_loveK`, `loveK_loveRoot`).
* `loveC_strictAntiOn`: **normal dispersion** (`c(k)` strictly decreasing), `loveC_bounds`.
* `love_groupVelocity_lt_phaseVelocity`: **`U = dω/dk < c`** at every `k > 0`, with `ω = k c(k)`
  shown differentiable (inverse-function derivative of `a(k)`); `love_group_lt_phase` is the same
  statement along the parameter `a`.

## Linearised depth inversion (a labelled *model*)

Data `δc_i = Σ_j K_ij δβ_j` with the layer-averaged fundamental-mode kernel
`K_ij = ∫_{jh}^{(j+1)h} 2k_i e^{-2k_i z} dz` (`depthKernel_eq_integral`). The kernel is not derived
from the eigenproblem here. `depthKernel_det_ne_zero` (distinct wavenumbers ⇒ invertible, via
`K = diag(1 - x) · Vandermonde(x)`, `x_i = e^{-2k_i h}`), `depthKernel_injective`,
`depthKernel_recovery` (exact recovery, noise maps to `K⁻¹ e`), `depthKernel_invisible`
(fewer wavenumbers than layers ⇒ an invisible perturbation), `abs_depthKernel_le`
(exponential loss of depth resolution).

## Not attacked

Derivation of Rayleigh/Love modes as solutions of the full 3D Navier equations (only the
depth-profile ODE/traction form is proved); higher Love modes; derivative of the true
sensitivity kernel from the eigenproblem; nonlinear depth inversion; stability constants for
`K⁻¹`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Real

namespace MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D

/-- Rayleigh secular function in `s = c²/β²`, `γ = β²/α²`. -/
def rayleighSecular (γ s : ℝ) : ℝ := (2 - s) ^ 2 - 4 * √(1 - γ * s) * √(1 - s)

/-- Rationalised Rayleigh cubic. -/
def rayleighCubic (γ s : ℝ) : ℝ := s ^ 3 - 8 * s ^ 2 + (24 - 16 * γ) * s - 16 * (1 - γ)

theorem rayleigh_rationalized (γ s : ℝ) :
    (2 - s) ^ 4 - 16 * ((1 - γ * s) * (1 - s)) = s * rayleighCubic γ s := by
  unfold rayleighCubic; ring

theorem rayleighSecular_zero (γ : ℝ) : rayleighSecular γ 0 = 0 := by
  norm_num [rayleighSecular]

theorem rayleighSecular_one (γ : ℝ) : rayleighSecular γ 1 = 1 := by
  norm_num [rayleighSecular]

theorem rayleighCubic_zero (γ : ℝ) : rayleighCubic γ 0 = -16 * (1 - γ) := by
  norm_num [rayleighCubic]

theorem rayleighCubic_one (γ : ℝ) : rayleighCubic γ 1 = 1 := by
  norm_num [rayleighCubic]; ring

/-- Off the trivial root, the secular equation is equivalent to the rationalised cubic. -/
theorem rayleighSecular_eq_zero_iff {γ s : ℝ} (hγs : 0 ≤ 1 - γ * s) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    rayleighSecular γ s = 0 ↔ rayleighCubic γ s = 0 := by
  have h1 : 0 ≤ 1 - s := by linarith
  have hX : 0 ≤ 4 * √(1 - γ * s) * √(1 - s) := by positivity
  have hX2 : (4 * √(1 - γ * s) * √(1 - s)) ^ 2 = 16 * ((1 - γ * s) * (1 - s)) := by
    rw [mul_pow, mul_pow, sq_sqrt hγs, sq_sqrt h1]; ring
  have key := rayleigh_rationalized γ s
  constructor
  · intro h
    have h2 : (2 - s) ^ 2 = 4 * √(1 - γ * s) * √(1 - s) := by
      unfold rayleighSecular at h; linarith
    have : s * rayleighCubic γ s = 0 := by
      rw [← key, show (2 - s) ^ 4 = ((2 - s) ^ 2) ^ 2 by ring, h2, hX2]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs0.ne'
    · exact h
  · intro h
    have h4 : ((2 - s) ^ 2) ^ 2 = (4 * √(1 - γ * s) * √(1 - s)) ^ 2 := by
      rw [hX2]; have := key; rw [h, mul_zero] at this; nlinarith
    have := (pow_left_inj₀ (by positivity) hX two_ne_zero).mp h4
    unfold rayleighSecular; linarith

/-- Chord inequality: `Q` is concave on `[0,1]`, exact form. -/
theorem rayleighCubic_chord (γ s t : ℝ) :
    (1 - s) * rayleighCubic γ t - (1 - t) * rayleighCubic γ s - (t - s) * rayleighCubic γ 1
      = (1 - s) * (t - s) * (t - 1) * (s + t - 7) := by
  unfold rayleighCubic; ring

theorem rayleighCubic_root_unique {γ s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hQs : rayleighCubic γ s = 0) (hQt : rayleighCubic γ t = 0) :
    s = t := by
  obtain ⟨hs0, hs1⟩ := hs; obtain ⟨ht0, ht1⟩ := ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := rayleighCubic_chord γ s t
    rw [hQs, hQt, rayleighCubic_one] at this
    have hp : 0 < (1 - s) * (t - s) * (1 - t) * (7 - s - t) := by
      apply mul_pos (mul_pos (mul_pos _ _) _) <;> linarith
    nlinarith
  · have := rayleighCubic_chord γ t s
    rw [hQs, hQt, rayleighCubic_one] at this
    have hp : 0 < (1 - t) * (s - t) * (1 - s) * (7 - s - t) := by
      apply mul_pos (mul_pos (mul_pos _ _) _) <;> linarith
    nlinarith

theorem continuous_rayleighCubic (γ : ℝ) : Continuous (rayleighCubic γ) := by
  unfold rayleighCubic; fun_prop

theorem rayleighCubic_root_between {γ a b : ℝ} (hab : a ≤ b) (ha : rayleighCubic γ a < 0)
    (hb : 0 < rayleighCubic γ b) : ∃ s ∈ Set.Ioo a b, rayleighCubic γ s = 0 := by
  have := intermediate_value_Ioo hab (continuous_rayleighCubic γ).continuousOn
  obtain ⟨s, hs, h⟩ := this ⟨ha, hb⟩
  exact ⟨s, hs, h⟩

/-- **Rayleigh's theorem.** For every `γ < 1` (every Poisson ratio `ν ∈ (-1, 1/2)` has
`γ ∈ (0, 3/4)`) the secular equation has exactly one root in `(0,1)`. -/
theorem rayleigh_existsUnique {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) :
    ∃! s, s ∈ Set.Ioo (0 : ℝ) 1 ∧ rayleighSecular γ s = 0 := by
  have hpos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 - γ * s := fun s hs => by nlinarith [hs.1, hs.2]
  obtain ⟨s, hs, hQ⟩ := rayleighCubic_root_between (γ := γ) zero_le_one
    (by rw [rayleighCubic_zero]; linarith) (by rw [rayleighCubic_one]; norm_num)
  refine ⟨s, ⟨hs, (rayleighSecular_eq_zero_iff (hpos s hs) hs.1 hs.2.le).mpr hQ⟩, ?_⟩
  rintro t ⟨ht, hR⟩
  exact rayleighCubic_root_unique ht hs
    ((rayleighSecular_eq_zero_iff (hpos t ht) ht.1 ht.2.le).mp hR) hQ


/-- The Rayleigh root `s_R = c_R²/β²` (junk value `0` outside `0 ≤ γ < 1`). -/
def rayleighRoot (γ : ℝ) : ℝ :=
  if h : 0 ≤ γ ∧ γ < 1 then (rayleigh_existsUnique h.1 h.2).exists.choose else 0

theorem rayleighRoot_spec {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) :
    rayleighRoot γ ∈ Set.Ioo (0 : ℝ) 1 ∧ rayleighSecular γ (rayleighRoot γ) = 0 := by
  unfold rayleighRoot
  split_ifs with h
  · exact (rayleigh_existsUnique h.1 h.2).exists.choose_spec
  · exact absurd ⟨hγ0, hγ⟩ h

theorem rayleighRoot_cubic {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) :
    rayleighCubic γ (rayleighRoot γ) = 0 := by
  obtain ⟨h, hR⟩ := rayleighRoot_spec hγ0 hγ
  exact (rayleighSecular_eq_zero_iff (by nlinarith [h.1, h.2]) h.1 h.2.le).mp hR

theorem eq_rayleighRoot_of_cubic {γ s : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hQ : rayleighCubic γ s = 0) : s = rayleighRoot γ :=
  rayleighCubic_root_unique hs (rayleighRoot_spec hγ0 hγ).1 hQ (rayleighRoot_cubic hγ0 hγ)

theorem lt_rayleighRoot_of_cubic_neg {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hQ : rayleighCubic γ a < 0) : a < rayleighRoot γ := by
  obtain ⟨s, hs, hQs⟩ := rayleighCubic_root_between ha.2.le hQ
    (by rw [rayleighCubic_one]; norm_num)
  rw [← eq_rayleighRoot_of_cubic hγ0 hγ ⟨ha.1.trans hs.1, hs.2⟩ hQs]; exact hs.1

theorem rayleighRoot_lt_of_cubic_pos {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hQ : 0 < rayleighCubic γ a) : rayleighRoot γ < a := by
  obtain ⟨s, hs, hQs⟩ := rayleighCubic_root_between ha.1.le
    (by rw [rayleighCubic_zero]; linarith) hQ
  rw [← eq_rayleighRoot_of_cubic hγ0 hγ ⟨hs.1, hs.2.trans ha.2⟩ hQs]; exact hs.2

/-- Bounds for `0 ≤ γ ≤ 1/2` (Poisson ratio `0 ≤ ν < 1/2`): `3/4 < s_R < 23/25`. -/
theorem rayleighRoot_bounds {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) :
    3 / 4 < rayleighRoot γ ∧ rayleighRoot γ < 23 / 25 := by
  have hγ1 : γ < 1 := by linarith
  refine ⟨lt_rayleighRoot_of_cubic_neg hγ0 hγ1 ⟨by norm_num, by norm_num⟩ ?_,
    rayleighRoot_lt_of_cubic_pos hγ0 hγ1 ⟨by norm_num, by norm_num⟩ ?_⟩ <;>
    · unfold rayleighCubic; nlinarith

/-- The Rayleigh root is strictly decreasing in `γ = β²/α²`. -/
theorem rayleighRoot_strictAnti {γ₁ γ₂ : ℝ} (h0 : 0 ≤ γ₁) (h12 : γ₁ < γ₂) (h2 : γ₂ < 1) :
    rayleighRoot γ₂ < rayleighRoot γ₁ := by
  have hs := (rayleighRoot_spec h0 (h12.trans h2)).1
  apply rayleighRoot_lt_of_cubic_pos (h0.trans h12.le) h2 hs
  have hQ := rayleighRoot_cubic h0 (h12.trans h2)
  have : rayleighCubic γ₂ (rayleighRoot γ₁)
      = rayleighCubic γ₁ (rayleighRoot γ₁) + 16 * (γ₂ - γ₁) * (1 - rayleighRoot γ₁) := by
    unfold rayleighCubic; ring
  rw [this, hQ]; have := hs.2; nlinarith

/-- Poisson solid (`λ = μ`, `γ = 1/3`): `s_R = 2 - 2/√3` (Rayleigh 1885). -/
theorem rayleighRoot_poisson : rayleighRoot (1 / 3) = 2 - 2 / √3 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hlo : 1 < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : √3 < 2 := by nlinarith [sqrt_nonneg 3]
  have hpos : 0 < √3 := by linarith
  symm; apply eq_rayleighRoot_of_cubic (by norm_num) (by norm_num)
  · constructor
    · rw [sub_pos, div_lt_iff₀ hpos]; linarith
    · have : 1 < 2 / √3 := by rw [lt_div_iff₀ hpos]; linarith
      linarith
  · unfold rayleighCubic; field_simp; nlinarith [h3]

/-- `γ = 1/2` (Poisson ratio `ν = 0`): `s_R = 3 - √5`. -/
theorem rayleighRoot_half : rayleighRoot (1 / 2) = 3 - √5 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hlo : 2 < √5 := by nlinarith [sqrt_nonneg 5]
  have hhi : √5 < 3 := by nlinarith [sqrt_nonneg 5]
  symm; apply eq_rayleighRoot_of_cubic (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩
  unfold rayleighCubic; nlinarith [h5]

/-- Rayleigh phase speed `c_R = β √s_R`; it is slower than both body waves. -/
def rayleighSpeed (β γ : ℝ) : ℝ := β * √(rayleighRoot γ)

theorem rayleighSpeed_lt {β γ : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ : γ < 1) :
    0 < rayleighSpeed β γ ∧ rayleighSpeed β γ < β ∧ rayleighSpeed β γ < β / √γ := by
  obtain ⟨⟨h0, h1⟩, -⟩ := rayleighRoot_spec hγ0.le hγ
  have hs1 : √(rayleighRoot γ) < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt h0.le h1
  have hg1 : √γ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt hγ0.le hγ
  have hgp : 0 < √γ := sqrt_pos.mpr hγ0
  have hlt : β < β / √γ := by rw [lt_div_iff₀ hgp]; nlinarith
  refine ⟨mul_pos hβ (sqrt_pos.mpr h0), ?_, ?_⟩
  · unfold rayleighSpeed; nlinarith
  · unfold rayleighSpeed; nlinarith


open Complex in
/-- Decaying depth profile `z ↦ A e^{-r z}` of a plane-wave potential. -/
def expProfile (A : ℂ) (r z : ℝ) : ℂ := A * Complex.exp (-(r : ℂ) * z)

open Complex in
theorem hasDerivAt_expProfile (A : ℂ) (r z : ℝ) :
    HasDerivAt (expProfile A r) (-(r : ℂ) * expProfile A r z) z := by
  have h : HasDerivAt (fun x : ℝ => -(r : ℂ) * (x : ℂ)) (-(r : ℂ) * 1) z :=
    ((hasDerivAt_id z).ofReal_comp).const_mul _
  have := (h.cexp).const_mul A
  unfold expProfile; convert this using 1; ring

theorem norm_expProfile (A : ℂ) (r z : ℝ) : ‖expProfile A r z‖ = ‖A‖ * Real.exp (-r * z) := by
  unfold expProfile
  rw [norm_mul, Complex.norm_exp]; congr 2; simp

/-- Second derivative: the potential profile solves `φ'' = r² φ`, i.e. the Helmholtz equation
`Δφ + k_α² φ = 0` once `r² = k² - k_α²`. -/
theorem hasDerivAt_expProfile_two (A : ℂ) (r z : ℝ) :
    HasDerivAt (fun x => -(r : ℂ) * expProfile A r x) ((r : ℂ) ^ 2 * expProfile A r z) z := by
  convert (hasDerivAt_expProfile A r z).const_mul (-(r : ℂ)) using 1; ring

/-- P-SV surface-wave displacement profiles (horizontal / vertical) from the potentials
`φ = A e^{-pz}`, `ψ = B e^{-qz}` with `∂ₓ ↦ ik`: `uₓ = ikφ - ψ'`, `u_z = φ' + ikψ`. -/
def psvUx (k p q : ℝ) (A B : ℂ) (z : ℝ) : ℂ :=
  Complex.I * k * expProfile A p z + (q : ℂ) * expProfile B q z

def psvUz (k p q : ℝ) (A B : ℂ) (z : ℝ) : ℂ :=
  -(p : ℂ) * expProfile A p z + Complex.I * k * expProfile B q z

/-- Normal traction `σ_zz = λ ∇·u + 2μ ∂_z u_z` at the surface `z = 0`. -/
def psvTractionZZ (lam μ k p q : ℝ) (A B : ℂ) : ℂ :=
  (lam : ℂ) * (Complex.I * k * psvUx k p q A B 0 + deriv (psvUz k p q A B) 0)
    + 2 * (μ : ℂ) * deriv (psvUz k p q A B) 0

/-- Shear traction `σ_xz = μ (∂_z uₓ + ∂ₓ u_z)` at the surface `z = 0`. -/
def psvTractionXZ (μ k p q : ℝ) (A B : ℂ) : ℂ :=
  (μ : ℂ) * (deriv (psvUx k p q A B) 0 + Complex.I * k * psvUz k p q A B 0)

theorem deriv_psvUx (k p q : ℝ) (A B : ℂ) (z : ℝ) :
    deriv (psvUx k p q A B) z
      = Complex.I * k * (-(p : ℂ) * expProfile A p z) + (q : ℂ) * (-(q : ℂ) * expProfile B q z) :=
  (((hasDerivAt_expProfile A p z).const_mul _).add
    ((hasDerivAt_expProfile B q z).const_mul _)).deriv

theorem deriv_psvUz (k p q : ℝ) (A B : ℂ) (z : ℝ) :
    deriv (psvUz k p q A B) z
      = -(p : ℂ) * (-(p : ℂ) * expProfile A p z) + Complex.I * k * (-(q : ℂ) * expProfile B q z) :=
  (((hasDerivAt_expProfile A p z).const_mul _).add
    ((hasDerivAt_expProfile B q z).const_mul _)).deriv

/-- **Traction-free boundary matrix.** With `λ = μ(1/γ - 2)` (i.e. `γ = μ/(λ+2μ) = β²/α²`),
`p² = k²(1 - γs)`, `q² = k²(1 - s)`, the surface tractions are `μ M (A,B)` with
`M = [[k²(2-s), -2ikq], [-2ikp, -k²(2-s)]]`. -/
theorem psvTraction_eq {γ μ k s p q : ℝ} (hγ : γ ≠ 0) (hp : p ^ 2 = k ^ 2 * (1 - γ * s))
    (hq : q ^ 2 = k ^ 2 * (1 - s)) (A B : ℂ) :
    psvTractionZZ (μ * (1 / γ - 2)) μ k p q A B
        = μ * (k ^ 2 * (2 - s) * A - 2 * Complex.I * k * q * B) ∧
      psvTractionXZ μ k p q A B
        = μ * (-2 * Complex.I * k * p * A - k ^ 2 * (2 - s) * B) := by
  have hp' : (p : ℂ) ^ 2 = (k : ℂ) ^ 2 * (1 - γ * s) := by exact_mod_cast hp
  have hq' : (q : ℂ) ^ 2 = (k : ℂ) ^ 2 * (1 - s) := by exact_mod_cast hq
  have hγ' : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have e0 : ∀ C : ℂ, ∀ r : ℝ, expProfile C r 0 = C := fun C r => by simp [expProfile]
  constructor
  · rw [psvTractionZZ, deriv_psvUz, psvUx, e0, e0]
    push_cast
    field_simp
    linear_combination ((μ : ℂ) * A) * hp' +
      ((μ : ℂ) * k ^ 2 * A * (1 - 2 * γ)) * Complex.I_sq
  · rw [psvTractionXZ, deriv_psvUx, psvUz, e0, e0]
    linear_combination (-(μ : ℂ) * B) * hq' + (μ * k ^ 2 * B) * Complex.I_sq


/-- **Secular equation ⇔ traction-free surface mode.** For `0 < γ < 1`, `μ ≠ 0`, `k > 0`,
`s ≤ 1`, with decay rates `p = k√(1-γs)`, `q = k√(1-s)`, the free-surface conditions
`σ_zz = σ_xz = 0` at `z = 0` have a nonzero amplitude pair `(A, B)` iff `R_γ(s) = 0`. -/
theorem rayleigh_mode_iff {γ μ k s : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) (hμ : μ ≠ 0) (hk : 0 < k)
    (hs : s ≤ 1) :
    (∃ A B : ℂ, (A, B) ≠ 0 ∧
        psvTractionZZ (μ * (1 / γ - 2)) μ k (k * √(1 - γ * s)) (k * √(1 - s)) A B = 0 ∧
        psvTractionXZ μ k (k * √(1 - γ * s)) (k * √(1 - s)) A B = 0) ↔
      rayleighSecular γ s = 0 := by
  have h1 : 0 ≤ 1 - γ * s := by nlinarith
  have h2 : 0 ≤ 1 - s := by linarith
  set p := k * √(1 - γ * s) with hpdef
  set q := k * √(1 - s) with hqdef
  have hp : p ^ 2 = k ^ 2 * (1 - γ * s) := by rw [hpdef, mul_pow, sq_sqrt h1]
  have hq : q ^ 2 = k ^ 2 * (1 - s) := by rw [hqdef, mul_pow, sq_sqrt h2]
  have hpq : p * q = k ^ 2 * (√(1 - γ * s) * √(1 - s)) := by rw [hpdef, hqdef]; ring
  have hpqC : (p : ℂ) * q = (k : ℂ) ^ 2 * ((√(1 - γ * s) * √(1 - s) : ℝ) : ℂ) := by
    exact_mod_cast hpq
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdet : ((k : ℂ) ^ 2 * (2 - s)) * (-(k : ℂ) ^ 2 * (2 - s))
      - (-2 * Complex.I * k * q) * (-2 * Complex.I * k * p)
      = -(k : ℂ) ^ 4 * (rayleighSecular γ s : ℂ) := by
    unfold rayleighSecular; push_cast at hpqC ⊢
    linear_combination (4 * (k : ℂ) ^ 2) * hpqC + (-4 * (k : ℂ) ^ 2 * p * q) * Complex.I_sq
  constructor
  · rintro ⟨A, B, hAB, hZ, hX⟩
    rw [(psvTraction_eq hγ0.ne' hp hq A B).1] at hZ
    rw [(psvTraction_eq hγ0.ne' hp hq A B).2] at hX
    have e1 := (mul_eq_zero.mp hZ).resolve_left hμC
    have e2 := (mul_eq_zero.mp hX).resolve_left hμC
    by_contra hR
    have hD : -(k : ℂ) ^ 4 * (rayleighSecular γ s : ℂ) ≠ 0 := by
      have : (rayleighSecular γ s : ℂ) ≠ 0 := by exact_mod_cast hR
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hkC)) this
    have hA : A = 0 := by
      have : (-(k : ℂ) ^ 4 * (rayleighSecular γ s : ℂ)) * A = 0 := by
        rw [← hdet]
        linear_combination (-(k : ℂ) ^ 2 * (2 - s)) * e1 - (-2 * Complex.I * k * q) * e2
      exact (mul_eq_zero.mp this).resolve_left hD
    have hB : B = 0 := by
      have : (-(k : ℂ) ^ 4 * (rayleighSecular γ s : ℂ)) * B = 0 := by
        rw [← hdet]; linear_combination ((k : ℂ) ^ 2 * (2 - s)) * e2 - (-2 * Complex.I * k * p) * e1
      exact (mul_eq_zero.mp this).resolve_left hD
    exact hAB (by rw [hA, hB]; rfl)
  · intro hR
    refine ⟨2 * Complex.I * k * q, (k : ℂ) ^ 2 * (2 - s), ?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.snd h
      simp only [Prod.snd_zero] at this
      have h2s : (2 - (s : ℂ)) ≠ 0 := by
        have : (2 - s : ℝ) ≠ 0 := by linarith
        exact_mod_cast this
      exact mul_ne_zero (pow_ne_zero _ hkC) h2s this
    · rw [(psvTraction_eq hγ0.ne' hp hq _ _).1]; ring
    · rw [(psvTraction_eq hγ0.ne' hp hq _ _).2]
      have : (rayleighSecular γ s : ℂ) = 0 := by exact_mod_cast hR
      linear_combination (μ : ℂ) * hdet + (μ : ℂ) * (-(k : ℂ) ^ 4) * this


/-! ### Love waves: SH layer of thickness `H` over a faster half-space -/

/-- Layer profile `v(z) = C cos(k a z)`, `0 ≤ z ≤ H`, with `a = √(c²/β₁² - 1)`. -/
def loveLayer (C k a z : ℝ) : ℝ := C * Real.cos (k * a * z)

/-- Half-space profile `v(z) = E e^{-k b (z - H)}`, `z ≥ H`, with `b = √(1 - c²/β₂²)`. -/
def loveHalf (E k b H z : ℝ) : ℝ := E * Real.exp (-(k * b) * (z - H))

theorem hasDerivAt_loveLayer (C k a z : ℝ) :
    HasDerivAt (loveLayer C k a) (-(C * (k * a) * Real.sin (k * a * z))) z := by
  have h : HasDerivAt (fun x : ℝ => k * a * x) (k * a * 1) z := (hasDerivAt_id z).const_mul _
  have := (h.cos).const_mul C
  unfold loveLayer; convert this using 1; ring

theorem hasDerivAt_loveLayer_deriv (C k a z : ℝ) :
    HasDerivAt (fun x => -(C * (k * a) * Real.sin (k * a * x)))
      (-(k * a) ^ 2 * loveLayer C k a z) z := by
  have h : HasDerivAt (fun x : ℝ => k * a * x) (k * a * 1) z := (hasDerivAt_id z).const_mul _
  have := ((h.sin).const_mul (C * (k * a))).neg
  unfold loveLayer; convert this using 1; ring

theorem hasDerivAt_loveHalf (E k b H z : ℝ) :
    HasDerivAt (loveHalf E k b H) (-(k * b) * loveHalf E k b H z) z := by
  have h : HasDerivAt (fun x : ℝ => -(k * b) * (x - H)) (-(k * b) * 1) z :=
    ((hasDerivAt_id z).sub_const H).const_mul _
  have := (h.exp).const_mul E
  unfold loveHalf; convert this using 1; ring

theorem hasDerivAt_loveHalf_deriv (E k b H z : ℝ) :
    HasDerivAt (fun x => -(k * b) * loveHalf E k b H x) ((k * b) ^ 2 * loveHalf E k b H z) z := by
  convert (hasDerivAt_loveHalf E k b H z).const_mul (-(k * b)) using 1; ring

/-- The layer profile satisfies the stress-free surface condition `v'(0) = 0`. -/
theorem loveLayer_free_surface (C k a : ℝ) : deriv (loveLayer C k a) 0 = 0 := by
  rw [(hasDerivAt_loveLayer C k a 0).deriv]; simp

/-- Love secular function `μ₁ a sin(kaH) - μ₂ b cos(kaH)` (the `tan` form without division). -/
def loveSecular (μ₁ μ₂ k H a b : ℝ) : ℝ :=
  μ₁ * a * Real.sin (k * a * H) - μ₂ * b * Real.cos (k * a * H)

/-- **Love dispersion ⇔ welded interface.** Displacement continuity and traction continuity
`μ₁ v₁'(H) = μ₂ v₂'(H)` admit a nonzero layer amplitude iff the Love secular equation holds. -/
theorem love_mode_iff {μ₁ μ₂ k H a b : ℝ} (hk : k ≠ 0) :
    (∃ C E : ℝ, C ≠ 0 ∧ loveLayer C k a H = loveHalf E k b H H ∧
        μ₁ * deriv (loveLayer C k a) H = μ₂ * deriv (loveHalf E k b H) H) ↔
      loveSecular μ₁ μ₂ k H a b = 0 := by
  have hl := fun C => (hasDerivAt_loveLayer C k a H).deriv
  have hh := fun E => (hasDerivAt_loveHalf E k b H H).deriv
  have h0 : ∀ E, loveHalf E k b H H = E := fun E => by simp [loveHalf]
  constructor
  · rintro ⟨C, E, hC, hv, ht⟩
    rw [hl, hh, h0] at ht; rw [h0] at hv
    unfold loveLayer at hv
    have : k * C * loveSecular μ₁ μ₂ k H a b = 0 := by
      unfold loveSecular; rw [← hv] at ht; linear_combination -ht
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hk hC)
  · intro h
    refine ⟨1, Real.cos (k * a * H), one_ne_zero, ?_, ?_⟩
    · rw [h0]; simp [loveLayer]
    · rw [hl, hh, h0]; unfold loveSecular at h; linear_combination (-k) * h


/-- Half-space decay ratio `b(a) = √(1 - β₁²(1+a²)/β₂²)` (with `c² = β₁²(1+a²)`). -/
def loveB (β₁ β₂ a : ℝ) : ℝ := √(1 - β₁ ^ 2 * (1 + a ^ 2) / β₂ ^ 2)

/-- Love dispersion function along the layer parameter `a`. -/
def loveD (μ₁ μ₂ β₁ β₂ k H a : ℝ) : ℝ := loveSecular μ₁ μ₂ k H a (loveB β₁ β₂ a)

theorem continuous_loveD (μ₁ μ₂ β₁ β₂ k H : ℝ) : Continuous (loveD μ₁ μ₂ β₁ β₂ k H) := by
  unfold loveD loveSecular loveB; fun_prop

theorem loveB_antitone {β₁ β₂ a a' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') :
    loveB β₁ β₂ a' ≤ loveB β₁ β₂ a := by
  unfold loveB; apply Real.sqrt_le_sqrt
  have : a ^ 2 ≤ a' ^ 2 := by nlinarith
  have : β₁ ^ 2 * (1 + a ^ 2) / β₂ ^ 2 ≤ β₁ ^ 2 * (1 + a' ^ 2) / β₂ ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _); nlinarith [sq_nonneg β₁]
  linarith

/-- On the fundamental-branch window `0 ≤ a`, `kaH ≤ π/2` the dispersion function is strictly
increasing. -/
theorem loveD_strictMonoOn {μ₁ μ₂ β₁ β₂ k H : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hk : 0 < k)
    (hH : 0 < H) :
    StrictMonoOn (loveD μ₁ μ₂ β₁ β₂ k H) {a | 0 ≤ a ∧ k * a * H ≤ π / 2} := by
  rintro a ⟨ha0, haπ⟩ a' ⟨ha'0, ha'π⟩ haa
  have hx : k * a * H ≤ k * a' * H := by
    have := mul_le_mul_of_nonneg_left haa.le hk.le; nlinarith
  have hx0 : 0 ≤ k * a * H := by positivity
  have hx'0 : 0 < k * a' * H := by
    have : 0 < a' := lt_of_le_of_lt ha0 haa; positivity
  have hsin : Real.sin (k * a * H) ≤ Real.sin (k * a' * H) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos], haπ⟩ ⟨by linarith [pi_pos], ha'π⟩ hx
  have hsin' : 0 < Real.sin (k * a' * H) :=
    Real.sin_pos_of_pos_of_lt_pi hx'0 (by linarith [pi_pos])
  have hcos : Real.cos (k * a' * H) ≤ Real.cos (k * a * H) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith [pi_pos]) hx
  have hcos' : 0 ≤ Real.cos (k * a' * H) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ha'π⟩
  have hb := loveB_antitone (β₁ := β₁) (β₂ := β₂) ha0 haa.le
  have hb' : 0 ≤ loveB β₁ β₂ a' := Real.sqrt_nonneg _
  have h1 : a * Real.sin (k * a * H) < a' * Real.sin (k * a' * H) := by
    calc a * Real.sin (k * a * H) ≤ a * Real.sin (k * a' * H) :=
          mul_le_mul_of_nonneg_left hsin ha0
      _ < a' * Real.sin (k * a' * H) := mul_lt_mul_of_pos_right haa hsin'
  have h2 : loveB β₁ β₂ a' * Real.cos (k * a' * H) ≤ loveB β₁ β₂ a * Real.cos (k * a * H) :=
    mul_le_mul hb hcos hcos' (Real.sqrt_nonneg _)
  unfold loveD loveSecular
  nlinarith [mul_lt_mul_of_pos_left h1 hμ₁, mul_le_mul_of_nonneg_left h2 hμ₂.le]

/-- **Fundamental Love branch: existence and uniqueness.** For a slow layer over a fast
half-space (`0 < β₁ < β₂`), positive rigidities, and every `k, H > 0`, there is exactly one
layer parameter `a` with `0 < kaH < π/2`, phase speed `c² = β₁²(1+a²) ∈ (β₁², β₂²)` and
`μ₁ a sin(kaH) = μ₂ b(a) cos(kaH)`. -/
theorem love_fundamental_existsUnique {μ₁ μ₂ β₁ β₂ k H : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hk : 0 < k) (hH : 0 < H) :
    ∃! a, 0 < a ∧ k * a * H < π / 2 ∧ β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2 ∧
      loveD μ₁ μ₂ β₁ β₂ k H a = 0 := by
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  have hkH : 0 < k * H := mul_pos hk hH
  set amax := √(β₂ ^ 2 / β₁ ^ 2 - 1) with hamax
  have hr : 1 < β₂ ^ 2 / β₁ ^ 2 := by
    rw [one_lt_div (by positivity)]; nlinarith
  have hamax0 : 0 < amax := Real.sqrt_pos.mpr (by linarith)
  have hamax2 : amax ^ 2 = β₂ ^ 2 / β₁ ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hbmax : loveB β₁ β₂ amax = 0 := by
    unfold loveB; rw [hamax2]; field_simp; simp
  set aπ := π / (2 * (k * H)) with haπ
  have haπ0 : 0 < aπ := by positivity
  have hkaπ : k * aπ * H = π / 2 := by rw [haπ]; field_simp
  set astar := min aπ amax with hastar
  have hstar0 : 0 < astar := lt_min haπ0 hamax0
  have hkstar : k * astar * H ≤ π / 2 := by
    rw [← hkaπ]; have := min_le_left aπ amax; nlinarith
  have hD0 : loveD μ₁ μ₂ β₁ β₂ k H 0 < 0 := by
    unfold loveD loveSecular loveB
    simp only [mul_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_one]
    have : 0 < √(1 - β₁ ^ 2 * (1 + 0 ^ 2) / β₂ ^ 2) := by
      apply Real.sqrt_pos.mpr; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    nlinarith
  have hDstar : 0 < loveD μ₁ μ₂ β₁ β₂ k H astar := by
    have hsin : 0 < Real.sin (k * astar * H) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    rcases le_total aπ amax with h | h
    · have : astar = aπ := min_eq_left h
      unfold loveD loveSecular; rw [this, hkaπ, Real.cos_pi_div_two, Real.sin_pi_div_two]
      nlinarith
    · have : astar = amax := min_eq_right h
      unfold loveD loveSecular; rw [this, hbmax]; rw [this] at hsin
      have := mul_pos (mul_pos hμ₁ hamax0) hsin; linarith
  obtain ⟨a, ⟨ha0, ha1⟩, hDa⟩ := intermediate_value_Ioo hstar0.le
    (continuous_loveD μ₁ μ₂ β₁ β₂ k H).continuousOn ⟨hD0, hDstar⟩
  have hmono := loveD_strictMonoOn (β₁ := β₁) (β₂ := β₂) hμ₁ hμ₂ hk hH
  have hka : k * a * H < k * astar * H := by nlinarith [mul_lt_mul_of_pos_left ha1 hkH]
  refine ⟨a, ⟨ha0, by linarith, ?_, hDa⟩, ?_⟩
  · have hlt : a < amax := lt_of_lt_of_le ha1 (min_le_right _ _)
    have : a ^ 2 < amax ^ 2 := by nlinarith
    rw [hamax2] at this
    have := mul_lt_mul_of_pos_left this (by positivity : 0 < β₁ ^ 2)
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : β₁ ^ 2 ≠ 0)] at this; nlinarith
  · rintro a' ⟨ha'0, ha'π, -, hDa'⟩
    by_contra hne
    exact hne (hmono.injOn ⟨ha'0.le, ha'π.le⟩ ⟨ha0.le, by linarith⟩ (hDa'.trans hDa.symm))


/-! ### Explicit parametrisation of the fundamental Love branch and group velocity -/

/-- `tan(kaH) = g(a) := μ₂ b(a) / (μ₁ a)` on the fundamental branch. -/
def loveG (μ₁ μ₂ β₁ β₂ a : ℝ) : ℝ := μ₂ * loveB β₁ β₂ a / (μ₁ * a)

/-- Wavenumber of the fundamental Love mode with layer parameter `a`:
`k(a) = arctan(g(a)) / (aH)`. -/
def loveK (μ₁ μ₂ β₁ β₂ H a : ℝ) : ℝ := Real.arctan (loveG μ₁ μ₂ β₁ β₂ a) / (a * H)

/-- Phase speed `c(a) = β₁ √(1 + a²)`. -/
def loveCa (β₁ a : ℝ) : ℝ := β₁ * √(1 + a ^ 2)

theorem loveB_pos {β₁ β₂ a : ℝ} (hβ₂ : 0 < β₂) (h : β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2) :
    0 < loveB β₁ β₂ a := by
  unfold loveB; apply Real.sqrt_pos.mpr; rw [sub_pos, div_lt_one (by positivity)]; exact h

theorem loveG_pos {μ₁ μ₂ β₁ β₂ a : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₂ : 0 < β₂)
    (ha : 0 < a) (h : β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2) : 0 < loveG μ₁ μ₂ β₁ β₂ a := by
  unfold loveG; have := loveB_pos hβ₂ h; positivity

/-- Every point of the parameter window lies on the fundamental branch at `k = k(a)`. -/
theorem loveK_spec {μ₁ μ₂ β₁ β₂ H a : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₂ : 0 < β₂)
    (hH : 0 < H) (ha : 0 < a) (h : β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2) :
    0 < loveK μ₁ μ₂ β₁ β₂ H a ∧ loveK μ₁ μ₂ β₁ β₂ H a * a * H < π / 2 ∧
      loveD μ₁ μ₂ β₁ β₂ (loveK μ₁ μ₂ β₁ β₂ H a) H a = 0 := by
  have hg := loveG_pos hμ₁ hμ₂ hβ₂ ha h
  have hθ : loveK μ₁ μ₂ β₁ β₂ H a * a * H = Real.arctan (loveG μ₁ μ₂ β₁ β₂ a) := by
    unfold loveK; field_simp
  refine ⟨div_pos (Real.arctan_pos.mpr hg) (by positivity), by
    rw [hθ]; exact Real.arctan_lt_pi_div_two _, ?_⟩
  unfold loveD loveSecular
  rw [hθ, Real.sin_arctan, Real.cos_arctan]
  have hs : 0 < √(1 + loveG μ₁ μ₂ β₁ β₂ a ^ 2) := by positivity
  unfold loveG; field_simp; ring

/-- `k(a)` is strictly decreasing on the window (so `a(k)` is strictly decreasing in `k`). -/
theorem loveK_strictAntiOn {μ₁ μ₂ β₁ β₂ H : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₂ : 0 < β₂)
    (hH : 0 < H) :
    StrictAntiOn (loveK μ₁ μ₂ β₁ β₂ H) {a | 0 < a ∧ β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2} := by
  rintro a ⟨ha, hab⟩ a' ⟨ha', hab'⟩ haa
  have hb := loveB_antitone (β₁ := β₁) (β₂ := β₂) ha.le haa.le
  have hbpos := loveB_pos hβ₂ hab
  have hg : loveG μ₁ μ₂ β₁ β₂ a' < loveG μ₁ μ₂ β₁ β₂ a := by
    unfold loveG
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : loveB β₁ β₂ a' * a ≤ loveB β₁ β₂ a * a := mul_le_mul_of_nonneg_right hb ha.le
    have : loveB β₁ β₂ a * a < loveB β₁ β₂ a * a' := mul_lt_mul_of_pos_left haa hbpos
    nlinarith [mul_pos hμ₁ hμ₂]
  have ht := Real.arctan_strictMono hg
  have ht0 : 0 < Real.arctan (loveG μ₁ μ₂ β₁ β₂ a') :=
    Real.arctan_pos.mpr (loveG_pos hμ₁ hμ₂ hβ₂ ha' hab')
  unfold loveK
  calc Real.arctan (loveG μ₁ μ₂ β₁ β₂ a') / (a' * H)
      < Real.arctan (loveG μ₁ μ₂ β₁ β₂ a) / (a' * H) := div_lt_div_of_pos_right ht (by positivity)
    _ < Real.arctan (loveG μ₁ μ₂ β₁ β₂ a) / (a * H) := by
      apply div_lt_div_of_pos_left (ht0.trans ht) (by positivity)
      exact mul_lt_mul_of_pos_right haa hH

theorem hasDerivAt_loveB {β₁ β₂ a : ℝ} (hβ₂ : 0 < β₂) (h : β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2) :
    HasDerivAt (loveB β₁ β₂) (-(β₁ ^ 2 * a) / (β₂ ^ 2 * loveB β₁ β₂ a)) a := by
  have hin : HasDerivAt (fun x => 1 - β₁ ^ 2 * (1 + x ^ 2) / β₂ ^ 2)
      (-(β₁ ^ 2 * (2 * a) / β₂ ^ 2)) a := by
    have := (((hasDerivAt_pow 2 a).const_add 1).const_mul (β₁ ^ 2)).div_const (β₂ ^ 2)
    convert (hasDerivAt_const a (1 : ℝ)).sub this using 1; push_cast; ring
  have hne : 1 - β₁ ^ 2 * (1 + a ^ 2) / β₂ ^ 2 ≠ 0 := by
    have := (div_lt_one (by positivity : (0 : ℝ) < β₂ ^ 2)).mpr h; linarith
  have hb := loveB_pos hβ₂ h
  have := hin.sqrt hne
  unfold loveB at hb ⊢; convert this using 1; field_simp

theorem hasDerivAt_loveCa (β₁ a : ℝ) :
    HasDerivAt (loveCa β₁) (β₁ * a / √(1 + a ^ 2)) a := by
  have hin : HasDerivAt (fun x => 1 + x ^ 2) (2 * a) a := by
    simpa using (hasDerivAt_pow 2 a).const_add 1
  have hpos : 0 < 1 + a ^ 2 := by positivity
  have := (hin.sqrt hpos.ne').const_mul β₁
  unfold loveCa; convert this using 1; field_simp

/-- **Group velocity is below phase velocity on the fundamental Love branch.** Along the explicit
parametrisation `a ↦ (k(a), c(a))`, `k' < 0 < c'`, `ω(a) = k(a)c(a)` has derivative
`k'c + kc'`, and the group velocity `U = (dω/da)/(dk/da) = c + k c'/k'` satisfies `U < c`. -/
theorem love_group_lt_phase {μ₁ μ₂ β₁ β₂ H a : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hH : 0 < H) (ha : 0 < a)
    (h : β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2) :
    ∃ k' c' : ℝ, HasDerivAt (loveK μ₁ μ₂ β₁ β₂ H) k' a ∧ HasDerivAt (loveCa β₁) c' a ∧
      k' < 0 ∧ 0 < c' ∧
      HasDerivAt (fun x => loveK μ₁ μ₂ β₁ β₂ H x * loveCa β₁ x)
        (k' * loveCa β₁ a + loveK μ₁ μ₂ β₁ β₂ H a * c') a ∧
      (k' * loveCa β₁ a + loveK μ₁ μ₂ β₁ β₂ H a * c') / k' < loveCa β₁ a := by
  set b := loveB β₁ β₂ a
  have hb : 0 < b := loveB_pos hβ₂ h
  set b' := -(β₁ ^ 2 * a) / (β₂ ^ 2 * b)
  have hb' : b' < 0 := by
    have : 0 < β₁ ^ 2 * a / (β₂ ^ 2 * b) := by positivity
    simp only [b', neg_div]; linarith
  have hB := hasDerivAt_loveB hβ₂ h
  have hG : HasDerivAt (loveG μ₁ μ₂ β₁ β₂)
      ((μ₂ * b' * (μ₁ * a) - μ₂ * b * (μ₁ * 1)) / (μ₁ * a) ^ 2) a := by
    have := (hB.const_mul μ₂).div ((hasDerivAt_id a).const_mul μ₁)
      (by simpa using (mul_pos hμ₁ ha).ne')
    exact this
  set g' := (μ₂ * b' * (μ₁ * a) - μ₂ * b * (μ₁ * 1)) / (μ₁ * a) ^ 2
  have hg' : g' < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    have : μ₂ * b' * (μ₁ * a) < 0 := by
      have := mul_pos hμ₂ (mul_pos hμ₁ ha); nlinarith
    have : 0 < μ₂ * b * (μ₁ * 1) := by positivity
    linarith
  have hgpos := loveG_pos hμ₁ hμ₂ hβ₂ ha h
  have hA := hG.arctan
  have hK := hA.div ((hasDerivAt_id a).mul_const H) (by simpa using (mul_pos ha hH).ne')
  set k' := (1 / (1 + loveG μ₁ μ₂ β₁ β₂ a ^ 2) * g' * (id a * H)
      - Real.arctan (loveG μ₁ μ₂ β₁ β₂ a) * (1 * H)) / (id a * H) ^ 2
  have hk' : k' < 0 := by
    apply div_neg_of_neg_of_pos _ (by simp only [id_eq]; positivity)
    have h1 : 1 / (1 + loveG μ₁ μ₂ β₁ β₂ a ^ 2) * g' * (id a * H) < 0 := by
      have : 0 < 1 / (1 + loveG μ₁ μ₂ β₁ β₂ a ^ 2) * (id a * H) := by simp only [id_eq]; positivity
      nlinarith
    have h2 : 0 < Real.arctan (loveG μ₁ μ₂ β₁ β₂ a) * (1 * H) :=
      mul_pos (Real.arctan_pos.mpr hgpos) (by linarith)
    linarith
  have hK' : HasDerivAt (loveK μ₁ μ₂ β₁ β₂ H) k' a := by
    have e : loveK μ₁ μ₂ β₁ β₂ H = (fun x => Real.arctan (loveG μ₁ μ₂ β₁ β₂ x)) /
        (fun x => id x * H) := by funext x; simp [loveK]
    rw [e]; exact hK
  have hC := hasDerivAt_loveCa β₁ a
  have hc' : 0 < β₁ * a / √(1 + a ^ 2) := by positivity
  refine ⟨k', _, hK', hC, hk', hc', hK'.mul hC, ?_⟩
  have hk0 := (loveK_spec hμ₁ hμ₂ hβ₂ hH ha h).1
  rw [div_lt_iff_of_neg hk']
  have : loveK μ₁ μ₂ β₁ β₂ H a * (β₁ * a / √(1 + a ^ 2)) > 0 := by positivity
  linarith


/-- Fundamental-branch condition at wavenumber `k`. -/
def loveBranch (μ₁ μ₂ β₁ β₂ k H a : ℝ) : Prop :=
  0 < a ∧ k * a * H < π / 2 ∧ β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2 ∧ loveD μ₁ μ₂ β₁ β₂ k H a = 0

open Classical in
/-- Layer parameter `a(k)` of the fundamental Love mode (junk `0` if there is none). -/
def loveRoot (μ₁ μ₂ β₁ β₂ H k : ℝ) : ℝ :=
  if h : ∃ a, loveBranch μ₁ μ₂ β₁ β₂ k H a then h.choose else 0

/-- Phase speed `c(k) = β₁ √(1 + a(k)²)` of the fundamental Love mode. -/
def loveC (μ₁ μ₂ β₁ β₂ H k : ℝ) : ℝ := loveCa β₁ (loveRoot μ₁ μ₂ β₁ β₂ H k)

section LoveBranch
variable {μ₁ μ₂ β₁ β₂ H : ℝ}

theorem loveRoot_spec (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hH : 0 < H) {k : ℝ} (hk : 0 < k) :
    loveBranch μ₁ μ₂ β₁ β₂ k H (loveRoot μ₁ μ₂ β₁ β₂ H k) := by
  have hex : ∃ a, loveBranch μ₁ μ₂ β₁ β₂ k H a :=
    (love_fundamental_existsUnique hμ₁ hμ₂ hβ₁ hβ hk hH).exists
  unfold loveRoot
  split_ifs
  exact hex.choose_spec

theorem eq_loveRoot (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hH : 0 < H) {k a : ℝ} (hk : 0 < k) (ha : loveBranch μ₁ μ₂ β₁ β₂ k H a) :
    a = loveRoot μ₁ μ₂ β₁ β₂ H k :=
  (love_fundamental_existsUnique hμ₁ hμ₂ hβ₁ hβ hk hH).unique ha
    (loveRoot_spec hμ₁ hμ₂ hβ₁ hβ hH hk)

theorem loveRoot_loveK (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hH : 0 < H) {a : ℝ} (ha : 0 < a) (h : β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2) :
    loveRoot μ₁ μ₂ β₁ β₂ H (loveK μ₁ μ₂ β₁ β₂ H a) = a := by
  obtain ⟨hk, hπ, hD⟩ := loveK_spec hμ₁ hμ₂ (hβ₁.trans hβ) hH ha h
  exact (eq_loveRoot hμ₁ hμ₂ hβ₁ hβ hH hk ⟨ha, hπ, h, hD⟩).symm

/-- Conversely the explicit formula recovers `k` from `a(k)`. -/
theorem loveK_loveRoot (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hH : 0 < H) {k : ℝ} (hk : 0 < k) :
    loveK μ₁ μ₂ β₁ β₂ H (loveRoot μ₁ μ₂ β₁ β₂ H k) = k := by
  obtain ⟨ha, hπ, -, hD⟩ := loveRoot_spec hμ₁ hμ₂ hβ₁ hβ hH hk
  set a := loveRoot μ₁ μ₂ β₁ β₂ H k
  have hx0 : 0 < k * a * H := by positivity
  have hcos : 0 < Real.cos (k * a * H) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hπ⟩
  have htan : Real.tan (k * a * H) = loveG μ₁ μ₂ β₁ β₂ a := by
    unfold loveD loveSecular at hD
    rw [Real.tan_eq_sin_div_cos, loveG, div_eq_div_iff hcos.ne' (by positivity)]
    linarith
  have := Real.arctan_eq_of_tan_eq htan ⟨by linarith [pi_pos], hπ⟩
  unfold loveK; rw [this]; field_simp

/-- **Normal dispersion.** The fundamental Love phase speed `c(k)` is strictly decreasing in
`k > 0`, and lies strictly between the two shear speeds. -/
theorem loveC_strictAntiOn (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hH : 0 < H) : StrictAntiOn (loveC μ₁ μ₂ β₁ β₂ H) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  obtain ⟨ha₁, -, hw₁, -⟩ := loveRoot_spec hμ₁ hμ₂ hβ₁ hβ hH (k := k₁) hk₁
  obtain ⟨ha₂, -, hw₂, -⟩ := loveRoot_spec hμ₁ hμ₂ hβ₁ hβ hH (k := k₂) hk₂
  have hroot : loveRoot μ₁ μ₂ β₁ β₂ H k₂ < loveRoot μ₁ μ₂ β₁ β₂ H k₁ := by
    by_contra hle; replace hle := not_lt.mp hle
    have e₁ := loveK_loveRoot hμ₁ hμ₂ hβ₁ hβ hH (k := k₁) hk₁
    have e₂ := loveK_loveRoot hμ₁ hμ₂ hβ₁ hβ hH (k := k₂) hk₂
    rcases hle.lt_or_eq with h | h
    · have := loveK_strictAntiOn hμ₁ hμ₂ (hβ₁.trans hβ) hH ⟨ha₁, hw₁⟩ ⟨ha₂, hw₂⟩ h
      rw [e₁, e₂] at this; linarith
    · rw [h] at e₁; rw [e₁] at e₂; linarith
  unfold loveC loveCa
  apply mul_lt_mul_of_pos_left _ hβ₁
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

theorem loveC_bounds (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hH : 0 < H) {k : ℝ} (hk : 0 < k) :
    β₁ < loveC μ₁ μ₂ β₁ β₂ H k ∧ loveC μ₁ μ₂ β₁ β₂ H k < β₂ := by
  obtain ⟨ha, -, hw, -⟩ := loveRoot_spec hμ₁ hμ₂ hβ₁ hβ hH hk
  set a := loveRoot μ₁ μ₂ β₁ β₂ H k
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  unfold loveC loveCa
  constructor
  · have : 1 < √(1 + a ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    nlinarith
  · have hsq : (β₁ * √(1 + a ^ 2)) ^ 2 < β₂ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hw
    nlinarith [sq_nonneg (β₁ * √(1 + a ^ 2) - β₂), Real.sqrt_nonneg (1 + a ^ 2)]

/-- **Group velocity `U = dω/dk < c`** for the fundamental Love mode at every `k > 0`: the
dispersion relation `ω(k) = k c(k)` is differentiable and its derivative is below `c(k)`. -/
theorem love_groupVelocity_lt_phaseVelocity (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ₁ : 0 < β₁)
    (hβ : β₁ < β₂) (hH : 0 < H) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ U, HasDerivAt (fun k => k * loveC μ₁ μ₂ β₁ β₂ H k) U k₀ ∧
      U < loveC μ₁ μ₂ β₁ β₂ H k₀ := by
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  obtain ⟨ha₀, -, hw₀, -⟩ := loveRoot_spec hμ₁ hμ₂ hβ₁ hβ hH hk₀
  set a₀ := loveRoot μ₁ μ₂ β₁ β₂ H k₀ with ha₀def
  obtain ⟨k', c', hK, hC, hk', -, -, hU⟩ := love_group_lt_phase hμ₁ hμ₂ hβ₁ hβ₂ hH ha₀ hw₀
  have hk0eq : loveK μ₁ μ₂ β₁ β₂ H a₀ = k₀ := loveK_loveRoot hμ₁ hμ₂ hβ₁ hβ hH hk₀
  -- continuity of `a(k)` at `k₀` (monotone with open image)
  set W := {a : ℝ | 0 < a ∧ β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2}
  have hWopen : IsOpen W :=
    (isOpen_lt continuous_const continuous_id : IsOpen {a : ℝ | 0 < a}).inter
      (isOpen_lt (by fun_prop : Continuous fun a : ℝ => β₁ ^ 2 * (1 + a ^ 2)) continuous_const :
        IsOpen {a : ℝ | β₁ ^ 2 * (1 + a ^ 2) < β₂ ^ 2})
  have hmono : MonotoneOn (fun k => -loveRoot μ₁ μ₂ β₁ β₂ H k) (Set.Ioi 0) := by
    intro k₁ hk₁ k₂ hk₂ hle
    obtain ⟨ha₁, -, hw₁, -⟩ := loveRoot_spec hμ₁ hμ₂ hβ₁ hβ hH (k := k₁) hk₁
    obtain ⟨ha₂, -, hw₂, -⟩ := loveRoot_spec hμ₁ hμ₂ hβ₁ hβ hH (k := k₂) hk₂
    simp only [neg_le_neg_iff]
    by_contra hlt; replace hlt := not_le.mp hlt
    have := loveK_strictAntiOn hμ₁ hμ₂ hβ₂ hH ⟨ha₁, hw₁⟩ ⟨ha₂, hw₂⟩ hlt
    rw [loveK_loveRoot hμ₁ hμ₂ hβ₁ hβ hH hk₁, loveK_loveRoot hμ₁ hμ₂ hβ₁ hβ hH hk₂] at this
    linarith
  have himg : (fun k => -loveRoot μ₁ μ₂ β₁ β₂ H k) '' Set.Ioi 0 ∈ nhds (-a₀) := by
    apply Filter.mem_of_superset ((hWopen.preimage continuous_neg).mem_nhds
      (show -(-a₀) ∈ W by rw [neg_neg]; exact ⟨ha₀, hw₀⟩))
    intro x hx
    have hx' : -x ∈ W := hx
    refine ⟨loveK μ₁ μ₂ β₁ β₂ H (-x),
      (loveK_spec hμ₁ hμ₂ hβ₂ hH hx'.1 hx'.2).1, ?_⟩
    simp only [loveRoot_loveK hμ₁ hμ₂ hβ₁ hβ hH hx'.1 hx'.2, neg_neg]
  have hcont : ContinuousAt (loveRoot μ₁ μ₂ β₁ β₂ H) k₀ := by
    have := (continuousAt_of_monotoneOn_of_image_mem_nhds hmono (Ioi_mem_nhds hk₀) himg).neg
    simpa using this
  have hR : HasDerivAt (loveRoot μ₁ μ₂ β₁ β₂ H) k'⁻¹ k₀ := by
    apply HasDerivAt.of_local_left_inverse hcont (by rw [← ha₀def]; exact hK) hk'.ne
    filter_upwards [Ioi_mem_nhds hk₀] with y hy using loveK_loveRoot hμ₁ hμ₂ hβ₁ hβ hH hy
  have hCk : HasDerivAt (loveC μ₁ μ₂ β₁ β₂ H) (c' * k'⁻¹) k₀ := by
    have := HasDerivAt.comp k₀ (by rw [← ha₀def]; exact hC) hR
    exact this
  refine ⟨1 * loveC μ₁ μ₂ β₁ β₂ H k₀ + k₀ * (c' * k'⁻¹), (hasDerivAt_id k₀).mul hCk, ?_⟩
  have e : 1 * loveC μ₁ μ₂ β₁ β₂ H k₀ + k₀ * (c' * k'⁻¹)
      = (k' * loveCa β₁ a₀ + loveK μ₁ μ₂ β₁ β₂ H a₀ * c') / k' := by
    rw [hk0eq, loveC, ← ha₀def, add_div, mul_div_cancel_left₀ _ hk'.ne]; ring
  rw [e]; exact hU

end LoveBranch


open Matrix

/-! ### Linearised depth inversion (labelled kernel model)

Fundamental-mode sensitivity `∂c/∂β(z) ∝ 2k e^{-2kz}`; on layers `[jh, (j+1)h)` the data are
`δc_i = Σ_j K_ij δβ_j`. This is a *model* (no derivation from the eigenproblem is claimed). -/

/-- Layer-averaged exponential depth kernel. -/
def depthKernel {m n : ℕ} (k : Fin m → ℝ) (h : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => Real.exp (-2 * k i * h * j) - Real.exp (-2 * k i * h * (j + 1))

/-- The kernel entry is the layer integral of the sensitivity `2k e^{-2kz}`. -/
theorem depthKernel_eq_integral {m n : ℕ} (k : Fin m → ℝ) (h : ℝ) (i : Fin m) (j : Fin n) :
    depthKernel (n := n) k h i j
      = ∫ z in (h * j)..(h * (j + 1)), 2 * k i * Real.exp (-2 * k i * z) := by
  have hd : ∀ z, HasDerivAt (fun z => -Real.exp (-2 * k i * z))
      (2 * k i * Real.exp (-2 * k i * z)) z := by
    intro z
    have h1 : HasDerivAt (fun x => Real.exp (-2 * k i * x))
        (Real.exp (-2 * k i * z) * (-2 * k i)) z := by
      simpa using ((hasDerivAt_id z).const_mul (-2 * k i)).exp
    convert h1.neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold depthKernel; ring_nf

theorem depthKernel_eq_pow {m n : ℕ} (k : Fin m → ℝ) (h : ℝ) (i : Fin m) (j : Fin n) :
    depthKernel (n := n) k h i j
      = (1 - Real.exp (-2 * k i * h)) * Real.exp (-2 * k i * h) ^ (j : ℕ) := by
  unfold depthKernel
  rw [← Real.exp_nat_mul,
    show -2 * k i * h * ((j : ℝ) + 1) = (j : ℕ) * (-2 * k i * h) + -2 * k i * h by
    ring, Real.exp_add]
  rw [show -2 * k i * h * (j : ℝ) = ((j : ℕ) : ℝ) * (-2 * k i * h) by ring]; ring

/-- Exponential loss of depth resolution: `|K_ij| ≤ e^{-2 k_i h j}`. -/
theorem abs_depthKernel_le {m n : ℕ} (k : Fin m → ℝ) (h : ℝ) (hk : ∀ i, 0 ≤ k i) (hh : 0 ≤ h)
    (i : Fin m) (j : Fin n) :
    |depthKernel (n := n) k h i j| ≤ Real.exp (-2 * k i * h * j) := by
  unfold depthKernel
  have h1 : Real.exp (-2 * k i * h * (j + 1)) ≤ Real.exp (-2 * k i * h * j) := by
    apply Real.exp_le_exp.mpr; have := hk i; nlinarith [mul_nonneg (hk i) hh]
  rw [abs_of_nonneg (by linarith)]; linarith [Real.exp_pos (-2 * k i * h * (j + 1))]

theorem depthKernel_eq_diagonal_mul_vandermonde {n : ℕ} (k : Fin n → ℝ) (h : ℝ) :
    depthKernel (n := n) k h
      = Matrix.diagonal (fun i => 1 - Real.exp (-2 * k i * h)) *
          Matrix.vandermonde (fun i => Real.exp (-2 * k i * h)) := by
  ext i j; rw [depthKernel_eq_pow, Matrix.diagonal_mul, Matrix.vandermonde_apply]

/-- **Identifiability.** With `n` distinct positive wavenumbers and `h > 0`, the `n`-layer
linearised kernel is invertible. -/
theorem depthKernel_det_ne_zero {n : ℕ} {k : Fin n → ℝ} {h : ℝ} (hk : ∀ i, 0 < k i)
    (hinj : Function.Injective k) (hh : 0 < h) : (depthKernel (n := n) k h).det ≠ 0 := by
  rw [depthKernel_eq_diagonal_mul_vandermonde, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ?_
  · have : Real.exp (-2 * k i * h) < 1 := by
      have hneg : -2 * k i * h < 0 := by have := hk i; nlinarith
      have := Real.exp_lt_exp.mpr hneg; rwa [Real.exp_zero] at this
    linarith
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    have := Real.exp_injective hij
    have hhne : h ≠ 0 := hh.ne'
    apply hinj
    have : k i * h = k j * h := by linarith
    exact mul_right_cancel₀ hhne this

theorem depthKernel_injective {n : ℕ} {k : Fin n → ℝ} {h : ℝ} (hk : ∀ i, 0 < k i)
    (hinj : Function.Injective k) (hh : 0 < h) {v w : Fin n → ℝ}
    (hvw : depthKernel (n := n) k h *ᵥ v = depthKernel (n := n) k h *ᵥ w) : v = w := by
  have hu : IsUnit (depthKernel (n := n) k h).det :=
    isUnit_iff_ne_zero.mpr (depthKernel_det_ne_zero hk hinj hh)
  have := congrArg (fun x => (depthKernel (n := n) k h)⁻¹ *ᵥ x) hvw
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this

/-- **Exact recovery and noise propagation.** `δβ = K⁻¹ δc`, and noisy data `δc + e` give
error exactly `K⁻¹ e`. -/
theorem depthKernel_recovery {n : ℕ} {k : Fin n → ℝ} {h : ℝ} (hk : ∀ i, 0 < k i)
    (hinj : Function.Injective k) (hh : 0 < h) (δβ e : Fin n → ℝ) :
    (depthKernel (n := n) k h)⁻¹ *ᵥ (depthKernel (n := n) k h *ᵥ δβ + e)
      = δβ + (depthKernel (n := n) k h)⁻¹ *ᵥ e := by
  have hu : IsUnit (depthKernel (n := n) k h).det :=
    isUnit_iff_ne_zero.mpr (depthKernel_det_ne_zero hk hinj hh)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- **Non-identifiability with too few wavenumbers.** With `m < n` wavenumbers there is a
nonzero layer perturbation invisible to all data. -/
theorem depthKernel_invisible {m n : ℕ} (hmn : m < n) (k : Fin m → ℝ) (h : ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ depthKernel (n := n) k h *ᵥ v = 0 := by
  have hker := LinearMap.ker_ne_bot_of_finrank_lt
    (f := (depthKernel (n := n) k h).mulVecLin) (by simpa using hmn)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨v, hv0, hv⟩

end MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D
