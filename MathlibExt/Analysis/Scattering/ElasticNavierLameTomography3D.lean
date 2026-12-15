/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import MathlibExt.Analysis.Scattering.InverseBornSeries
public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Elastic Navier–Lamé Tomography in `ℝ³` (Track E, rung E3)

Time-harmonic isotropic elasticity `L u = μ Δu + (λ + μ) ∇(∇·u) + ρ ϖ² u` on `ℝ³`, its exact
P/S splitting, and closed-form first-Born decoupling of density and Lamé perturbations
`(δρ, δλ, δμ)` from far-field data.

## Main results

1. **Plane waves and the symbol** (`navierLame_planeWaveField`, `navierSymbol_split`):
   `L (e^{i⟨ξ,·⟩} a) = e^{i⟨ξ,·⟩} N(ξ) a` with `N(ξ) a = (ρϖ² − μ|ξ|²) a − (λ+μ)(ξ·a) ξ`, and
   `N(ξ) = (ρϖ² − (λ+2μ)|ξ|²) P_ξ + (ρϖ² − μ|ξ|²)(I − P_ξ)` exactly.
2. **Plane-wave P/S dichotomy** (`navierLame_planeWave_PS`, `kP_lt_kS`): for `μ > 0`,
   `λ + μ > 0`, `ρ, ϖ > 0`, a nonzero plane wave `e^{ik⟨θ,x⟩} a` (`|θ| = 1`, `k > 0`) solves
   `L u = 0` iff `k = k_P = ϖ√(ρ/(λ+2μ))` and `a ∥ θ`, or `k = k_S = ϖ√(ρ/μ)` and `a ⊥ θ`;
   and `k_P < k_S`.
3. **Exact P/S (Helmholtz) decoupling of smooth solutions** (`navierLame_PS_decoupling`,
   `navierLame_PS_decoupling_kP_kS`, `navierLame_of_PS`): every smooth solution of `L u = 0`
   is `u = u_P + u_S` with explicit `u_P = −((λ+2μ)/(ρϖ²)) ∇(∇·u)` (curl-free,
   `Δu_P + k_P² u_P = 0`) and `u_S = (μ/(ρϖ²)) ∇×∇×u` (divergence-free, `Δu_S + k_S² u_S = 0`);
   conversely any such superposition solves `L u = 0`. Built on `divS_LS`
   (`∇·Lu = (λ+2μ)Δ∇·u + ρϖ²∇·u`), `curlS_LS` and equality of mixed partials (`D_comm`).
4. **Elastic first-Born amplitude in Fourier form** (`bornForm_planeWaves`,
   `elasticBornAmplitude_eq`, `_PP`, `_SS`, `_PS`, `_SP`): for momentum transfer
   `q = k_β ω − k_α θ`,
   `A_{αβ} = C_β [ϖ²⟨d,e⟩ δρ̂ − k_αk_β⟨θ,d⟩⟨ω,e⟩ δλ̂ − k_αk_β(⟨θ,ω⟩⟨d,e⟩ + ⟨θ,e⟩⟨d,ω⟩) δμ̂](q)`;
   in particular `S→S`, `P→S` and `S→P` data carry no `δλ` term.
5. **Closed-form decoupling and identifiability** (`elasticBorn_closedForm_decoupling`,
   `elasticInversion_eq`, `elasticBorn_fourier_eq_of_data_eq`): for every `0 < |ξ| ≤ 2k_P`, two
   `S→S` amplitudes at one angle pair (`k_S(ω − θ) = ξ`, polarizations `θ × ω` and
   `(ω − cθ, cω − θ)`, determinant `(1 − c²)² ≠ 0`) and one `P→P` amplitude
   (`k_P(ω' − θ') = ξ`) return `(δρ̂(ξ), δλ̂(ξ), δμ̂(ξ))` by an explicit formula.
6. **Kupradze's elastic Green tensor solves Navier–Lamé off the source** (`elasticGreen`,
   `navierLame_elasticGreen`): `G_{ij} = (1/μ) Φ_{k_S} δ_{ij} + (1/(ρϖ²)) ∂ᵢ∂ⱼ(Φ_{k_S} − Φ_{k_P})`,
   `Φ_k(x) = e^{ik|x|}/(4π|x|)` (`helmholtzGreen3D`), satisfies `L Gⱼ = 0` at every `x ≠ 0`.
   The algebra (`aL_aGreenHat`) is proved once for any three commuting derivations and
   instantiated on fields smooth off the origin (`SmO`, `DO`, `DO_comm`), using main's
   `helmholtz_green3D_away_zero` for `(Δ + k²)Φ_k = 0`.
7. **Far field and P/S polarization** (`pd_pd_helmholtzGreen3D_eq`, `norm_greenRem_le`,
   `elasticGreen_farField`, `elasticGreen_farField_polarization`): for `|z| ≥ 1`, `ẑ = z/|z|`,
   `G_{ij}(z) = C_P ẑᵢẑⱼ e^{ik_P r}/r + C_S (δᵢⱼ − ẑᵢẑⱼ) e^{ik_S r}/r + E_{ij}(z)` with
   `C_P = 1/(4π(λ+2μ))`, `C_S = 1/(4πμ)` (`farFieldConst`) and the explicit bound
   `|E_{ij}(z)| ≤ (k_P + k_S + 2)/(πρϖ²|z|²)`; the P amplitude `ẑẑᵀp` is parallel to `ẑ` and the
   S amplitude `(I − ẑẑᵀ)p` is orthogonal to `ẑ`.

## Scope (honest statement of what is NOT proved here)

* The Green tensor is proved to solve `L G = 0` classically on `ℝ³ \ {0}`; the distributional
  identity `L G = −δ I` on all of `ℝ³` is not formalized here.
* `elasticBornAmplitude` is the classical weak-form Born far-field formula (`C_P`, `C_S` times the
  integrated-by-parts Born pairing). Its prefactors and projectors are exactly the far-field data of
  `elasticGreen` proved in Section 7, but the derivation of the Born amplitude from the elastic
  Lippmann–Schwinger equation (far field of the volume potential `∫ G(x−y) f(y) dy`, uniform in
  `y`) is not part of this file.
* Only first-Born (linearized) data are inverted; no multiple-scattering remainder bound.
* The Fourier triple is recovered on the punctured ball `0 < |ξ| ≤ 2k_P`; no extension beyond.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D

open _root_.Complex
open scoped RealInnerProductSpace

/-- Physical space `ℝ³`. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: partial derivatives, plane waves, the Navier–Lamé operator -/

/-- Partial derivative `∂ⱼ f` of a complex scalar field on `ℝ³`, as the Fréchet derivative in the
`j`-th coordinate direction. -/
def pd (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))

/-- Scalar plane wave `x ↦ exp (i ⟨ξ, x⟩) c` with real wave vector `ξ` and complex amplitude `c`. -/
def pw (ξ : R3) (c : ℂ) (x : R3) : ℂ := Complex.exp (I * (⟪ξ, x⟫ : ℂ)) * c

theorem hasFDerivAt_pw (ξ : R3) (c : ℂ) (x : R3) :
    HasFDerivAt (pw ξ c)
      (c • Complex.exp (I * (⟪ξ, x⟫ : ℂ)) •
        (I • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) x := by
  have h1 : HasFDerivAt (fun y : R3 => ((⟪ξ, y⟫ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ ξ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ ξ).hasFDerivAt
  exact (h1.const_mul I).cexp.mul_const c

/-- `∂ⱼ (e^{i⟨ξ,x⟩} c) = e^{i⟨ξ,x⟩} (i ξⱼ c)`. -/
theorem pd_pw (j : Fin 3) (ξ : R3) (c : ℂ) : pd j (pw ξ c) = pw ξ (I * (ξ j : ℂ) * c) := by
  funext x
  rw [pd, (hasFDerivAt_pw ξ c x).fderiv]
  simp [pw, EuclideanSpace.inner_single_right]
  ring

theorem pw_ne_zero (ξ : R3) {c : ℂ} (hc : c ≠ 0) (x : R3) : pw ξ c x ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) hc

theorem pw_zero (ξ : R3) : pw ξ 0 = 0 := by
  funext x; simp [pw]

theorem pw_add (ξ : R3) (c c' : ℂ) : pw ξ (c + c') = pw ξ c + pw ξ c' := by
  funext x; simp [pw, mul_add]

theorem pw_mul_pw (ξ η : R3) (c c' : ℂ) (x : R3) :
    pw ξ c x * pw η c' x = pw (ξ + η) (c * c') x := by
  simp only [pw, inner_add_left, ofReal_add, mul_add, Complex.exp_add]
  ring

/-- A (complex) vector field on `ℝ³`, stored by components. -/
abbrev VField := Fin 3 → R3 → ℂ

/-- Laplacian `Δ f = Σⱼ ∂ⱼ∂ⱼ f`. -/
def lap (f : R3 → ℂ) (x : R3) : ℂ := ∑ j, pd j (pd j f) x

/-- Divergence `∇ · u = Σᵢ ∂ᵢ uᵢ`. -/
def div (u : VField) (x : R3) : ℂ := ∑ i, pd i (u i) x

/-- Curl `∇ × u`, componentwise. -/
def curl (u : VField) : VField :=
  ![fun x => pd 1 (u 2) x - pd 2 (u 1) x,
    fun x => pd 2 (u 0) x - pd 0 (u 2) x,
    fun x => pd 0 (u 1) x - pd 1 (u 0) x]

/-- **Time-harmonic Navier–Lamé operator** with Lamé parameters `λ, μ`, density `ρ` and angular
frequency `ϖ`: `L u = μ Δu + (λ + μ) ∇(∇ · u) + ρ ϖ² u`. -/
def navierLame (lam mu rho freq : ℝ) (u : VField) : VField := fun i x =>
  (mu : ℂ) * lap (u i) x + ((lam + mu : ℝ) : ℂ) * pd i (div u) x +
    ((rho * freq ^ 2 : ℝ) : ℂ) * u i x

/-- Vector plane wave `x ↦ e^{i⟨ξ,x⟩} a` with complex polarization `a`. -/
def planeWaveField (ξ : R3) (a : Fin 3 → ℂ) : VField := fun i => pw ξ (a i)

/-- Bilinear (non-conjugated) pairing of a real direction with a complex polarization. -/
def dotC (ξ : R3) (a : Fin 3 → ℂ) : ℂ := ∑ i, (ξ i : ℂ) * a i

theorem norm_sq_eq_sum (ξ : R3) : ‖ξ‖ ^ 2 = ∑ i, ξ i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp

/-- **Navier symbol**: `N(ξ) a = (ρϖ² − μ|ξ|²) a − (λ + μ) (ξ · a) ξ`. -/
def navierSymbol (lam mu rho freq : ℝ) (ξ : R3) (a : Fin 3 → ℂ) : Fin 3 → ℂ := fun i =>
  ((rho * freq ^ 2 - mu * ‖ξ‖ ^ 2 : ℝ) : ℂ) * a i - ((lam + mu : ℝ) : ℂ) * dotC ξ a * (ξ i : ℂ)

theorem lap_pw (ξ : R3) (c : ℂ) : lap (pw ξ c) = pw ξ (-((‖ξ‖ ^ 2 : ℝ) : ℂ) * c) := by
  funext x
  simp only [lap, pd_pw, pw, norm_sq_eq_sum, Fin.sum_univ_three]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem div_planeWaveField (ξ : R3) (a : Fin 3 → ℂ) :
    div (planeWaveField ξ a) = pw ξ (I * dotC ξ a) := by
  funext x
  simp only [div, planeWaveField, pd_pw, pw, dotC, Fin.sum_univ_three]
  ring

/-- **The Navier–Lamé operator acts on plane waves by its symbol**:
`L (e^{i⟨ξ,·⟩} a) = e^{i⟨ξ,·⟩} N(ξ) a`. -/
theorem navierLame_planeWaveField (lam mu rho freq : ℝ) (ξ : R3) (a : Fin 3 → ℂ) :
    navierLame lam mu rho freq (planeWaveField ξ a) =
      planeWaveField ξ (navierSymbol lam mu rho freq ξ a) := by
  funext i x
  simp only [navierLame, planeWaveField, lap_pw, div_planeWaveField, pd_pw, navierSymbol, pw]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-! ### Section 2: exact P/S splitting of the symbol and plane-wave dispersion -/

/-- **Exact P/S splitting of the Navier symbol** (`ξ ≠ 0`): with the longitudinal projection
`P_ξ a = ((ξ · a)/|ξ|²) ξ`,
`N(ξ) a = (ρϖ² − (λ+2μ)|ξ|²) P_ξ a + (ρϖ² − μ|ξ|²) (a − P_ξ a)`. -/
theorem navierSymbol_split (lam mu rho freq : ℝ) {ξ : R3} (hξ : ξ ≠ 0) (a : Fin 3 → ℂ) (i : Fin 3) :
    navierSymbol lam mu rho freq ξ a i =
      ((rho * freq ^ 2 - (lam + 2 * mu) * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (dotC ξ a / ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (ξ i : ℂ)) +
        ((rho * freq ^ 2 - mu * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (a i - dotC ξ a / ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (ξ i : ℂ)) := by
  have h : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  simp only [navierSymbol]
  field_simp
  push_cast
  ring

theorem dotC_smul (k : ℝ) (θ : R3) (a : Fin 3 → ℂ) : dotC (k • θ) a = (k : ℂ) * dotC θ a := by
  simp only [dotC, PiLp.smul_apply, smul_eq_mul, ofReal_mul, Finset.mul_sum]
  ring_nf

theorem sum_sq_of_unit {θ : R3} (hθ : ‖θ‖ = 1) : ∑ i, θ i ^ 2 = 1 := by
  rw [← norm_sq_eq_sum, hθ, one_pow]

/-- Symbol of a plane wave travelling in the unit direction `θ` with wavenumber `k`. -/
theorem navierSymbol_smul_unit (lam mu rho freq : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (k : ℝ)
    (a : Fin 3 → ℂ) (i : Fin 3) :
    navierSymbol lam mu rho freq (k • θ) a i =
      ((rho * freq ^ 2 - mu * k ^ 2 : ℝ) : ℂ) * a i -
        ((lam + mu : ℝ) : ℂ) * (k : ℂ) ^ 2 * dotC θ a * (θ i : ℂ) := by
  have hn : ‖k • θ‖ ^ 2 = k ^ 2 := by rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs]
  simp only [navierSymbol, hn, dotC_smul, PiLp.smul_apply, smul_eq_mul, ofReal_mul]
  ring

/-- **Algebraic plane-wave dispersion relation for the Navier symbol.** For a unit direction `θ`,
`k ≠ 0` and `λ + μ ≠ 0`, `N(kθ) a = 0` iff `a = 0`, or the wave is **longitudinal (P)**:
`ρϖ² = (λ+2μ)k²` and `a = (θ · a) θ`, or it is **transverse (S)**: `ρϖ² = μk²` and `θ · a = 0`. -/
theorem navierSymbol_eq_zero_iff (lam mu rho freq : ℝ) (hlm : lam + mu ≠ 0) {θ : R3}
    (hθ : ‖θ‖ = 1) {k : ℝ} (hk : k ≠ 0) (a : Fin 3 → ℂ) :
    navierSymbol lam mu rho freq (k • θ) a = 0 ↔
      a = 0 ∨ (rho * freq ^ 2 = (lam + 2 * mu) * k ^ 2 ∧ a = fun i => dotC θ a * (θ i : ℂ)) ∨
        (rho * freq ^ 2 = mu * k ^ 2 ∧ dotC θ a = 0) := by
  have hsum : ∑ i, ((θ i : ℂ)) ^ 2 = 1 := by exact_mod_cast sum_sq_of_unit hθ
  have hS := navierSymbol_smul_unit lam mu rho freq hθ k a
  constructor
  · intro h0
    have hi : ∀ i, ((rho * freq ^ 2 - mu * k ^ 2 : ℝ) : ℂ) * a i =
        ((lam + mu : ℝ) : ℂ) * (k : ℂ) ^ 2 * dotC θ a * (θ i : ℂ) := by
      intro i; have := congrFun h0 i; rw [hS] at this; simpa [sub_eq_zero] using this
    by_cases hd : dotC θ a = 0
    · by_cases hω : rho * freq ^ 2 - mu * k ^ 2 = 0
      · exact Or.inr (Or.inr ⟨by linarith, hd⟩)
      · left; funext i
        have := hi i
        rw [hd, mul_zero, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hω)
    · right; left
      -- contract with θ
      have hc : ((rho * freq ^ 2 - mu * k ^ 2 : ℝ) : ℂ) * dotC θ a =
          ((lam + mu : ℝ) : ℂ) * (k : ℂ) ^ 2 * dotC θ a := by
        have : ∑ i, (θ i : ℂ) * (((rho * freq ^ 2 - mu * k ^ 2 : ℝ) : ℂ) * a i) =
            ∑ i, (θ i : ℂ) * (((lam + mu : ℝ) : ℂ) * (k : ℂ) ^ 2 * dotC θ a * (θ i : ℂ)) :=
          Finset.sum_congr rfl fun i _ => by rw [hi i]
        calc _ = ∑ i, (θ i : ℂ) * (((rho * freq ^ 2 - mu * k ^ 2 : ℝ) : ℂ) * a i) := by
                simp only [dotC, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = _ := this
          _ = ((lam + mu : ℝ) : ℂ) * (k : ℂ) ^ 2 * dotC θ a * ∑ i, ((θ i : ℂ)) ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [hsum, mul_one]
      have hc' : ((rho * freq ^ 2 - mu * k ^ 2 : ℝ) : ℂ) = ((lam + mu : ℝ) : ℂ) * (k : ℂ) ^ 2 :=
        mul_right_cancel₀ hd hc
      have hreal : rho * freq ^ 2 - mu * k ^ 2 = (lam + mu) * k ^ 2 := by exact_mod_cast hc'
      refine ⟨by linarith, ?_⟩
      funext i
      have := hi i
      rw [hc'] at this
      have hne : ((lam + mu : ℝ) : ℂ) * (k : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hlm) (pow_ne_zero 2 (by exact_mod_cast hk))
      apply mul_left_cancel₀ hne
      rw [this]; ring
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · funext i; rw [hS]; simp [h, dotC]
    · funext i
      rw [hS]
      have h3 : rho * freq ^ 2 - mu * k ^ 2 = (lam + mu) * k ^ 2 := by linarith
      have hai : a i = dotC θ a * (θ i : ℂ) := congrFun h2 i
      rw [h3, hai]
      simp only [Pi.zero_apply]
      push_cast
      ring
    · funext i; rw [hS]
      have h3 : rho * freq ^ 2 - mu * k ^ 2 = 0 := by linarith
      simp [h3, h2]

/-- **Plane-wave solutions of the Navier–Lamé equation.** For a unit direction `θ`, `k ≠ 0`
and `λ + μ ≠ 0`, the plane wave `e^{ik⟨θ,x⟩} a` solves `L u = 0` on all of `ℝ³` iff it is zero,
a longitudinal P-wave (`ρϖ² = (λ+2μ)k²`, `a ∥ θ`), or a transverse S-wave (`ρϖ² = μk²`,
`θ · a = 0`). -/
theorem navierLame_planeWave_eq_zero_iff (lam mu rho freq : ℝ) (hlm : lam + mu ≠ 0) {θ : R3}
    (hθ : ‖θ‖ = 1) {k : ℝ} (hk : k ≠ 0) (a : Fin 3 → ℂ) :
    (∀ i x, navierLame lam mu rho freq (planeWaveField (k • θ) a) i x = 0) ↔
      a = 0 ∨ (rho * freq ^ 2 = (lam + 2 * mu) * k ^ 2 ∧ a = fun i => dotC θ a * (θ i : ℂ)) ∨
        (rho * freq ^ 2 = mu * k ^ 2 ∧ dotC θ a = 0) := by
  rw [← navierSymbol_eq_zero_iff lam mu rho freq hlm hθ hk, navierLame_planeWaveField]
  constructor
  · intro h; funext i
    by_contra hne
    exact pw_ne_zero _ hne 0 (h i 0)
  · intro h i x; simp [planeWaveField, h, pw_zero]

/-- P-wavenumber `k_P = ϖ √(ρ / (λ + 2μ))`. -/
def kP (lam mu rho freq : ℝ) : ℝ := freq * Real.sqrt (rho / (lam + 2 * mu))

/-- S-wavenumber `k_S = ϖ √(ρ / μ)`. -/
def kS (mu rho freq : ℝ) : ℝ := freq * Real.sqrt (rho / mu)

theorem kP_sq {lam mu rho freq : ℝ} (hρ : 0 ≤ rho) (hP : 0 < lam + 2 * mu) :
    kP lam mu rho freq ^ 2 = rho * freq ^ 2 / (lam + 2 * mu) := by
  rw [kP, mul_pow, Real.sq_sqrt (div_nonneg hρ hP.le)]; ring

theorem kS_sq {mu rho freq : ℝ} (hρ : 0 ≤ rho) (hμ : 0 < mu) :
    kS mu rho freq ^ 2 = rho * freq ^ 2 / mu := by
  rw [kS, mul_pow, Real.sq_sqrt (div_nonneg hρ hμ.le)]; ring

theorem kP_pos {lam mu rho freq : ℝ} (hρ : 0 < rho) (hP : 0 < lam + 2 * mu) (hϖ : 0 < freq) :
    0 < kP lam mu rho freq :=
  mul_pos hϖ (Real.sqrt_pos.mpr (div_pos hρ hP))

theorem kS_pos {mu rho freq : ℝ} (hρ : 0 < rho) (hμ : 0 < mu) (hϖ : 0 < freq) :
    0 < kS mu rho freq :=
  mul_pos hϖ (Real.sqrt_pos.mpr (div_pos hρ hμ))

/-- **S-waves are slower: `k_S > k_P`** whenever `μ > 0`, `λ + μ > 0`, `ρ > 0`, `ϖ > 0`. -/
theorem kP_lt_kS {lam mu rho freq : ℝ} (hμ : 0 < mu) (hlm : 0 < lam + mu) (hρ : 0 < rho)
    (hϖ : 0 < freq) : kP lam mu rho freq < kS mu rho freq := by
  apply mul_lt_mul_of_pos_left _ hϖ
  apply Real.sqrt_lt_sqrt (div_nonneg hρ.le (by linarith))
  exact div_lt_div_of_pos_left hρ hμ (by linarith)

/-- For `k > 0`: `ρϖ² = (λ+2μ)k² ↔ k = k_P`. -/
theorem eq_kP_iff {lam mu rho freq k : ℝ} (hρ : 0 < rho) (hP : 0 < lam + 2 * mu)
    (hϖ : 0 < freq) (hk : 0 < k) :
    rho * freq ^ 2 = (lam + 2 * mu) * k ^ 2 ↔ k = kP lam mu rho freq := by
  have hkp := kP_pos hρ hP hϖ
  rw [← sq_eq_sq₀ hk.le hkp.le, kP_sq hρ.le hP, eq_div_iff hP.ne']
  constructor <;> intro h <;> linarith

/-- For `k > 0`: `ρϖ² = μk² ↔ k = k_S`. -/
theorem eq_kS_iff {mu rho freq k : ℝ} (hρ : 0 < rho) (hμ : 0 < mu) (hϖ : 0 < freq) (hk : 0 < k) :
    rho * freq ^ 2 = mu * k ^ 2 ↔ k = kS mu rho freq := by
  have hks := kS_pos hρ hμ hϖ
  rw [← sq_eq_sq₀ hk.le hks.le, kS_sq hρ.le hμ, eq_div_iff hμ.ne']
  constructor <;> intro h <;> linarith

/-- **Plane-wave P/S decoupling in physical form.** For `μ > 0`, `λ + μ > 0`, `ρ > 0`,
`ϖ > 0`, a unit direction `θ`, a wavenumber `k > 0` and a polarization `a ≠ 0`, the plane wave
`e^{ik⟨θ,x⟩} a` solves the Navier–Lamé equation iff either `k = k_P` and `a ∥ θ` (P-wave) or
`k = k_S` and `a ⊥ θ` (S-wave); and `k_P < k_S`, so the two branches are exclusive. -/
theorem navierLame_planeWave_PS (lam mu rho freq : ℝ) (hμ : 0 < mu) (hlm : 0 < lam + mu)
    (hρ : 0 < rho) (hϖ : 0 < freq) {θ : R3} (hθ : ‖θ‖ = 1) {k : ℝ} (hk : 0 < k)
    {a : Fin 3 → ℂ} (ha : a ≠ 0) :
    (∀ i x, navierLame lam mu rho freq (planeWaveField (k • θ) a) i x = 0) ↔
      (k = kP lam mu rho freq ∧ a = fun i => dotC θ a * (θ i : ℂ)) ∨
        (k = kS mu rho freq ∧ dotC θ a = 0) := by
  have hP : 0 < lam + 2 * mu := by linarith
  rw [navierLame_planeWave_eq_zero_iff lam mu rho freq hlm.ne' hθ hk.ne' a,
    eq_kP_iff hρ hP hϖ hk, eq_kS_iff hρ hμ hϖ hk]
  simp [ha]

/-! ### Section 3: the elastic first-Born amplitude and its Fourier form -/

open MeasureTheory
open MathlibExt.Analysis.Scattering.InverseBornSeries

/-- Fourier value `f̂(q) = ∫ e^{-i⟨y,q⟩} f(y) dy` (angular-frequency convention). -/
def fourierAt (f : R3 → ℂ) (q : R3) : ℂ :=
  ∫ y : R3, Complex.exp (-(I * (⟪y, q⟫ : ℂ))) * f y

/-- `fourierAt` is Mathlib's Fourier transform `𝓕` at `q / (2π)`. -/
theorem fourierAt_eq_fourier (f : R3 → ℂ) (q : R3) :
    fourierAt f q = FourierTransform.fourier f ((1 / (2 * Real.pi)) • q) := by
  have h := bornAmplitude_eq_integral (d := 3) 1 f q 0
  rw [bornAmplitude, sub_zero] at h
  rw [h, fourierAt]
  simp

theorem integrable_fourierIntegrand {f : R3 → ℂ} (hf : Integrable f) (q : R3) :
    Integrable (fun y : R3 => Complex.exp (-(I * (⟪y, q⟫ : ℂ))) * f y) := by
  refine hf.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).neg).aestronglyMeasurable
  · rw [← neg_mul, Complex.norm_exp]
    simp

/-- Symmetric-gradient pairing `Σᵢⱼ (∂ᵢuⱼ + ∂ⱼuᵢ)(∂ᵢvⱼ + ∂ⱼvᵢ) = 4 ε(u) : ε(v)`. -/
def strainPair (u v : VField) (y : R3) : ℂ :=
  ∑ i, ∑ j, (pd i (u j) y + pd j (u i) y) * (pd i (v j) y + pd j (v i) y)

/-- **Weak (integrated-by-parts) elastic Born pairing** of an incident field `u` with a test field
`v` against density / Lamé perturbations `(δρ, δλ, δμ)`:
`∫ ϖ² δρ u·v − δλ (∇·u)(∇·v) − 2 δμ ε(u):ε(v)`. This is `∫ f · v` for the Born source
`f = ϖ² δρ u + ∇(δλ ∇·u) + ∇·(δμ (∇u + ∇uᵀ))` after one integration by parts. -/
def bornForm (freq : ℝ) (δρ δlam δmu : R3 → ℂ) (u v : VField) : ℂ :=
  ∫ y : R3, ((freq ^ 2 : ℝ) : ℂ) * δρ y * (∑ i, u i y * v i y) -
    δlam y * (div u y * div v y) - δmu y / 2 * strainPair u v y

/-- Real polarization vector viewed as a complex amplitude. -/
def cpol (d : R3) : Fin 3 → ℂ := fun i => (d i : ℂ)

/-- **Fourier form of the elastic Born pairing for plane waves.** For an incident plane wave
`d e^{i k₁⟨θ,y⟩}` and a test plane wave `e e^{-i k₂⟨ω,y⟩}` (`d, e, θ, ω ∈ ℝ³` arbitrary),
with momentum transfer `q = k₂ ω − k₁ θ`:
`B = ϖ² ⟨d,e⟩ δρ̂(q) − k₁k₂ ⟨θ,d⟩⟨ω,e⟩ δλ̂(q) − k₁k₂ (⟨θ,ω⟩⟨d,e⟩ + ⟨θ,e⟩⟨d,ω⟩) δμ̂(q)`. -/
theorem bornForm_planeWaves (freq : ℝ) {δρ δlam δmu : R3 → ℂ} (hρ : Integrable δρ)
    (hlam : Integrable δlam) (hmu : Integrable δmu) (k₁ k₂ : ℝ) (θ d ω e : R3) :
    bornForm freq δρ δlam δmu (planeWaveField (k₁ • θ) (cpol d))
        (planeWaveField (-(k₂ • ω)) (cpol e)) =
      ((freq ^ 2 * ⟪d, e⟫ : ℝ) : ℂ) * fourierAt δρ (k₂ • ω - k₁ • θ) -
        ((k₁ * k₂ * ⟪θ, d⟫ * ⟪ω, e⟫ : ℝ) : ℂ) * fourierAt δlam (k₂ • ω - k₁ • θ) -
        ((k₁ * k₂ * (⟪θ, ω⟫ * ⟪d, e⟫ + ⟪θ, e⟫ * ⟪d, ω⟫) : ℝ) : ℂ) *
          fourierAt δmu (k₂ • ω - k₁ • θ) := by
  set q : R3 := k₂ • ω - k₁ • θ
  set E : R3 → ℂ := fun y => Complex.exp (-(I * (⟪y, q⟫ : ℂ)))
  have key : ∀ y : R3,
      ((freq ^ 2 : ℝ) : ℂ) * δρ y *
          (∑ i, planeWaveField (k₁ • θ) (cpol d) i y * planeWaveField (-(k₂ • ω)) (cpol e) i y) -
        δlam y * (div (planeWaveField (k₁ • θ) (cpol d)) y *
          div (planeWaveField (-(k₂ • ω)) (cpol e)) y) -
        δmu y / 2 * strainPair (planeWaveField (k₁ • θ) (cpol d))
          (planeWaveField (-(k₂ • ω)) (cpol e)) y =
      ((freq ^ 2 * ⟪d, e⟫ : ℝ) : ℂ) * (E y * δρ y) -
        ((k₁ * k₂ * ⟪θ, d⟫ * ⟪ω, e⟫ : ℝ) : ℂ) * (E y * δlam y) -
        ((k₁ * k₂ * (⟪θ, ω⟫ * ⟪d, e⟫ + ⟪θ, e⟫ * ⟪d, ω⟫) : ℝ) : ℂ) * (E y * δmu y) := by
    intro y
    have hE : E y = Complex.exp (I * (⟪k₁ • θ, y⟫ : ℂ)) *
        Complex.exp (I * (⟪-(k₂ • ω), y⟫ : ℂ)) := by
      rw [← Complex.exp_add]
      simp only [E, q]
      congr 1
      simp only [inner_sub_right, inner_smul_right, inner_neg_right,
        real_inner_comm y]
      push_cast
      ring
    rw [hE]
    simp only [strainPair, div_planeWaveField, planeWaveField, pd_pw, pw, cpol, dotC,
      Fin.sum_univ_three, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  simp only [bornForm, key, fourierAt]
  have i1 := (integrable_fourierIntegrand hρ q).const_mul ((freq ^ 2 * ⟪d, e⟫ : ℝ) : ℂ)
  have i2 := (integrable_fourierIntegrand hlam q).const_mul
    ((k₁ * k₂ * ⟪θ, d⟫ * ⟪ω, e⟫ : ℝ) : ℂ)
  have i3 := (integrable_fourierIntegrand hmu q).const_mul
    ((k₁ * k₂ * (⟪θ, ω⟫ * ⟪d, e⟫ + ⟪θ, e⟫ * ⟪d, ω⟫) : ℝ) : ℂ)
  simp only [E]
  rw [integral_sub (by exact i1.sub i2) i3, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-! ### Section 4: P/S far-field modes, polarization selection rules, closed-form decoupling -/

/-- Elastic wave mode: longitudinal (`P`) or transverse (`S`). -/
inductive WaveMode
  | P
  | S
  deriving DecidableEq

/-- Wavenumber of a mode. -/
def waveNumber (lam mu rho freq : ℝ) : WaveMode → ℝ
  | .P => kP lam mu rho freq
  | .S => kS mu rho freq

/-- Far-field prefactor of a mode in the elastic Green tensor:
`1/(4π(λ+2μ))` for `P`, `1/(4πμ)` for `S`. -/
def farFieldConst (lam mu : ℝ) : WaveMode → ℝ
  | .P => 1 / (4 * Real.pi * (lam + 2 * mu))
  | .S => 1 / (4 * Real.pi * mu)

/-- **Elastic first-Born far-field amplitude** (weak form): incident `α`-mode plane wave with unit
direction `θ` and polarization `d`, scattered `β`-mode observed in direction `ω` and projected on
polarization `e`: `C_β · B(δρ, δλ, δμ; d e^{i k_α⟨θ,·⟩}, e e^{-i k_β⟨ω,·⟩})`.

Scope note: this is the classical Born far-field formula written directly in weak form (the
`β`-mode far field of the Green tensor is `C_β e^{-ik_β⟨ω,y⟩}` times the `β`-projector); the
derivation of this far-field asymptotics from the elastic Lippmann–Schwinger equation is not
formalized in this file. -/
def elasticBornAmplitude (lam mu rho freq : ℝ) (δρ δlam δmu : R3 → ℂ) (α β : WaveMode)
    (θ d ω e : R3) : ℂ :=
  (farFieldConst lam mu β : ℂ) *
    bornForm freq δρ δlam δmu (planeWaveField (waveNumber lam mu rho freq α • θ) (cpol d))
      (planeWaveField (-(waveNumber lam mu rho freq β • ω)) (cpol e))

/-- **General elastic Born amplitude in Fourier form** (all four mode pairs at once). -/
theorem elasticBornAmplitude_eq (lam mu rho freq : ℝ) {δρ δlam δmu : R3 → ℂ}
    (hρ : Integrable δρ) (hlam : Integrable δlam) (hmu : Integrable δmu) (α β : WaveMode)
    (θ d ω e : R3) :
    elasticBornAmplitude lam mu rho freq δρ δlam δmu α β θ d ω e =
      (farFieldConst lam mu β : ℂ) *
        (((freq ^ 2 * ⟪d, e⟫ : ℝ) : ℂ) *
            fourierAt δρ (waveNumber lam mu rho freq β • ω - waveNumber lam mu rho freq α • θ) -
          ((waveNumber lam mu rho freq α * waveNumber lam mu rho freq β * ⟪θ, d⟫ * ⟪ω, e⟫ : ℝ) :
              ℂ) *
            fourierAt δlam (waveNumber lam mu rho freq β • ω - waveNumber lam mu rho freq α • θ) -
          ((waveNumber lam mu rho freq α * waveNumber lam mu rho freq β *
              (⟪θ, ω⟫ * ⟪d, e⟫ + ⟪θ, e⟫ * ⟪d, ω⟫) : ℝ) : ℂ) *
            fourierAt δmu
              (waveNumber lam mu rho freq β • ω - waveNumber lam mu rho freq α • θ)) := by
  rw [elasticBornAmplitude, bornForm_planeWaves freq hρ hlam hmu]

/-- **P→P amplitude** (`d = θ`, `e = ω`, unit directions), `c = ⟨θ,ω⟩`, `q = k_P(ω − θ)`:
`A_PP = C_P [ϖ² c δρ̂ − k_P² δλ̂ − 2 k_P² c² δμ̂](q)`. -/
theorem elasticBornAmplitude_PP (lam mu rho freq : ℝ) {δρ δlam δmu : R3 → ℂ}
    (hρ : Integrable δρ) (hlam : Integrable δlam) (hmu : Integrable δmu) {θ ω : R3}
    (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) :
    elasticBornAmplitude lam mu rho freq δρ δlam δmu .P .P θ θ ω ω =
      (farFieldConst lam mu .P : ℂ) *
        (((freq ^ 2 * ⟪θ, ω⟫ : ℝ) : ℂ) * fourierAt δρ (kP lam mu rho freq • (ω - θ)) -
          ((kP lam mu rho freq ^ 2 : ℝ) : ℂ) * fourierAt δlam (kP lam mu rho freq • (ω - θ)) -
          ((2 * kP lam mu rho freq ^ 2 * ⟪θ, ω⟫ ^ 2 : ℝ) : ℂ) *
            fourierAt δmu (kP lam mu rho freq • (ω - θ))) := by
  have h1 : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have h2 : ⟪ω, ω⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
  rw [elasticBornAmplitude_eq lam mu rho freq hρ hlam hmu, smul_sub]
  simp only [waveNumber, h1, h2, real_inner_comm ω θ]
  congr 2
  · congr 2; push_cast; ring
  · push_cast; ring

/-- **S→S amplitude** (`d ⊥ θ`, `e ⊥ ω`), `q = k_S(ω − θ)`: the `δλ` coefficient vanishes,
`A_SS = C_S [ϖ² ⟨d,e⟩ δρ̂ − k_S² (⟨θ,ω⟩⟨d,e⟩ + ⟨θ,e⟩⟨d,ω⟩) δμ̂](q)`. -/
theorem elasticBornAmplitude_SS (lam mu rho freq : ℝ) {δρ δlam δmu : R3 → ℂ}
    (hρ : Integrable δρ) (hlam : Integrable δlam) (hmu : Integrable δmu) {θ d ω e : R3}
    (hd : ⟪θ, d⟫ = 0) :
    elasticBornAmplitude lam mu rho freq δρ δlam δmu .S .S θ d ω e =
      (farFieldConst lam mu .S : ℂ) *
        (((freq ^ 2 * ⟪d, e⟫ : ℝ) : ℂ) * fourierAt δρ (kS mu rho freq • (ω - θ)) -
          ((kS mu rho freq ^ 2 * (⟪θ, ω⟫ * ⟪d, e⟫ + ⟪θ, e⟫ * ⟪d, ω⟫) : ℝ) : ℂ) *
            fourierAt δmu (kS mu rho freq • (ω - θ))) := by
  rw [elasticBornAmplitude_eq lam mu rho freq hρ hlam hmu, smul_sub]
  simp only [waveNumber, hd]
  push_cast
  ring_nf

/-- **P→S mode conversion** (`d = θ` unit, `e ⊥ ω`), `q = k_S ω − k_P θ`: no `δλ` term,
`A_PS = C_S ⟨θ,e⟩ [ϖ² δρ̂ − 2 k_P k_S ⟨θ,ω⟩ δμ̂](q)`. -/
theorem elasticBornAmplitude_PS (lam mu rho freq : ℝ) {δρ δlam δmu : R3 → ℂ}
    (hρ : Integrable δρ) (hlam : Integrable δlam) (hmu : Integrable δmu) {θ ω e : R3}
    (hθ : ‖θ‖ = 1) (he : ⟪ω, e⟫ = 0) :
    elasticBornAmplitude lam mu rho freq δρ δlam δmu .P .S θ θ ω e =
      (farFieldConst lam mu .S : ℂ) * ((⟪θ, e⟫ : ℝ) : ℂ) *
        (((freq ^ 2 : ℝ) : ℂ) * fourierAt δρ (kS mu rho freq • ω - kP lam mu rho freq • θ) -
          ((2 * kP lam mu rho freq * kS mu rho freq * ⟪θ, ω⟫ : ℝ) : ℂ) *
            fourierAt δmu (kS mu rho freq • ω - kP lam mu rho freq • θ)) := by
  have h1 : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  rw [elasticBornAmplitude_eq lam mu rho freq hρ hlam hmu]
  simp only [waveNumber, he, h1, real_inner_comm ω θ]
  push_cast
  ring

/-- **S→P mode conversion** (`d ⊥ θ`, `e = ω`), `q = k_P ω − k_S θ`: no `δλ` term,
`A_SP = C_P ⟨d,ω⟩ [ϖ² δρ̂ − 2 k_S k_P ⟨θ,ω⟩ δμ̂](q)`. -/
theorem elasticBornAmplitude_SP (lam mu rho freq : ℝ) {δρ δlam δmu : R3 → ℂ}
    (hρ : Integrable δρ) (hlam : Integrable δlam) (hmu : Integrable δmu) {θ d ω : R3}
    (hd : ⟪θ, d⟫ = 0) :
    elasticBornAmplitude lam mu rho freq δρ δlam δmu .S .P θ d ω ω =
      (farFieldConst lam mu .P : ℂ) * ((⟪d, ω⟫ : ℝ) : ℂ) *
        (((freq ^ 2 : ℝ) : ℂ) * fourierAt δρ (kP lam mu rho freq • ω - kS mu rho freq • θ) -
          ((2 * kS mu rho freq * kP lam mu rho freq * ⟪θ, ω⟫ : ℝ) : ℂ) *
            fourierAt δmu (kP lam mu rho freq • ω - kS mu rho freq • θ)) := by
  rw [elasticBornAmplitude_eq lam mu rho freq hρ hlam hmu]
  simp only [waveNumber, hd]
  push_cast
  ring

/-- Cross product on `ℝ³`. -/
def crossR3 (u v : R3) : R3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem inner_eq_three (x y : R3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem inner_self_of_unit {θ : R3} (hθ : ‖θ‖ = 1) : ⟪θ, θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hθ, one_pow]

theorem inner_crossR3_left (u v : R3) : ⟪u, crossR3 u v⟫ = 0 := by
  rw [inner_eq_three]; simp [crossR3]; ring

theorem inner_crossR3_right (u v : R3) : ⟪v, crossR3 u v⟫ = 0 := by
  rw [inner_eq_three]; simp [crossR3]; ring

/-- Lagrange's identity `|u × v|² = |u|²|v|² − ⟨u,v⟩²`. -/
theorem inner_crossR3_self (u v : R3) :
    ⟪crossR3 u v, crossR3 u v⟫ = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  simp only [inner_eq_three]; simp [crossR3]; ring

/-- **Closed-form elastic Born inversion map.** From two `S→S` data `D₁, D₂` taken at the same
angle pair (with `c = ⟨θ,ω⟩`, `s² = 1 − c²`) and one `P→P` datum `D₃` (with `c_P = ⟨θ',ω'⟩`),
return `(δρ̂, δλ̂, δμ̂)`:
`δμ̂ = (D₂ − c D₁)/(C_S k_S² s⁴)`, `δρ̂ = ((1 − 2c²) D₁ + c D₂)/(C_S ϖ² s⁴)`,
`δλ̂ = (ϖ² c_P δρ̂ − 2 k_P² c_P² δμ̂ − D₃/C_P)/k_P²`. -/
def elasticInversion (CS CP kS kP F c cP D1 D2 D3 : ℂ) : ℂ × ℂ × ℂ :=
  let mu := (D2 - c * D1) / (CS * kS ^ 2 * (1 - c ^ 2) ^ 2)
  let rho := ((1 - 2 * c ^ 2) * D1 + c * D2) / (CS * F * (1 - c ^ 2) ^ 2)
  (rho, (F * cP * rho - 2 * kP ^ 2 * cP ^ 2 * mu - D3 / CP) / kP ^ 2, mu)

/-- **Algebraic decoupling.** If the three data have the `S-S` / `S-S` / `P-P` Born structure, the
closed-form inversion returns exactly `(ρ, λ, μ)`; the only conditions are
`C_S, C_P, k_S, k_P, ϖ² ≠ 0` and `s² = 1 − c² ≠ 0`. -/
theorem elasticInversion_eq {CS CP kS kP F c cP ρ lam mu D1 D2 D3 : ℂ} (hCS : CS ≠ 0)
    (hCP : CP ≠ 0) (hkS : kS ≠ 0) (hkP : kP ≠ 0) (hF : F ≠ 0) (hs : 1 - c ^ 2 ≠ 0)
    (h1 : D1 = CS * (F * (1 - c ^ 2) * ρ - kS ^ 2 * (c * (1 - c ^ 2)) * mu))
    (h2 : D2 = CS * (F * (c * (1 - c ^ 2)) * ρ -
      kS ^ 2 * (c * (c * (1 - c ^ 2)) + (-(1 - c ^ 2)) * (1 - c ^ 2)) * mu))
    (h3 : D3 = CP * (F * cP * ρ - kP ^ 2 * lam - 2 * kP ^ 2 * cP ^ 2 * mu)) :
    elasticInversion CS CP kS kP F c cP D1 D2 D3 = (ρ, lam, mu) := by
  have hmu : (D2 - c * D1) / (CS * kS ^ 2 * (1 - c ^ 2) ^ 2) = mu := by
    rw [div_eq_iff (by simp [hCS, hkS, hs]), h1, h2]; ring
  have hρ : ((1 - 2 * c ^ 2) * D1 + c * D2) / (CS * F * (1 - c ^ 2) ^ 2) = ρ := by
    rw [div_eq_iff (by simp [hCS, hF, hs]), h1, h2]; ring
  simp only [elasticInversion, hmu, hρ, Prod.mk.injEq, true_and, and_true]
  rw [div_eq_iff (pow_ne_zero 2 hkP), h3]
  field_simp
  ring

/-- Two-sided Ewald geometry: if `ξ = k(ω − θ)` with unit `θ, ω` then `|ξ|² = 2k²(1 − ⟨θ,ω⟩)`. -/
theorem norm_sq_smul_sub {θ ω : R3} (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) (k : ℝ) :
    ‖k • (ω - θ)‖ ^ 2 = 2 * k ^ 2 * (1 - ⟪θ, ω⟫) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, @norm_sub_sq_real, hθ, hω, real_inner_comm]
  ring

/-- The `S-S` angle pair used for `ξ` is non-degenerate: `1 − ⟨θ,ω⟩² ≠ 0` whenever
`ξ = k_S(ω − θ)` with `0 < |ξ| < 2k_S`. -/
theorem one_sub_inner_sq_ne_zero {θ ω : R3} (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) {k : ℝ} (hk : 0 < k)
    (h0 : k • (ω - θ) ≠ 0) (h2 : ‖k • (ω - θ)‖ < 2 * k) : 1 - ⟪θ, ω⟫ ^ 2 ≠ 0 := by
  have hn := norm_sq_smul_sub hθ hω k
  have hpos : 0 < ‖k • (ω - θ)‖ := norm_pos_iff.mpr h0
  have hlt : ‖k • (ω - θ)‖ ^ 2 < (2 * k) ^ 2 := by
    exact pow_lt_pow_left₀ h2 hpos.le two_ne_zero
  have hp2 : 0 < ‖k • (ω - θ)‖ ^ 2 := by positivity
  have hk2 : 0 < k ^ 2 := by positivity
  have hc1 : ⟪θ, ω⟫ < 1 := by nlinarith
  have hc2 : -1 < ⟪θ, ω⟫ := by nlinarith
  nlinarith

/-- **Decoupling at prescribed angle pairs.** For unit `θ, ω, θ', ω'` with `k_S(ω − θ) = ξ`,
`k_P(ω' − θ') = ξ` and `1 − ⟨θ,ω⟩² ≠ 0`, the closed-form inversion of the two `S→S` amplitudes
(polarizations `θ × ω` and `(ω − cθ, cω − θ)`) and the `P→P` amplitude returns
`(δρ̂(ξ), δλ̂(ξ), δμ̂(ξ))`. -/
theorem elasticBorn_decoupling_at (lam mu rho freq : ℝ) (hμ : 0 < mu)
    (hlm : 0 < lam + mu) (hρ0 : 0 < rho) (hϖ : 0 < freq) {δρ δlam δmu : R3 → ℂ}
    (hρ : Integrable δρ) (hlam : Integrable δlam) (hmu : Integrable δmu) {ξ θ ω θ' ω' : R3}
    (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) (hθ' : ‖θ'‖ = 1) (hω' : ‖ω'‖ = 1)
    (hξS : kS mu rho freq • (ω - θ) = ξ) (hξP : kP lam mu rho freq • (ω' - θ') = ξ)
    (hs : 1 - ⟪θ, ω⟫ ^ 2 ≠ 0) :
    (fourierAt δρ ξ, fourierAt δlam ξ, fourierAt δmu ξ) =
      elasticInversion (farFieldConst lam mu .S) (farFieldConst lam mu .P) (kS mu rho freq)
        (kP lam mu rho freq) ((freq ^ 2 : ℝ) : ℂ) (⟪θ, ω⟫ : ℝ) (⟪θ', ω'⟫ : ℝ)
        (elasticBornAmplitude lam mu rho freq δρ δlam δmu .S .S θ (crossR3 θ ω) ω
          (crossR3 θ ω))
        (elasticBornAmplitude lam mu rho freq δρ δlam δmu .S .S θ (ω - ⟪θ, ω⟫ • θ) ω
          (⟪θ, ω⟫ • ω - θ))
        (elasticBornAmplitude lam mu rho freq δρ δlam δmu .P .P θ' θ' ω' ω') := by
  have hP : 0 < lam + 2 * mu := by linarith
  have hkP := kP_pos hρ0 hP hϖ
  have hkS := kS_pos hρ0 hμ hϖ
  have tθ := inner_self_of_unit hθ
  have tω := inner_self_of_unit hω
  have hd : ⟪θ, ω - ⟪θ, ω⟫ • θ⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, tθ]; ring
  symm
  apply elasticInversion_eq
  · simp only [farFieldConst, ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
    exact mul_ne_zero (by positivity) hμ.ne'
  · simp only [farFieldConst, ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
    exact mul_ne_zero (by positivity) hP.ne'
  · exact_mod_cast hkS.ne'
  · exact_mod_cast hkP.ne'
  · exact_mod_cast (pow_pos hϖ 2).ne'
  · exact_mod_cast hs
  · rw [elasticBornAmplitude_SS lam mu rho freq hρ hlam hmu (inner_crossR3_left θ ω), hξS,
      inner_crossR3_self, tθ, tω, real_inner_comm ω (crossR3 θ ω), inner_crossR3_right,
      inner_crossR3_left]
    push_cast; ring
  · have hde : ⟪ω - ⟪θ, ω⟫ • θ, ⟪θ, ω⟫ • ω - θ⟫ = ⟪θ, ω⟫ * (1 - ⟪θ, ω⟫ ^ 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        tθ, tω, real_inner_comm θ ω]; ring
    have hθe : ⟪θ, ⟪θ, ω⟫ • ω - θ⟫ = -(1 - ⟪θ, ω⟫ ^ 2) := by
      simp only [inner_sub_right, real_inner_smul_right, tθ]; ring
    have hdω : ⟪ω - ⟪θ, ω⟫ • θ, ω⟫ = 1 - ⟪θ, ω⟫ ^ 2 := by
      simp only [inner_sub_left, real_inner_smul_left, tω]; ring
    rw [elasticBornAmplitude_SS lam mu rho freq hρ hlam hmu hd, hξS, hde, hθe, hdω]
    push_cast; ring
  · rw [elasticBornAmplitude_PP lam mu rho freq hρ hlam hmu hθ' hω', hξP]
    push_cast; ring

/-- Existence of the angle pairs used by the decoupling, for every `0 < |ξ| ≤ 2k_P`. -/
theorem exists_decoupling_angles (lam mu rho freq : ℝ) (hμ : 0 < mu) (hlm : 0 < lam + mu)
    (hρ0 : 0 < rho) (hϖ : 0 < freq) {ξ : R3} (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ 2 * kP lam mu rho freq) :
    ∃ θ ω θ' ω' : R3, ‖θ‖ = 1 ∧ ‖ω‖ = 1 ∧ ‖θ'‖ = 1 ∧ ‖ω'‖ = 1 ∧
      kS mu rho freq • (ω - θ) = ξ ∧ kP lam mu rho freq • (ω' - θ') = ξ ∧
      1 - ⟪θ, ω⟫ ^ 2 ≠ 0 := by
  have hP : 0 < lam + 2 * mu := by linarith
  have hkP := kP_pos hρ0 hP hϖ
  have hkS := kS_pos hρ0 hμ hϖ
  have hPS := kP_lt_kS hμ hlm hρ0 hϖ
  obtain ⟨ω, θ, hω, hθ, hξS⟩ :=
    ewald_ball_coverage (d := 3) (by norm_num) hkS (show ‖ξ‖ ≤ 2 * kS mu rho freq by linarith)
  obtain ⟨ω', θ', hω', hθ', hξP⟩ := ewald_ball_coverage (d := 3) (by norm_num) hkP hξ
  exact ⟨θ, ω, θ', ω', hθ, hω, hθ', hω', hξS, hξP,
    one_sub_inner_sq_ne_zero hθ hω hkS (by rw [hξS]; exact hξ0) (by rw [hξS]; linarith)⟩

/-- **Closed-form Born decoupling of `(δρ, δλ, δμ)` from `S-S` and `P-P` far-field data.**
Let `μ > 0`, `λ + μ > 0`, `ρ > 0`, `ϖ > 0` and integrable perturbations `δρ, δλ, δμ`. For every
momentum transfer `0 < |ξ| ≤ 2k_P` there are unit angle pairs `(θ, ω)` with `k_S(ω − θ) = ξ`
and `(θ', ω')` with `k_P(ω' − θ') = ξ` such that, with the transverse polarizations
`n = θ × ω ⊥ θ, ω` and `d = ω − cθ ⊥ θ`, `e = cω − θ ⊥ ω` (`c = ⟨θ,ω⟩`, `1 − c² ≠ 0`), the
Fourier triple `(δρ̂(ξ), δλ̂(ξ), δμ̂(ξ))` is returned in closed form by `elasticInversion` from
the two `S→S` amplitudes `A_SS(θ,n;ω,n)`, `A_SS(θ,d;ω,e)` and the one `P→P` amplitude
`A_PP(θ',ω')`. -/
theorem elasticBorn_closedForm_decoupling (lam mu rho freq : ℝ) (hμ : 0 < mu)
    (hlm : 0 < lam + mu) (hρ0 : 0 < rho) (hϖ : 0 < freq) {δρ δlam δmu : R3 → ℂ}
    (hρ : Integrable δρ) (hlam : Integrable δlam) (hmu : Integrable δmu) {ξ : R3}
    (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ 2 * kP lam mu rho freq) :
    ∃ θ ω θ' ω' : R3, ‖θ‖ = 1 ∧ ‖ω‖ = 1 ∧ ‖θ'‖ = 1 ∧ ‖ω'‖ = 1 ∧
      kS mu rho freq • (ω - θ) = ξ ∧ kP lam mu rho freq • (ω' - θ') = ξ ∧
      1 - ⟪θ, ω⟫ ^ 2 ≠ 0 ∧
      ⟪θ, crossR3 θ ω⟫ = 0 ∧ ⟪ω, crossR3 θ ω⟫ = 0 ∧
      ⟪θ, ω - ⟪θ, ω⟫ • θ⟫ = 0 ∧ ⟪ω, ⟪θ, ω⟫ • ω - θ⟫ = 0 ∧
      (fourierAt δρ ξ, fourierAt δlam ξ, fourierAt δmu ξ) =
        elasticInversion (farFieldConst lam mu .S) (farFieldConst lam mu .P) (kS mu rho freq)
          (kP lam mu rho freq) ((freq ^ 2 : ℝ) : ℂ) (⟪θ, ω⟫ : ℝ) (⟪θ', ω'⟫ : ℝ)
          (elasticBornAmplitude lam mu rho freq δρ δlam δmu .S .S θ (crossR3 θ ω) ω
            (crossR3 θ ω))
          (elasticBornAmplitude lam mu rho freq δρ δlam δmu .S .S θ (ω - ⟪θ, ω⟫ • θ) ω
            (⟪θ, ω⟫ • ω - θ))
          (elasticBornAmplitude lam mu rho freq δρ δlam δmu .P .P θ' θ' ω' ω') := by
  obtain ⟨θ, ω, θ', ω', hθ, hω, hθ', hω', hξS, hξP, hs⟩ :=
    exists_decoupling_angles lam mu rho freq hμ hlm hρ0 hϖ hξ0 hξ
  have tθ := inner_self_of_unit hθ
  have tω := inner_self_of_unit hω
  refine ⟨θ, ω, θ', ω', hθ, hω, hθ', hω', hξS, hξP, hs, inner_crossR3_left θ ω,
    inner_crossR3_right θ ω, ?_, ?_,
    elasticBorn_decoupling_at lam mu rho freq hμ hlm hρ0 hϖ hρ hlam hmu hθ hω hθ' hω' hξS hξP hs⟩
  · rw [inner_sub_right, real_inner_smul_right, tθ]; ring
  · rw [inner_sub_right, real_inner_smul_right, tω, real_inner_comm]; ring

/-- **Identifiability.** Two integrable perturbation triples producing the same `S→S` and `P→P`
Born amplitudes for all unit directions and all polarizations have the same Fourier transforms
on the punctured ball `0 < |ξ| ≤ 2k_P`. -/
theorem elasticBorn_fourier_eq_of_data_eq (lam mu rho freq : ℝ) (hμ : 0 < mu)
    (hlm : 0 < lam + mu) (hρ0 : 0 < rho) (hϖ : 0 < freq) {δρ δlam δmu δρ' δlam' δmu' : R3 → ℂ}
    (hρ : Integrable δρ) (hlam : Integrable δlam) (hmu : Integrable δmu)
    (hρ' : Integrable δρ') (hlam' : Integrable δlam') (hmu' : Integrable δmu')
    (hSS : ∀ θ d ω e, elasticBornAmplitude lam mu rho freq δρ δlam δmu .S .S θ d ω e =
      elasticBornAmplitude lam mu rho freq δρ' δlam' δmu' .S .S θ d ω e)
    (hPP : ∀ θ ω, elasticBornAmplitude lam mu rho freq δρ δlam δmu .P .P θ θ ω ω =
      elasticBornAmplitude lam mu rho freq δρ' δlam' δmu' .P .P θ θ ω ω)
    {ξ : R3} (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ 2 * kP lam mu rho freq) :
    fourierAt δρ ξ = fourierAt δρ' ξ ∧ fourierAt δlam ξ = fourierAt δlam' ξ ∧
      fourierAt δmu ξ = fourierAt δmu' ξ := by
  obtain ⟨θ, ω, θ', ω', hθ, hω, hθ', hω', hξS, hξP, hs⟩ :=
    exists_decoupling_angles lam mu rho freq hμ hlm hρ0 hϖ hξ0 hξ
  have h := elasticBorn_decoupling_at lam mu rho freq hμ hlm hρ0 hϖ hρ hlam hmu hθ hω hθ' hω'
    hξS hξP hs
  have h' := elasticBorn_decoupling_at lam mu rho freq hμ hlm hρ0 hϖ hρ' hlam' hmu' hθ hω hθ' hω'
    hξS hξP hs
  rw [hSS, hSS, hPP, ← h'] at h
  simpa [Prod.mk.injEq] using h

/-! ### Section 5: exact P/S (Helmholtz) decoupling of smooth Navier–Lamé solutions -/

open scoped ContDiff

/-- Smooth complex scalar fields on `ℝ³`, as a `ℂ`-submodule. -/
def smoothFields : Submodule ℂ (R3 → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    exact hf.add hg
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact contDiff_const
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    exact contDiff_const.smul hf

theorem mem_smoothFields {f : R3 → ℂ} : f ∈ smoothFields ↔ ContDiff ℝ ∞ f := Iff.rfl

/-- The type of smooth scalar fields. -/
abbrev Sm := ↥smoothFields

theorem Sm.contDiff (f : Sm) : ContDiff ℝ ∞ (f : R3 → ℂ) := mem_smoothFields.mp f.2

theorem contDiff_pd {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) : ContDiff ℝ ∞ (pd j f) := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  exact h.clm_apply contDiff_const

/-- Partial derivative `∂ⱼ` as a `ℂ`-linear map on smooth fields. -/
def D (j : Fin 3) : Sm →ₗ[ℂ] Sm where
  toFun f := ⟨pd j f, mem_smoothFields.mpr (contDiff_pd f.contDiff j)⟩
  map_add' f g := by
    ext x
    have hf : DifferentiableAt ℝ (f : R3 → ℂ) x :=
      (f.contDiff.differentiable (by simp)).differentiableAt
    have hg : DifferentiableAt ℝ (g : R3 → ℂ) x :=
      (g.contDiff.differentiable (by simp)).differentiableAt
    simp only [Submodule.coe_add, pd]
    rw [fderiv_add hf hg]
    rfl
  map_smul' c f := by
    ext x
    have hf : DifferentiableAt ℝ (f : R3 → ℂ) x :=
      (f.contDiff.differentiable (by simp)).differentiableAt
    simp only [Submodule.coe_smul, pd, RingHom.id_apply]
    rw [fderiv_const_smul hf]
    rfl

@[simp] theorem coe_D (j : Fin 3) (f : Sm) : ((D j f : Sm) : R3 → ℂ) = pd j f := rfl

/-- **Equality of mixed partials** on smooth fields: `∂ᵢ∂ⱼ f = ∂ⱼ∂ᵢ f`. -/
theorem D_comm (i j : Fin 3) (f : Sm) : D i (D j f) = D j (D i f) := by
  ext x
  have hf : ContDiff ℝ ∞ (f : R3 → ℂ) := f.contDiff
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : R3 → ℂ)) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have hsymm := ContDiffAt.isSymmSndFDerivAt (n := ∞) (hf.contDiffAt (x := x)) (by simp)
  change fderiv ℝ (fun y => fderiv ℝ (f : R3 → ℂ) y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ (fun y => fderiv ℝ (f : R3 → ℂ) y (EuclideanSpace.single i (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ))
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsymm _ _

theorem D10 (f : Sm) : D 1 (D 0 f) = D 0 (D 1 f) := D_comm 1 0 f
theorem D20 (f : Sm) : D 2 (D 0 f) = D 0 (D 2 f) := D_comm 2 0 f
theorem D21 (f : Sm) : D 2 (D 1 f) = D 1 (D 2 f) := D_comm 2 1 f

/-- Smooth vector fields. -/
abbrev SmV := Fin 3 → Sm

/-- Laplacian on smooth fields. -/
def lapS (f : Sm) : Sm := D 0 (D 0 f) + D 1 (D 1 f) + D 2 (D 2 f)

/-- Divergence on smooth vector fields. -/
def divS (u : SmV) : Sm := D 0 (u 0) + D 1 (u 1) + D 2 (u 2)

/-- Curl on smooth vector fields. -/
def curlS (u : SmV) : SmV :=
  ![D 1 (u 2) - D 2 (u 1), D 2 (u 0) - D 0 (u 2), D 0 (u 1) - D 1 (u 0)]

/-- Navier–Lamé operator on smooth vector fields. -/
def LS (lam mu rho freq : ℝ) (u : SmV) : SmV := fun i =>
  (mu : ℂ) • lapS (u i) + ((lam + mu : ℝ) : ℂ) • D i (divS u) + ((rho * freq ^ 2 : ℝ) : ℂ) • u i

theorem coe_lapS (f : Sm) : ((lapS f : Sm) : R3 → ℂ) = lap f := by
  funext x; simp [lapS, lap, Fin.sum_univ_three]

theorem coe_divS (u : SmV) : ((divS u : Sm) : R3 → ℂ) = div (fun i => (u i : R3 → ℂ)) := by
  funext x; simp [divS, div, Fin.sum_univ_three]

/-- `LS` is the pointwise Navier–Lamé operator `navierLame` restricted to smooth fields. -/
theorem coe_LS (lam mu rho freq : ℝ) (u : SmV) (i : Fin 3) :
    ((LS lam mu rho freq u i : Sm) : R3 → ℂ) =
      navierLame lam mu rho freq (fun j => (u j : R3 → ℂ)) i := by
  funext x
  simp only [LS, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, coe_D,
    smul_eq_mul, navierLame, coe_lapS, ← coe_divS]

/-- `Δuᵢ = ∂ᵢ(∇·u) − (∇×∇×u)ᵢ`. -/
theorem lapS_eq (u : SmV) (i : Fin 3) : lapS (u i) = D i (divS u) - curlS (curlS u) i := by
  fin_cases i <;>
    simp [lapS, divS, curlS, map_add, map_sub, D10, D20, D21] <;> abel

theorem curlS_grad (a : ℂ) (f : Sm) : curlS (fun i => a • D i f) = 0 := by
  funext i
  fin_cases i <;> simp [curlS, map_smul, D10, D20, D21]

theorem divS_curlS (u : SmV) : divS (curlS u) = 0 := by
  simp [divS, curlS, map_sub, D10, D20, D21]

theorem D_lapS (i : Fin 3) (f : Sm) : D i (lapS f) = lapS (D i f) := by
  fin_cases i <;> simp [lapS, map_add, D10, D20, D21]

theorem curlS_lapS (u : SmV) (i : Fin 3) :
    curlS (fun j => lapS (u j)) i = lapS (curlS u i) := by
  fin_cases i <;> simp [curlS, lapS, map_add, map_sub, D10, D20, D21] <;> abel

theorem curlS_comb (a b : ℂ) (v w : SmV) (i : Fin 3) :
    curlS (fun j => a • v j + b • w j) i = a • curlS v i + b • curlS w i := by
  fin_cases i <;> simp [curlS, map_add, map_smul, smul_sub] <;> abel

theorem curlS_zero (i : Fin 3) : curlS (0 : SmV) i = 0 := by
  fin_cases i <;> simp [curlS]

theorem lapS_smul (a : ℂ) (f : Sm) : lapS (a • f) = a • lapS f := by
  simp [lapS, map_smul, smul_add]

theorem lapS_add (f g : Sm) : lapS (f + g) = lapS f + lapS g := by
  simp only [lapS, map_add]; abel

/-- **Divergence of the Navier–Lamé operator**: `∇·(Lu) = (λ+2μ) Δ(∇·u) + ρϖ² ∇·u`. -/
theorem divS_LS (lam mu rho freq : ℝ) (u : SmV) :
    divS (LS lam mu rho freq u) =
      ((lam + 2 * mu : ℝ) : ℂ) • lapS (divS u) + ((rho * freq ^ 2 : ℝ) : ℂ) • divS u := by
  simp only [divS, LS, lapS, map_add, map_smul, D10, D20, D21]
  push_cast
  module

/-- **Curl of the Navier–Lamé operator**: `∇×(Lu) = μ Δ(∇×u) + ρϖ² ∇×u`. -/
theorem curlS_LS (lam mu rho freq : ℝ) (u : SmV) (i : Fin 3) :
    curlS (LS lam mu rho freq u) i =
      (mu : ℂ) • lapS (curlS u i) + ((rho * freq ^ 2 : ℝ) : ℂ) • curlS u i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlS, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, LS, lapS,
      divS, map_add, map_sub, map_smul, D10, D20, D21] <;>
    module

/-- Longitudinal part `u_P = −((λ+2μ)/(ρϖ²)) ∇(∇·u)`. -/
def pPart (lam mu rho freq : ℝ) (u : SmV) : SmV := fun i =>
  (-((lam + 2 * mu : ℝ) : ℂ) / ((rho * freq ^ 2 : ℝ) : ℂ)) • D i (divS u)

/-- Transverse part `u_S = (μ/(ρϖ²)) ∇×∇×u`. -/
def sPart (_lam mu rho freq : ℝ) (u : SmV) : SmV := fun i =>
  ((mu : ℂ) / ((rho * freq ^ 2 : ℝ) : ℂ)) • curlS (curlS u) i

/-- **Exact P/S (Helmholtz) decoupling of smooth time-harmonic Navier–Lamé solutions.**
If `L u = 0` with `ρϖ² ≠ 0`, then `u = u_P + u_S` with the explicit parts
`u_P = −((λ+2μ)/(ρϖ²)) ∇(∇·u)` and `u_S = (μ/(ρϖ²)) ∇×∇×u`, where `u_P` is curl-free,
`u_S` is divergence-free, and each solves its own Helmholtz equation:
`(λ+2μ) Δu_P + ρϖ² u_P = 0` and `μ Δu_S + ρϖ² u_S = 0`. -/
theorem navierLame_PS_decoupling (lam mu rho freq : ℝ) (hc : rho * freq ^ 2 ≠ 0) (u : SmV)
    (hu : LS lam mu rho freq u = 0) :
    u = pPart lam mu rho freq u + sPart lam mu rho freq u ∧
      curlS (pPart lam mu rho freq u) = 0 ∧ divS (sPart lam mu rho freq u) = 0 ∧
      (∀ i, ((lam + 2 * mu : ℝ) : ℂ) • lapS (pPart lam mu rho freq u i) +
        ((rho * freq ^ 2 : ℝ) : ℂ) • pPart lam mu rho freq u i = 0) ∧
      (∀ i, (mu : ℂ) • lapS (sPart lam mu rho freq u i) +
        ((rho * freq ^ 2 : ℝ) : ℂ) • sPart lam mu rho freq u i = 0) := by
  set c : ℂ := ((rho * freq ^ 2 : ℝ) : ℂ) with hcdef
  have hc' : c ≠ 0 := by rw [hcdef]; exact_mod_cast hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i
    have h := congrFun hu i
    simp only [LS, Pi.zero_apply] at h
    have hl := lapS_eq u i
    apply smul_right_injective Sm hc'
    simp only [Pi.add_apply, pPart, sPart, smul_add, smul_smul]
    rw [mul_div_cancel₀ _ hc', mul_div_cancel₀ _ hc']
    rw [hl] at h
    rw [← hcdef] at h
    push_cast at h ⊢
    linear_combination (norm := module) h
  · exact curlS_grad _ _
  · have : sPart lam mu rho freq u = fun i => ((mu : ℂ) / c) • curlS (curlS u) i := rfl
    rw [this]
    simp only [divS, map_smul, ← smul_add]
    have := divS_curlS (curlS u)
    simp only [divS] at this
    rw [this, smul_zero]
  · intro i
    have h0 := divS_LS lam mu rho freq u
    rw [hu] at h0
    have hz : divS (0 : SmV) = 0 := by simp [divS]
    rw [hz] at h0
    simp only [pPart, lapS_smul, ← D_lapS]
    have := congrArg (fun f => (-((lam + 2 * mu : ℝ) : ℂ) / c) • D i f) h0
    simp only [map_add, map_smul, smul_zero, map_zero] at this
    rw [← hcdef] at this h0 ⊢
    linear_combination (norm := module) (-1 : ℂ) • this
  · intro i
    have h0 : ∀ j, (mu : ℂ) • lapS (curlS u j) + c • curlS u j = 0 := by
      intro j
      rw [← curlS_LS, hu, curlS_zero]
    have hfun : (fun j => (mu : ℂ) • lapS (curlS u j) + c • curlS u j) = (0 : SmV) :=
      funext h0
    have key := curlS_comb (mu : ℂ) c (fun j => lapS (curlS u j)) (curlS u) i
    rw [hfun, curlS_zero, curlS_lapS] at key
    simp only [sPart, lapS_smul]
    rw [smul_comm, smul_comm c, ← smul_add, ← key, smul_zero]

/-- **Converse (superposition of P and S waves).** If `u_P` is curl-free with
`(λ+2μ) Δu_P + ρϖ² u_P = 0` and `u_S` is divergence-free with `μ Δu_S + ρϖ² u_S = 0`, then
`u_P + u_S` solves the Navier–Lamé equation `L u = 0`. -/
theorem navierLame_of_PS (lam mu rho freq : ℝ) (uP uS : SmV) (hP : curlS uP = 0)
    (hS : divS uS = 0)
    (hPh : ∀ i, ((lam + 2 * mu : ℝ) : ℂ) • lapS (uP i) + ((rho * freq ^ 2 : ℝ) : ℂ) • uP i = 0)
    (hSh : ∀ i, (mu : ℂ) • lapS (uS i) + ((rho * freq ^ 2 : ℝ) : ℂ) • uS i = 0) :
    LS lam mu rho freq (uP + uS) = 0 := by
  funext i
  have hlP := lapS_eq uP i
  rw [hP] at hlP
  have hcc : curlS (0 : SmV) i = 0 := curlS_zero i
  rw [hcc, sub_zero] at hlP
  have hdiv : divS (uP + uS) = divS uP := by
    simp only [divS, Pi.add_apply, map_add] at hS ⊢
    rw [show D 0 (uP 0) + D 0 (uS 0) + (D 1 (uP 1) + D 1 (uS 1)) + (D 2 (uP 2) + D 2 (uS 2)) =
      (D 0 (uP 0) + D 1 (uP 1) + D 2 (uP 2)) + (D 0 (uS 0) + D 1 (uS 1) + D 2 (uS 2)) by abel,
      hS, add_zero]
  have h1 := hPh i
  have h2 := hSh i
  simp only [LS, Pi.add_apply, Pi.zero_apply, lapS_add, hdiv, ← hlP]
  push_cast at h1 h2 ⊢
  linear_combination (norm := module) h1 + h2

/-- **Physical form of the decoupling.** For `μ > 0`, `λ + μ > 0`, `ρ > 0`, `ϖ > 0`, every smooth
solution of `L u = 0` splits as `u = u_P + u_S` with `∇×u_P = 0`, `∇·u_S = 0`,
`Δu_P + k_P² u_P = 0` and `Δu_S + k_S² u_S = 0`, where `k_P < k_S`. -/
theorem navierLame_PS_decoupling_kP_kS (lam mu rho freq : ℝ) (hμ : 0 < mu) (hlm : 0 < lam + mu)
    (hρ : 0 < rho) (hϖ : 0 < freq) (u : SmV) (hu : LS lam mu rho freq u = 0) :
    u = pPart lam mu rho freq u + sPart lam mu rho freq u ∧
      curlS (pPart lam mu rho freq u) = 0 ∧ divS (sPart lam mu rho freq u) = 0 ∧
      (∀ i, lapS (pPart lam mu rho freq u i) +
        ((kP lam mu rho freq ^ 2 : ℝ) : ℂ) • pPart lam mu rho freq u i = 0) ∧
      (∀ i, lapS (sPart lam mu rho freq u i) +
        ((kS mu rho freq ^ 2 : ℝ) : ℂ) • sPart lam mu rho freq u i = 0) ∧
      kP lam mu rho freq < kS mu rho freq := by
  have hP : 0 < lam + 2 * mu := by linarith
  have hc : rho * freq ^ 2 ≠ 0 := by positivity
  obtain ⟨h1, h2, h3, h4, h5⟩ := navierLame_PS_decoupling lam mu rho freq hc u hu
  refine ⟨h1, h2, h3, fun i => ?_, fun i => ?_, kP_lt_kS hμ hlm hρ hϖ⟩
  · have h := congrArg (fun f => (((lam + 2 * mu : ℝ) : ℂ))⁻¹ • f) (h4 i)
    simp only [smul_zero, smul_add, smul_smul] at h
    rw [kP_sq hρ.le hP]
    have hne : ((lam + 2 * mu : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    rw [inv_mul_cancel₀ hne, one_smul] at h
    rw [← h]
    congr 1
    congr 1
    push_cast
    field_simp
  · have h := congrArg (fun f => ((mu : ℂ))⁻¹ • f) (h5 i)
    simp only [smul_zero, smul_add, smul_smul] at h
    rw [kS_sq hρ.le hμ]
    have hne : (mu : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    rw [inv_mul_cancel₀ hne, one_smul] at h
    rw [← h]
    congr 1
    congr 1
    push_cast
    field_simp

/-! ### Section 6: the elastic (Kupradze) Green tensor solves Navier–Lamé off the origin

The algebra is done once, over any `ℂ`-module with three commuting derivations, then instantiated
on smooth fields on `ℝ³ \ {0}` (made total by the value `0` at the origin), where the outgoing
Helmholtz Green function `Φ_k(x) = e^{ik|x|}/(4π|x|)` lives. -/

section GreenAlgebra

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Laplacian `Σⱼ DⱼDⱼ` of three derivations, as a linear map. -/
def aLap (D : Fin 3 → M →ₗ[ℂ] M) : M →ₗ[ℂ] M :=
  D 0 ∘ₗ D 0 + D 1 ∘ₗ D 1 + D 2 ∘ₗ D 2

/-- Divergence `Σᵢ Dᵢ uᵢ`. -/
def aDiv (D : Fin 3 → M →ₗ[ℂ] M) (u : Fin 3 → M) : M := D 0 (u 0) + D 1 (u 1) + D 2 (u 2)

/-- Navier–Lamé operator `μ Δu + (λ+μ) ∇(∇·u) + ρϖ² u` for three derivations. -/
def aL (D : Fin 3 → M →ₗ[ℂ] M) (lam mu rho freq : ℝ) (u : Fin 3 → M) : Fin 3 → M := fun i =>
  (mu : ℂ) • aLap D (u i) + ((lam + mu : ℝ) : ℂ) • D i (aDiv D u) +
    ((rho * freq ^ 2 : ℝ) : ℂ) • u i

/-- Scaled Green column `Ĝⱼ = ρϖ² μ Gⱼ`: `(Ĝⱼ)ᵢ = ρϖ² δᵢⱼ φ_S + μ ∂ᵢ∂ⱼ(φ_S − φ_P)`. -/
def aGreenHat (D : Fin 3 → M →ₗ[ℂ] M) (mu rho freq : ℝ) (φS φP : M) (j : Fin 3) :
    Fin 3 → M := fun i =>
  (if i = j then ((rho * freq ^ 2 : ℝ) : ℂ) else 0) • φS + (mu : ℂ) • D i (D j (φS - φP))

theorem aLap_apply (D : Fin 3 → M →ₗ[ℂ] M) (f : M) :
    aLap D f = D 0 (D 0 f) + D 1 (D 1 f) + D 2 (D 2 f) := rfl

theorem aLap_D (D : Fin 3 → M →ₗ[ℂ] M) (hD : ∀ i j f, D i (D j f) = D j (D i f)) (i : Fin 3)
    (f : M) : aLap D (D i f) = D i (aLap D f) := by
  have h : ∀ k, D i (D k (D k f)) = D k (D k (D i f)) := fun k => by rw [hD i k, hD i k]
  simp only [aLap_apply, map_add, h]

theorem aDiv_aGreenHat (D : Fin 3 → M →ₗ[ℂ] M) (mu rho freq : ℝ) (φS φP : M) (j : Fin 3) :
    aDiv D (aGreenHat D mu rho freq φS φP j) =
      ((rho * freq ^ 2 : ℝ) : ℂ) • D j φS + (mu : ℂ) • aLap D (D j (φS - φP)) := by
  fin_cases j <;> simp [aDiv, aGreenHat, aLap_apply, map_add, map_smul] <;> module

theorem aL_smul (D : Fin 3 → M →ₗ[ℂ] M) (lam mu rho freq : ℝ) (a : ℂ) (u : Fin 3 → M)
    (i : Fin 3) :
    aL D lam mu rho freq (fun k => a • u k) i = a • aL D lam mu rho freq u i := by
  simp only [aL, aDiv, map_add, map_smul]
  module

/-- **Algebraic core of the Kupradze Green tensor.** For three commuting derivations, if
`μ Δφ_S + ρϖ² φ_S = 0` and `(λ+2μ) Δφ_P + ρϖ² φ_P = 0`, every scaled column
`(Ĝⱼ)ᵢ = ρϖ² δᵢⱼ φ_S + μ ∂ᵢ∂ⱼ(φ_S − φ_P)` solves the Navier–Lamé equation `L Ĝⱼ = 0`. -/
theorem aL_aGreenHat (D : Fin 3 → M →ₗ[ℂ] M) (hD : ∀ i j f, D i (D j f) = D j (D i f))
    (lam mu rho freq : ℝ) {φS φP : M}
    (hS : (mu : ℂ) • aLap D φS + ((rho * freq ^ 2 : ℝ) : ℂ) • φS = 0)
    (hP : ((lam + 2 * mu : ℝ) : ℂ) • aLap D φP + ((rho * freq ^ 2 : ℝ) : ℂ) • φP = 0)
    (i j : Fin 3) : aL D lam mu rho freq (aGreenHat D mu rho freq φS φP j) i = 0 := by
  have hDD : ∀ f, aLap D (D i (D j f)) = D i (D j (aLap D f)) := fun f => by
    rw [aLap_D D hD, aLap_D D hD]
  have hS' := congrArg (fun f => D i (D j f)) hS
  have hP' := congrArg (fun f => D i (D j f)) hP
  simp only [map_add, map_smul, map_zero] at hS' hP'
  push_cast at hS hP hS' hP'
  have e1 : aLap D (aGreenHat D mu rho freq φS φP j i) =
      (if i = j then (rho : ℂ) * (freq : ℂ) ^ 2 else 0) • aLap D φS +
        (mu : ℂ) • D i (D j (aLap D φS)) - (mu : ℂ) • D i (D j (aLap D φP)) := by
    simp only [aGreenHat, map_add, map_smul, hDD, map_sub, smul_sub]
    push_cast
    module
  have e2 : D i (aDiv D (aGreenHat D mu rho freq φS φP j)) =
      ((rho : ℂ) * (freq : ℂ) ^ 2) • D i (D j φS) + (mu : ℂ) • D i (D j (aLap D φS)) -
        (mu : ℂ) • D i (D j (aLap D φP)) := by
    rw [aDiv_aGreenHat, aLap_D D hD]
    simp only [map_add, map_smul, map_sub, smul_sub]
    push_cast
    module
  have e3 : aGreenHat D mu rho freq φS φP j i =
      (if i = j then (rho : ℂ) * (freq : ℂ) ^ 2 else 0) • φS + (mu : ℂ) • D i (D j φS) -
        (mu : ℂ) • D i (D j φP) := by
    simp only [aGreenHat, map_sub, smul_sub]
    push_cast
    module
  simp only [aL]
  rw [e1, e2, e3]
  push_cast
  linear_combination (norm := module)
    (if i = j then (rho : ℂ) * (freq : ℂ) ^ 2 else 0) • hS +
      ((lam : ℂ) + 2 * (mu : ℂ)) • hS' - (mu : ℂ) • hP'

end GreenAlgebra

open Filter Topology
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (helmholtzGreen3D)
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation (greenScalar greenH1 greenH1Deriv
  greenFDeriv1 greenFDeriv2 hasFDerivAt_helmholtzGreen3D hasFDerivAt_greenFDeriv1
  helmholtz_green3D_away_zero innerCLM_apply_apply csmulRight_apply)

/-- Punctured space `ℝ³ \ {0}`. -/
def punct : Set R3 := {x | x ≠ 0}

theorem isOpen_punct : IsOpen punct := isOpen_ne

theorem punct_mem_nhds {x : R3} (hx : x ≠ 0) : punct ∈ 𝓝 x := isOpen_punct.mem_nhds hx

/-- `∂ⱼ` only sees the germ. -/
theorem pd_congr {f g : R3 → ℂ} {x : R3} (h : f =ᶠ[𝓝 x] g) (j : Fin 3) : pd j f x = pd j g x := by
  simp only [pd, h.fderiv_eq]

theorem pd_eventuallyEq {f g : R3 → ℂ} {x : R3} (h : f =ᶠ[𝓝 x] g) (j : Fin 3) :
    pd j f =ᶠ[𝓝 x] pd j g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact pd_congr hy j

/-- `∂ᵢ∂ⱼ f(x) = D²f(x)(eᵢ, eⱼ)` once `Df` is differentiable at `x`. -/
theorem pd_pd_eq {f : R3 → ℂ} {x : R3} (hd : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Fin 3) :
    pd i (pd j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) := by
  change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ)) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem differentiableAt_fderiv_of_contDiffAt {f : R3 → ℂ} {x : R3}
    (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

/-- Mixed partials commute at a point of smoothness. -/
theorem pd_comm_of_contDiffAt {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  rw [pd_pd_eq hd, pd_pd_eq hd]
  exact ContDiffAt.isSymmSndFDerivAt (n := ∞) hf (by simp) _ _

/-- Fields smooth on `ℝ³ \ {0}` and vanishing at `0`, as a `ℂ`-submodule. -/
def smoothOffZero : Submodule ℂ (R3 → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ f punct ∧ f 0 = 0}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, by simp [hf.2, hg.2]⟩
  zero_mem' := ⟨contDiffOn_const, rfl⟩
  smul_mem' c f hf := ⟨contDiffOn_const.smul hf.1, by simp [hf.2]⟩

/-- The type of fields smooth off the origin. -/
abbrev SmO := ↥smoothOffZero

theorem SmO.zero_apply (f : SmO) : (f : R3 → ℂ) 0 = 0 := f.2.2

theorem SmO.contDiffAt (f : SmO) {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (f : R3 → ℂ) x :=
  f.2.1.contDiffAt (punct_mem_nhds hx)

theorem SmO.differentiableAt (f : SmO) {x : R3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (f : R3 → ℂ) x :=
  (f.contDiffAt hx).differentiableAt (by simp)

/-- `∂ⱼ` off the origin, set to `0` at the origin. -/
def pdO (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := if x = 0 then 0 else pd j f x

theorem pdO_of_ne {x : R3} (hx : x ≠ 0) (j : Fin 3) (f : R3 → ℂ) : pdO j f x = pd j f x := by
  simp [pdO, hx]

theorem pdO_eventuallyEq {x : R3} (hx : x ≠ 0) (j : Fin 3) (f : R3 → ℂ) :
    pdO j f =ᶠ[𝓝 x] pd j f := by
  filter_upwards [punct_mem_nhds hx] with y hy
  exact pdO_of_ne hy j f

theorem contDiffOn_pdO (f : SmO) (j : Fin 3) : ContDiffOn ℝ ∞ (pdO j f) punct := by
  have h := (f.2.1.fderiv_of_isOpen isOpen_punct (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := EuclideanSpace.single j (1 : ℝ)))
  refine h.congr fun y hy => ?_
  exact pdO_of_ne hy j f

/-- `∂ⱼ` as a `ℂ`-linear map on fields smooth off the origin. -/
def DO (j : Fin 3) : SmO →ₗ[ℂ] SmO where
  toFun f := ⟨pdO j f, contDiffOn_pdO f j, by simp [pdO]⟩
  map_add' f g := by
    ext x
    by_cases hx : x = 0
    · simp [pdO, hx]
    · simp only [Submodule.coe_add, Pi.add_apply, pdO_of_ne hx, pd]
      rw [fderiv_add (f.differentiableAt hx) (g.differentiableAt hx)]
      rfl
  map_smul' c f := by
    ext x
    by_cases hx : x = 0
    · simp [pdO, hx]
    · simp only [Submodule.coe_smul, Pi.smul_apply, pdO_of_ne hx, pd, RingHom.id_apply]
      rw [fderiv_const_smul (f.differentiableAt hx)]
      rfl

theorem coe_DO (j : Fin 3) (f : SmO) : ((DO j f : SmO) : R3 → ℂ) = pdO j f := rfl

theorem coe_DO_of_ne {x : R3} (hx : x ≠ 0) (j : Fin 3) (f : SmO) :
    ((DO j f : SmO) : R3 → ℂ) x = pd j f x := pdO_of_ne hx j f

theorem coe_DO_DO_of_ne {x : R3} (hx : x ≠ 0) (i j : Fin 3) (f : SmO) :
    ((DO i (DO j f) : SmO) : R3 → ℂ) x = pd i (pd j f) x := by
  rw [coe_DO_of_ne hx, coe_DO]
  exact pd_congr (pdO_eventuallyEq hx j f) i

/-- Mixed partials commute on fields smooth off the origin. -/
theorem DO_comm (i j : Fin 3) (f : SmO) : DO i (DO j f) = DO j (DO i f) := by
  ext x
  by_cases hx : x = 0
  · simp [coe_DO, pdO, hx]
  · rw [coe_DO_DO_of_ne hx, coe_DO_DO_of_ne hx]
    exact pd_comm_of_contDiffAt (f.contDiffAt hx) i j

/-- On `ℝ³ \ {0}`, `aLap DO` is Mathlib's Laplacian. -/
theorem coe_aLap_DO_of_ne {x : R3} (hx : x ≠ 0) (f : SmO) :
    ((aLap DO f : SmO) : R3 → ℂ) x = Laplacian.laplacian (f : R3 → ℂ) x := by
  have hd := differentiableAt_fderiv_of_contDiffAt (f.contDiffAt hx)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [aLap_apply, Submodule.coe_add, Pi.add_apply, coe_DO_DO_of_ne hx, pd_pd_eq hd,
    iteratedFDeriv_two_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-! #### The outgoing Helmholtz Green function as a field smooth off the origin -/

theorem contDiffAt_helmholtzGreen3D (k : ℝ) {x : R3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (helmholtzGreen3D k) x := by
  have hn : ContDiffAt ℝ ∞ (fun z : R3 => ‖z‖) x := contDiffAt_norm ℝ hx
  have hc : ContDiffAt ℝ ∞ (fun z : R3 => ((‖z‖ : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hn
  have hnum : ContDiffAt ℝ ∞
      (fun z : R3 => Complex.exp (Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ))) x :=
    (contDiffAt_const.mul hc).cexp
  have hden : ContDiffAt ℝ ∞ (fun z : R3 => ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul hn)
  have hne : ((4 * Real.pi * ‖x‖ : ℝ) : ℂ) ≠ 0 := by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact_mod_cast (by positivity : (4 * Real.pi * ‖x‖ : ℝ) ≠ 0)
  have h := hnum.mul (hden.inv hne)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [helmholtzGreen3D, div_eq_mul_inv]

theorem helmholtzGreen3D_zero (k : ℝ) : helmholtzGreen3D k 0 = 0 := by
  simp [helmholtzGreen3D]

/-- `Φ_k(x) = e^{ik|x|}/(4π|x|)` as a field smooth off the origin. -/
def greenO (k : ℝ) : SmO :=
  ⟨helmholtzGreen3D k, fun _ hx => (contDiffAt_helmholtzGreen3D k hx).contDiffWithinAt,
    helmholtzGreen3D_zero k⟩

/-- `(Δ + k²) Φ_k = 0` on `ℝ³ \ {0}`, in the module `SmO`. -/
theorem helmholtz_greenO (k : ℝ) :
    aLap DO (greenO k) + ((k ^ 2 : ℝ) : ℂ) • greenO k = 0 := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp [SmO.zero_apply]
  · simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      coe_aLap_DO_of_ne hx, ZeroMemClass.coe_zero, Pi.zero_apply, smul_eq_mul]
    have h := helmholtz_green3D_away_zero k hx
    push_cast
    exact h

/-! #### The elastic Green tensor -/

/-- **Kupradze's elastic Green tensor** (outgoing), column `j`, component `i`:
`G_{ij}(x) = (1/μ) Φ_{k_S}(x) δ_{ij} + (1/(ρϖ²)) ∂ᵢ∂ⱼ(Φ_{k_S} − Φ_{k_P})(x)`, with
`Φ_k(x) = e^{ik|x|}/(4π|x|)`. -/
def elasticGreen (lam mu rho freq : ℝ) (j : Fin 3) : VField := fun i x =>
  (if i = j then ((mu : ℂ))⁻¹ * helmholtzGreen3D (kS mu rho freq) x else 0) +
    (((rho * freq ^ 2 : ℝ) : ℂ))⁻¹ *
      (pd i (pd j (helmholtzGreen3D (kS mu rho freq))) x -
        pd i (pd j (helmholtzGreen3D (kP lam mu rho freq))) x)

/-- `navierLame` at `x` only sees the germs of the components at `x`. -/
theorem navierLame_congr (lam mu rho freq : ℝ) {u v : VField} {x : R3}
    (h : ∀ i, u i =ᶠ[𝓝 x] v i) (i : Fin 3) :
    navierLame lam mu rho freq u i x = navierLame lam mu rho freq v i x := by
  have hdiv : div u =ᶠ[𝓝 x] div v := by
    have h0 := pd_eventuallyEq (h 0) 0
    have h1 := pd_eventuallyEq (h 1) 1
    have h2 := pd_eventuallyEq (h 2) 2
    filter_upwards [h0, h1, h2] with y y0 y1 y2
    simp only [div, Fin.sum_univ_three, y0, y1, y2]
  simp only [navierLame, lap, Fin.sum_univ_three,
    pd_congr (pd_eventuallyEq (h i) 0) 0, pd_congr (pd_eventuallyEq (h i) 1) 1,
    pd_congr (pd_eventuallyEq (h i) 2) 2, pd_congr hdiv i, (h i).eq_of_nhds]

/-- On `ℝ³ \ {0}`, `aL DO` is the pointwise Navier–Lamé operator. -/
theorem coe_aL_DO_of_ne (lam mu rho freq : ℝ) {x : R3} (hx : x ≠ 0) (u : Fin 3 → SmO)
    (i : Fin 3) :
    ((aL DO lam mu rho freq u i : SmO) : R3 → ℂ) x =
      navierLame lam mu rho freq (fun k => (u k : R3 → ℂ)) i x := by
  have hdiv : ((aDiv DO u : SmO) : R3 → ℂ) =ᶠ[𝓝 x] div (fun k => (u k : R3 → ℂ)) := by
    filter_upwards [punct_mem_nhds hx] with y hy
    simp only [aDiv, Submodule.coe_add, Pi.add_apply, coe_DO_of_ne hy, div, Fin.sum_univ_three]
  simp only [aL, aLap_apply, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, coe_DO_DO_of_ne hx]
  simp only [coe_DO_of_ne hx, pd_congr hdiv i, navierLame, lap, Fin.sum_univ_three]

/-- **The elastic Green tensor solves the Navier–Lamé equation off the source point.** For
`μ > 0`, `λ + μ > 0`, `ρ > 0`, `ϖ > 0`, every column `Gⱼ` of Kupradze's tensor satisfies
`μ ΔGⱼ + (λ+μ) ∇(∇·Gⱼ) + ρϖ² Gⱼ = 0` at every `x ≠ 0`. -/
theorem navierLame_elasticGreen (lam mu rho freq : ℝ) (hμ : 0 < mu) (hlm : 0 < lam + mu)
    (hρ : 0 < rho) (hϖ : 0 < freq) (j i : Fin 3) {x : R3} (hx : x ≠ 0) :
    navierLame lam mu rho freq (elasticGreen lam mu rho freq j) i x = 0 := by
  have hP : 0 < lam + 2 * mu := by linarith
  have hc : (rho * freq ^ 2 : ℝ) ≠ 0 := by positivity
  set c : ℂ := ((rho * freq ^ 2 : ℝ) : ℂ) with hcdef
  have hc' : c ≠ 0 := by rw [hcdef]; exact_mod_cast hc
  have hμ' : (mu : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  set φS := greenO (kS mu rho freq)
  set φP := greenO (kP lam mu rho freq)
  -- Helmholtz equations in the form required by `aL_aGreenHat`
  have hS : (mu : ℂ) • aLap DO φS + c • φS = 0 := by
    have h := congrArg (fun f => (mu : ℂ) • f) (helmholtz_greenO (kS mu rho freq))
    simp only [smul_add, smul_zero, smul_smul] at h
    rw [← h, kS_sq hρ.le hμ]
    congr 2
    rw [hcdef]; push_cast; field_simp
  have hPh : ((lam + 2 * mu : ℝ) : ℂ) • aLap DO φP + c • φP = 0 := by
    have h := congrArg (fun f => ((lam + 2 * mu : ℝ) : ℂ) • f)
      (helmholtz_greenO (kP lam mu rho freq))
    simp only [smul_add, smul_zero, smul_smul] at h
    rw [← h, kP_sq hρ.le hP]
    have hne : ((lam + 2 * mu : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    congr 2
    rw [hcdef]; push_cast at hne ⊢; field_simp
  -- the column as a field smooth off the origin
  set G : Fin 3 → SmO := fun k => ((mu : ℂ) * c)⁻¹ • aGreenHat DO mu rho freq φS φP j k
  have hG : aL DO lam mu rho freq G i = 0 := by
    rw [aL_smul, aL_aGreenHat DO DO_comm lam mu rho freq hS hPh, smul_zero]
  have hev : ∀ k, (G k : R3 → ℂ) =ᶠ[𝓝 x] elasticGreen lam mu rho freq j k := by
    intro k
    filter_upwards [punct_mem_nhds hx] with y hy
    simp only [G, aGreenHat, Submodule.coe_smul, Submodule.coe_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, map_sub, Submodule.coe_sub, Pi.sub_apply,
      coe_DO_DO_of_ne hy, elasticGreen, φS, φP, greenO]
    simp only [hcdef]
    have hc2 : ((rho * freq ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
    split_ifs
    · field_simp
    · field_simp; ring
  rw [← navierLame_congr lam mu rho freq hev, ← coe_aL_DO_of_ne lam mu rho freq hx, hG]
  rfl

/-! ### Section 7: far field of the elastic Green tensor and P/S polarization -/

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (norm_helmholtzGreen3D)

/-- Off the origin, the second partials of `Φ_k` are the explicit Hessian `greenFDeriv2`. -/
theorem pd_pd_helmholtzGreen3D (k : ℝ) {z : R3} (hz : z ≠ 0) (i j : Fin 3) :
    pd i (pd j (helmholtzGreen3D k)) z =
      greenFDeriv2 k z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hev : fderiv ℝ (helmholtzGreen3D k) =ᶠ[𝓝 z] greenFDeriv1 k := by
    filter_upwards [punct_mem_nhds hz] with y hy
    exact (hasFDerivAt_helmholtzGreen3D k hy).fderiv
  have h2 := (hasFDerivAt_greenFDeriv1 k hz).congr_of_eventuallyEq hev
  rw [pd_pd_eq h2.differentiableAt, h2.fderiv]

/-- Remainder of the far-field expansion of `∂ᵢ∂ⱼΦ_k`:
`R_{ij}(z) = Φ_k(z) [δᵢⱼ (ik/r − 1/r²) + ẑᵢẑⱼ (−3ik/r + 3/r²)]`, `r = |z|`. -/
def greenRem (k : ℝ) (z : R3) (i j : Fin 3) : ℂ :=
  helmholtzGreen3D k z *
    ((if i = j then (1 : ℂ) else 0) * (I * (k : ℂ) / (‖z‖ : ℂ) - 1 / (‖z‖ : ℂ) ^ 2) +
      ((z i * z j / ‖z‖ ^ 2 : ℝ) : ℂ) * (-3 * I * (k : ℂ) / (‖z‖ : ℂ) + 3 / (‖z‖ : ℂ) ^ 2))

/-- **Exact second-derivative expansion of `Φ_k`**: for `z ≠ 0`,
`∂ᵢ∂ⱼΦ_k(z) = −k² ẑᵢẑⱼ Φ_k(z) + R_{ij}(z)`. -/
theorem pd_pd_helmholtzGreen3D_eq (k : ℝ) {z : R3} (hz : z ≠ 0) (i j : Fin 3) :
    pd i (pd j (helmholtzGreen3D k)) z =
      -((k : ℂ) ^ 2) * ((z i * z j / ‖z‖ ^ 2 : ℝ) : ℂ) * helmholtzGreen3D k z +
        greenRem k z i j := by
  rw [pd_pd_helmholtzGreen3D k hz]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [greenFDeriv2, add_apply, FunLike.coe_smul, Pi.smul_apply, csmulRight_apply,
    innerCLM_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul, greenH1, greenH1Deriv, greenRem]
  rw [show greenScalar k ‖z‖ = helmholtzGreen3D k z from rfl]
  by_cases hij : i = j
  · subst hij
    simp only [PiLp.single_apply, ite_true]
    push_cast
    field_simp
    ring
  · simp only [PiLp.single_apply, Ne.symm hij, hij, ite_false]
    push_cast
    field_simp
    ring

theorem abs_apply_le_norm (z : R3) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  have h : z i ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq' h (norm_nonneg z) |>.2 |> fun h2 =>
    abs_le.mpr ⟨(abs_le_of_sq_le_sq' h (norm_nonneg z)).1, h2⟩

/-- **Explicit `O(r⁻²)` bound on the remainder**: `|R_{ij}(z)| ≤ (|k| + 1)/(π|z|²)` for
`|z| ≥ 1`. -/
theorem norm_greenRem_le (k : ℝ) {z : R3} (hz : 1 ≤ ‖z‖) (i j : Fin 3) :
    ‖greenRem k z i j‖ ≤ (|k| + 1) / (Real.pi * ‖z‖ ^ 2) := by
  have hr0 : 0 < ‖z‖ := by linarith
  have hA : ‖(if i = j then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have hB : ‖((z i * z j / ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ‖z‖ ^ 2), div_le_one (by positivity)]
    calc |z i| * |z j| ≤ ‖z‖ * ‖z‖ :=
          mul_le_mul (abs_apply_le_norm z i) (abs_apply_le_norm z j) (abs_nonneg _) hr0.le
      _ = ‖z‖ ^ 2 := by ring
  have hinv : 1 / ‖z‖ ^ 2 ≤ 1 / ‖z‖ := one_div_le_one_div_of_le hr0 (by nlinarith)
  have hX : ‖I * (k : ℂ) / (‖z‖ : ℂ) - 1 / (‖z‖ : ℂ) ^ 2‖ ≤ (|k| + 1) / ‖z‖ := by
    calc _ ≤ ‖I * (k : ℂ) / (‖z‖ : ℂ)‖ + ‖1 / (‖z‖ : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = |k| / ‖z‖ + 1 / ‖z‖ ^ 2 := by
          simp [Complex.norm_real]
      _ ≤ (|k| + 1) / ‖z‖ := by rw [add_div]; linarith
  have hY : ‖-3 * I * (k : ℂ) / (‖z‖ : ℂ) + 3 / (‖z‖ : ℂ) ^ 2‖ ≤ 3 * ((|k| + 1) / ‖z‖) := by
    calc _ ≤ ‖-3 * I * (k : ℂ) / (‖z‖ : ℂ)‖ + ‖3 / (‖z‖ : ℂ) ^ 2‖ := norm_add_le _ _
      _ = 3 * (|k| / ‖z‖) + 3 * (1 / ‖z‖ ^ 2) := by
          simp [Complex.norm_real]
          ring
      _ ≤ 3 * ((|k| + 1) / ‖z‖) := by rw [add_div]; linarith
  have hsum : ‖(if i = j then (1 : ℂ) else 0) * (I * (k : ℂ) / (‖z‖ : ℂ) - 1 / (‖z‖ : ℂ) ^ 2) +
      ((z i * z j / ‖z‖ ^ 2 : ℝ) : ℂ) * (-3 * I * (k : ℂ) / (‖z‖ : ℂ) + 3 / (‖z‖ : ℂ) ^ 2)‖ ≤
      4 * ((|k| + 1) / ‖z‖) := by
    calc _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * ((|k| + 1) / ‖z‖) + 1 * (3 * ((|k| + 1) / ‖z‖)) := by gcongr
      _ = _ := by ring
  rw [greenRem, norm_mul, norm_helmholtzGreen3D]
  calc (4 * Real.pi * ‖z‖)⁻¹ * ‖_‖ ≤ (4 * Real.pi * ‖z‖)⁻¹ * (4 * ((|k| + 1) / ‖z‖)) := by
        gcongr
    _ = (|k| + 1) / (Real.pi * ‖z‖ ^ 2) := by field_simp

/-- Longitudinal (P) far-field polarization matrix `ω ωᵀ`. -/
def longProj (v : R3) (i j : Fin 3) : ℝ := v i * v j

/-- Transverse (S) far-field polarization matrix `I − ω ωᵀ`. -/
def transProj (v : R3) (i j : Fin 3) : ℝ := (if i = j then 1 else 0) - v i * v j

/-- **Far field of the elastic Green tensor, with explicit remainder.** For `μ > 0`, `λ + μ > 0`,
`ρ > 0`, `ϖ > 0` and `|z| ≥ 1`, with `r = |z|`, `ẑ = z/r`:
`G_{ij}(z) = C_P ẑᵢẑⱼ e^{ik_P r}/r + C_S (δᵢⱼ − ẑᵢẑⱼ) e^{ik_S r}/r + E_{ij}(z)` with
`C_P = 1/(4π(λ+2μ))`, `C_S = 1/(4πμ)` (`farFieldConst`) and
`|E_{ij}(z)| ≤ (k_P + k_S + 2)/(πρϖ² r²)`. -/
theorem elasticGreen_farField (lam mu rho freq : ℝ) (hμ : 0 < mu) (hlm : 0 < lam + mu)
    (hρ : 0 < rho) (hϖ : 0 < freq) (j i : Fin 3) {z : R3} (hz : 1 ≤ ‖z‖) :
    ‖elasticGreen lam mu rho freq j i z -
        ((farFieldConst lam mu .P : ℂ) * (longProj (‖z‖⁻¹ • z) i j : ℂ) *
            Complex.exp (I * (kP lam mu rho freq : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ) +
          (farFieldConst lam mu .S : ℂ) * (transProj (‖z‖⁻¹ • z) i j : ℂ) *
            Complex.exp (I * (kS mu rho freq : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ))‖ ≤
      (kP lam mu rho freq + kS mu rho freq + 2) / (Real.pi * (rho * freq ^ 2) * ‖z‖ ^ 2) := by
  have hP : 0 < lam + 2 * mu := by linarith
  have hr0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hr0
  have hc : 0 < rho * freq ^ 2 := by positivity
  have hzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hμC : (mu : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hPC : ((lam : ℂ) + 2 * (mu : ℂ)) ≠ 0 := by exact_mod_cast hP.ne'
  have hcC : ((rho : ℂ) * (freq : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hc.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hρC : (rho : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hϖC : (freq : ℂ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have hPC' : (mu : ℂ) * 2 + (lam : ℂ) ≠ 0 := by
    rw [show (mu : ℂ) * 2 + (lam : ℂ) = (lam : ℂ) + 2 * (mu : ℂ) by ring]; exact hPC
  have hkS : ((kS mu rho freq : ℝ) : ℂ) ^ 2 = (rho : ℂ) * (freq : ℂ) ^ 2 / (mu : ℂ) := by
    have := kS_sq (freq := freq) hρ.le hμ
    exact_mod_cast this
  have hkP : ((kP lam mu rho freq : ℝ) : ℂ) ^ 2 =
      (rho : ℂ) * (freq : ℂ) ^ 2 / ((lam : ℂ) + 2 * (mu : ℂ)) := by
    have := kP_sq (lam := lam) (freq := freq) hρ.le hP
    exact_mod_cast this
  have key : elasticGreen lam mu rho freq j i z -
        ((farFieldConst lam mu .P : ℂ) * (longProj (‖z‖⁻¹ • z) i j : ℂ) *
            Complex.exp (I * (kP lam mu rho freq : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ) +
          (farFieldConst lam mu .S : ℂ) * (transProj (‖z‖⁻¹ • z) i j : ℂ) *
            Complex.exp (I * (kS mu rho freq : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ)) =
      (((rho * freq ^ 2 : ℝ) : ℂ))⁻¹ *
        (greenRem (kS mu rho freq) z i j - greenRem (kP lam mu rho freq) z i j) := by
    simp only [elasticGreen, pd_pd_helmholtzGreen3D_eq _ hz0, hkS, hkP, farFieldConst,
      longProj, transProj, PiLp.smul_apply, smul_eq_mul, helmholtzGreen3D]
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [key, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have h1 := norm_greenRem_le (kS mu rho freq) hz i j
  have h2 := norm_greenRem_le (kP lam mu rho freq) hz i j
  rw [abs_of_pos (kS_pos hρ hμ hϖ)] at h1
  rw [abs_of_pos (kP_pos hρ hP hϖ)] at h2
  calc (rho * freq ^ 2)⁻¹ * ‖greenRem (kS mu rho freq) z i j - greenRem (kP lam mu rho freq) z i j‖
      ≤ (rho * freq ^ 2)⁻¹ * ((kS mu rho freq + 1) / (Real.pi * ‖z‖ ^ 2) +
          (kP lam mu rho freq + 1) / (Real.pi * ‖z‖ ^ 2)) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by field_simp; ring

theorem norm_normalize {z : R3} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- **P polarization is longitudinal**: `(ω ωᵀ) p = (ω · p) ω`, i.e. parallel to `ω`. -/
theorem longProj_apply (v : R3) (p : Fin 3 → ℂ) (i : Fin 3) :
    ∑ j, (longProj v i j : ℂ) * p j = dotC v p * (v i : ℂ) := by
  simp only [longProj, dotC, Fin.sum_univ_three]
  push_cast
  ring

/-- **S polarization is transverse**: for a unit `ω`, `(I − ω ωᵀ) p ⊥ ω`. -/
theorem transProj_transverse {v : R3} (hv : ‖v‖ = 1) (p : Fin 3 → ℂ) :
    dotC v (fun i => ∑ j, (transProj v i j : ℂ) * p j) = 0 := by
  have hs : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by
    have := sum_sq_of_unit hv
    simp only [Fin.sum_univ_three] at this
    exact_mod_cast this
  simp only [transProj, dotC, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  push_cast
  linear_combination (-(v 0 : ℂ) * p 0 - (v 1 : ℂ) * p 1 - (v 2 : ℂ) * p 2) * hs

/-- **Far-field polarization of the elastic Green tensor.** For every source polarization `p`
and `|z| ≥ 1`, with `ẑ = z/|z|` (a unit vector),
`(G(z) p)ᵢ = C_P (e^{ik_P r}/r) (ẑ·p) ẑᵢ + C_S (e^{ik_S r}/r) (Π^⊥p)ᵢ + O(r⁻²)`, where the P
amplitude `(ẑ·p) ẑ` is parallel to `ẑ` and the S amplitude `Π^⊥p = (I − ẑẑᵀ)p` is orthogonal
to `ẑ`; the remainder is bounded entrywise by `(k_P + k_S + 2)/(πρϖ²|z|²)`. -/
theorem elasticGreen_farField_polarization (lam mu rho freq : ℝ) (hμ : 0 < mu)
    (hlm : 0 < lam + mu) (hρ : 0 < rho) (hϖ : 0 < freq) {z : R3} (hz : 1 ≤ ‖z‖) :
    ‖‖z‖⁻¹ • z‖ = 1 ∧
      (∀ p : Fin 3 → ℂ, ∀ i, ∑ j, (longProj (‖z‖⁻¹ • z) i j : ℂ) * p j =
        dotC (‖z‖⁻¹ • z) p * ((‖z‖⁻¹ • z) i : ℂ)) ∧
      (∀ p : Fin 3 → ℂ,
        dotC (‖z‖⁻¹ • z) (fun i => ∑ j, (transProj (‖z‖⁻¹ • z) i j : ℂ) * p j) = 0) ∧
      (∀ i j, ‖elasticGreen lam mu rho freq j i z -
        ((farFieldConst lam mu .P : ℂ) * (longProj (‖z‖⁻¹ • z) i j : ℂ) *
            Complex.exp (I * (kP lam mu rho freq : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ) +
          (farFieldConst lam mu .S : ℂ) * (transProj (‖z‖⁻¹ • z) i j : ℂ) *
            Complex.exp (I * (kS mu rho freq : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ))‖ ≤
        (kP lam mu rho freq + kS mu rho freq + 2) / (Real.pi * (rho * freq ^ 2) * ‖z‖ ^ 2)) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu := norm_normalize hz0
  exact ⟨hu, fun p i => longProj_apply _ p i, fun p => transProj_transverse hu p,
    fun i j => elasticGreen_farField lam mu rho freq hμ hlm hρ hϖ j i hz⟩

end MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D
