/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
# Elastic Navier–Lamé Tomography in `ℝ³` (Track E, rung E3)

PARTIAL — header to be completed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D

open Complex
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
  (mu : ℂ) * lap (u i) x + ((lam + mu : ℝ) : ℂ) * pd i (div u) x + ((rho * freq ^ 2 : ℝ) : ℂ) * u i x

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

end MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D
