/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Coulomb long-range scattering tomography in 3D (screened-Coulomb / Born model)

Units `ħ = m = 1`; Hamiltonian `H = -½Δ + V` on `ℝ³`, energy `k² / 2`, Coulomb tail
`V_C(x) = γ / |x|`. Fourier convention is Mathlib's `𝓕 f ξ = ∫ e^{-2πi⟨x, ξ⟩} f x dx`; the Born
amplitude at momentum transfer `q = k (θ' - θ)` is
`f_B[V](q) = -(1/2π) ∫ e^{-i⟨q, x⟩} V x dx = -(1/2π) 𝓕 V (q / 2π)` (`bornAmp`).

**Fidelity.** Coulomb wave functions (confluent hypergeometric) are not in Mathlib and the exact
Coulomb scattering amplitude is NOT constructed here. Every amplitude statement is about the
*screened* (Yukawa) model `γ e^{-μ|x|}/|x|` at Born level, and its `μ → 0⁺` limit. That limit is the
Rutherford amplitude `-γ / (2 k² sin²(Θ/2))`; the exact Coulomb amplitude differs from it only by a
(log-divergent) phase, so it is the *cross section* `|f|²`, not the phase, that this file matches.

## Main results

1. **Screening is necessary** (`not_integrable_coulomb`): the bare Coulomb potential is not
   integrable on `ℝ³` for `γ ≠ 0`, so its Born integral does not exist.
2. **Screened Born amplitude** (`bornAmp_screenedCoulomb`): exactly `-2γ / (|q|² + μ²)`, via the
   exact Yukawa Fourier transform `fourier_yukawaGreen3D` already on `main`.
3. **Rutherford limit and cross section** (`tendsto_bornAmp_screenedCoulomb`,
   `norm_sub_sq_eq_four_sin_sq`, `rutherford_crossSection`, `screened_crossSection`):
   `|f|² = (γ / (2 k² sin²(Θ/2)))²`, `cos Θ = ⟨θ, θ'⟩`; the sign of `γ` is invisible in `|f|²`
   (`norm_rutherfordAmp_neg`) but `|γ|` is recovered (`abs_charge_eq`).
4. **Dollard modified free dynamics** (`hasDerivAt_dollardPhase`, `hasDerivAt_dollardEvol`,
   `norm_dollardEvol`, `dollardEvol_eq_free_mul_log`, `not_tendsto_logPhase`): the Fourier-side
   phase `t|p|²/2 + (γ/|p|) log t` has time derivative `|p|²/2 + V_C(t p)` (classical Coulomb
   potential along the free trajectory), is unitary, and its log correction has no limit as
   `t → ∞` — free (unmodified) comparison dynamics cannot work.
5. **Cook dichotomy** (`integral_coulomb_ray`, `not_integrableOn_coulomb_ray`,
   `integrableOn_shortRange_ray`): `∫₁ᵀ V_C(s p) ds = (γ/|p|) log T` diverges, while any continuous
   `V` with `|V x| ≤ C (1 + |x|)^{-(1+ε)}` is integrable along every free ray.
6. **Short-range recovery in a Coulomb background** (`tendsto_bornAmp_screened_add`,
   `fourier_eq_of_coulombData`, `tendsto_charge`, `exists_unit_pair`, `coulomb_uniqueness`,
   `norm_recon_sub_le`): Born data of `screened + V_s` converge to `coulombData`; the charge is read
   off the forward peak `|q|² f → -2γ`; the short-range part is recovered by Rutherford subtraction
   on the Ewald ball `|ξ| ≤ k/π` with error `2πδ`; data at all energies determine `(γ, V_s)`.
7. Capstone `coulombLongRangeScatteringTomography3D`.

NOT ATTACKED: exact Coulomb wave functions / amplitude and its phase; existence and completeness
of Dollard wave operators on `L²`; exact (non-Born) short-range-plus-Coulomb scattering.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D

open MeasureTheory FourierTransform Filter Topology Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation (yukawaGreen3D fourier_yukawaGreen3D)

/-- Euclidean 3-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ## Potentials and Born amplitude -/

/-- Bare Coulomb potential `γ / |x|` (value `0` at `x = 0`). -/
def coulomb (γ : ℝ) (x : R3) : ℝ := γ / ‖x‖

/-- Screened Coulomb (Yukawa) potential `γ e^{-μ|x|} / |x|` (value `0` at `x = 0`). -/
def screenedCoulomb (γ μ : ℝ) (x : R3) : ℂ := ((γ * Real.exp (-μ * ‖x‖) / ‖x‖ : ℝ) : ℂ)

/-- Born amplitude at momentum transfer `q`: `-(1/2π) ∫ e^{-i⟨q,x⟩} V x dx`. -/
def bornAmp (V : R3 → ℂ) (q : R3) : ℂ :=
  -((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 V ((2 * Real.pi)⁻¹ • q)

/-- Rutherford amplitude `-2γ / |q|²` (the `μ → 0⁺` limit of the screened Born amplitude). -/
def rutherfordAmp (γ : ℝ) (q : R3) : ℂ := ((-2 * γ / ‖q‖ ^ 2 : ℝ) : ℂ)

/-- Coulomb-background data: Rutherford amplitude plus Born amplitude of the short-range part. -/
def coulombData (γ : ℝ) (Vs : R3 → ℂ) (q : R3) : ℂ := rutherfordAmp γ q + bornAmp Vs q

theorem screenedCoulomb_eq (γ μ : ℝ) (x : R3) :
    screenedCoulomb γ μ x = ((4 * Real.pi * γ : ℝ) : ℂ) * yukawaGreen3D μ x := by
  unfold screenedCoulomb yukawaGreen3D
  rw [← Complex.ofReal_mul]
  congr 1
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · field_simp

theorem fourier_const_mul (c : ℂ) (f : R3 → ℂ) (ξ : R3) :
    𝓕 (fun x => c * f x) ξ = c * 𝓕 f ξ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  congr 1
  ext x
  simp only [smul_eq_mul]
  ring

theorem fourier_add_of_integrable {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : R3) :
    𝓕 (f + g) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_add]
  · congr 1
    ext x
    simp [smul_add]
  · exact (Real.fourierIntegral_convergent_iff ξ).2 hf
  · exact (Real.fourierIntegral_convergent_iff ξ).2 hg

theorem fourier_sub_of_integrable {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : R3) :
    𝓕 (f - g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub]
  · congr 1
    ext x
    simp [smul_sub]
  · exact (Real.fourierIntegral_convergent_iff ξ).2 hf
  · exact (Real.fourierIntegral_convergent_iff ξ).2 hg

theorem bornAmp_add {V W : R3 → ℂ} (hV : Integrable V) (hW : Integrable W) (q : R3) :
    bornAmp (V + W) q = bornAmp V q + bornAmp W q := by
  unfold bornAmp
  rw [fourier_add_of_integrable hV hW]
  ring

theorem integrable_screenedCoulomb (γ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (screenedCoulomb γ μ) := by
  have h : screenedCoulomb γ μ = fun x => ((4 * Real.pi * γ : ℝ) : ℂ) * yukawaGreen3D μ x :=
    funext (screenedCoulomb_eq γ μ)
  rw [h]
  exact (fourier_yukawaGreen3D hμ 0).1.const_mul _

theorem fourier_screenedCoulomb (γ : ℝ) {μ : ℝ} (hμ : 0 < μ) (ξ : R3) :
    𝓕 (screenedCoulomb γ μ) ξ =
      ((4 * Real.pi * γ / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ ^ 2) : ℝ) : ℂ) := by
  have h : screenedCoulomb γ μ = fun x => ((4 * Real.pi * γ : ℝ) : ℂ) * yukawaGreen3D μ x :=
    funext (screenedCoulomb_eq γ μ)
  rw [h, fourier_const_mul, (fourier_yukawaGreen3D hμ ξ).2, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, div_eq_mul_inv]

/-- **Screened Born amplitude**: `f_B[γ e^{-μ|x|}/|x|](q) = -2γ / (|q|² + μ²)`. -/
theorem bornAmp_screenedCoulomb (γ : ℝ) {μ : ℝ} (hμ : 0 < μ) (q : R3) :
    bornAmp (screenedCoulomb γ μ) q = ((-2 * γ / (‖q‖ ^ 2 + μ ^ 2) : ℝ) : ℂ) := by
  unfold bornAmp
  rw [fourier_screenedCoulomb γ hμ, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul]
  congr 1
  have hπ : 0 < Real.pi := Real.pi_pos
  have hn : ‖(2 * Real.pi)⁻¹ • q‖ = (2 * Real.pi)⁻¹ * ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hD : 4 * Real.pi ^ 2 * ‖(2 * Real.pi)⁻¹ • q‖ ^ 2 + μ ^ 2 = ‖q‖ ^ 2 + μ ^ 2 := by
    rw [hn]
    field_simp
    ring
  rw [hD]
  have hpos : 0 < ‖q‖ ^ 2 + μ ^ 2 := by positivity
  field_simp
  ring

/-! ## Screening is necessary -/

/-- **The bare Coulomb potential is not integrable** on `ℝ³` (`γ ≠ 0`): its Born integral does
not exist, which is why amplitudes are taken in the screened model and then `μ → 0⁺`. -/
theorem not_integrable_coulomb {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ Integrable (fun x : R3 => (coulomb γ x : ℂ)) := by
  intro hint
  set M : ℝ := ∫ x, ‖(coulomb γ x : ℂ)‖
  have hM0 : 0 ≤ M := integral_nonneg fun x => norm_nonneg _
  have hbound : ∀ μ : ℝ, 0 < μ → |4 * Real.pi * γ| / μ ^ 2 ≤ M := by
    intro μ hμ
    have h1 := Real.norm_fourier_le_integral_norm (screenedCoulomb γ μ) (0 : R3)
    rw [fourier_screenedCoulomb γ hμ, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : ∫ x, ‖screenedCoulomb γ μ x‖ ≤ M := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
        hint.norm
      refine Eventually.of_forall fun x => ?_
      simp only [screenedCoulomb, coulomb, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_mul, Real.abs_exp]
      rcases eq_or_ne ‖x‖ 0 with h | h
      · simp [h]
      · have hx : 0 < |‖x‖| := abs_pos.2 h
        rw [div_le_div_iff_of_pos_right hx]
        have he : Real.exp (-μ * ‖x‖) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [norm_nonneg x]
        nlinarith [abs_nonneg γ]
    have h3 : |4 * Real.pi * γ / (4 * Real.pi ^ 2 * ‖(0 : R3)‖ ^ 2 + μ ^ 2)| =
        |4 * Real.pi * γ| / μ ^ 2 := by
      simp [abs_div]
    linarith [h1, h2, h3.symm.le, h3.le]
  have hA : 0 < |4 * Real.pi * γ| := by
    have : 4 * Real.pi * γ ≠ 0 := by
      have := Real.pi_pos
      positivity
    exact abs_pos.2 this
  set μ : ℝ := Real.sqrt (|4 * Real.pi * γ| / (M + 1))
  have hμ : 0 < μ := Real.sqrt_pos.2 (by positivity)
  have hμ2 : μ ^ 2 = |4 * Real.pi * γ| / (M + 1) := Real.sq_sqrt (by positivity)
  have := hbound μ hμ
  rw [hμ2, div_div_eq_mul_div, mul_div_cancel_left₀ _ hA.ne'] at this
  linarith

/-! ## Rutherford limit and cross section -/

/-- **Rutherford limit**: as the screening `μ → 0⁺`, the screened Born amplitude converges to the
Rutherford amplitude `-2γ / |q|²` at every momentum transfer `q ≠ 0`. -/
theorem tendsto_bornAmp_screenedCoulomb (γ : ℝ) {q : R3} (hq : q ≠ 0) :
    Tendsto (fun μ => bornAmp (screenedCoulomb γ μ) q) (𝓝[>] 0) (𝓝 (rutherfordAmp γ q)) := by
  have hq2 : ‖q‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 hq
    positivity
  have hc : ContinuousAt (fun μ : ℝ => ((-2 * γ / (‖q‖ ^ 2 + μ ^ 2) : ℝ) : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp
      (ContinuousAt.div continuousAt_const (by fun_prop) hq2)
  have ht := (hc.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hval : ((-2 * γ / (‖q‖ ^ 2 + (0 : ℝ) ^ 2) : ℝ) : ℂ) = rutherfordAmp γ q := by
    simp [rutherfordAmp]
  rw [hval] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact (bornAmp_screenedCoulomb γ hμ q).symm

/-- For unit `θ, θ'` with scattering angle `Θ = arccos ⟨θ, θ'⟩`: `|θ' - θ|² = 4 sin²(Θ/2)`. -/
theorem norm_sub_sq_eq_four_sin_sq {θ θ' : R3} (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ‖θ' - θ‖ ^ 2 = 4 * Real.sin (Real.arccos ⟪θ, θ'⟫ / 2) ^ 2 := by
  have hc := abs_real_inner_le_norm θ θ'
  rw [hθ, hθ', mul_one] at hc
  have hcos : Real.cos (Real.arccos ⟪θ, θ'⟫) = ⟪θ, θ'⟫ :=
    Real.cos_arccos (abs_le.1 hc).1 (abs_le.1 hc).2
  have h2 := Real.cos_two_mul_eq_one_sub (Real.arccos ⟪θ, θ'⟫ / 2)
  rw [show 2 * (Real.arccos ⟪θ, θ'⟫ / 2) = Real.arccos ⟪θ, θ'⟫ by ring, hcos] at h2
  rw [norm_sub_sq_real, hθ, hθ', real_inner_comm]
  linarith

/-- **Rutherford cross section** (`ħ = m = 1`, `H = -½Δ + γ/|x|`, energy `k²/2`):
`|f(k, θ, θ')|² = (γ / (2 k² sin²(Θ/2)))²`. -/
theorem rutherford_crossSection (γ k : ℝ) {θ θ' : R3} (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ‖rutherfordAmp γ (k • (θ' - θ))‖ ^ 2 =
      (γ / (2 * k ^ 2 * Real.sin (Real.arccos ⟪θ, θ'⟫ / 2) ^ 2)) ^ 2 := by
  rw [rutherfordAmp, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, norm_sub_sq_eq_four_sin_sq hθ hθ']
  ring

/-- Screened cross section: `|f_μ|² = (2γ / (4 k² sin²(Θ/2) + μ²))²`. -/
theorem screened_crossSection (γ k : ℝ) {μ : ℝ} (hμ : 0 < μ) {θ θ' : R3} (hθ : ‖θ‖ = 1)
    (hθ' : ‖θ'‖ = 1) :
    ‖bornAmp (screenedCoulomb γ μ) (k • (θ' - θ))‖ ^ 2 =
      (2 * γ / (4 * k ^ 2 * Real.sin (Real.arccos ⟪θ, θ'⟫ / 2) ^ 2 + μ ^ 2)) ^ 2 := by
  rw [bornAmp_screenedCoulomb γ hμ, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_eq_four_sin_sq hθ hθ']
  ring

/-- The cross section does not see the sign of the charge. -/
theorem norm_rutherfordAmp_neg (γ : ℝ) (q : R3) :
    ‖rutherfordAmp (-γ) q‖ = ‖rutherfordAmp γ q‖ := by
  simp only [rutherfordAmp, Complex.norm_real, Real.norm_eq_abs]
  rw [show -2 * -γ / ‖q‖ ^ 2 = -(-2 * γ / ‖q‖ ^ 2) by ring, abs_neg]

/-- The modulus of the charge is recovered from the cross section at any `q ≠ 0`. -/
theorem abs_charge_eq (γ : ℝ) {q : R3} (hq : q ≠ 0) :
    |γ| = ‖q‖ ^ 2 / 2 * ‖rutherfordAmp γ q‖ := by
  have hq2 : 0 < ‖q‖ ^ 2 := by
    have := norm_pos_iff.2 hq
    positivity
  simp only [rutherfordAmp, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos hq2]
  rw [abs_neg, abs_two]
  field_simp

/-! ## Dollard modified free dynamics -/

/-- Dollard phase on the Fourier side: `φ_D(t, p) = t |p|² / 2 + (γ / |p|) log t`. -/
def dollardPhase (γ : ℝ) (p : R3) (t : ℝ) : ℝ := t * ‖p‖ ^ 2 / 2 + γ / ‖p‖ * Real.log t

/-- Dollard modified free evolution multiplier `e^{-i φ_D(t, p)}`. -/
def dollardEvol (γ : ℝ) (p : R3) (t : ℝ) : ℂ :=
  Complex.exp (-((dollardPhase γ p t : ℝ) : ℂ) * Complex.I)

/-- Free evolution multiplier `e^{-i t |p|² / 2}`. -/
def freeEvol (p : R3) (t : ℝ) : ℂ := Complex.exp (-((t * ‖p‖ ^ 2 / 2 : ℝ) : ℂ) * Complex.I)

/-- **Dollard's defining property**: `∂_t φ_D(t, p) = |p|²/2 + V_C(t p)`, the free energy plus the
classical Coulomb potential along the free trajectory `x = t p`. -/
theorem hasDerivAt_dollardPhase (γ : ℝ) {p : R3} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dollardPhase γ p) (‖p‖ ^ 2 / 2 + coulomb γ (t • p)) t := by
  have h := (((hasDerivAt_id t).mul_const (‖p‖ ^ 2)).div_const 2).add
    ((Real.hasDerivAt_log ht.ne').const_mul (γ / ‖p‖))
  have hp' : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  convert h using 1
  · funext s
    simp only [dollardPhase, Pi.add_apply, id]
  · simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos ht, one_mul]
    field_simp

theorem norm_dollardEvol (γ : ℝ) (p : R3) (t : ℝ) : ‖dollardEvol γ p t‖ = 1 := by
  rw [dollardEvol, neg_mul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, neg_zero, Real.exp_zero]

/-- **Dollard–Schrödinger equation on the Fourier side**:
`i ∂_t (e^{-iφ_D} a) = (|p|²/2 + V_C(t p)) e^{-iφ_D} a`. -/
theorem hasDerivAt_dollardEvol (γ : ℝ) {p : R3} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) (a : ℂ) :
    HasDerivAt (fun s => dollardEvol γ p s * a)
      (-Complex.I * ((‖p‖ ^ 2 / 2 + coulomb γ (t • p) : ℝ) : ℂ) * (dollardEvol γ p t * a)) t := by
  have h1 := (hasDerivAt_dollardPhase γ hp ht).ofReal_comp
  have h2 := ((h1.neg).mul_const Complex.I).cexp.mul_const a
  convert h2 using 1
  · funext s
    simp only [dollardEvol, Pi.neg_apply, neg_mul]
  · simp only [dollardEvol, Pi.neg_apply]
    ring

/-- Dollard evolution = free evolution times the long-range log phase `e^{-i (γ/|p|) log t}`. -/
theorem dollardEvol_eq_free_mul_log (γ : ℝ) (p : R3) (t : ℝ) :
    dollardEvol γ p t =
      freeEvol p t * Complex.exp (-((γ / ‖p‖ * Real.log t : ℝ) : ℂ) * Complex.I) := by
  rw [dollardEvol, freeEvol, ← Complex.exp_add, dollardPhase]
  congr 1
  push_cast
  ring

/-- **The long-range log phase has no limit**: for `c ≠ 0`, `e^{-i c log t}` does not converge as
`t → ∞`; so the Coulomb tail cannot be compared with the unmodified free dynamics. -/
theorem not_tendsto_logPhase {c : ℝ} (hc : c ≠ 0) (L : ℂ) :
    ¬ Tendsto (fun t : ℝ => Complex.exp (-((c * Real.log t : ℝ) : ℂ) * Complex.I)) atTop (𝓝 L) := by
  intro h
  set g : ℝ → ℂ := fun s => Complex.exp (-((c * s : ℝ) : ℂ) * Complex.I)
  have hg : Tendsto g atTop (𝓝 L) := by
    have := h.comp Real.tendsto_exp_atTop
    refine this.congr fun s => ?_
    simp [g, Real.log_exp]
  have hshift : Tendsto (fun s : ℝ => s + Real.pi / c) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b - Real.pi / c, fun a ha => by linarith⟩
  have hg' : Tendsto (fun s => g (s + Real.pi / c)) atTop (𝓝 L) := hg.comp hshift
  have hneg : ∀ s, g (s + Real.pi / c) = -g s := by
    intro s
    simp only [g]
    rw [show (-((c * (s + Real.pi / c) : ℝ) : ℂ) * Complex.I) =
        -((c * s : ℝ) : ℂ) * Complex.I + (-(Real.pi : ℂ) * Complex.I) by
      have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
      push_cast
      field_simp
      ring, Complex.exp_add]
    rw [show -(Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    ring
  have hg'' : Tendsto (fun s => -g s) atTop (𝓝 L) := hg'.congr hneg
  have hL : -L = L := tendsto_nhds_unique hg.neg hg''
  have hL0 : L = 0 := by
    have : (2 : ℂ) * L = 0 := by linear_combination -hL
    simpa using this
  have hnorm : Tendsto (fun s => ‖g s‖) atTop (𝓝 ‖L‖) := hg.norm
  have h1 : ∀ s, ‖g s‖ = 1 := by
    intro s
    simp only [g]
    rw [neg_mul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, neg_zero, Real.exp_zero]
  simp only [h1, hL0, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

/-! ## Cook dichotomy along free rays -/

/-- `∫₁ᵀ V_C(s p) ds = (γ / |p|) log T`: the Coulomb tail along a free ray diverges like `log T`. -/
theorem integral_coulomb_ray (γ : ℝ) (p : R3) {T : ℝ} (hT : 1 ≤ T) :
    ∫ s in (1 : ℝ)..T, coulomb γ (s • p) = γ / ‖p‖ * Real.log T := by
  have hEq : EqOn (fun s : ℝ => coulomb γ (s • p)) (fun s => γ / ‖p‖ * s⁻¹) (uIcc 1 T) := by
    intro s hs
    rw [uIcc_of_le hT] at hs
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs.1
    simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    rw [mul_comm s, ← div_div, div_eq_mul_inv]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const_mul,
    integral_inv_of_pos one_pos (by linarith), div_one]

/-- **Coulomb fails Cook's criterion**: `s ↦ V_C(s p)` is not integrable on `(1, ∞)`. -/
theorem not_integrableOn_coulomb_ray {γ : ℝ} (hγ : γ ≠ 0) {p : R3} (hp : p ≠ 0) :
    ¬ IntegrableOn (fun s : ℝ => coulomb γ (s • p)) (Ioi 1) := by
  intro h
  have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
  have h2 : IntegrableOn (fun s : ℝ => ‖p‖ / γ * coulomb γ (s • p)) (Ioi 1) := h.const_mul _
  have h3 : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioi 1) := by
    refine h2.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hs0 : 0 < s := lt_trans one_pos hs
    simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, Real.rpow_neg_one]
    field_simp
  have := (integrableOn_Ioi_rpow_iff (s := -1) one_pos).1 h3
  linarith

/-- **Short-range potentials satisfy Cook's criterion**: if `V` is continuous with
`|V x| ≤ C (1 + |x|)^{-(1+ε)}`, then `s ↦ V(s p)` is integrable on `(1, ∞)` for every `p ≠ 0`. -/
theorem integrableOn_shortRange_ray {V : R3 → ℂ} {C ε : ℝ} (hε : 0 < ε) (hVc : Continuous V)
    (hV : ∀ x, ‖V x‖ ≤ C * (1 + ‖x‖) ^ (-(1 + ε))) {p : R3} (hp : p ≠ 0) :
    IntegrableOn (fun s : ℝ => V (s • p)) (Ioi 1) := by
  have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hint : IntegrableOn (fun s : ℝ => C * ‖p‖ ^ (-(1 + ε)) * s ^ (-(1 + ε))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine hint.mono' ((hVc.comp (continuous_id.smul continuous_const)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs0 : 0 < s := lt_trans one_pos hs
  have hC : 0 ≤ C := by
    have h0 := hV 0
    have : 0 < (1 + ‖(0 : R3)‖) ^ (-(1 + ε)) := Real.rpow_pos_of_pos (by positivity) _
    nlinarith [norm_nonneg (V 0)]
  calc ‖V (s • p)‖ ≤ C * (1 + ‖s • p‖) ^ (-(1 + ε)) := hV _
    _ ≤ C * (s * ‖p‖) ^ (-(1 + ε)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = C * ‖p‖ ^ (-(1 + ε)) * s ^ (-(1 + ε)) := by
        rw [Real.mul_rpow hs0.le hp'.le]
        ring

/-! ## Short-range recovery in a Coulomb background -/

/-- **Born data of screened Coulomb + short range converge to `coulombData`** as `μ → 0⁺`. -/
theorem tendsto_bornAmp_screened_add (γ : ℝ) {Vs : R3 → ℂ} (hVs : Integrable Vs) {q : R3}
    (hq : q ≠ 0) :
    Tendsto (fun μ => bornAmp (screenedCoulomb γ μ + Vs) q) (𝓝[>] 0)
      (𝓝 (coulombData γ Vs q)) := by
  have h := (tendsto_bornAmp_screenedCoulomb γ hq).add_const (bornAmp Vs q)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact (bornAmp_add (integrable_screenedCoulomb γ hμ) hVs q).symm

/-- **Rutherford subtraction**: `𝓕 V_s ξ = -2π (data(2πξ) - f_R(2πξ))`. -/
theorem fourier_eq_of_coulombData (γ : ℝ) (Vs : R3 → ℂ) (ξ : R3) :
    𝓕 Vs ξ = -((2 * Real.pi : ℝ) : ℂ) *
      (coulombData γ Vs ((2 * Real.pi) • ξ) - rutherfordAmp γ ((2 * Real.pi) • ξ)) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  have hπc : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ
  rw [coulombData, add_sub_cancel_left, bornAmp, smul_smul, inv_mul_cancel₀ hπ, one_smul]
  field_simp

theorem norm_bornAmp_le (V : R3 → ℂ) (q : R3) :
    ‖bornAmp V q‖ ≤ (2 * Real.pi)⁻¹ * ∫ x, ‖V x‖ := by
  have hπ : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
  rw [bornAmp, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hπ]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (by positivity)

/-- **Charge from the forward peak**: `|q|² · data(q) → -2γ` as `q → 0`, `q ≠ 0`. -/
theorem tendsto_charge (γ : ℝ) {Vs : R3 → ℂ} :
    Tendsto (fun q : R3 => ((‖q‖ ^ 2 : ℝ) : ℂ) * coulombData γ Vs q) (𝓝[≠] 0)
      (𝓝 ((-2 * γ : ℝ) : ℂ)) := by
  set M : ℝ := (2 * Real.pi)⁻¹ * ∫ x, ‖Vs x‖
  have hb : Tendsto (fun q : R3 => ((‖q‖ ^ 2 : ℝ) : ℂ) * bornAmp Vs q) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun q : R3 => ‖q‖ ^ 2 * M) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun q : R3 => ‖q‖ ^ 2 * M) := by fun_prop
      have := hc.tendsto (0 : R3)
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun q => ?_) h0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_bornAmp_le Vs q) (by positivity)
  have h := hb.const_add ((-2 * γ : ℝ) : ℂ)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq2 : ‖q‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 (show q ≠ 0 from hq)
    positivity
  rw [coulombData, rutherfordAmp, mul_add, ← Complex.ofReal_mul, mul_div_cancel₀ _ hq2]

/-- A unit vector orthogonal to any given `q ∈ ℝ³`. -/
theorem exists_unit_orthogonal (q : R3) : ∃ e : R3, ‖e‖ = 1 ∧ ⟪e, q⟫ = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · refine ⟨EuclideanSpace.single 0 1, by simp, by simp⟩
  · have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨by simp⟩
    have hdim : Module.finrank ℝ (ℝ ∙ q)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hq
    have hne : (ℝ ∙ q)ᗮ ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hdim
      exact absurd hdim (by norm_num)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvq : ⟪v, q⟫ = 0 := by
      have := Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self q) hv
      rwa [real_inner_comm] at this
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    · rw [real_inner_smul_left, hvq, mul_zero]

/-- **Ewald coverage**: every `q` with `|q| ≤ 2k` is a momentum transfer `k (θ' - θ)` of unit
incident/scattered directions. -/
theorem exists_unit_pair {k : ℝ} (hk : 0 < k) {q : R3} (hq : ‖q‖ ≤ 2 * k) :
    ∃ θ θ' : R3, ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧ k • (θ' - θ) = q := by
  obtain ⟨e, he, heq⟩ := exists_unit_orthogonal q
  set a : ℝ := (2 * k)⁻¹
  set s : ℝ := Real.sqrt (1 - (a * ‖q‖) ^ 2)
  have ha : 0 < a := by positivity
  have haq : a * ‖q‖ ≤ 1 := by
    have : a * ‖q‖ ≤ a * (2 * k) := mul_le_mul_of_nonneg_left hq ha.le
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have hs2 : s ^ 2 = 1 - (a * ‖q‖) ^ 2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg ha.le (norm_nonneg q)])
  have hunit : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ‖s • e + (σ * a) • q‖ = 1 := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hsq : ‖s • e + (σ * a) • q‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, heq, norm_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he, mul_pow, mul_pow, sq_abs, sq_abs,
        hs2, mul_zero, mul_zero, mul_zero]
      linear_combination (a * ‖q‖) ^ 2 * hσ2
    have h0 : 0 ≤ ‖s • e + (σ * a) • q‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖s • e + (σ * a) • q‖ - 1)]
  refine ⟨s • e + (-1 * a) • q, s • e + (1 * a) • q, hunit _ (Or.inr rfl), hunit _ (Or.inl rfl),
    ?_⟩
  rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
  have : k * (1 * a - -1 * a) = 1 := by
    simp only [a]
    field_simp
    ring
  rw [this, one_smul]

/-- **Uniqueness from data at all energies**: Coulomb-background data at every `k > 0` and every
pair of distinct unit directions determine both the charge `γ` and the continuous integrable
short-range part `V_s`. -/
theorem coulomb_uniqueness {γ γ' : ℝ} {Vs Ws : R3 → ℂ} (hV : Integrable Vs) (hW : Integrable Ws)
    (hVc : Continuous Vs) (hWc : Continuous Ws)
    (hdata : ∀ k : ℝ, 0 < k → ∀ θ θ' : R3, ‖θ‖ = 1 → ‖θ'‖ = 1 → θ ≠ θ' →
      coulombData γ Vs (k • (θ' - θ)) = coulombData γ' Ws (k • (θ' - θ))) :
    γ = γ' ∧ Vs = Ws := by
  have hall : ∀ q : R3, q ≠ 0 → coulombData γ Vs q = coulombData γ' Ws q := by
    intro q hq
    have hk : 0 < ‖q‖ := norm_pos_iff.2 hq
    obtain ⟨θ, θ', hθ, hθ', hq'⟩ := exists_unit_pair hk (by linarith)
    have hne : θ ≠ θ' := by
      rintro rfl
      rw [sub_self, smul_zero] at hq'
      exact hq hq'.symm
    rw [← hq']
    exact hdata _ hk θ θ' hθ hθ' hne
  have : (𝓝[≠] (0 : R3)).NeBot := Module.punctured_nhds_neBot ℝ R3 0
  have hγ : ((-2 * γ : ℝ) : ℂ) = ((-2 * γ' : ℝ) : ℂ) := by
    refine tendsto_nhds_unique (tendsto_charge γ (Vs := Vs)) ?_
    refine (tendsto_charge γ' (Vs := Ws)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hall q hq]
  have hγ' : γ = γ' := by
    have := Complex.ofReal_injective hγ
    linarith
  subst hγ'
  refine ⟨rfl, ?_⟩
  have hF : ∀ ξ : R3, ξ ≠ 0 → 𝓕 (Vs - Ws) ξ = 0 := by
    intro ξ hξ
    have hπ : (2 * Real.pi : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
    rw [fourier_sub_of_integrable hV hW, fourier_eq_of_coulombData γ Vs,
      fourier_eq_of_coulombData γ Ws,
      hall _ (smul_ne_zero hπ hξ), sub_self]
  have hae : 𝓕 (Vs - Ws) =ᵐ[volume] 0 := by
    have hc : ({0}ᶜ : Set R3) ∈ ae (volume : Measure R3) := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [hc] with ξ hξ
    exact hF ξ hξ
  have hFi : Integrable (𝓕 (Vs - Ws)) := (integrable_zero R3 ℂ volume).congr hae.symm
  funext v
  have hinv := (hV.sub hW).fourierInv_fourier_eq hFi (hVc.sub hWc).continuousAt (v := v)
  have h0 : 𝓕⁻ (𝓕 (Vs - Ws)) v = 0 := by
    rw [Real.fourierInv_eq, integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · filter_upwards [hae] with ξ hξ
      simp [hξ]
  rw [h0] at hinv
  exact sub_eq_zero.1 hinv.symm

/-- **Fixed-energy stability**: noisy data `D` with `|D - data| ≤ δ` on all direction pairs at
energy `k` give, by Rutherford subtraction, `𝓕 V_s` on the Ewald ball `|ξ| ≤ k/π` within `2πδ`. -/
theorem norm_recon_sub_le (γ : ℝ) (Vs : R3 → ℂ) (D : R3 → ℂ) {k δ : ℝ} (hk : 0 < k)
    (hD : ∀ θ θ' : R3, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖D (k • (θ' - θ)) - coulombData γ Vs (k • (θ' - θ))‖ ≤ δ)
    {ξ : R3} (hξ : ‖ξ‖ ≤ k / Real.pi) :
    ‖-((2 * Real.pi : ℝ) : ℂ) * (D ((2 * Real.pi) • ξ) - rutherfordAmp γ ((2 * Real.pi) • ξ)) -
      𝓕 Vs ξ‖ ≤ 2 * Real.pi * δ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hq : ‖(2 * Real.pi) • ξ‖ ≤ 2 * k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left hξ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    calc 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * (k / Real.pi) := this
      _ = 2 * k := by field_simp
  obtain ⟨θ, θ', hθ, hθ', hqe⟩ := exists_unit_pair hk hq
  have h := hD θ θ' hθ hθ'
  rw [hqe] at h
  rw [fourier_eq_of_coulombData γ Vs, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ## Capstone -/

/-- **Coulomb long-range scattering tomography in 3D** (screened-Coulomb / Born model,
`ħ = m = 1`): bare Coulomb is not integrable; the screened Born amplitude is `-2γ/(|q|²+μ²)` and
tends to Rutherford as `μ → 0⁺`, with cross section `(γ/(2k² sin²(Θ/2)))²`; the Dollard phase
solves the Fourier-side Coulomb–Schrödinger equation along free trajectories and its log
correction has no limit; Coulomb fails and short-range potentials pass Cook's criterion; data at
all energies determine the charge and the short-range part. -/
theorem coulombLongRangeScatteringTomography3D :
    (∀ γ : ℝ, γ ≠ 0 → ¬ Integrable (fun x : R3 => (coulomb γ x : ℂ))) ∧
    (∀ (γ μ : ℝ), 0 < μ → ∀ q : R3,
      bornAmp (screenedCoulomb γ μ) q = ((-2 * γ / (‖q‖ ^ 2 + μ ^ 2) : ℝ) : ℂ)) ∧
    (∀ (γ : ℝ) (q : R3), q ≠ 0 →
      Tendsto (fun μ => bornAmp (screenedCoulomb γ μ) q) (𝓝[>] 0) (𝓝 (rutherfordAmp γ q))) ∧
    (∀ (γ k : ℝ) (θ θ' : R3), ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖rutherfordAmp γ (k • (θ' - θ))‖ ^ 2 =
        (γ / (2 * k ^ 2 * Real.sin (Real.arccos ⟪θ, θ'⟫ / 2) ^ 2)) ^ 2) ∧
    (∀ (γ : ℝ) (p : R3), p ≠ 0 → ∀ t : ℝ, 0 < t →
      HasDerivAt (dollardPhase γ p) (‖p‖ ^ 2 / 2 + coulomb γ (t • p)) t) ∧
    (∀ c : ℝ, c ≠ 0 → ∀ L : ℂ,
      ¬ Tendsto (fun t : ℝ => Complex.exp (-((c * Real.log t : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 L)) ∧
    (∀ (γ : ℝ) (p : R3), γ ≠ 0 → p ≠ 0 →
      ¬ IntegrableOn (fun s : ℝ => coulomb γ (s • p)) (Ioi 1)) ∧
    (∀ (γ γ' : ℝ) (Vs Ws : R3 → ℂ), Integrable Vs → Integrable Ws → Continuous Vs →
      Continuous Ws →
      (∀ k : ℝ, 0 < k → ∀ θ θ' : R3, ‖θ‖ = 1 → ‖θ'‖ = 1 → θ ≠ θ' →
        coulombData γ Vs (k • (θ' - θ)) = coulombData γ' Ws (k • (θ' - θ))) →
      γ = γ' ∧ Vs = Ws) := by
  refine ⟨fun γ hγ => not_integrable_coulomb hγ, fun γ μ hμ q => bornAmp_screenedCoulomb γ hμ q,
    fun γ q hq => tendsto_bornAmp_screenedCoulomb γ hq,
    fun γ k θ θ' hθ hθ' => rutherford_crossSection γ k hθ hθ',
    fun γ p hp t ht => hasDerivAt_dollardPhase γ hp ht, fun c hc L => not_tendsto_logPhase hc L,
    fun γ p hγ hp => not_integrableOn_coulomb_ray hγ hp,
    fun γ γ' Vs Ws hV hW hVc hWc h => coulomb_uniqueness hV hW hVc hWc h⟩

end MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D

end
