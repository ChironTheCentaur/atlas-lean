/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Multi-Frequency Inverse Source Tomography in `ℝ³`

Board side-work rung O3. A source `f`, bounded and measurable on a bounded measurable
`X ⊆ closedBall 0 R ⊂ ℝ³`, radiates at wavenumber `k` the field
`u_k(x) = ∫_X G_k(x - y) f(y) dy` with the outgoing Green function
`G_k(z) = e^{ik‖z‖}/(4π‖z‖)` of `HelmholtzVolumeScattering` (so `(Δ + k²) u_k = -f`), with far-field
pattern `u_k^∞(ω) = (4π)⁻¹ ∫_X e^{-ik⟨y,ω⟩} f(y) dy`. With Mathlib's Fourier convention
`𝓕 g(ξ) = ∫ e^{-2πi⟨x,ξ⟩} g(x) dx` the far field at `k` is `𝓕(1_X f)` on the sphere of radius
`k/2π` (scale `2π`, as on main).

## Main results

* `sourceFarField_eq_fourier`: `u_k^∞(ω) = (4π)⁻¹ 𝓕(1_X f)((k/2π) ω)`.
* `isNonRadiating_iff_fourier_sphere`: **non-radiating sources** (far field `≡ 0` at `k > 0`)
  are exactly those with `𝓕(1_X f) = 0` on the sphere `‖ξ‖ = k/2π`.
* `norm_farNorm_radiatedField_sub_le`, `tendsto_farNorm_radiatedField`: explicit near-to-far bound
  `‖4πr e^{-ikr} u_k(rω) - 4π u_k^∞(ω)‖ ≤ (2R + |k|R²) M |X| / r` for `r ≥ 2R`, and the limit.
* `norm_radiatedField_le_of_isNonRadiating`, `isNonRadiating_iff_tendsto`: non-radiating iff
  `r u_k(rω) → 0` in every direction; then `‖u_k(rω)‖ = O(1/r²)`.
* `dense_shellSet`, `fourier_eq_of_farField_eq`, `source_ae_eq_of_farField_eq`:
  **multi-frequency uniqueness** — far fields at every wavenumber of a set `D` accumulating at
  every `t ≥ 0` (all `k > 0`, or only the positive rationals: `denseFreq_Ioi`, `denseFreq_posRat`)
  determine `1_X f` a.e.
* `bandRecon`, `bandRecon_sourceFarField`, `tendsto_bandRecon`, `tendsto_bandRecon_source`:
  **closed-form recovery** `f_K(x) = ∫_{‖ξ‖ ≤ K/2π} e^{2πi⟨ξ,x⟩} 4π u^∞_{2π‖ξ‖}(ξ/‖ξ‖) dξ`,
  converging to `𝓕⁻𝓕(1_X f)(x)` as `K → ∞`, hence to `(1_X f)(x)` at continuity points
  (when `𝓕(1_X f)` is integrable).
* `norm_bandRecon_sub_le`: noisy data within `δ` on `0 ≤ k ≤ K` move `f_K` by
  `≤ 4π δ |B(0, K/2π)|`.
* `plancherel_R3`, `integral_norm_sq_le_of_farField_le`: **increasing stability** (Bao–Lin–Triki
  shape): `‖1_X f‖²_{L²} ≤ (4πε)² |B(0,K/2π)| + (2π/K)² Λ` — a data term in the far-field size
  `ε` on the band `0 ≤ k ≤ K` plus a high-frequency tail term `O(K⁻²)` under the a-priori bound
  `∫ ‖ξ‖² ‖𝓕(1_X f)(ξ)‖² ≤ Λ` (an `Ḣ¹` bound written on the Fourier side, taken as a hypothesis).
* `fourier_helmholtzImage`, `exists_nonRadiating_source`: **single-frequency non-uniqueness** —
  `𝓕((Δ + k²)φ)(ξ) = (k² - 4π²‖ξ‖²) 𝓕φ(ξ)`, and for a concrete smooth bump `φ` the source
  `(Δ + k²)φ` is continuous, supported in `closedBall 0 1`, not a.e. zero, and non-radiating at `k`.
  `exists_radiating_freq`: such a source radiates at some wavenumber of every dense set.
* `inverse_source_multifrequency_capstone`: items 1–5 above in one statement.

## Scope (honest)

* "Non-radiating" is in the far-field sense. The Rellich-lemma consequence "non-radiating ⇒
  `u_k ≡ 0` outside the support" is NOT ATTACKED; we prove the weaker `O(1/r²)` decay and the iff
  with `r u_k(rω) → 0`.
* The radiated field is defined by its Green representation; the PDE `(Δ + k²) u_k = -f` is NOT
  ATTACKED here.
* Uniqueness uses frequencies accumulating at every `t ≥ 0`; uniqueness from a finite band
  `[k₁, k₂]` (Paley–Wiener analyticity of `𝓕(1_X f)`) is NOT ATTACKED.
* The Bao–Lin–Triki estimate is given in the explicit data + tail form above with the a-priori
  bound as a hypothesis; the Sobolev-space (`H^s`) and logarithmic/Hölder optimization forms are
  NOT ATTACKED.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-! ### Section 1: Radiated field, far field and the Fourier shell -/

section FarField

/-- Field radiated by a source `f` on `X` at wavenumber `k`:
`u_k(x) = ∫_X G_k(x - y) f(y) dy`, `G_k(z) = e^{ik‖z‖}/(4π‖z‖)`. -/
def radiatedField (k : ℝ) (X : Set R3) (f : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y in X, helmholtzGreen3D k (x - y) * f y

/-- Far-field pattern of the source: `u_k^∞(ω) = (4π)⁻¹ ∫_X e^{-ik⟨y,ω⟩} f(y) dy`. -/
def sourceFarField (k : ℝ) (X : Set R3) (f : R3 → ℂ) (ω : R3) : ℂ :=
  ((4 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * f y

/-- `f` is **non-radiating at wavenumber `k`**: its far field vanishes in every direction. -/
def IsNonRadiating (k : ℝ) (X : Set R3) (f : R3 → ℂ) : Prop :=
  ∀ ω : R3, ‖ω‖ = 1 → sourceFarField k X f ω = 0

theorem integral_farExp_eq_fourier (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (f : R3 → ℂ)
    (v : R3) :
    ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, v⟫ : ℂ))) * f y =
      𝓕 (X.indicator f) ((k / (2 * Real.pi)) • v) := by
  rw [Real.fourier_eq, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      real_inner_smul_right]
    congr 1
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  · simp [Set.indicator_of_notMem hx]

/-- **Far field = Fourier transform on the shell of radius `k/2π`** (Mathlib's `e^{-2πi⟨x,ξ⟩}`
convention): `u_k^∞(ω) = (4π)⁻¹ 𝓕(1_X f)((k/2π) ω)`. -/
theorem sourceFarField_eq_fourier (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (f : R3 → ℂ)
    (ω : R3) :
    sourceFarField k X f ω =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 (X.indicator f) ((k / (2 * Real.pi)) • ω) := by
  rw [sourceFarField, integral_farExp_eq_fourier k hX]

theorem fourier_eq_four_pi_mul_sourceFarField (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (f : R3 → ℂ) (ω : R3) :
    𝓕 (X.indicator f) ((k / (2 * Real.pi)) • ω) =
      ((4 * Real.pi : ℝ) : ℂ) * sourceFarField k X f ω := by
  rw [sourceFarField_eq_fourier k hX]
  have : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

theorem norm_unit_smul_of_norm {ξ : R3} (hξ : ξ ≠ 0) : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]

/-- `ξ = (k/2π) ω` with `k = 2π‖ξ‖`, `ω = ξ/‖ξ‖` (also at `ξ = 0`, where both sides vanish). -/
theorem shell_param (ξ : R3) :
    ((2 * Real.pi * ‖ξ‖) / (2 * Real.pi)) • (‖ξ‖⁻¹ • ξ) = ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [smul_smul]
  have : 2 * Real.pi * ‖ξ‖ / (2 * Real.pi) * ‖ξ‖⁻¹ = 1 := by field_simp
  rw [this, one_smul]

/-- **Non-radiating sources ⇔ vanishing Fourier transform on the sphere `‖ξ‖ = k/2π`**
(far-field sense, `k > 0`). -/
theorem isNonRadiating_iff_fourier_sphere {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) (f : R3 → ℂ) :
    IsNonRadiating k X f ↔ ∀ ξ : R3, ‖ξ‖ = k / (2 * Real.pi) → 𝓕 (X.indicator f) ξ = 0 := by
  have h4 : ((4 * Real.pi : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have hc : 0 < k / (2 * Real.pi) := by positivity
  constructor
  · intro h ξ hξ
    have hξ0 : ξ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hξ; linarith
    have hω := h (‖ξ‖⁻¹ • ξ) (norm_unit_smul_of_norm hξ0)
    rw [sourceFarField_eq_fourier k hX, mul_eq_zero] at hω
    have hpt : (k / (2 * Real.pi)) • (‖ξ‖⁻¹ • ξ) = ξ := by
      rw [smul_smul, ← hξ, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ0), one_smul]
    rw [hpt] at hω
    exact hω.resolve_left h4
  · intro h ω hω
    rw [sourceFarField_eq_fourier k hX]
    have : ‖(k / (2 * Real.pi)) • ω‖ = k / (2 * Real.pi) := by
      rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos hc]
    rw [h _ this, mul_zero]

end FarField

/-! ### Section 2: Near-to-far: the radiated field approaches its far field at rate `O(1/r)` -/

section NearToFar

theorem helmholtzGreen3D_neg (k : ℝ) (z : R3) :
    helmholtzGreen3D k (-z) = helmholtzGreen3D k z := by
  unfold helmholtzGreen3D
  rw [norm_neg]

theorem helmholtzGreen3D_sub_comm (k : ℝ) (x y : R3) :
    helmholtzGreen3D k (x - y) = helmholtzGreen3D k (y - x) := by
  rw [← neg_sub, helmholtzGreen3D_neg]

theorem volume_lt_top_of_subset_closedBall {R : ℝ} (hR : 0 ≤ R) {X : Set R3}
    (hXsub : X ⊆ closedBall (0 : R3) R) : volume X < ∞ :=
  ((measure_mono hXsub).trans (volume_closedBall_R3 0 hR).le).trans_lt ENNReal.ofReal_lt_top

/-- A bounded a.e.-strongly measurable function is integrable on a bounded `X`. -/
theorem integrableOn_of_norm_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {h : R3 → ℂ}
    (hh : AEStronglyMeasurable h (volume.restrict X)) {C : ℝ} (hC : ∀ w ∈ X, ‖h w‖ ≤ C) :
    IntegrableOn h X := by
  have hconst : IntegrableOn (fun _ : R3 => C) X :=
    integrableOn_const (volume_lt_top_of_subset_closedBall hR hXsub).ne
  refine Integrable.mono' hconst hh ?_
  filter_upwards [ae_restrict_mem hX] with w hw
  exact hC w hw

/-- Far-field normalization `4π r e^{-ikr}`. -/
def farNorm (k r : ℝ) : ℂ :=
  ((4 * Real.pi * r : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ)))

theorem norm_farNorm (k : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖farNorm k r‖ = 4 * Real.pi * r := by
  unfold farNorm
  have harg : -(Complex.I * (k : ℂ) * (r : ℂ)) = ((-(k * r) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Far-field rate constant `2R + |k| R²`. -/
def farConst (k R : ℝ) : ℝ :=
  2 * R + |k| * R ^ 2

theorem farConst_nonneg (k : ℝ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ farConst k R := by
  unfold farConst; positivity

theorem norm_ofReal_mul_expI_sub_expI_le (a φ ψ : ℝ) :
    ‖(a : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * ψ)‖ ≤
      |a - 1| + |φ - ψ| := by
  have he : Complex.exp (Complex.I * ψ) * Complex.exp (Complex.I * ((φ - ψ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * φ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsplit : (a : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * ψ) =
      ((a - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * φ) +
        Complex.exp (Complex.I * ψ) * (Complex.exp (Complex.I * ((φ - ψ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, he]; push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

/-- **Explicit near-to-far kernel bound:** for a unit direction `θ`, `‖x‖ ≤ R` and `r ≥ 2R`,
`‖4πr e^{-ikr} G_k(x - rθ) - e^{-ik⟨x,θ⟩}‖ ≤ (2R + |k|R²)/r`. -/
theorem norm_farKernel_sub_le (k : ℝ) {R r : ℝ} (hR : 0 ≤ R) (hr : 2 * R ≤ r) (hr0 : 0 < r)
    {θ : R3} (hθ : ‖θ‖ = 1) {x : R3} (hx : ‖x‖ ≤ R) :
    ‖farNorm k r * helmholtzGreen3D k (x - r • θ) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)))‖ ≤ farConst k R / r := by
  set d := ‖x - r • θ‖ with hd
  set c := ⟪x, θ⟫ with hc
  have hrθ : ‖r • θ‖ = r := by rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  have hdlo : r - ‖x‖ ≤ d := by
    have := norm_sub_norm_le (r • θ) x
    rw [hrθ, norm_sub_rev] at this; exact this
  have hdhi : d ≤ r + ‖x‖ := by
    have := norm_sub_le x (r • θ); rw [hrθ] at this; linarith
  have hd0 : 0 < d := by linarith [norm_nonneg x]
  have hd2 : d ^ 2 = r ^ 2 - 2 * r * c + ‖x‖ ^ 2 := by
    rw [hd, @norm_sub_sq_real, real_inner_smul_right, hrθ, ← hc]; ring
  have hcx : |c| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm x θ; rwa [hθ, mul_one] at this
  have hc_le : c ≤ ‖x‖ := (le_abs_self c).trans hcx
  have hprod : (d - (r - c)) * (d + (r - c)) = ‖x‖ ^ 2 - c ^ 2 := by
    have : (d - (r - c)) * (d + (r - c)) = d ^ 2 - (r - c) ^ 2 := by ring
    rw [this, hd2]; ring
  have hsum : r ≤ d + (r - c) := by linarith
  have hnum : ‖x‖ ^ 2 - c ^ 2 ≤ R ^ 2 := by
    have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith [sq_nonneg c]
  have hds0 : 0 ≤ d - (r - c) := by
    by_contra hneg
    push Not at hneg
    have : (d - (r - c)) * (d + (r - c)) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    have hcx' : c ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg c) hcx 2
    linarith
  have hphase : |d - (r - c)| ≤ R ^ 2 / r := by
    rw [abs_of_nonneg hds0, le_div_iff₀ hr0]
    calc (d - (r - c)) * r ≤ (d - (r - c)) * (d + (r - c)) :=
          mul_le_mul_of_nonneg_left hsum hds0
      _ ≤ R ^ 2 := by rw [hprod]; exact hnum
  have hamp : |r / d - 1| ≤ 2 * R / r := by
    rw [div_sub_one hd0.ne', abs_div, abs_of_pos hd0, div_le_div_iff₀ hd0 hr0]
    have h1 : |r - d| ≤ R := by
      rw [abs_le]; constructor <;> linarith
    calc |r - d| * r ≤ R * r := mul_le_mul_of_nonneg_right h1 hr0.le
      _ ≤ R * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) hR
      _ = 2 * R * d := by ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
  have hK : farNorm k r * helmholtzGreen3D k (x - r • θ) =
      ((r / d : ℝ) : ℂ) * Complex.exp (Complex.I * ((k * (d - r) : ℝ) : ℂ)) := by
    unfold farNorm helmholtzGreen3D
    rw [← hd]
    have hexp : Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (d : ℂ)) =
          Complex.exp (Complex.I * ((k * (d - r) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]
    push_cast
    field_simp
  have hT : Complex.exp (-(Complex.I * (k : ℂ) * (c : ℂ))) =
      Complex.exp (Complex.I * ((-(k * c) : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hK, hT]
  refine (norm_ofReal_mul_expI_sub_expI_le _ _ _).trans ?_
  have hph : |k * (d - r) - -(k * c)| ≤ |k| * (R ^ 2 / r) := by
    have : k * (d - r) - -(k * c) = k * (d - (r - c)) := by ring
    rw [this, abs_mul]
    exact mul_le_mul_of_nonneg_left hphase (abs_nonneg k)
  calc |r / d - 1| + |k * (d - r) - -(k * c)| ≤ 2 * R / r + |k| * (R ^ 2 / r) :=
        add_le_add hamp hph
    _ = farConst k R / r := by unfold farConst; ring

/-- Receiver-side form: `‖4πr e^{-ikr} G_k(rω - y) - e^{-ik⟨y,ω⟩}‖ ≤ (2R + |k|R²)/r`. -/
theorem norm_farKernel_receiver_sub_le (k : ℝ) {R r : ℝ} (hR : 0 ≤ R) (hr : 2 * R ≤ r)
    (hr0 : 0 < r) {ω : R3} (hω : ‖ω‖ = 1) {y : R3} (hy : ‖y‖ ≤ R) :
    ‖farNorm k r * helmholtzGreen3D k (r • ω - y) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ ≤ farConst k R / r := by
  rw [helmholtzGreen3D_sub_comm]
  exact norm_farKernel_sub_le k hR hr hr0 hω hy

theorem measurable_farExp (k : ℝ) (ω : R3) :
    Measurable (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) := by
  fun_prop

/-- **Near-to-far for sources, explicit rate.** For a bounded source on `X ⊆ closedBall 0 R`,
unit `ω` and `r ≥ 2R`:
`‖4πr e^{-ikr} u_k(rω) - 4π u_k^∞(ω)‖ ≤ (2R + |k|R²) M |X| / r`. -/
theorem norm_farNorm_radiatedField_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 ≤ R) (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ y ∈ X, ‖f y‖ ≤ M) {r : ℝ} (hr : 2 * R ≤ r) (hr0 : 0 < r) {ω : R3} (hω : ‖ω‖ = 1) :
    ‖farNorm k r * radiatedField k X f (r • ω) -
        ((4 * Real.pi : ℝ) : ℂ) * sourceFarField k X f ω‖ ≤
      farConst k R / r * (M * volume.real X) := by
  have hyR : ∀ y ∈ X, ‖y‖ ≤ R := fun y hy => by
    simpa [mem_closedBall, dist_zero_right] using hXsub hy
  have hM : ∀ y ∈ X, 0 ≤ M := fun y hy => (norm_nonneg _).trans (hf y hy)
  set e : R3 → ℂ := fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) with he
  set D : R3 → ℂ := fun y =>
    (farNorm k r * helmholtzGreen3D k (r • ω - y) - e y) * f y with hD
  have hDm : Measurable D :=
    ((measurable_const.mul ((measurable_helmholtzGreen3D k).comp
      (measurable_const.sub measurable_id))).sub (measurable_farExp k ω)).mul hfm
  have hDb : ∀ y ∈ X, ‖D y‖ ≤ farConst k R / r * M := fun y hy => by
    rw [hD, norm_mul]
    exact mul_le_mul (norm_farKernel_receiver_sub_le k hR hr hr0 hω (hyR y hy)) (hf y hy)
      (norm_nonneg _) (div_nonneg (farConst_nonneg k hR) hr0.le)
  have heb : ∀ y ∈ X, ‖e y * f y‖ ≤ M := fun y hy => by
    rw [norm_mul, he]
    have : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, one_mul]; exact hf y hy
  have hDi : IntegrableOn D X := integrableOn_of_norm_le hX hR hXsub hDm.aestronglyMeasurable hDb
  have hei : IntegrableOn (fun y => e y * f y) X :=
    integrableOn_of_norm_le hX hR hXsub ((measurable_farExp k ω).mul hfm).aestronglyMeasurable heb
  have hsplit : farNorm k r * radiatedField k X f (r • ω) -
      ((4 * Real.pi : ℝ) : ℂ) * sourceFarField k X f ω = ∫ y in X, D y := by
    have h4 : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsf : ((4 * Real.pi : ℝ) : ℂ) * sourceFarField k X f ω = ∫ y in X, e y * f y := by
      rw [sourceFarField, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]
    rw [hsf, radiatedField, ← integral_const_mul, ← integral_sub _ hei]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hD]; ring
    · have := hDi.add hei
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp only [hD, Pi.add_apply]; ring
  rw [hsplit]
  have hfin : volume X < ∞ := volume_lt_top_of_subset_closedBall hR hXsub
  calc ‖∫ y in X, D y‖ ≤ farConst k R / r * M * volume.real X :=
        norm_setIntegral_le_of_norm_le_const hfin hDb
    _ = farConst k R / r * (M * volume.real X) := by ring

theorem tendsto_div_atTop_zero (C : ℝ) : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- **Far-field limit:** `4πr e^{-ikr} u_k(rω) → 4π u_k^∞(ω)` as `r → ∞`. -/
theorem tendsto_farNorm_radiatedField (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 ≤ R) (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ y ∈ X, ‖f y‖ ≤ M) {ω : R3} (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => farNorm k r * radiatedField k X f (r • ω)) atTop
      (𝓝 (((4 * Real.pi : ℝ) : ℂ) * sourceFarField k X f ω)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_div_atTop_zero (farConst k R * (M * volume.real X)))
  filter_upwards [eventually_ge_atTop (max (2 * R) 1)] with r hr
  have hr1 : 2 * R ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
  calc _ ≤ farConst k R / r * (M * volume.real X) :=
        norm_farNorm_radiatedField_sub_le k hX hR hXsub hfm hf hr1 hr0 hω
    _ = farConst k R * (M * volume.real X) / r := by ring

/-- **Non-radiating sources have `O(1/r²)` fields:** if `u_k^∞ ≡ 0` then
`‖u_k(rω)‖ ≤ (2R + |k|R²) M |X| / (4π r²)` for `r ≥ 2R`. -/
theorem norm_radiatedField_le_of_isNonRadiating (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 ≤ R) (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f)
    {M : ℝ} (hf : ∀ y ∈ X, ‖f y‖ ≤ M) (hNR : IsNonRadiating k X f) {r : ℝ} (hr : 2 * R ≤ r)
    (hr0 : 0 < r) {ω : R3} (hω : ‖ω‖ = 1) :
    ‖radiatedField k X f (r • ω)‖ ≤
      farConst k R * (M * volume.real X) / (4 * Real.pi * r ^ 2) := by
  have h := norm_farNorm_radiatedField_sub_le k hX hR hXsub hfm hf hr hr0 hω
  rw [hNR ω hω, mul_zero, sub_zero, norm_mul, norm_farNorm k hr0.le] at h
  rw [le_div_iff₀ (by positivity)]
  have h' : 4 * Real.pi * r * ‖radiatedField k X f (r • ω)‖ * r ≤
      farConst k R / r * (M * volume.real X) * r := mul_le_mul_of_nonneg_right h hr0.le
  calc ‖radiatedField k X f (r • ω)‖ * (4 * Real.pi * r ^ 2)
      = 4 * Real.pi * r * ‖radiatedField k X f (r • ω)‖ * r := by ring
    _ ≤ farConst k R / r * (M * volume.real X) * r := h'
    _ = farConst k R * (M * volume.real X) := by field_simp

/-- **Non-radiating ⇔ the field decays faster than `1/r` in every direction.** -/
theorem isNonRadiating_iff_tendsto (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 ≤ R) (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ y ∈ X, ‖f y‖ ≤ M) :
    IsNonRadiating k X f ↔ ∀ ω : R3, ‖ω‖ = 1 →
      Tendsto (fun r : ℝ => (r : ℂ) * radiatedField k X f (r • ω)) atTop (𝓝 0) := by
  constructor
  · intro hNR ω hω
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_div_atTop_zero (farConst k R * (M * volume.real X) / (4 * Real.pi)))
    filter_upwards [eventually_ge_atTop (max (2 * R) 1)] with r hr
    have hr1 : 2 * R ≤ r := (le_max_left _ _).trans hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
    have h := norm_radiatedField_le_of_isNonRadiating k hX hR hXsub hfm hf hNR hr1 hr0 hω
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    calc r * ‖radiatedField k X f (r • ω)‖
        ≤ r * (farConst k R * (M * volume.real X) / (4 * Real.pi * r ^ 2)) := by gcongr
      _ = farConst k R * (M * volume.real X) / (4 * Real.pi) / r := by
          field_simp
  · intro h ω hω
    have hlim := tendsto_farNorm_radiatedField k hX hR hXsub hfm hf hω
    have hzero : Tendsto (fun r : ℝ => farNorm k r * radiatedField k X f (r • ω)) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h' := (h ω hω).norm
      rw [norm_zero] at h'
      have h4 := h'.const_mul (4 * Real.pi)
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with r hr
      simp only [norm_mul, norm_farNorm k hr, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr]
      ring
    have h4 : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have := tendsto_nhds_unique hlim hzero
    exact (mul_eq_zero.mp this).resolve_left h4

end NearToFar

/-! ### Section 3: Multi-frequency uniqueness from a dense set of wavenumbers -/

section Uniqueness

/-- `D ⊆ ℝ` accumulates at every `t ≥ 0` (e.g. all `k > 0`, or the positive rationals). -/
def DenseFreq (D : Set ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ k ∈ D, |k - t| < ε

/-- The union of the Fourier shells reached by far fields at the wavenumbers in `D`. -/
def shellSet (D : Set ℝ) : Set R3 :=
  {ξ | ∃ k ∈ D, ∃ ω : R3, ‖ω‖ = 1 ∧ ξ = (k / (2 * Real.pi)) • ω}

theorem denseFreq_Ioi : DenseFreq (Ioi 0) := fun t ht ε hε =>
  ⟨t + ε / 2, by simp only [mem_Ioi]; linarith, by
    rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith⟩

theorem denseFreq_posRat : DenseFreq {k : ℝ | 0 < k ∧ ∃ q : ℚ, (q : ℝ) = k} := fun t ht ε hε => by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  refine ⟨q, ⟨by linarith, q, rfl⟩, ?_⟩
  rw [abs_lt]; constructor <;> linarith

/-- The Fourier shells of a `DenseFreq` set of wavenumbers are dense in `ℝ³`. -/
theorem dense_shellSet {D : Set ℝ} (hD : DenseFreq D) : Dense (shellSet D) := by
  rw [Metric.dense_iff]
  intro x ε hε
  set u : R3 := if x = 0 then EuclideanSpace.single 0 1 else ‖x‖⁻¹ • x with hu
  have hu1 : ‖u‖ = 1 := by
    by_cases hx : x = 0
    · simp [hu, hx]
    · simp only [hu, hx, ↓reduceIte]; exact norm_unit_smul_of_norm hx
  have hxu : x = ‖x‖ • u := by
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hu, hx, ↓reduceIte]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨k, hkD, hk⟩ := hD (2 * Real.pi * ‖x‖) (by positivity) (2 * Real.pi * ε) (by positivity)
  refine ⟨(k / (2 * Real.pi)) • u, ?_, k, hkD, u, hu1, rfl⟩
  rw [mem_ball, dist_eq_norm]
  conv_lhs => rw [hxu, ← sub_smul, norm_smul, hu1, mul_one, Real.norm_eq_abs]
  rw [show k / (2 * Real.pi) - ‖x‖ = (k - 2 * Real.pi * ‖x‖) / (2 * Real.pi) by field_simp,
    abs_div, abs_of_pos h2pi, div_lt_iff₀ h2pi]
  linarith

theorem continuous_fourier_of_integrable {g : R3 → ℂ} (hg : Integrable g) :
    Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hg

/-- **Far fields on a dense set of wavenumbers determine the Fourier transform everywhere.** -/
theorem fourier_eq_of_farField_eq {X : Set R3} (hX : MeasurableSet X) {f₁ f₂ : R3 → ℂ}
    (h₁ : Integrable (X.indicator f₁)) (h₂ : Integrable (X.indicator f₂)) {D : Set ℝ}
    (hD : DenseFreq D)
    (hdata : ∀ k ∈ D, ∀ ω : R3, ‖ω‖ = 1 → sourceFarField k X f₁ ω = sourceFarField k X f₂ ω) :
    𝓕 (X.indicator f₁) = 𝓕 (X.indicator f₂) := by
  refine Continuous.ext_on (dense_shellSet hD) (continuous_fourier_of_integrable h₁)
    (continuous_fourier_of_integrable h₂) ?_
  rintro ξ ⟨k, hk, ω, hω, rfl⟩
  rw [fourier_eq_four_pi_mul_sourceFarField k hX, fourier_eq_four_pi_mul_sourceFarField k hX,
    hdata k hk ω hω]

theorem integrable_indicator_of_bdd {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ z ∈ X, ‖f z‖ ≤ M) : Integrable (X.indicator f) :=
  (integrableOn_of_norm_le hX hR hXsub hfm.aestronglyMeasurable hf).integrable_indicator hX

theorem memLp_two_indicator_of_bdd {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ z ∈ X, ‖f z‖ ≤ M) : MemLp (X.indicator f) 2 volume := by
  have : IsFiniteMeasure (volume.restrict X) :=
    isFiniteMeasure_restrict.mpr (volume_lt_top_of_subset_closedBall hR hXsub).ne
  refine (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr
    (MemLp.of_bound hfm.aestronglyMeasurable M ?_)
  filter_upwards [ae_restrict_mem hX] with z hz
  exact hf z hz

/-- **Fourier uniqueness** for bounded sources on bounded `X` (Plancherel injectivity). -/
theorem indicator_ae_eq_of_fourier_eq {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {f₁ f₂ : R3 → ℂ} (hm₁ : Measurable f₁)
    (hm₂ : Measurable f₂) {M : ℝ} (hf₁ : ∀ z ∈ X, ‖f₁ z‖ ≤ M) (hf₂ : ∀ z ∈ X, ‖f₂ z‖ ≤ M)
    (hF : 𝓕 (X.indicator f₁) = 𝓕 (X.indicator f₂)) :
    X.indicator f₁ =ᵐ[volume] X.indicator f₂ := by
  have h1i := integrable_indicator_of_bdd hX hR hXsub hm₁ hf₁
  have h2i := integrable_indicator_of_bdd hX hR hXsub hm₂ hf₂
  have h1L := memLp_two_indicator_of_bdd hX hR hXsub hm₁ hf₁
  have h2L := memLp_two_indicator_of_bdd hX hR hXsub hm₂ hf₂
  have hLp_fourier_eq : (𝓕 (h1L.toLp (X.indicator f₁)) : L2R 3) =
      𝓕 (h2L.toLp (X.indicator f₂)) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd (d := 3) h1i h1L, fourier_ae_eq_L2_Rd (d := 3) h2i h2L]
      with ζ h1 h2
    rw [← h1, ← h2, hF]
  have hLp_eq : h1L.toLp (X.indicator f₁) = h2L.toLp (X.indicator f₂) :=
    (Lp.fourierTransformₗᵢ (Rd 3) ℂ).injective hLp_fourier_eq
  filter_upwards [h1L.coeFn_toLp, h2L.coeFn_toLp, Lp.ext_iff.mp hLp_eq] with x hx1 hx2 hxeq
  rw [← hx1, ← hx2, hxeq]

/-- **Multi-frequency inverse source uniqueness.** Two bounded sources on a bounded `X` whose
far fields agree in every direction at every wavenumber of a `DenseFreq` set `D` (e.g. all
`k > 0`, or only the positive rationals) agree almost everywhere. -/
theorem source_ae_eq_of_farField_eq {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {f₁ f₂ : R3 → ℂ} (hm₁ : Measurable f₁)
    (hm₂ : Measurable f₂) {M : ℝ} (hf₁ : ∀ z ∈ X, ‖f₁ z‖ ≤ M) (hf₂ : ∀ z ∈ X, ‖f₂ z‖ ≤ M)
    {D : Set ℝ} (hD : DenseFreq D)
    (hdata : ∀ k ∈ D, ∀ ω : R3, ‖ω‖ = 1 → sourceFarField k X f₁ ω = sourceFarField k X f₂ ω) :
    X.indicator f₁ =ᵐ[volume] X.indicator f₂ :=
  indicator_ae_eq_of_fourier_eq hX hR hXsub hm₁ hm₂ hf₁ hf₂
    (fourier_eq_of_farField_eq hX (integrable_indicator_of_bdd hX hR hXsub hm₁ hf₁)
      (integrable_indicator_of_bdd hX hR hXsub hm₂ hf₂) hD hdata)

end Uniqueness

/-! ### Section 4: Closed-form band-limited recovery and increasing stability -/

section Recovery

/-- Unit direction of `ξ` (an arbitrary fixed unit vector at `ξ = 0`). -/
def shellDir (ξ : R3) : R3 :=
  if ξ = 0 then EuclideanSpace.single 0 1 else ‖ξ‖⁻¹ • ξ

theorem norm_shellDir (ξ : R3) : ‖shellDir ξ‖ = 1 := by
  by_cases hξ : ξ = 0
  · simp [shellDir, hξ]
  · simp only [shellDir, hξ, ↓reduceIte]; exact norm_unit_smul_of_norm hξ

/-- Every `ξ ∈ ℝ³` is on the shell of wavenumber `2π‖ξ‖`, direction `shellDir ξ`. -/
theorem shell_param_dir (ξ : R3) : ((2 * Real.pi * ‖ξ‖) / (2 * Real.pi)) • shellDir ξ = ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [shellDir, hξ, ↓reduceIte]; exact shell_param ξ

/-- **Closed-form band-limited reconstruction** from multi-frequency far-field data
`data k ω ≈ u_k^∞(ω)`, `0 ≤ k ≤ K`:
`f_K(x) = ∫_{‖ξ‖ ≤ K/2π} e^{2πi⟨ξ,x⟩} 4π data(2π‖ξ‖, ξ/‖ξ‖) dξ`. -/
def bandRecon (K : ℝ) (data : ℝ → R3 → ℂ) (x : R3) : ℂ :=
  ∫ ξ in closedBall (0 : R3) (K / (2 * Real.pi)),
    (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) * data (2 * Real.pi * ‖ξ‖) (shellDir ξ))

theorem four_pi_mul_sourceFarField_shell {X : Set R3} (hX : MeasurableSet X) (f : R3 → ℂ)
    (ξ : R3) :
    ((4 * Real.pi : ℝ) : ℂ) * sourceFarField (2 * Real.pi * ‖ξ‖) X f (shellDir ξ) =
      𝓕 (X.indicator f) ξ := by
  rw [← fourier_eq_four_pi_mul_sourceFarField _ hX, shell_param_dir]

/-- With exact data the reconstruction is the band-limited inverse Fourier integral. -/
theorem bandRecon_sourceFarField (K : ℝ) {X : Set R3} (hX : MeasurableSet X) (f : R3 → ℂ)
    (x : R3) :
    bandRecon K (fun k ω => sourceFarField k X f ω) x =
      ∫ ξ in closedBall (0 : R3) (K / (2 * Real.pi)),
        (Real.fourierChar ⟪ξ, x⟫ : ℂ) * 𝓕 (X.indicator f) ξ := by
  unfold bandRecon
  simp_rw [four_pi_mul_sourceFarField_shell hX f]

theorem continuous_fourierChar_inner (x : R3) :
    Continuous (fun ξ : R3 => (Real.fourierChar ⟪ξ, x⟫ : ℂ)) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner
    continuous_const))

theorem norm_fourierChar_inner (ξ x : R3) : ‖(Real.fourierChar ⟪ξ, x⟫ : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- **Convergence of the closed-form reconstruction:** if `𝓕(1_X f)` is integrable, the
band-limited reconstructions converge, as the top wavenumber `K → ∞`, to the inverse Fourier
transform of `𝓕(1_X f)`. -/
theorem tendsto_bandRecon {X : Set R3} (hX : MeasurableSet X) (f : R3 → ℂ)
    (hF : Integrable (𝓕 (X.indicator f))) (x : R3) :
    Tendsto (fun K : ℝ => bandRecon K (fun k ω => sourceFarField k X f ω) x) atTop
      (𝓝 (𝓕⁻ (𝓕 (X.indicator f)) x)) := by
  simp_rw [bandRecon_sourceFarField _ hX]
  have hmono : Monotone (fun K : ℝ => closedBall (0 : R3) (K / (2 * Real.pi))) := fun a b hab =>
    closedBall_subset_closedBall (div_le_div_of_nonneg_right hab (by positivity))
  have hU : (⋃ K : ℝ, closedBall (0 : R3) (K / (2 * Real.pi))) = univ := by
    refine eq_univ_of_forall fun ξ => mem_iUnion.mpr ⟨2 * Real.pi * ‖ξ‖, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact le_of_eq (by field_simp)
  have hint : Integrable (fun ξ : R3 => (Real.fourierChar ⟪ξ, x⟫ : ℂ) * 𝓕 (X.indicator f) ξ) := by
    refine hF.norm.mono' ((continuous_fourierChar_inner x).aestronglyMeasurable.mul hF.1)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_fourierChar_inner, one_mul]
  have hi : IntegrableOn (fun ξ : R3 => (Real.fourierChar ⟪ξ, x⟫ : ℂ) * 𝓕 (X.indicator f) ξ)
      (⋃ K : ℝ, closedBall (0 : R3) (K / (2 * Real.pi))) := by
    rw [hU]; exact hint.integrableOn
  have h := tendsto_setIntegral_of_monotone (μ := volume)
    (fun K => measurableSet_closedBall) hmono hi
  rw [hU, setIntegral_univ] at h
  convert h using 2
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp [Circle.smul_def, real_inner_comm]

/-- **Pointwise recovery:** at every continuity point of `1_X f` (and `𝓕(1_X f)` integrable),
the closed-form reconstructions converge to the source value `(1_X f)(x)`. -/
theorem tendsto_bandRecon_source {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ z ∈ X, ‖f z‖ ≤ M) (hF : Integrable (𝓕 (X.indicator f))) {x : R3}
    (hx : ContinuousAt (X.indicator f) x) :
    Tendsto (fun K : ℝ => bandRecon K (fun k ω => sourceFarField k X f ω) x) atTop
      (𝓝 (X.indicator f x)) := by
  have h := tendsto_bandRecon hX f hF x
  rwa [(integrable_indicator_of_bdd hX hR hXsub hfm hf).fourierInv_fourier_eq hF hx] at h

/-- **Noisy closed-form reconstruction, Lipschitz in the data:** if the measured data are within
`δ` of the true far fields for all `0 ≤ k ≤ K` and unit `ω`, the reconstruction moves by at most
`4π δ |B(0, K/2π)|`. -/
theorem norm_bandRecon_sub_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ z ∈ X, ‖f z‖ ≤ M) {K δ : ℝ} (data : ℝ → R3 → ℂ)
    (hmeas : AEStronglyMeasurable (fun ξ : R3 => data (2 * Real.pi * ‖ξ‖) (shellDir ξ))
      (volume.restrict (closedBall (0 : R3) (K / (2 * Real.pi)))))
    (hδ : ∀ k : ℝ, 0 ≤ k → k ≤ K → ∀ ω : R3, ‖ω‖ = 1 →
      ‖data k ω - sourceFarField k X f ω‖ ≤ δ) (x : R3) :
    ‖bandRecon K data x - bandRecon K (fun k ω => sourceFarField k X f ω) x‖ ≤
      4 * Real.pi * δ * volume.real (closedBall (0 : R3) (K / (2 * Real.pi))) := by
  set B := closedBall (0 : R3) (K / (2 * Real.pi)) with hB
  have hFc := continuous_fourier_of_integrable (integrable_indicator_of_bdd hX hR hXsub hfm hf)
  have hBfin : volume B < ∞ := measure_closedBall_lt_top
  have hk : ∀ ξ ∈ B, 0 ≤ 2 * Real.pi * ‖ξ‖ ∧ 2 * Real.pi * ‖ξ‖ ≤ K := fun ξ hξ => by
    rw [hB, mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity)] at hξ
    exact ⟨by positivity, by linarith⟩
  have hex : IntegrableOn (fun ξ : R3 => (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) * sourceFarField (2 * Real.pi * ‖ξ‖) X f (shellDir ξ))) B := by
    simp_rw [four_pi_mul_sourceFarField_shell hX f]
    exact ((continuous_fourierChar_inner x).mul hFc).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hdiff : ∀ ξ ∈ B, ‖(Real.fourierChar ⟪ξ, x⟫ : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) * data (2 * Real.pi * ‖ξ‖) (shellDir ξ)) -
      (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) * sourceFarField (2 * Real.pi * ‖ξ‖) X f (shellDir ξ))‖ ≤
      4 * Real.pi * δ := fun ξ hξ => by
    rw [← mul_sub, ← mul_sub, norm_mul, norm_fourierChar_inner, one_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (hδ _ (hk ξ hξ).1 (hk ξ hξ).2 _ (norm_shellDir ξ)) (by positivity)
  have hdat : IntegrableOn (fun ξ : R3 => (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) * data (2 * Real.pi * ‖ξ‖) (shellDir ξ))) B := by
    have hsub : IntegrableOn (fun ξ : R3 => (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
        (((4 * Real.pi : ℝ) : ℂ) * data (2 * Real.pi * ‖ξ‖) (shellDir ξ)) -
        (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
        (((4 * Real.pi : ℝ) : ℂ) * sourceFarField (2 * Real.pi * ‖ξ‖) X f (shellDir ξ))) B := by
      refine Integrable.mono' (integrableOn_const hBfin.ne (C := 4 * Real.pi * δ))
        ((((continuous_fourierChar_inner x).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.mul hmeas))).sub hex.1) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
      exact hdiff ξ hξ
    refine (hsub.add hex).congr (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply]; ring
  unfold bandRecon
  rw [← integral_sub hdat hex]
  exact norm_setIntegral_le_of_norm_le_const hBfin hdiff

end Recovery

/-! ### Section 5: Plancherel and increasing stability (Bao–Lin–Triki shape) -/

section Stability

theorem integral_rpow_two_eq_of_eLpNorm_eq {g h : R3 → ℂ} (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) (he : eLpNorm g 2 volume = eLpNorm h 2 volume) :
    ∫ x, ‖g x‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at he
  have hg0 : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ≥0∞).toReal := integral_nonneg fun _ => by positivity
  have hh0 : 0 ≤ ∫ x, ‖h x‖ ^ (2 : ℝ≥0∞).toReal := integral_nonneg fun _ => by positivity
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at he
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2] at he hg0 hh0
  have he' := congrArg (fun t : ℝ => t ^ (2 : ℝ)) he
  rw [← Real.rpow_mul hg0, ← Real.rpow_mul hh0, inv_mul_cancel₀ two_ne_zero, Real.rpow_one,
    Real.rpow_one] at he'
  simp_rw [Real.rpow_two] at he'
  exact he'

/-- **Plancherel** for integrable `L²` functions on `ℝ³`:
`∫ ‖g‖² = ∫ ‖𝓕 g‖²`, and `𝓕 g ∈ L²`. -/
theorem plancherel_R3 {g : R3 → ℂ} (h₁ : Integrable g) (h₂ : MemLp g 2 volume) :
    MemLp (𝓕 g) 2 volume ∧ ∫ x, ‖g x‖ ^ 2 = ∫ ξ, ‖𝓕 g ξ‖ ^ 2 := by
  have hae := fourier_ae_eq_L2_Rd (d := 3) h₁ h₂
  have hF : MemLp (𝓕 g) 2 volume :=
    (Lp.memLp (𝓕 (h₂.toLp g) : L2R 3)).ae_eq hae.symm
  refine ⟨hF, integral_rpow_two_eq_of_eLpNorm_eq h₂ hF ?_⟩
  have hn : ‖(𝓕 (h₂.toLp g) : L2R 3)‖ = ‖h₂.toLp g‖ :=
    (Lp.fourierTransformₗᵢ (Rd 3) ℂ).norm_map _
  rw [Lp.norm_def, Lp.norm_toLp] at hn
  rw [eLpNorm_congr_ae hae]
  exact ((ENNReal.toReal_eq_toReal_iff' h₂.eLpNorm_ne_top (Lp.eLpNorm_ne_top _)).mp hn.symm)

theorem norm_fourier_le_of_farField_le {X : Set R3} (hX : MeasurableSet X) (f : R3 → ℂ)
    {K ε : ℝ} (hdata : ∀ k : ℝ, 0 ≤ k → k ≤ K → ∀ ω : R3, ‖ω‖ = 1 →
      ‖sourceFarField k X f ω‖ ≤ ε) {ξ : R3}
    (hξ : ξ ∈ closedBall (0 : R3) (K / (2 * Real.pi))) :
    ‖𝓕 (X.indicator f) ξ‖ ≤ 4 * Real.pi * ε := by
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity)] at hξ
  rw [← four_pi_mul_sourceFarField_shell hX f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hdata _ (by positivity) (by linarith) _ (norm_shellDir ξ))
    (by positivity)

/-- **Increasing stability for multi-frequency inverse source problems.** Let `g = 1_X f` with
`f` bounded on the bounded set `X`, with far-field data of size at most `ε` at every wavenumber
`0 ≤ k ≤ K` (all unit directions), and with the a-priori `Ḣ¹`-type bound
`∫ ‖ξ‖² ‖𝓕 g(ξ)‖² ≤ Λ`. Then

`‖g‖²_{L²} ≤ (4π ε)² |B(0, K/2π)| + (2π/K)² Λ`:

a **data term** (Lipschitz in `ε`, constant growing like `K³`) plus a **high-frequency tail term**
decaying like `K⁻²` as the top wavenumber `K` grows. -/
theorem integral_norm_sq_le_of_farField_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 ≤ R) (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ z ∈ X, ‖f z‖ ≤ M) {K ε Λ : ℝ} (hK : 0 < K)
    (hdata : ∀ k : ℝ, 0 ≤ k → k ≤ K → ∀ ω : R3, ‖ω‖ = 1 → ‖sourceFarField k X f ω‖ ≤ ε)
    (hΛi : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖𝓕 (X.indicator f) ξ‖ ^ 2))
    (hΛ : ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (X.indicator f) ξ‖ ^ 2 ≤ Λ) :
    ∫ x, ‖X.indicator f x‖ ^ 2 ≤
      (4 * Real.pi * ε) ^ 2 * volume.real (closedBall (0 : R3) (K / (2 * Real.pi))) +
        (2 * Real.pi / K) ^ 2 * Λ := by
  set g := X.indicator f with hg
  set B := closedBall (0 : R3) (K / (2 * Real.pi)) with hB
  have hP := plancherel_R3 (integrable_indicator_of_bdd hX hR hXsub hfm hf)
    (memLp_two_indicator_of_bdd hX hR hXsub hfm hf)
  have hFL := hP.1
  have hpl := hP.2
  have hFi : Integrable (fun ξ => ‖𝓕 g ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hFL.aestronglyMeasurable).mp hFL
  have hsplit := integral_add_compl (μ := volume) (measurableSet_closedBall (x := (0 : R3))
    (ε := K / (2 * Real.pi))) hFi
  rw [hpl, ← hsplit]
  have hε0 : 0 ≤ ε := by
    have := hdata 0 le_rfl hK.le (EuclideanSpace.single 0 1) (by simp)
    exact (norm_nonneg _).trans this
  have hin : ∫ ξ in B, ‖𝓕 g ξ‖ ^ 2 ≤ (4 * Real.pi * ε) ^ 2 * volume.real B := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B)
      (f := fun ξ => ‖𝓕 g ξ‖ ^ 2) measure_closedBall_lt_top (C := (4 * Real.pi * ε) ^ 2)
      (fun ξ hξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_fourier_le_of_farField_le hX f hdata hξ) 2)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ this)
  have hout : ∫ ξ in Bᶜ, ‖𝓕 g ξ‖ ^ 2 ≤ (2 * Real.pi / K) ^ 2 * Λ := by
    have hpt : ∀ ξ ∈ Bᶜ, ‖𝓕 g ξ‖ ^ 2 ≤
        (2 * Real.pi / K) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := fun ξ hξ => by
      simp only [hB, mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hξ
      have h1 : 1 ≤ (2 * Real.pi / K) ^ 2 * ‖ξ‖ ^ 2 := by
        rw [← mul_pow]
        have : 1 ≤ 2 * Real.pi / K * ‖ξ‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hK]
          rw [div_lt_iff₀ (by positivity)] at hξ
          linarith
        nlinarith
      calc ‖𝓕 g ξ‖ ^ 2 = 1 * ‖𝓕 g ξ‖ ^ 2 := (one_mul _).symm
        _ ≤ (2 * Real.pi / K) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2 := by gcongr
        _ = _ := by ring
    calc ∫ ξ in Bᶜ, ‖𝓕 g ξ‖ ^ 2
        ≤ ∫ ξ in Bᶜ, (2 * Real.pi / K) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) :=
          setIntegral_mono_on hFi.integrableOn (hΛi.const_mul _).integrableOn
            measurableSet_closedBall.compl hpt
      _ = (2 * Real.pi / K) ^ 2 * ∫ ξ in Bᶜ, ‖ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2 := integral_const_mul _ _
      _ ≤ (2 * Real.pi / K) ^ 2 * Λ := by
          gcongr
          exact (setIntegral_le_integral hΛi (Eventually.of_forall fun _ => by positivity)).trans
            hΛ
  linarith

end Stability

/-! ### Section 6: Non-radiating sources exist (single-frequency non-uniqueness) -/

section NonRadiating

open Laplacian
open scoped ContDiff

/-- A smooth compactly supported function is a Schwartz map. -/
def schwartzOfCompactSupport (g : R3 → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    SchwartzMap R3 ℂ where
  toFun := g
  smooth' := hg
  decay' k n := by
    have hcont : Continuous (fun x : R3 => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      (continuous_norm.pow k).mul (hg.continuous_iteratedFDeriv (mod_cast le_top)).norm
    have hcs : HasCompactSupport (fun x : R3 => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      (hc.iteratedFDeriv n).norm.mul_left
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
    exact ⟨C, fun x => (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hC x)⟩

/-- The bump `b` with `b = 1` on `closedBall 0 (1/2)` and `tsupport b = closedBall 0 1`. -/
def unitBump : ContDiffBump (0 : R3) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A concrete nonzero compactly supported Schwartz source profile. -/
def bumpSchwartz : SchwartzMap R3 ℂ :=
  schwartzOfCompactSupport (fun x => ((unitBump x : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp unitBump.contDiff)
    (unitBump.hasCompactSupport.comp_left Complex.ofReal_zero)

theorem bumpSchwartz_apply (x : R3) : bumpSchwartz x = ((unitBump x : ℝ) : ℂ) := rfl

theorem bumpSchwartz_zero : bumpSchwartz 0 = 1 := by
  rw [bumpSchwartz_apply, unitBump.one_of_mem_closedBall (by simp [unitBump])]
  simp

theorem tsupport_bumpSchwartz : tsupport (bumpSchwartz : R3 → ℂ) ⊆ closedBall (0 : R3) 1 := by
  have h : (bumpSchwartz : R3 → ℂ) = (fun t : ℝ => (t : ℂ)) ∘ unitBump := rfl
  rw [h]
  refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
  rw [unitBump.tsupport_eq]
  simp [unitBump]

/-- The Helmholtz image `ψ = (Δ + k²) φ` of a Schwartz profile `φ`. -/
def helmholtzImage (k : ℝ) (φ : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  Δ φ + ((k ^ 2 : ℝ) : ℂ) • φ

/-- **Fourier symbol of the Helmholtz operator:** `𝓕((Δ + k²) φ)(ξ) = (k² - 4π²‖ξ‖²) 𝓕 φ(ξ)`. -/
theorem fourier_helmholtzImage (k : ℝ) (φ : SchwartzMap R3 ℂ) (ξ : R3) :
    𝓕 (helmholtzImage k φ : R3 → ℂ) ξ =
      ((k ^ 2 - (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (φ : R3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, helmholtzImage,
    FourierAdd.fourier_add, FourierSMul.fourier_smul, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    FourierSMul.fourier_smul, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  simp only [add_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : (fun x : R3 => ‖x‖ ^ 2).HasTemperateGrowth)]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- `(Δ + k²) φ` is non-radiating at `k` in the far-field sense, as a source on any `X` that
contains its support. -/
theorem isNonRadiating_helmholtzImage {k : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X)
    (φ : SchwartzMap R3 ℂ)
    (hsupp : X.indicator (helmholtzImage k φ : R3 → ℂ) = helmholtzImage k φ) :
    IsNonRadiating k X (helmholtzImage k φ) := by
  rw [isNonRadiating_iff_fourier_sphere hk hX, hsupp]
  intro ξ hξ
  rw [fourier_helmholtzImage, hξ]
  have : k ^ 2 - (2 * Real.pi) ^ 2 * (k / (2 * Real.pi)) ^ 2 = 0 := by field_simp; ring
  rw [this, Complex.ofReal_zero, zero_mul]

theorem tsupport_laplacian_subset (φ : SchwartzMap R3 ℂ) :
    Function.support ((Δ φ : SchwartzMap R3 ℂ) : R3 → ℂ) ⊆ tsupport (φ : R3 → ℂ) := by
  intro x hx
  by_contra hnot
  apply hx
  rw [SchwartzMap.laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : iteratedFDeriv ℝ 2 (φ : R3 → ℂ) x = 0 :=
    Function.notMem_support.mp fun h => hnot (support_iteratedFDeriv_subset 2 h)
  rw [this]
  rfl

theorem helmholtzImage_eq_zero_of_notMem (k : ℝ) (φ : SchwartzMap R3 ℂ) {x : R3}
    (hx : x ∉ tsupport (φ : R3 → ℂ)) : helmholtzImage k φ x = 0 := by
  have h1 : ((Δ φ : SchwartzMap R3 ℂ) : R3 → ℂ) x = 0 :=
    Function.notMem_support.mp fun h => hx (tsupport_laplacian_subset φ h)
  have h2 : (φ : R3 → ℂ) x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [helmholtzImage, add_apply, h1, h2]

/-- A Schwartz map whose Fourier transform vanishes off a sphere of positive radius is zero. -/
theorem eq_zero_of_fourier_eq_zero_off_sphere {c : ℝ} (hc : 0 < c) (φ : SchwartzMap R3 ℂ)
    (h : ∀ ξ : R3, ‖ξ‖ ≠ c → 𝓕 (φ : R3 → ℂ) ξ = 0) : φ = 0 := by
  have hcont : Continuous (𝓕 (φ : R3 → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).continuous
  have hdense : Dense {ξ : R3 | ‖ξ‖ ≠ c} := by
    rw [Metric.dense_iff]
    intro x ε hε
    by_cases hx : ‖x‖ = c
    · refine ⟨(1 + ε / (2 * c)) • x, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have : (1 + ε / (2 * c)) • x - x = (ε / (2 * c)) • x := by
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [this, norm_smul, hx, Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
        linarith
      · simp only [Set.mem_ofPred_eq, norm_smul, hx, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        intro h'
        have : ε / (2 * c) * c = 0 := by linarith
        have : ε / (2 * c) = 0 := by
          rcases mul_eq_zero.mp this with h0 | h0
          · exact h0
          · exact absurd h0 hc.ne'
        have : 0 < ε / (2 * c) := by positivity
        linarith
    · exact ⟨x, mem_ball_self hε, hx⟩
  have hF : 𝓕 (φ : R3 → ℂ) = 0 :=
    Continuous.ext_on hdense hcont continuous_const fun ξ hξ => h ξ hξ
  have hF' : 𝓕 φ = 0 := by
    ext ξ
    rw [SchwartzMap.fourier_coe, hF]
    rfl
  have hinv : (𝓕⁻ (𝓕 φ : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ) = φ := fourierInv_fourier_eq φ
  rw [← hinv, hF', fourierInv_zero]

/-- **Single-frequency non-uniqueness.** For every wavenumber `k > 0` there is a bounded,
continuous source supported in `closedBall 0 1`, **not** a.e. zero, whose far field vanishes in
every direction at `k`: it is indistinguishable from the zero source at that one frequency. -/
theorem exists_nonRadiating_source {k : ℝ} (hk : 0 < k) :
    ∃ f : R3 → ℂ, Continuous f ∧ (∃ M, ∀ z, ‖f z‖ ≤ M) ∧
      (∀ z, z ∉ closedBall (0 : R3) 1 → f z = 0) ∧
      IsNonRadiating k (closedBall (0 : R3) 1) f ∧
      ¬ (closedBall (0 : R3) 1).indicator f =ᵐ[volume] 0 := by
  set ψ := helmholtzImage k bumpSchwartz with hψ
  have hout : ∀ z, z ∉ closedBall (0 : R3) 1 → ψ z = 0 := fun z hz =>
    helmholtzImage_eq_zero_of_notMem k bumpSchwartz fun h => hz (tsupport_bumpSchwartz h)
  have hind : (closedBall (0 : R3) 1).indicator (ψ : R3 → ℂ) = ψ := by
    funext z
    by_cases hz : z ∈ closedBall (0 : R3) 1
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hout z hz]
  obtain ⟨M, hM⟩ := ψ.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : R3) 1) hout)
  refine ⟨ψ, ψ.continuous, ⟨M, hM⟩, hout,
    isNonRadiating_helmholtzImage hk measurableSet_closedBall bumpSchwartz hind, ?_⟩
  intro hae
  rw [hind] at hae
  have hFψ : ∀ ξ, 𝓕 (ψ : R3 → ℂ) ξ = 0 := fun ξ => by
    rw [Real.fourier_eq]
    refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero R3 ℂ)
    filter_upwards [hae] with x hx
    simp [hx]
  have hc : 0 < k / (2 * Real.pi) := by positivity
  have h0 : bumpSchwartz = 0 := by
    refine eq_zero_of_fourier_eq_zero_off_sphere hc bumpSchwartz fun ξ hξ => ?_
    have h := hFψ ξ
    rw [fourier_helmholtzImage] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    intro h'
    rw [Complex.ofReal_eq_zero] at h'
    apply hξ
    have hsq : ‖ξ‖ ^ 2 = (k / (2 * Real.pi)) ^ 2 := by field_simp; linarith
    exact (pow_left_inj₀ (norm_nonneg ξ) hc.le two_ne_zero).mp hsq
  have := bumpSchwartz_zero
  rw [h0, zero_apply] at this
  exact zero_ne_one this

/-- **Multi-frequency data are necessary and sufficient:** the single-frequency non-radiating
source of `exists_nonRadiating_source` radiates at some wavenumber of every `DenseFreq` set. -/
theorem exists_radiating_freq {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ z ∈ X, ‖f z‖ ≤ M) (hne : ¬ X.indicator f =ᵐ[volume] 0) {D : Set ℝ}
    (hD : DenseFreq D) : ∃ k ∈ D, ¬ IsNonRadiating k X f := by
  by_contra hall
  push Not at hall
  apply hne
  have hM0 : ∀ z ∈ X, ‖(0 : R3 → ℂ) z‖ ≤ max M 0 := fun z _ => by simp
  have hfM : ∀ z ∈ X, ‖f z‖ ≤ max M 0 := fun z hz => (hf z hz).trans (le_max_left _ _)
  have h := source_ae_eq_of_farField_eq (f₂ := (0 : R3 → ℂ)) hX hR hXsub hfm measurable_const
    hfM hM0 hD fun k hk v hv => by
      rw [hall k hk v hv]
      simp [sourceFarField]
  refine h.trans (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X <;> simp [hx]

end NonRadiating

/-! ### Section 7: Capstone -/

section Capstone

/-- **Multi-frequency inverse source tomography in `ℝ³` (capstone).** For a bounded measurable
source `f` on a bounded measurable `X ⊆ closedBall 0 R`:

1. at every `k > 0`, `f` is non-radiating iff `𝓕(1_X f)` vanishes on the sphere `‖ξ‖ = k/2π`;
2. at every `k` and unit `ω`, `4πr e^{-ikr} u_k(rω) → 4π u_k^∞(ω)` as `r → ∞`;
3. far fields at all `k > 0` (all unit directions) determine `1_X f` almost everywhere;
4. for `K > 0`, data of size `≤ ε` on `0 ≤ k ≤ K` and the a-priori bound
   `∫ ‖ξ‖² ‖𝓕(1_X f)‖² ≤ Λ` give `‖1_X f‖²_{L²} ≤ (4πε)² |B(0,K/2π)| + (2π/K)² Λ`;
5. single-frequency data never suffice: at every `k > 0` a nonzero source supported in
   `closedBall 0 1` is non-radiating. -/
theorem inverse_source_multifrequency_capstone {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 ≤ R) (hXsub : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hfm : Measurable f) {M : ℝ}
    (hf : ∀ z ∈ X, ‖f z‖ ≤ M) :
    (∀ k : ℝ, 0 < k →
      (IsNonRadiating k X f ↔ ∀ ξ : R3, ‖ξ‖ = k / (2 * Real.pi) → 𝓕 (X.indicator f) ξ = 0)) ∧
    (∀ (k : ℝ) (ω : R3), ‖ω‖ = 1 →
      Tendsto (fun r : ℝ => farNorm k r * radiatedField k X f (r • ω)) atTop
        (𝓝 (((4 * Real.pi : ℝ) : ℂ) * sourceFarField k X f ω))) ∧
    (∀ f₂ : R3 → ℂ, Measurable f₂ → (∀ z ∈ X, ‖f₂ z‖ ≤ M) →
      (∀ k : ℝ, 0 < k → ∀ ω : R3, ‖ω‖ = 1 → sourceFarField k X f ω = sourceFarField k X f₂ ω) →
      X.indicator f =ᵐ[volume] X.indicator f₂) ∧
    (∀ K ε Λ : ℝ, 0 < K →
      (∀ k : ℝ, 0 ≤ k → k ≤ K → ∀ ω : R3, ‖ω‖ = 1 → ‖sourceFarField k X f ω‖ ≤ ε) →
      Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖𝓕 (X.indicator f) ξ‖ ^ 2) →
      ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (X.indicator f) ξ‖ ^ 2 ≤ Λ →
      ∫ x, ‖X.indicator f x‖ ^ 2 ≤
        (4 * Real.pi * ε) ^ 2 * volume.real (closedBall (0 : R3) (K / (2 * Real.pi))) +
          (2 * Real.pi / K) ^ 2 * Λ) ∧
    (∀ k : ℝ, 0 < k → ∃ g : R3 → ℂ, Continuous g ∧ (∃ C, ∀ z, ‖g z‖ ≤ C) ∧
      (∀ z, z ∉ closedBall (0 : R3) 1 → g z = 0) ∧
      IsNonRadiating k (closedBall (0 : R3) 1) g ∧
      ¬ (closedBall (0 : R3) 1).indicator g =ᵐ[volume] 0) :=
  ⟨fun _ hk => isNonRadiating_iff_fourier_sphere hk hX f,
    fun k _ hω => tendsto_farNorm_radiatedField k hX hR hXsub hfm hf hω,
    fun _ hm₂ hf₂ hdata => source_ae_eq_of_farField_eq hX hR hXsub hfm hm₂ hf hf₂ denseFreq_Ioi
      hdata,
    fun _ _ _ hK hdata hΛi hΛ =>
      integral_norm_sq_le_of_farField_le hX hR hXsub hfm hf hK hdata hΛi hΛ,
    fun _ hk => exists_nonRadiating_source hk⟩

end Capstone

end MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D
