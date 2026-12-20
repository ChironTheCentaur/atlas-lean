/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Relativistic Klein–Gordon Tomography in `ℝ³`: Separating `V` and `q` with `±ω`

We pin the stationary Klein–Gordon equation with an electrostatic (time-component) potential `V`
and a scalar (Lorentz-scalar / mass-shift) potential `q`,
`(-Δ + m² - (ω - V)²) u = q u`,
and show how the **frequency pair `±ω`** separates the two potentials.

## Fidelity notes (pinned conventions)

* `kgOperator m ω V q u x = -Δu + m²u - (ω - V)²u - q u` is the literal operator.
* `kgOperator_eq`: it is a Helmholtz/Schrödinger operator at the **mass-shell energy**
  `k² = ω² - m²` (`massShell`) with the **exact** effective potential
  `kgEffPot ω V q = 2ωV - V² - q`. With the PDE written as above, the linear (Born) part is
  `2ωV - q` (`kgLinPot`); the dispatch's `2ωV + q` corresponds to the opposite sign of `q`.
* `massShell m (-ω) = massShell m ω`: the pair `±ω` probes the **same** Ewald sphere.

## Main results

1. **Exact potential-level separation (no Born):** `kgEffPot_sub_neg` (odd part `4ωV`, the `V²`
   term cancels exactly), `kgEffPot_add_neg` (even part `-2(V² + q)`), closed forms
   `potential_eq_of_pm`, `scalar_eq_of_pm`, uniqueness `kg_pm_unique`, and the reduction
   `kg_reduction_to_schrodinger`: any injective Schrödinger data map at energy `ω² - m²` applied at
   `±ω` determines `(V, q)`.
2. **Single-frequency obstruction:** `kgEffPot_ambiguousScalar`, `single_frequency_not_injective`:
   one `ω` sees only `2ωV - V² - q`, so every `V'` is compatible with some `q'`.
3. **Linearised model and its `V²` floor:** `kgEffPot_sub_kgLinPot` (`-V²` exactly),
   `kgLinPot_sub_neg`, `kgLinPot_add_neg`, `linear_model_scalar_error` (using the linear model on
   exact potentials misreads `q` by exactly `V²`).
4. **Plane waves and dispersion:** `laplacian_planeWave`, `kgOperator_const_planeWave`,
   `kg_const_dispersion_iff` (`k² = (ω - V₀)² - m² + q₀`), `kg_free_massShell_iff`, and the exact
   homogeneous inversion `const_background_recovery` from the two wavenumbers at `±ω`.
5. **Born data at `±ω`:** `bornAmp_eq_fourier` (first Born amplitude `= -(4π)⁻¹ 𝓕W` at the transfer
   vector), `kgBornData_sub_neg` (`= -(ω/π) 𝓕V`), `kgBornData_add_neg` (`= (2π)⁻¹ 𝓕(V² + q)`),
   closed forms `fourier_potential_eq`, `fourier_scalarSq_eq`, noise bounds
   `noisy_potential_bound` (`π(δp + δm)/|ω|`), `noisy_scalarSq_bound` (`2π(δp + δm)`), the
   Born-data `V²` floor `linear_model_floor` (`= ‖𝓕(V²)(ξ)‖ ≤ ∫‖V‖²`), attained in the forward
   direction for real `V` (`linear_model_floor_forward`).
6. **Coverage and uniqueness:** `exists_unit_orthogonal`, `exists_unit_pair` (every
   `‖ξ‖ ≤ k/π` is a transfer vector), `kg_ball_recovery` (one pair `±ω` gives `𝓕V` and
   `𝓕(V² + q)` on the whole ball `‖ξ‖ ≤ k/π`), `ae_eq_of_fourier_eq`, and
   `kg_born_uniqueness`: Born data at `±ω` for all `ω > |m|` determine `V` and `q` a.e.
7. **Capstone:** `relativistic_klein_gordon_tomography_capstone`.

## NOT ATTACKED

* Existence of the KG scattering solution / Lippmann–Schwinger for `kgEffPot` and the derivation of
  the first Born far field from it (the Born amplitude is the pinned data model; cf. main's
  `HelmholtzPDERadiation` and the Yukawa/KG rung Q4, PR #660).
* Klein paradox / supercritical `V` (`|V| > ω - m` regions), spin (Dirac, cf. L2 #617), nonlinear
  (beyond-Born) data, partial or noisy-in-`ω` data, Born remainder bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D

open MeasureTheory FourierTransform Laplacian
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
  (ComplexVec3 cgoPlaneWave evalR cdot laplacian_cgoPlaneWave)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND (fourier_ae_eq_L2_Rd)

/-! ### Section 1: the operator, the mass shell, and exact `±ω` separation -/

/-- The literal stationary Klein–Gordon operator `-Δu + m²u - (ω - V)²u - q u`. -/
def kgOperator (m ω : ℝ) (V q u : R3 → ℂ) (x : R3) : ℂ :=
  -Δ u x + (m : ℂ) ^ 2 * u x - ((ω : ℂ) - V x) ^ 2 * u x - q x * u x

/-- The exact effective (Schrödinger) potential `2ωV - V² - q` at frequency `ω`. -/
def kgEffPot (ω : ℝ) (V q : R3 → ℂ) (x : R3) : ℂ :=
  2 * (ω : ℂ) * V x - V x ^ 2 - q x

/-- The linearised (Born-in-`(V, q)`) potential `2ωV - q`. -/
def kgLinPot (ω : ℝ) (V q : R3 → ℂ) (x : R3) : ℂ :=
  2 * (ω : ℂ) * V x - q x

/-- The mass-shell energy `k² = ω² - m²`. -/
def massShell (m ω : ℝ) : ℝ :=
  ω ^ 2 - m ^ 2

/-- **KG = Helmholtz at the mass shell plus the exact effective potential.** -/
theorem kgOperator_eq (m ω : ℝ) (V q u : R3 → ℂ) (x : R3) :
    kgOperator m ω V q u x =
      -(Δ u x + ((massShell m ω : ℝ) : ℂ) * u x) + kgEffPot ω V q x * u x := by
  simp only [kgOperator, kgEffPot, massShell]
  push_cast
  ring

/-- `±ω` lie on the same mass shell (same Ewald sphere). -/
theorem massShell_neg (m ω : ℝ) : massShell m (-ω) = massShell m ω := by
  simp [massShell]

/-- **Odd part is exactly `4ωV`** (the `V²` term cancels; no Born approximation). -/
theorem kgEffPot_sub_neg (ω : ℝ) (V q : R3 → ℂ) (x : R3) :
    kgEffPot ω V q x - kgEffPot (-ω) V q x = 4 * (ω : ℂ) * V x := by
  simp only [kgEffPot]
  push_cast
  ring

/-- **Even part is exactly `-2(V² + q)`.** -/
theorem kgEffPot_add_neg (ω : ℝ) (V q : R3 → ℂ) (x : R3) :
    kgEffPot ω V q x + kgEffPot (-ω) V q x = -2 * (V x ^ 2 + q x) := by
  simp only [kgEffPot]
  push_cast
  ring

/-- Closed-form `V` from the effective potentials at `±ω`. -/
theorem potential_eq_of_pm {ω : ℝ} (hω : ω ≠ 0) (V q : R3 → ℂ) (x : R3) :
    V x = (kgEffPot ω V q x - kgEffPot (-ω) V q x) / (4 * (ω : ℂ)) := by
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [kgEffPot_sub_neg]
  field_simp

/-- Closed-form `q` from the effective potentials at `±ω` (`V²` corrected exactly). -/
theorem scalar_eq_of_pm {ω : ℝ} (hω : ω ≠ 0) (V q : R3 → ℂ) (x : R3) :
    q x = -(kgEffPot ω V q x + kgEffPot (-ω) V q x) / 2 -
      ((kgEffPot ω V q x - kgEffPot (-ω) V q x) / (4 * (ω : ℂ))) ^ 2 := by
  rw [← potential_eq_of_pm hω, kgEffPot_add_neg]
  ring

/-- **Exact uniqueness from `±ω`:** the effective potentials at `ω` and `-ω` determine `(V, q)`. -/
theorem kg_pm_unique {ω : ℝ} (hω : ω ≠ 0) {V₁ q₁ V₂ q₂ : R3 → ℂ}
    (hp : kgEffPot ω V₁ q₁ = kgEffPot ω V₂ q₂)
    (hm : kgEffPot (-ω) V₁ q₁ = kgEffPot (-ω) V₂ q₂) : V₁ = V₂ ∧ q₁ = q₂ := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · rw [potential_eq_of_pm hω V₁ q₁ x, potential_eq_of_pm hω V₂ q₂ x, hp, hm]
  · rw [scalar_eq_of_pm hω V₁ q₁ x, scalar_eq_of_pm hω V₂ q₂ x, hp, hm]

/-- **Reduction to two Schrödinger problems at the same energy.** If the (abstract) data map
`data E` of Schrödinger potentials at energy `E = ω² - m²` is injective, KG data at `±ω` determine
`(V, q)`. -/
theorem kg_reduction_to_schrodinger {D : Type*} (data : ℝ → (R3 → ℂ) → D) {m ω : ℝ}
    (hω : ω ≠ 0) (hinj : Function.Injective (data (massShell m ω))) {V₁ q₁ V₂ q₂ : R3 → ℂ}
    (hp₁ : data (massShell m ω) (kgEffPot ω V₁ q₁) = data (massShell m ω) (kgEffPot ω V₂ q₂))
    (hm₁ : data (massShell m (-ω)) (kgEffPot (-ω) V₁ q₁) =
      data (massShell m (-ω)) (kgEffPot (-ω) V₂ q₂)) : V₁ = V₂ ∧ q₁ = q₂ := by
  rw [massShell_neg] at hm₁
  exact kg_pm_unique hω (hinj hp₁) (hinj hm₁)

/-! ### Section 2: single-frequency obstruction and the linearised model -/

/-- The scalar potential that makes `V'` indistinguishable from `(V, q)` at one frequency `ω`. -/
def ambiguousScalar (ω : ℝ) (V q V' : R3 → ℂ) (x : R3) : ℂ :=
  2 * (ω : ℂ) * V' x - V' x ^ 2 - kgEffPot ω V q x

/-- **Single-frequency ambiguity:** every `V'` is matched by `ambiguousScalar`. -/
theorem kgEffPot_ambiguousScalar (ω : ℝ) (V q V' : R3 → ℂ) :
    kgEffPot ω V' (ambiguousScalar ω V q V') = kgEffPot ω V q := by
  funext x
  simp only [kgEffPot, ambiguousScalar]
  ring

/-- **One frequency cannot separate `V` from `q`.** -/
theorem single_frequency_not_injective (ω : ℝ) :
    ∃ V₁ q₁ V₂ q₂ : R3 → ℂ, V₁ ≠ V₂ ∧ kgEffPot ω V₁ q₁ = kgEffPot ω V₂ q₂ := by
  refine ⟨0, 0, fun _ => 1, ambiguousScalar ω 0 0 (fun _ => 1), ?_,
    (kgEffPot_ambiguousScalar ω 0 0 (fun _ => 1)).symm⟩
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The exact effective potential differs from the linear model by exactly `-V²`. -/
theorem kgEffPot_sub_kgLinPot (ω : ℝ) (V q : R3 → ℂ) (x : R3) :
    kgEffPot ω V q x - kgLinPot ω V q x = -V x ^ 2 := by
  simp only [kgEffPot, kgLinPot]
  ring

/-- Linear model, odd part: `4ωV`. -/
theorem kgLinPot_sub_neg (ω : ℝ) (V q : R3 → ℂ) (x : R3) :
    kgLinPot ω V q x - kgLinPot (-ω) V q x = 4 * (ω : ℂ) * V x := by
  simp only [kgLinPot]
  push_cast
  ring

/-- Linear model, even part: `-2q`. -/
theorem kgLinPot_add_neg (ω : ℝ) (V q : R3 → ℂ) (x : R3) :
    kgLinPot ω V q x + kgLinPot (-ω) V q x = -2 * q x := by
  simp only [kgLinPot]
  push_cast
  ring

/-- **The `V²` floor:** reading `q` from the even part with the linear model misreads it by `V²`. -/
theorem linear_model_scalar_error (ω : ℝ) (V q : R3 → ℂ) (x : R3) :
    -(kgEffPot ω V q x + kgEffPot (-ω) V q x) / 2 - q x = V x ^ 2 := by
  rw [kgEffPot_add_neg]
  ring

/-! ### Section 3: plane waves and the dispersion relation -/

/-- The plane wave `e^{i k ⟨θ, x⟩}`. -/
def planeWave (k : ℝ) (θ x : R3) : ℂ :=
  Complex.exp (Complex.I * ((k * ⟪θ, x⟫ : ℝ) : ℂ))

theorem planeWave_eq_cgo (k : ℝ) (θ : R3) :
    planeWave k θ = cgoPlaneWave ⟨k • θ, 0⟩ := by
  funext x
  simp [planeWave, cgoPlaneWave, evalR, real_inner_smul_left]

theorem planeWave_ne_zero (k : ℝ) (θ x : R3) : planeWave k θ x ≠ 0 :=
  Complex.exp_ne_zero _

/-- `Δ e^{ik⟨θ,x⟩} = -k²‖θ‖² e^{ik⟨θ,x⟩}` (via main's `laplacian_cgoPlaneWave`). -/
theorem laplacian_planeWave (k : ℝ) (θ x : R3) :
    Δ (planeWave k θ) x = -((k ^ 2 * ‖θ‖ ^ 2 : ℝ) : ℂ) * planeWave k θ x := by
  have h := laplacian_cgoPlaneWave ⟨k • θ, 0⟩ x
  have hc : cdot ⟨k • θ, 0⟩ ⟨k • θ, 0⟩ = ((k ^ 2 * ‖θ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [cdot, inner_zero_left, inner_zero_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    ring
  rw [hc, ← planeWave_eq_cgo] at h
  linear_combination h

/-- The KG operator on a plane wave in a constant background `(V₀, q₀)` is a multiplier. -/
theorem kgOperator_const_planeWave (m ω k V₀ q₀ : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (x : R3) :
    kgOperator m ω (fun _ => (V₀ : ℂ)) (fun _ => (q₀ : ℂ)) (planeWave k θ) x =
      ((k ^ 2 + m ^ 2 - (ω - V₀) ^ 2 - q₀ : ℝ) : ℂ) * planeWave k θ x := by
  simp only [kgOperator, laplacian_planeWave, hθ]
  push_cast
  ring

/-- **Dispersion relation in a constant background:** `k² = (ω - V₀)² - m² + q₀`. -/
theorem kg_const_dispersion_iff (m ω k V₀ q₀ : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (x : R3) :
    kgOperator m ω (fun _ => (V₀ : ℂ)) (fun _ => (q₀ : ℂ)) (planeWave k θ) x = 0 ↔
      k ^ 2 = (ω - V₀) ^ 2 - m ^ 2 + q₀ := by
  rw [kgOperator_const_planeWave m ω k V₀ q₀ hθ x, mul_eq_zero,
    or_iff_left (planeWave_ne_zero k θ x), Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- **Free mass shell:** a unit plane wave solves the free KG equation iff `k² = ω² - m²`;
the same `k` works for `-ω`. -/
theorem kg_free_massShell_iff (m ω k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (x : R3) :
    kgOperator m ω (fun _ => ((0 : ℝ) : ℂ)) (fun _ => ((0 : ℝ) : ℂ)) (planeWave k θ) x = 0 ↔
      k ^ 2 = massShell m ω := by
  rw [kg_const_dispersion_iff m ω k 0 0 hθ x, massShell]
  constructor <;> intro h <;> linarith

/-- **Exact homogeneous inversion from `±ω`:** the two wavenumbers determine `(V₀, q₀)`. -/
theorem const_background_recovery {m ω V₀ q₀ kp km : ℝ} (hω : ω ≠ 0)
    (hp₁ : kp ^ 2 = (ω - V₀) ^ 2 - m ^ 2 + q₀) (hm₁ : km ^ 2 = (-ω - V₀) ^ 2 - m ^ 2 + q₀) :
    V₀ = (km ^ 2 - kp ^ 2) / (4 * ω) ∧
      q₀ = (kp ^ 2 + km ^ 2) / 2 - ω ^ 2 - V₀ ^ 2 + m ^ 2 := by
  refine ⟨?_, by rw [hp₁, hm₁]; ring⟩
  rw [hp₁, hm₁]
  field_simp
  ring

/-! ### Section 4: first Born data at `±ω` -/

/-- First Born far-field amplitude of a Schrödinger potential `W` at wavenumber `k`, incident
direction `θ`, observation direction `θ'`: `-(4π)⁻¹ ∫ e^{-ik⟨θ' - θ, x⟩} W(x) dx`. -/
def bornAmp (k : ℝ) (W : R3 → ℂ) (θ θ' : R3) : ℂ :=
  -(1 / (4 * Real.pi) : ℂ) *
    ∫ x, Complex.exp (-(Complex.I * ((k * ⟪θ' - θ, x⟫ : ℝ) : ℂ))) * W x

/-- Transfer vector `(k / 2π)(θ' - θ)` (Mathlib's `𝓕` uses `e^{-2πi⟨x,ξ⟩}`). -/
def transferVec (k : ℝ) (θ θ' : R3) : R3 :=
  (k / (2 * Real.pi)) • (θ' - θ)

/-- Mass-shell wavenumber `k = √(ω² - m²)`. -/
def kgWavenumber (m ω : ℝ) : ℝ :=
  Real.sqrt (massShell m ω)

/-- KG Born data at frequency `ω`: the first Born amplitude of the exact effective potential at the
mass-shell wavenumber. -/
def kgBornData (m ω : ℝ) (V q : R3 → ℂ) (θ θ' : R3) : ℂ :=
  bornAmp (kgWavenumber m ω) (kgEffPot ω V q) θ θ'

theorem kgWavenumber_neg (m ω : ℝ) : kgWavenumber m (-ω) = kgWavenumber m ω := by
  simp [kgWavenumber, massShell_neg]

/-- **Born amplitude = Fourier transform at the transfer vector.** -/
theorem bornAmp_eq_fourier (k : ℝ) (W : R3 → ℂ) (θ θ' : R3) :
    bornAmp k W θ θ' = -(1 / (4 * Real.pi) : ℂ) * 𝓕 W (transferVec k θ θ') := by
  rw [bornAmp, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [transferVec, smul_eq_mul]
  congr 2
  rw [real_inner_smul_right, real_inner_comm]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

theorem integrable_phase_mul {W : R3 → ℂ} (hW : Integrable W) (k : ℝ) (θ θ' : R3) :
    Integrable (fun x => Complex.exp (-(Complex.I * ((k * ⟪θ' - θ, x⟫ : ℝ) : ℂ))) * W x) := by
  refine hW.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · rw [Complex.norm_exp]
    simp

theorem bornAmp_add {W₁ W₂ : R3 → ℂ} (h₁ : Integrable W₁) (h₂ : Integrable W₂) (k : ℝ)
    (θ θ' : R3) :
    bornAmp k (fun x => W₁ x + W₂ x) θ θ' = bornAmp k W₁ θ θ' + bornAmp k W₂ θ θ' := by
  simp only [bornAmp, mul_add]
  rw [integral_add (integrable_phase_mul h₁ k θ θ') (integrable_phase_mul h₂ k θ θ')]
  ring

theorem bornAmp_sub {W₁ W₂ : R3 → ℂ} (h₁ : Integrable W₁) (h₂ : Integrable W₂) (k : ℝ)
    (θ θ' : R3) :
    bornAmp k W₁ θ θ' - bornAmp k W₂ θ θ' = bornAmp k (fun x => W₁ x - W₂ x) θ θ' := by
  simp only [bornAmp, mul_sub]
  rw [integral_sub (integrable_phase_mul h₁ k θ θ') (integrable_phase_mul h₂ k θ θ')]
  ring

theorem bornAmp_const_mul (c : ℂ) (W : R3 → ℂ) (k : ℝ) (θ θ' : R3) :
    bornAmp k (fun x => c * W x) θ θ' = c * bornAmp k W θ θ' := by
  simp only [bornAmp, mul_left_comm _ c, integral_const_mul]

theorem integrable_kgEffPot {V q : R3 → ℂ} (hV : Integrable V) (hV2 : Integrable fun x => V x ^ 2)
    (hq : Integrable q) (ω : ℝ) : Integrable (kgEffPot ω V q) :=
  ((hV.const_mul (2 * (ω : ℂ))).sub hV2).sub hq

/-- **Odd Born data:** `d(ω) - d(-ω) = -(ω/π) 𝓕V(ξ)`. -/
theorem kgBornData_sub_neg {V q : R3 → ℂ} (hV : Integrable V)
    (hV2 : Integrable fun x => V x ^ 2) (hq : Integrable q) (m ω : ℝ) (θ θ' : R3) :
    kgBornData m ω V q θ θ' - kgBornData m (-ω) V q θ θ' =
      -((ω / Real.pi : ℝ) : ℂ) * 𝓕 V (transferVec (kgWavenumber m ω) θ θ') := by
  rw [kgBornData, kgBornData, kgWavenumber_neg,
    bornAmp_sub (integrable_kgEffPot hV hV2 hq ω) (integrable_kgEffPot hV hV2 hq (-ω))]
  have hfun : (fun x => kgEffPot ω V q x - kgEffPot (-ω) V q x) =
      fun x => (4 * (ω : ℂ)) * V x := by
    funext x
    rw [kgEffPot_sub_neg]
  rw [hfun, bornAmp_const_mul, bornAmp_eq_fourier]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **Even Born data:** `d(ω) + d(-ω) = (2π)⁻¹ 𝓕(V² + q)(ξ)`. -/
theorem kgBornData_add_neg {V q : R3 → ℂ} (hV : Integrable V)
    (hV2 : Integrable fun x => V x ^ 2) (hq : Integrable q) (m ω : ℝ) (θ θ' : R3) :
    kgBornData m ω V q θ θ' + kgBornData m (-ω) V q θ θ' =
      (1 / (2 * Real.pi) : ℂ) *
        𝓕 (fun x => V x ^ 2 + q x) (transferVec (kgWavenumber m ω) θ θ') := by
  rw [kgBornData, kgBornData, kgWavenumber_neg,
    ← bornAmp_add (integrable_kgEffPot hV hV2 hq ω) (integrable_kgEffPot hV hV2 hq (-ω))]
  have hfun : (fun x => kgEffPot ω V q x + kgEffPot (-ω) V q x) =
      fun x => (-2 : ℂ) * (V x ^ 2 + q x) := by
    funext x
    rw [kgEffPot_add_neg]
  rw [hfun, bornAmp_const_mul, bornAmp_eq_fourier]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- **Closed-form `𝓕V` from the pair `±ω`.** -/
theorem fourier_potential_eq {V q : R3 → ℂ} (hV : Integrable V)
    (hV2 : Integrable fun x => V x ^ 2) (hq : Integrable q) (m : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (θ θ' : R3) :
    𝓕 V (transferVec (kgWavenumber m ω) θ θ') =
      -((Real.pi / ω : ℝ) : ℂ) * (kgBornData m ω V q θ θ' - kgBornData m (-ω) V q θ θ') := by
  rw [kgBornData_sub_neg hV hV2 hq m ω θ θ']
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **Closed-form `𝓕(V² + q)` from the pair `±ω`.** -/
theorem fourier_scalarSq_eq {V q : R3 → ℂ} (hV : Integrable V)
    (hV2 : Integrable fun x => V x ^ 2) (hq : Integrable q) (m ω : ℝ) (θ θ' : R3) :
    𝓕 (fun x => V x ^ 2 + q x) (transferVec (kgWavenumber m ω) θ θ') =
      2 * (Real.pi : ℂ) * (kgBornData m ω V q θ θ' + kgBornData m (-ω) V q θ θ') := by
  rw [kgBornData_add_neg hV hV2 hq m ω θ θ']
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- **Noisy `V` recovery:** data errors `δp, δm` give a `𝓕V` error `≤ π(δp + δm)/|ω|`. -/
theorem noisy_potential_bound {V q : R3 → ℂ} (hV : Integrable V)
    (hV2 : Integrable fun x => V x ^ 2) (hq : Integrable q) (m : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (θ θ' : R3) {dp dm : ℂ} {δp δm : ℝ} (hp₁ : ‖dp - kgBornData m ω V q θ θ'‖ ≤ δp)
    (hm₁ : ‖dm - kgBornData m (-ω) V q θ θ'‖ ≤ δm) :
    ‖-((Real.pi / ω : ℝ) : ℂ) * (dp - dm) - 𝓕 V (transferVec (kgWavenumber m ω) θ θ')‖ ≤
      Real.pi * (δp + δm) / |ω| := by
  rw [fourier_potential_eq hV hV2 hq m hω θ θ', ← mul_sub, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, div_mul_eq_mul_div]
  gcongr
  calc ‖dp - dm - (kgBornData m ω V q θ θ' - kgBornData m (-ω) V q θ θ')‖
      = ‖(dp - kgBornData m ω V q θ θ') - (dm - kgBornData m (-ω) V q θ θ')‖ := by
        congr 1; ring
    _ ≤ ‖dp - kgBornData m ω V q θ θ'‖ + ‖dm - kgBornData m (-ω) V q θ θ'‖ := norm_sub_le _ _
    _ ≤ δp + δm := add_le_add hp₁ hm₁

/-- **Noisy `V² + q` recovery:** error `≤ 2π(δp + δm)`. -/
theorem noisy_scalarSq_bound {V q : R3 → ℂ} (hV : Integrable V)
    (hV2 : Integrable fun x => V x ^ 2) (hq : Integrable q) (m ω : ℝ) (θ θ' : R3) {dp dm : ℂ}
    {δp δm : ℝ} (hp₁ : ‖dp - kgBornData m ω V q θ θ'‖ ≤ δp)
    (hm₁ : ‖dm - kgBornData m (-ω) V q θ θ'‖ ≤ δm) :
    ‖2 * (Real.pi : ℂ) * (dp + dm) -
        𝓕 (fun x => V x ^ 2 + q x) (transferVec (kgWavenumber m ω) θ θ')‖ ≤
      2 * Real.pi * (δp + δm) := by
  rw [fourier_scalarSq_eq hV hV2 hq m ω θ θ', ← mul_sub, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  gcongr
  calc ‖dp + dm - (kgBornData m ω V q θ θ' + kgBornData m (-ω) V q θ θ')‖
      = ‖(dp - kgBornData m ω V q θ θ') + (dm - kgBornData m (-ω) V q θ θ')‖ := by
        congr 1; ring
    _ ≤ ‖dp - kgBornData m ω V q θ θ'‖ + ‖dm - kgBornData m (-ω) V q θ θ'‖ := norm_add_le _ _
    _ ≤ δp + δm := add_le_add hp₁ hm₁

/-- `‖𝓕 f ξ‖ ≤ ∫ ‖f‖`. -/
theorem norm_fourier_le (f : R3 → ℂ) (ξ : R3) : ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [Circle.norm_smul]

/-- **Born-data `V²` floor:** the linear model reads `𝓕q` off the even data with error exactly
`𝓕(V²)(ξ)`, bounded by `∫‖V‖²`. -/
theorem linear_model_floor {V q : R3 → ℂ} (hV : Integrable V)
    (hV2 : Integrable fun x => V x ^ 2) (hq : Integrable q) (m ω : ℝ) (θ θ' : R3) :
    2 * (Real.pi : ℂ) * (kgBornData m ω V q θ θ' + kgBornData m (-ω) V q θ θ') -
        𝓕 q (transferVec (kgWavenumber m ω) θ θ') =
      𝓕 (fun x => V x ^ 2) (transferVec (kgWavenumber m ω) θ θ') ∧
    ‖2 * (Real.pi : ℂ) * (kgBornData m ω V q θ θ' + kgBornData m (-ω) V q θ θ') -
        𝓕 q (transferVec (kgWavenumber m ω) θ θ')‖ ≤ ∫ x, ‖V x‖ ^ 2 := by
  have hsplit : 𝓕 (fun x => V x ^ 2 + q x) (transferVec (kgWavenumber m ω) θ θ') =
      𝓕 (fun x => V x ^ 2) (transferVec (kgWavenumber m ω) θ θ') +
        𝓕 q (transferVec (kgWavenumber m ω) θ θ') := by
    have h := bornAmp_add hV2 hq (kgWavenumber m ω) θ θ'
    simp only [bornAmp_eq_fourier] at h
    have hπ : (1 / (4 * Real.pi) : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have h' := mul_left_cancel₀ (neg_ne_zero.mpr hπ) (h.trans (mul_add _ _ _).symm)
    exact h'
  have heq : 2 * (Real.pi : ℂ) * (kgBornData m ω V q θ θ' + kgBornData m (-ω) V q θ θ') -
        𝓕 q (transferVec (kgWavenumber m ω) θ θ') =
      𝓕 (fun x => V x ^ 2) (transferVec (kgWavenumber m ω) θ θ') := by
    rw [← fourier_scalarSq_eq hV hV2 hq m ω θ θ', hsplit]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  refine (norm_fourier_le _ _).trans (le_of_eq ?_)
  simp_rw [norm_pow]

/-- **The floor is attained in the forward direction for real `V`:**
`‖𝓕(V²)(0)‖ = ∫ ‖V‖²`. -/
theorem linear_model_floor_forward (v : R3 → ℝ) :
    ‖𝓕 (fun x => ((v x : ℝ) : ℂ) ^ 2) 0‖ = ∫ x, ‖((v x : ℝ) : ℂ)‖ ^ 2 := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  have h : (fun x => ((v x : ℝ) : ℂ) ^ 2) = fun x => (((v x) ^ 2 : ℝ) : ℂ) := by
    funext x; push_cast; ring
  rw [h, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  congr 1
  funext x
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Section 5: coverage of the Ewald ball and uniqueness -/

/-- Every vector of `ℝ³` has a unit vector orthogonal to it. -/
theorem exists_unit_orthogonal (v : R3) : ∃ e : R3, ‖e‖ = 1 ∧ ⟪e, v⟫ = 0 := by
  by_cases hv : v = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, by simp [hv]⟩
  have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨by simp⟩
  have hfin := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hv
  obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
    (M := ↥(ℝ ∙ v)ᗮ)).mp (by rw [hfin]; norm_num)
  have hw0 : (w : R3) ≠ 0 := by simpa using hw
  have hwv : ⟪v, (w : R3)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  refine ⟨‖(w : R3)‖⁻¹ • (w : R3), norm_smul_inv_norm hw0, ?_⟩
  rw [real_inner_smul_left, real_inner_comm, hwv, mul_zero]

/-- **Coverage:** every `ξ` with `‖ξ‖ ≤ k/π` is a transfer vector of a pair of unit directions. -/
theorem exists_unit_pair {k : ℝ} (hk : 0 < k) {ξ : R3} (hξ : ‖ξ‖ ≤ k / Real.pi) :
    ∃ θ θ' : R3, ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧ transferVec k θ θ' = ξ := by
  obtain ⟨v, hv⟩ : ∃ v : R3, v = ((2 * Real.pi) / k) • ξ := ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have hvn : ‖v‖ ≤ 2 := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 2 * Real.pi / k * ‖ξ‖ ≤ 2 * Real.pi / k * (k / Real.pi) := by gcongr
      _ = 2 := by field_simp
  obtain ⟨e, he1, he0⟩ := exists_unit_orthogonal v
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (1 - ‖v‖ ^ 2 / 4) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 - ‖v‖ ^ 2 / 4 := by
    rw [hs, Real.sq_sqrt]
    nlinarith [norm_nonneg v]
  have hunit : ∀ c : ℝ, c ^ 2 = 1 / 4 → ‖c • v + s • e‖ = 1 := by
    intro c hc
    have hsq : ‖c • v + s • e‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm, he0,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he1, mul_pow, mul_pow, sq_abs,
        sq_abs, hc, hs2]
      ring
    have h0 := norm_nonneg (c • v + s • e)
    nlinarith
  refine ⟨(-(1 / 2 : ℝ)) • v + s • e, (1 / 2 : ℝ) • v + s • e, hunit _ (by norm_num),
    hunit _ (by norm_num), ?_⟩
  have hdiff : ((1 / 2 : ℝ) • v + s • e) - ((-(1 / 2 : ℝ)) • v + s • e) = v := by
    rw [add_sub_add_right_eq_sub, ← sub_smul]
    norm_num
  rw [transferVec, hdiff, hv, smul_smul]
  have : k / (2 * Real.pi) * (2 * Real.pi / k) = 1 := by field_simp
  rw [this, one_smul]

/-- **`L¹ ∩ L²` Fourier uniqueness on `ℝ³`** (via main's `fourier_ae_eq_L2_Rd`). -/
theorem ae_eq_of_fourier_eq {f g : R3 → ℂ} (hf : Integrable f) (hf2 : MemLp f 2)
    (hg : Integrable g) (hg2 : MemLp g 2) (h : ∀ ξ, 𝓕 f ξ = 𝓕 g ξ) : f =ᵐ[volume] g := by
  have hLp : (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure R3)) = 𝓕 (hg2.toLp g) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd hf hf2, fourier_ae_eq_L2_Rd hg hg2] with ξ h1 h2
    rw [← h1, ← h2, h ξ]
  have hLp' : hf2.toLp f = hg2.toLp g := (Lp.fourierTransformₗᵢ R3 ℂ).injective hLp
  filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp, Lp.ext_iff.mp hLp'] with x h1 h2 h3
  rw [← h1, ← h2, h3]

/-- **One pair `±ω` recovers `𝓕V` and `𝓕(V² + q)` on the whole Ewald ball `‖ξ‖ ≤ k/π`.** -/
theorem kg_ball_recovery {V q : R3 → ℂ} (hV : Integrable V)
    (hV2 : Integrable fun x => V x ^ 2) (hq : Integrable q) {m ω : ℝ} (hω : ω ≠ 0)
    (hk : 0 < kgWavenumber m ω) {ξ : R3} (hξ : ‖ξ‖ ≤ kgWavenumber m ω / Real.pi) :
    ∃ θ θ' : R3, ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧
      𝓕 V ξ = -((Real.pi / ω : ℝ) : ℂ) *
        (kgBornData m ω V q θ θ' - kgBornData m (-ω) V q θ θ') ∧
      𝓕 (fun x => V x ^ 2 + q x) ξ =
        2 * (Real.pi : ℂ) * (kgBornData m ω V q θ θ' + kgBornData m (-ω) V q θ θ') := by
  obtain ⟨θ, θ', hθ, hθ', hξeq⟩ := exists_unit_pair hk hξ
  refine ⟨θ, θ', hθ, hθ', ?_, ?_⟩
  · rw [← hξeq]; exact fourier_potential_eq hV hV2 hq m hω θ θ'
  · rw [← hξeq]; exact fourier_scalarSq_eq hV hV2 hq m ω θ θ'

/-- For every `ξ` there is a frequency `ω > |m|` whose Ewald ball contains `ξ`. -/
theorem exists_freq_covering (m : ℝ) (ξ : R3) :
    ∃ ω : ℝ, |m| < ω ∧ ω ≠ 0 ∧ 0 < kgWavenumber m ω ∧ ‖ξ‖ ≤ kgWavenumber m ω / Real.pi := by
  have hπ := Real.pi_pos
  set a := Real.pi * ‖ξ‖ + 1 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨|m| + a, by linarith, by positivity, ?_, ?_⟩
  · rw [kgWavenumber, Real.sqrt_pos, massShell]
    nlinarith [abs_nonneg m, sq_abs m]
  · rw [le_div_iff₀ hπ, kgWavenumber]
    apply Real.le_sqrt_of_sq_le
    rw [massShell]
    nlinarith [abs_nonneg m, sq_abs m, norm_nonneg ξ]

/-- **Born-data uniqueness:** KG Born data at `±ω` for every `ω > |m|` determine `V` and `q`
almost everywhere (`L¹ ∩ L²` hypotheses). -/
theorem kg_born_uniqueness {m : ℝ} {V₁ q₁ V₂ q₂ : R3 → ℂ}
    (hV₁ : Integrable V₁) (hV₁2 : MemLp V₁ 2) (hV₁sq : Integrable fun x => V₁ x ^ 2)
    (hq₁ : Integrable q₁) (hW₁ : MemLp (fun x => V₁ x ^ 2 + q₁ x) 2)
    (hV₂ : Integrable V₂) (hV₂2 : MemLp V₂ 2) (hV₂sq : Integrable fun x => V₂ x ^ 2)
    (hq₂ : Integrable q₂) (hW₂ : MemLp (fun x => V₂ x ^ 2 + q₂ x) 2)
    (hdata : ∀ ω : ℝ, |m| < ω → ∀ θ θ' : R3, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      kgBornData m ω V₁ q₁ θ θ' = kgBornData m ω V₂ q₂ θ θ' ∧
        kgBornData m (-ω) V₁ q₁ θ θ' = kgBornData m (-ω) V₂ q₂ θ θ') :
    V₁ =ᵐ[volume] V₂ ∧ q₁ =ᵐ[volume] q₂ := by
  have hboth : ∀ ξ, 𝓕 V₁ ξ = 𝓕 V₂ ξ ∧
      𝓕 (fun x => V₁ x ^ 2 + q₁ x) ξ = 𝓕 (fun x => V₂ x ^ 2 + q₂ x) ξ := by
    intro ξ
    obtain ⟨ω, hωm, hω0, hk, hξ⟩ := exists_freq_covering m ξ
    obtain ⟨θ, θ', hθ, hθ', hξeq⟩ := exists_unit_pair hk hξ
    obtain ⟨hdp, hdm⟩ := hdata ω hωm θ θ' hθ hθ'
    subst hξeq
    refine ⟨?_, ?_⟩
    · rw [fourier_potential_eq hV₁ hV₁sq hq₁ m hω0 θ θ',
        fourier_potential_eq hV₂ hV₂sq hq₂ m hω0 θ θ', hdp, hdm]
    · rw [fourier_scalarSq_eq hV₁ hV₁sq hq₁ m ω θ θ', fourier_scalarSq_eq hV₂ hV₂sq hq₂ m ω θ θ',
        hdp, hdm]
  have hV : V₁ =ᵐ[volume] V₂ :=
    ae_eq_of_fourier_eq hV₁ hV₁2 hV₂ hV₂2 fun ξ => (hboth ξ).1
  have hW : (fun x => V₁ x ^ 2 + q₁ x) =ᵐ[volume] fun x => V₂ x ^ 2 + q₂ x :=
    ae_eq_of_fourier_eq (hV₁sq.add hq₁) hW₁ (hV₂sq.add hq₂) hW₂ fun ξ => (hboth ξ).2
  refine ⟨hV, ?_⟩
  filter_upwards [hV, hW] with x h1 h2
  have h2' : V₁ x ^ 2 + q₁ x = V₂ x ^ 2 + q₂ x := h2
  rw [h1] at h2'
  exact add_left_cancel h2'

/-! ### Section 6: capstone -/

/-- **Relativistic Klein–Gordon tomography capstone.**
1. the pair `±ω` lies on one mass shell and the effective potentials at `±ω` determine `(V, q)`
   exactly (no Born approximation);
2. one frequency alone cannot separate `V` from `q`;
3. the linear model misreads `q` by exactly `V²`;
4. one pair `±ω` with `k = √(ω² - m²) > 0` recovers `𝓕V` and `𝓕(V² + q)` on the whole ball
   `‖ξ‖ ≤ k/π` from first Born data;
5. Born data at `±ω` for all `ω > |m|` determine `V` and `q` almost everywhere. -/
theorem relativistic_klein_gordon_tomography_capstone {m : ℝ} {V₁ q₁ V₂ q₂ : R3 → ℂ}
    (hV₁ : Integrable V₁) (hV₁2 : MemLp V₁ 2) (hV₁sq : Integrable fun x => V₁ x ^ 2)
    (hq₁ : Integrable q₁) (hW₁ : MemLp (fun x => V₁ x ^ 2 + q₁ x) 2)
    (hV₂ : Integrable V₂) (hV₂2 : MemLp V₂ 2) (hV₂sq : Integrable fun x => V₂ x ^ 2)
    (hq₂ : Integrable q₂) (hW₂ : MemLp (fun x => V₂ x ^ 2 + q₂ x) 2) :
    (∀ ω : ℝ, massShell m (-ω) = massShell m ω) ∧
    (∀ ω : ℝ, ω ≠ 0 → kgEffPot ω V₁ q₁ = kgEffPot ω V₂ q₂ →
      kgEffPot (-ω) V₁ q₁ = kgEffPot (-ω) V₂ q₂ → V₁ = V₂ ∧ q₁ = q₂) ∧
    (∀ ω : ℝ, ∃ V q V' q' : R3 → ℂ, V ≠ V' ∧ kgEffPot ω V q = kgEffPot ω V' q') ∧
    (∀ ω : ℝ, ∀ x, -(kgEffPot ω V₁ q₁ x + kgEffPot (-ω) V₁ q₁ x) / 2 - q₁ x = V₁ x ^ 2) ∧
    (∀ ω : ℝ, ω ≠ 0 → 0 < kgWavenumber m ω → ∀ ξ : R3, ‖ξ‖ ≤ kgWavenumber m ω / Real.pi →
      ∃ θ θ' : R3, ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧
        𝓕 V₁ ξ = -((Real.pi / ω : ℝ) : ℂ) *
          (kgBornData m ω V₁ q₁ θ θ' - kgBornData m (-ω) V₁ q₁ θ θ') ∧
        𝓕 (fun x => V₁ x ^ 2 + q₁ x) ξ =
          2 * (Real.pi : ℂ) * (kgBornData m ω V₁ q₁ θ θ' + kgBornData m (-ω) V₁ q₁ θ θ')) ∧
    ((∀ ω : ℝ, |m| < ω → ∀ θ θ' : R3, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      kgBornData m ω V₁ q₁ θ θ' = kgBornData m ω V₂ q₂ θ θ' ∧
        kgBornData m (-ω) V₁ q₁ θ θ' = kgBornData m (-ω) V₂ q₂ θ θ') →
      V₁ =ᵐ[volume] V₂ ∧ q₁ =ᵐ[volume] q₂) :=
  ⟨massShell_neg m, fun _ hω hp hm => kg_pm_unique hω hp hm, single_frequency_not_injective,
    fun ω => linear_model_scalar_error ω V₁ q₁,
    fun _ hω hk _ hξ => kg_ball_recovery hV₁ hV₁sq hq₁ hω hk hξ,
    kg_born_uniqueness hV₁ hV₁2 hV₁sq hq₁ hW₁ hV₂ hV₂2 hV₂sq hq₂ hW₂⟩

end MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D
