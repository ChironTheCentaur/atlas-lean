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
# Low-frequency Rayleigh moment tomography in `ℝ³`

Board rung J5. For a real contrast `η` on a scatterer `X ⊆ B(0, R) ⊂ ℝ³` we study the far-field
amplitude as the wavenumber `k → 0`, at Born level and for the full Lippmann–Schwinger field.

## Main results

* `norm_bornAmp_sub_bornTaylor_le`: the Born amplitude `A_B(k, ξ) = ∫_X η e^{-ik⟨y, ξ⟩}` equals
  `∑_{n ≤ N} (-ik)ⁿ/n! · M_n(ξ)` up to `2 (|k| ‖ξ‖ R)^{N+1} / (N+1)! · ‖η‖₁`, for every `N`, with
  directional moments `M_n(ξ) = ∫_X η ⟨y, ξ⟩ⁿ`; `rayleigh_born` is the `k²` Rayleigh law.
* `moment_zero`, `moment_one`, `moment_two`: monopole `∫ η` (contrast × volume), dipole `⟨d, ξ⟩`
  (`centroid = d / m₀`), quadrupole quadratic form `∑ Q_{ij} ξ_i ξ_j`.
* `tendsto_moment_of_bornAmp` and the monopole/dipole/quadrupole corollaries: every moment is an
  explicit `k → 0` limit of data.
* `moment_eq_of_bornAmp_eq`, `bornAmp_eq_of_moment_eq`, `bornAmp_eq_of_lowFrequency_backscatter`:
  data on any band `k ∈ (0, ε)` fix all moments, hence the Born data at every `k`; backscatter
  `(θ, ω) = (-u, u)` over unit `u` suffices.
* `contrast_ae_eq_of_lowFrequency_backscatter`: **headline** — low-frequency Born backscatter
  determines the zero-extended contrast (support and values) a.e. on `ℝ³` (`L¹ ∩ L²` contrasts).
* `ball_parameters_recovered`: homogeneous ball witness; centre `= d/m₀`,
  `ρ² = (5/3)(tr Q/m₀ - ‖c‖²)`, contrast `= m₀ / ((4π/3)ρ³)`.
* `norm_nlAmp_sub_born_sub_selfEnergy_le`, `norm_nlAmp_sub_rayleigh_le`,
  `nlAmp_lowFrequency_coefficients`: for any bounded a.e. solution of the outgoing LS equation, the
  nonlinear amplitude is `m₀ - ik M₁ - (k²/2) M₂ + k² S + O(|k|³)` with explicit constant, where
  `S = ∫∫ η(x) η(y) / (4π|x - y|)` is the static self-energy; so monopole and dipole are read off
  nonlinear data exactly, and the `k²` coefficient is `-½ M₂ + S`.

## Scope notes

* The `k²η` (Schrödinger-type) contrast has static LS solution `u ≡ u₀`; no classical polarization
  tensor arises (that needs a divergence-form contrast). Its order-`k²` nonlinear correction is `S`.
* Not proved here: the nonlinear expansion beyond `O(|k|³)`; existence of LS solutions for small
  `k ≠ 0` in this pointwise form (main's contraction framework works on `L^∞` classes); the
  ellipsoid witness.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset Complex
open scoped ENNReal RealInnerProductSpace Nat

namespace MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3 helmholtzGreen3D
  norm_helmholtzGreen3D measurable_helmholtzGreen3D lintegral_eNorm_sq_helmholtzGreen3D_sub_le
  planeWaveFun norm_planeWaveFun)

/-! ### Section 1: Taylor remainder of `e^{-ikt}` -/

section Taylor

/-- Pointwise Taylor remainder of the Born phase `a e^{-ikt}` at order `N`, valid as soon as
`2 |k t| ≤ N + 2` (in particular for `|k t| ≤ 1`). -/
theorem norm_born_phase_sub_taylor_le (a t k : ℝ) (N : ℕ) (h : 2 * |k * t| ≤ N + 2) :
    ‖(a : ℂ) * cexp (-(I * ((k * t : ℝ) : ℂ))) -
        ∑ n ∈ range (N + 1), (-(I * k)) ^ n / (n ! : ℂ) * ((a * t ^ n : ℝ) : ℂ)‖ ≤
      |a| * (2 * |k * t| ^ (N + 1) / (N + 1)!) := by
  set z : ℂ := -(I * ((k * t : ℝ) : ℂ)) with hz
  have hnz : ‖z‖ = |k * t| := by
    rw [hz, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ∑ n ∈ range (N + 1), (-(I * k)) ^ n / (n ! : ℂ) * ((a * t ^ n : ℝ) : ℂ) =
      (a : ℂ) * ∑ n ∈ range (N + 1), z ^ n / (n ! : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hz]; push_cast; ring
  rw [hsum, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  have hb := Complex.exp_bound' (x := z) (n := N + 1) (by
    rw [hnz, div_le_iff₀ (by positivity)]
    push_cast
    linarith)
  rw [hnz] at hb
  calc ‖cexp z - ∑ n ∈ range (N + 1), z ^ n / (n ! : ℂ)‖
      ≤ |k * t| ^ (N + 1) / ((N + 1)! : ℝ) * 2 := hb
    _ = 2 * |k * t| ^ (N + 1) / (N + 1)! := by ring

end Taylor

/-! ### Section 2: Born amplitude, directional moments, explicit `O(|k|^{N+1})` expansion -/

section Born

variable {X : Set R3} {R : ℝ}

/-- Born (single-scattering) far-field amplitude of the real contrast `η` on `X`, at wavenumber `k`
and momentum transfer `ξ = ω - θ`: `A_B(k, ξ) = ∫_X η(y) e^{-ik⟨y, ξ⟩} dy`. The physical far field
is `k² / (4π)` times this (`rayleigh_born`). -/
def bornAmp (X : Set R3) (η : R3 → ℝ) (k : ℝ) (ξ : R3) : ℂ :=
  ∫ y in X, (η y : ℂ) * cexp (-(I * ((k * ⟪y, ξ⟫ : ℝ) : ℂ)))

/-- Directional moment of order `n`: `M_n(ξ) = ∫_X η(y) ⟨y, ξ⟩ⁿ dy`. -/
def moment (X : Set R3) (η : R3 → ℝ) (n : ℕ) (ξ : R3) : ℝ :=
  ∫ y in X, η y * ⟪y, ξ⟫ ^ n

/-- Order-`N` low-frequency Taylor polynomial `∑_{n ≤ N} (-ik)ⁿ / n! · M_n(ξ)`. -/
def bornTaylor (X : Set R3) (η : R3 → ℝ) (N : ℕ) (k : ℝ) (ξ : R3) : ℂ :=
  ∑ n ∈ range (N + 1), (-(I * k)) ^ n / (n ! : ℂ) * (moment X η n ξ : ℂ)

theorem abs_inner_le_of_mem (hXR : X ⊆ closedBall 0 R) {y : R3} (hy : y ∈ X) (ξ : R3) :
    |⟪y, ξ⟫| ≤ R * ‖ξ‖ := by
  have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hXR hy)
  calc |⟪y, ξ⟫| ≤ ‖y‖ * ‖ξ‖ := abs_real_inner_le_norm y ξ
    _ ≤ R * ‖ξ‖ := by gcongr

theorem integrableOn_mul_inner_pow (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    {η : R3 → ℝ} (hη : IntegrableOn η X) (n : ℕ) (ξ : R3) :
    IntegrableOn (fun y => η y * ⟪y, ξ⟫ ^ n) X := by
  refine Integrable.mul_bdd (c := (R * ‖ξ‖) ^ n) hη ?_ ?_
  · exact ((continuous_id.inner continuous_const).pow n).aestronglyMeasurable
  · refine (ae_restrict_iff' hX).mpr (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_of_mem hXR hy ξ) n

theorem integrableOn_born_integrand {η : R3 → ℝ} (hη : IntegrableOn η X)
    (k : ℝ) (ξ : R3) :
    IntegrableOn (fun y => (η y : ℂ) * cexp (-(I * ((k * ⟪y, ξ⟫ : ℝ) : ℂ)))) X := by
  refine Integrable.mul_bdd (c := 1) hη.ofReal ?_ ?_
  · exact (Continuous.cexp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => le_of_eq ?_
    rw [show -(I * ((k * ⟪y, ξ⟫ : ℝ) : ℂ)) = ((-(k * ⟪y, ξ⟫) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

/-- **Low-frequency Born expansion to any order with explicit remainder.** For `X ⊆ B(0,R)`,
`η ∈ L¹(X)`, every order `N` and every `k, ξ` with `2 |k| ‖ξ‖ R ≤ N + 2` (e.g. `|k| ‖ξ‖ R ≤ 1`):
`‖A_B(k, ξ) - ∑_{n ≤ N} (-ik)ⁿ/n! · M_n(ξ)‖ ≤ 2 (|k| ‖ξ‖ R)^{N+1} / (N+1)! · ∫_X |η|`. -/
theorem norm_bornAmp_sub_bornTaylor_le (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    {η : R3 → ℝ} (hη : IntegrableOn η X) (N : ℕ) (k : ℝ) (ξ : R3)
    (hk : 2 * (|k| * ‖ξ‖ * R) ≤ N + 2) :
    ‖bornAmp X η k ξ - bornTaylor X η N k ξ‖ ≤
      2 * (|k| * ‖ξ‖ * R) ^ (N + 1) / (N + 1)! * ∫ y in X, |η y| := by
  have hterm : ∀ n ∈ range (N + 1), IntegrableOn
      (fun y => (-(I * k)) ^ n / (n ! : ℂ) * ((η y * ⟪y, ξ⟫ ^ n : ℝ) : ℂ)) X := fun n _ =>
    ((integrableOn_mul_inner_pow hX hXR hη n ξ).ofReal).const_mul _
  have hT : bornTaylor X η N k ξ = ∫ y in X, ∑ n ∈ range (N + 1),
      (-(I * k)) ^ n / (n ! : ℂ) * ((η y * ⟪y, ξ⟫ ^ n : ℝ) : ℂ) := by
    rw [integral_finsetSum _ hterm, bornTaylor]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, moment, integral_complex_ofReal]
  rw [hT, bornAmp, ← integral_sub (integrableOn_born_integrand hη k ξ)
    (integrable_finsetSum _ hterm), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hη.abs.const_mul _) ?_
  refine (ae_restrict_iff' hX).mpr (Eventually.of_forall fun y hy => ?_)
  have hkt : |k * ⟪y, ξ⟫| ≤ |k| * ‖ξ‖ * R := by
    rw [abs_mul, mul_assoc]
    gcongr
    rw [mul_comm]
    exact abs_inner_le_of_mem hXR hy ξ
  calc _ ≤ |η y| * (2 * |k * ⟪y, ξ⟫| ^ (N + 1) / (N + 1)!) :=
        norm_born_phase_sub_taylor_le (η y) ⟪y, ξ⟫ k N (by linarith)
    _ ≤ |η y| * (2 * (|k| * ‖ξ‖ * R) ^ (N + 1) / (N + 1)!) := by gcongr
    _ = _ := by ring

/-- **Rayleigh law (Born level).** The physical far field `k²/(4π) · A_B(k, ξ)` equals the monopole
term `k²/(4π) · ∫_X η` up to an explicit `O(|k|³)` error. -/
theorem rayleigh_born (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R) {η : R3 → ℝ}
    (hη : IntegrableOn η X) (k : ℝ) (ξ : R3) (hk : |k| * ‖ξ‖ * R ≤ 1) :
    ‖((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * bornAmp X η k ξ -
        ((k ^ 2 / (4 * Real.pi) * ∫ y in X, η y : ℝ) : ℂ)‖ ≤
      |k| ^ 3 * (‖ξ‖ * R / (2 * Real.pi) * ∫ y in X, |η y|) := by
  have hb := norm_bornAmp_sub_bornTaylor_le hX hXR hη 0 k ξ (by linarith)
  simp only [bornTaylor, zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, moment, pow_one, mul_one] at hb
  rw [Nat.factorial_one, Nat.cast_one, div_one] at hb
  have hc : 0 ≤ k ^ 2 / (4 * Real.pi) := by positivity
  rw [ofReal_mul, ← integral_complex_ofReal, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc]
  calc k ^ 2 / (4 * Real.pi) * ‖bornAmp X η k ξ - ∫ y in X, (η y : ℂ)‖
      ≤ k ^ 2 / (4 * Real.pi) * (2 * (|k| * ‖ξ‖ * R) * ∫ y in X, |η y|) :=
        mul_le_mul_of_nonneg_left (by rw [integral_complex_ofReal]; exact hb) hc
    _ = |k| ^ 3 * (‖ξ‖ * R / (2 * Real.pi) * ∫ y in X, |η y|) := by
        rw [← sq_abs k]; field_simp; ring

end Born

/-! ### Section 3: monopole, dipole (centroid) and quadrupole tensor -/

section Multipoles

variable {X : Set R3} {R : ℝ}

/-- Monopole: total contrast `m₀ = ∫_X η` (for `η ≡ c` on `X` this is `c · vol X`). -/
def monopole (X : Set R3) (η : R3 → ℝ) : ℝ := ∫ y in X, η y

/-- Dipole vector `d = ∫_X η(y) y dy`. -/
def dipole (X : Set R3) (η : R3 → ℝ) : R3 := ∫ y in X, η y • y

/-- Quadrupole (second-moment) tensor `Q_{ij} = ∫_X η(y) y_i y_j dy`. -/
def quadrupole (X : Set R3) (η : R3 → ℝ) (i j : Fin 3) : ℝ := ∫ y in X, η y * (y i * y j)

/-- Centroid `c = d / m₀` (meaningful when `m₀ ≠ 0`). -/
def centroid (X : Set R3) (η : R3 → ℝ) : R3 := (monopole X η)⁻¹ • dipole X η

theorem moment_zero (X : Set R3) (η : R3 → ℝ) (ξ : R3) : moment X η 0 ξ = monopole X η := by
  simp [moment, monopole]

theorem integrableOn_smul_self (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    {η : R3 → ℝ} (hη : IntegrableOn η X) : IntegrableOn (fun y => η y • y) X := by
  refine Integrable.smul_bdd hη R continuous_id.aestronglyMeasurable ?_
  exact (ae_restrict_iff' hX).mpr (Eventually.of_forall fun y hy =>
    mem_closedBall_zero_iff.mp (hXR hy))

theorem moment_one (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R) {η : R3 → ℝ}
    (hη : IntegrableOn η X) (ξ : R3) : moment X η 1 ξ = ⟪dipole X η, ξ⟫ := by
  rw [moment, dipole, real_inner_comm, ← integral_inner (integrableOn_smul_self hX hXR hη)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [inner_smul_right, real_inner_comm]

theorem inner_eq_sum (y ξ : R3) : ⟪y, ξ⟫ = ∑ i, y i * ξ i := by
  simp [PiLp.inner_apply, mul_comm]

theorem integrableOn_mul_coord_mul_coord (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    {η : R3 → ℝ} (hη : IntegrableOn η X) (i j : Fin 3) :
    IntegrableOn (fun y : R3 => η y * (y i * y j)) X := by
  refine Integrable.mul_bdd (c := R * R) hη (by fun_prop) ?_
  refine (ae_restrict_iff' hX).mpr (Eventually.of_forall fun y hy => ?_)
  have hy : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hXR hy)
  have hi : |y i| ≤ R := (by simpa using PiLp.norm_apply_le y i : ‖y i‖ ≤ ‖y‖).trans hy
  have hj : |y j| ≤ R := (by simpa using PiLp.norm_apply_le y j : ‖y j‖ ≤ ‖y‖).trans hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)

/-- The second directional moment is the quadratic form of the quadrupole tensor:
`M₂(ξ) = ∑_{i,j} Q_{ij} ξ_i ξ_j`. -/
theorem moment_two (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R) {η : R3 → ℝ}
    (hη : IntegrableOn η X) (ξ : R3) :
    moment X η 2 ξ = ∑ i, ∑ j, quadrupole X η i j * (ξ i * ξ j) := by
  have hpt : ∀ y : R3, η y * ⟪y, ξ⟫ ^ 2 = ∑ i, ∑ j, η y * (y i * y j) * (ξ i * ξ j) := by
    intro y
    rw [inner_eq_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [moment, hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrableOn_mul_coord_mul_coord hX hXR hη i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrableOn_mul_coord_mul_coord hX hXR hη i j).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, quadrupole]

end Multipoles

/-! ### Section 4: moment recovery from low-frequency data, and Born uniqueness -/

section Recovery

variable {X X' : Set R3} {R : ℝ}

theorem eventually_small_freq (ξ : R3) (R : ℝ) :
    ∀ᶠ k in 𝓝 (0 : ℝ), |k| * ‖ξ‖ * R ≤ 1 := by
  have ht : Tendsto (fun k : ℝ => |k| * ‖ξ‖ * R) (𝓝 0) (𝓝 0) := by
    have := (by fun_prop : Continuous fun k : ℝ => |k| * ‖ξ‖ * R).tendsto 0
    simpa using this
  exact ht.eventually (ge_mem_nhds zero_lt_one)

/-- **Moment recovery.** The `n`-th directional moment is the `k → 0` limit of the normalized
data remainder: `M_n(ξ) = lim_{k→0} (A_B(k, ξ) - ∑_{m<n} (-ik)ᵐ/m! M_m(ξ)) / ((-ik)ⁿ/n!)`. -/
theorem tendsto_moment_of_bornAmp (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R) {η : R3 → ℝ}
    (hη : IntegrableOn η X) (n : ℕ) (ξ : R3) :
    Tendsto (fun k : ℝ => (bornAmp X η k ξ -
        ∑ m ∈ range n, (-(I * k)) ^ m / (m ! : ℂ) * (moment X η m ξ : ℂ)) /
          ((-(I * k)) ^ n / (n ! : ℂ)))
      (𝓝[≠] 0) (𝓝 (moment X η n ξ : ℂ)) := by
  set C : ℝ := 2 * (‖ξ‖ * R) ^ (n + 1) / (n + 1)! * (∫ y in X, |η y|) * (n ! : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (g := fun k : ℝ => C * |k|) ?_
  · filter_upwards [nhdsWithin_le_nhds (eventually_small_freq ξ R), self_mem_nhdsWithin]
      with k hk hk0
    have hk0' : k ≠ 0 := hk0
    have hw : ((-(I * k)) ^ n / (n ! : ℂ)) ≠ 0 := by
      refine div_ne_zero (pow_ne_zero _ ?_) (by exact_mod_cast (Nat.factorial_pos n).ne')
      simpa [Complex.I_ne_zero] using hk0'
    have heq : (bornAmp X η k ξ - ∑ m ∈ range n, (-(I * k)) ^ m / (m ! : ℂ) *
          (moment X η m ξ : ℂ)) / ((-(I * k)) ^ n / (n ! : ℂ)) - (moment X η n ξ : ℂ) =
        (bornAmp X η k ξ - bornTaylor X η n k ξ) / ((-(I * k)) ^ n / (n ! : ℂ)) := by
      rw [bornTaylor, Finset.sum_range_succ, eq_div_iff hw, sub_mul, div_mul_cancel₀ _ hw]
      ring
    have hwn : ‖(-(I * k)) ^ n / (n ! : ℂ)‖ = |k| ^ n / n ! := by
      rw [norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
    have hb := norm_bornAmp_sub_bornTaylor_le hX hXR hη n k ξ (by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith)
    have hkpos : 0 < |k| := abs_pos.mpr hk0'
    rw [heq, norm_div, hwn, div_le_iff₀ (by positivity)]
    calc ‖bornAmp X η k ξ - bornTaylor X η n k ξ‖
        ≤ 2 * (|k| * ‖ξ‖ * R) ^ (n + 1) / (n + 1)! * ∫ y in X, |η y| := hb
      _ = C * |k| * (|k| ^ n / n !) := by
        simp only [C]
        have : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        field_simp
        ring
  · have := ((by fun_prop : Continuous fun k : ℝ => C * |k|).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this

/-- Monopole recovery: `A_B(k, ξ) → ∫_X η` as `k → 0`. -/
theorem tendsto_bornAmp_monopole (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    {η : R3 → ℝ} (hη : IntegrableOn η X) (ξ : R3) :
    Tendsto (fun k : ℝ => bornAmp X η k ξ) (𝓝[≠] 0) (𝓝 (monopole X η : ℂ)) := by
  simpa [moment_zero] using tendsto_moment_of_bornAmp hX hXR hη 0 ξ

/-- Dipole recovery: `(A_B(k, ξ) - m₀) / (-ik) → ⟨d, ξ⟩` as `k → 0`. -/
theorem tendsto_bornAmp_dipole (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    {η : R3 → ℝ} (hη : IntegrableOn η X) (ξ : R3) :
    Tendsto (fun k : ℝ => (bornAmp X η k ξ - monopole X η) / (-(I * k)))
      (𝓝[≠] 0) (𝓝 (⟪dipole X η, ξ⟫ : ℂ)) := by
  simpa [moment_zero, moment_one hX hXR hη] using tendsto_moment_of_bornAmp hX hXR hη 1 ξ

/-- Quadrupole recovery: `(A_B(k, ξ) - m₀ + ik⟨d, ξ⟩) / (-k²/2) → ∑ Q_{ij} ξ_i ξ_j`. -/
theorem tendsto_bornAmp_quadrupole (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    {η : R3 → ℝ} (hη : IntegrableOn η X) (ξ : R3) :
    Tendsto (fun k : ℝ => (bornAmp X η k ξ - monopole X η + I * k * ⟪dipole X η, ξ⟫) /
        (-(k : ℂ) ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 ((∑ i, ∑ j, quadrupole X η i j * (ξ i * ξ j) : ℝ) : ℂ)) := by
  have h := tendsto_moment_of_bornAmp hX hXR hη 2 ξ
  rw [moment_two hX hXR hη] at h
  refine h.congr fun k => ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, moment_zero,
    moment_one hX hXR hη]
  congr 1
  · ring
  · rw [show ((2 ! : ℕ) : ℂ) = 2 by norm_num]; ring_nf; rw [Complex.I_sq]; ring

/-- **Uniqueness of all moments from a low-frequency band.** If two scatterers have equal Born data
at `ξ` for every `k ∈ (0, ε)`, they have equal directional moments `M_n(ξ)` of every order. -/
theorem moment_eq_of_bornAmp_eq (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    (hX' : MeasurableSet X') (hX'R : X' ⊆ closedBall 0 R) {η η' : R3 → ℝ}
    (hη : IntegrableOn η X) (hη' : IntegrableOn η' X') {ε : ℝ} (hε : 0 < ε) (ξ : R3)
    (hdata : ∀ k ∈ Ioo 0 ε, bornAmp X η k ξ = bornAmp X' η' k ξ) (n : ℕ) :
    moment X η n ξ = moment X' η' n ξ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := (tendsto_moment_of_bornAmp hX hXR hη n ξ).mono_left
      (nhdsWithin_mono _ fun x (hx : x ∈ Ioi (0 : ℝ)) => mem_compl_singleton_iff.mpr (ne_of_gt hx))
    have h2 := (tendsto_moment_of_bornAmp hX' hX'R hη' n ξ).mono_left
      (nhdsWithin_mono _ fun x (hx : x ∈ Ioi (0 : ℝ)) => mem_compl_singleton_iff.mpr (ne_of_gt hx))
    have hev : (fun k : ℝ => (bornAmp X η k ξ -
        ∑ m ∈ range n, (-(I * k)) ^ m / (m ! : ℂ) * (moment X η m ξ : ℂ)) /
          ((-(I * k)) ^ n / (n ! : ℂ))) =ᶠ[𝓝[>] 0] fun k : ℝ => (bornAmp X' η' k ξ -
        ∑ m ∈ range n, (-(I * k)) ^ m / (m ! : ℂ) * (moment X' η' m ξ : ℂ)) /
          ((-(I * k)) ^ n / (n ! : ℂ)) := by
      filter_upwards [Ioo_mem_nhdsGT hε] with k hk
      rw [hdata k hk]
      congr 2
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [ih m (Finset.mem_range.mp hm)]
    exact_mod_cast tendsto_nhds_unique (h1.congr' hev) h2

/-- **Analytic continuation in `k`.** Equal directional moments of every order force equal Born data
at `ξ` for every wavenumber `k ∈ ℝ`. -/
theorem bornAmp_eq_of_moment_eq (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R)
    (hX' : MeasurableSet X') (hX'R : X' ⊆ closedBall 0 R) {η η' : R3 → ℝ}
    (hη : IntegrableOn η X) (hη' : IntegrableOn η' X') (ξ : R3)
    (hmom : ∀ n, moment X η n ξ = moment X' η' n ξ) (k : ℝ) :
    bornAmp X η k ξ = bornAmp X' η' k ξ := by
  set c : ℝ := |k| * ‖ξ‖ * R
  set S : ℝ := (∫ y in X, |η y|) + ∫ y in X', |η' y|
  have hT : ∀ N, bornTaylor X η N k ξ = bornTaylor X' η' N k ξ := fun N => by
    simp only [bornTaylor, hmom]
  have hlim : Tendsto (fun N : ℕ => 2 * (c ^ (N + 1) / (N + 1)!) * S) atTop (𝓝 0) := by
    have h0 := (FloorSemiring.tendsto_pow_div_factorial_atTop c).comp (tendsto_add_atTop_nat 1)
    simpa using (h0.const_mul 2).mul_const S
  have hbound : ∀ᶠ N : ℕ in atTop, ‖bornAmp X η k ξ - bornAmp X' η' k ξ‖ ≤
      2 * (c ^ (N + 1) / (N + 1)!) * S := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * c)] with N hN
    have hN' : 2 * c ≤ N + 2 := by linarith
    have h1 := norm_bornAmp_sub_bornTaylor_le hX hXR hη N k ξ hN'
    have h2 := norm_bornAmp_sub_bornTaylor_le hX' hX'R hη' N k ξ hN'
    rw [hT N] at h1
    calc ‖bornAmp X η k ξ - bornAmp X' η' k ξ‖
        ≤ ‖bornAmp X η k ξ - bornTaylor X' η' N k ξ‖ +
          ‖bornAmp X' η' k ξ - bornTaylor X' η' N k ξ‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (bornAmp X η k ξ) (bornTaylor X' η' N k ξ)
            (bornAmp X' η' k ξ)
          rwa [norm_sub_rev (bornTaylor X' η' N k ξ)] at this
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by simp only [S, c]; ring
  have := ge_of_tendsto hlim hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- Homogeneity: the Born data depend on `(k, ξ)` only through `k ξ`. -/
theorem bornAmp_smul (X : Set R3) (η : R3 → ℝ) (k c : ℝ) (ξ : R3) :
    bornAmp X η k (c • ξ) = bornAmp X η (k * c) ξ := by
  simp only [bornAmp, inner_smul_right, mul_assoc]

/-- **Born low-frequency backscatter determines the full Born far field.** If two scatterers in
`B(0, R)` give equal backscatter data `A_B(k, 2u)` (incidence `θ = -u`, observation `ω = u`) for
every unit direction `u` and every `k` in an arbitrarily small band `(0, ε)`, then their Born data
agree at every wavenumber and every momentum transfer. -/
theorem bornAmp_eq_of_lowFrequency_backscatter (hX : MeasurableSet X)
    (hXR : X ⊆ closedBall 0 R) (hX' : MeasurableSet X') (hX'R : X' ⊆ closedBall 0 R)
    {η η' : R3 → ℝ} (hη : IntegrableOn η X) (hη' : IntegrableOn η' X') {ε : ℝ} (hε : 0 < ε)
    (hdata : ∀ u : R3, ‖u‖ = 1 → ∀ k ∈ Ioo 0 ε,
      bornAmp X η k ((2 : ℝ) • u) = bornAmp X' η' k ((2 : ℝ) • u))
    (k : ℝ) (ξ : R3) : bornAmp X η k ξ = bornAmp X' η' k ξ := by
  have hall : ∀ u : R3, ‖u‖ = 1 → ∀ k : ℝ,
      bornAmp X η k ((2 : ℝ) • u) = bornAmp X' η' k ((2 : ℝ) • u) := fun u hu =>
    bornAmp_eq_of_moment_eq hX hXR hX' hX'R hη hη' _
      (moment_eq_of_bornAmp_eq hX hXR hX' hX'R hη hη' hε _ (hdata u hu))
  by_cases hξ : ξ = 0
  · set u : R3 := EuclideanSpace.single 0 1
    have hu : ‖u‖ = 1 := by simp [u]
    have h0 : ξ = (0 : ℝ) • ((2 : ℝ) • u) := by simp [hξ]
    rw [h0, bornAmp_smul X η, bornAmp_smul X' η']
    exact hall u hu _
  · set u : R3 := ‖ξ‖⁻¹ • ξ
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hn
    have h0 : ξ = (‖ξ‖ / 2) • ((2 : ℝ) • u) := by
      simp only [u, smul_smul]
      field_simp
      simp
    rw [h0, bornAmp_smul X η, bornAmp_smul X' η']
    exact hall u hu _

end Recovery

/-! ### Section 5: low-frequency Born tomography — the contrast itself is determined -/

section Tomography

variable {X X' : Set R3} {R : ℝ}

/-- Zero extension of the contrast, as a complex function on `ℝ³`. -/
def contrastExt (X : Set R3) (η : R3 → ℝ) : R3 → ℂ := X.indicator fun y => (η y : ℂ)

/-- The Born amplitude at `k = 2π` is Mathlib's Fourier transform of the zero-extended contrast. -/
theorem fourier_contrastExt (hX : MeasurableSet X) (η : R3 → ℝ) (w : R3) :
    FourierTransform.fourier (contrastExt X η) w = bornAmp X η (2 * Real.pi) w := by
  rw [Real.fourier_eq', bornAmp, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ X
  · simp only [contrastExt, Set.indicator_of_mem hv, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · simp [contrastExt, Set.indicator_of_notMem hv]

theorem integrable_contrastExt (hX : MeasurableSet X) {η : R3 → ℝ} (hη : IntegrableOn η X) :
    Integrable (contrastExt X η) :=
  (integrable_indicator_iff hX).mpr hη.ofReal

theorem memLp_two_contrastExt (hX : MeasurableSet X) {η : R3 → ℝ}
    (hη2 : MemLp η 2 ((volume : Measure R3).restrict X)) : MemLp (contrastExt X η) 2 :=
  (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr hη2.ofReal

/-- **Low-frequency Rayleigh tomography (Born level), headline uniqueness.** Two real contrasts
`η ∈ L¹ ∩ L²(X)`, `η' ∈ L¹ ∩ L²(X')` on scatterers inside `B(0, R)` whose Born backscatter data
`A_B(k, 2u)` agree for every unit `u` and every `k` in an arbitrarily small band `(0, ε)` are equal:
their zero extensions coincide a.e. on `ℝ³` (so the support *and* the contrast are recovered). -/
theorem contrast_ae_eq_of_lowFrequency_backscatter (hX : MeasurableSet X)
    (hXR : X ⊆ closedBall 0 R) (hX' : MeasurableSet X') (hX'R : X' ⊆ closedBall 0 R)
    {η η' : R3 → ℝ} (hη : IntegrableOn η X) (hη' : IntegrableOn η' X')
    (hη2 : MemLp η 2 ((volume : Measure R3).restrict X))
    (hη2' : MemLp η' 2 ((volume : Measure R3).restrict X')) {ε : ℝ} (hε : 0 < ε)
    (hdata : ∀ u : R3, ‖u‖ = 1 → ∀ k ∈ Ioo 0 ε,
      bornAmp X η k ((2 : ℝ) • u) = bornAmp X' η' k ((2 : ℝ) • u)) :
    contrastExt X η =ᵐ[volume] contrastExt X' η' := by
  have hF : ∀ w : R3, FourierTransform.fourier (contrastExt X η) w =
      FourierTransform.fourier (contrastExt X' η') w := fun w => by
    rw [fourier_contrastExt hX, fourier_contrastExt hX']
    exact bornAmp_eq_of_lowFrequency_backscatter hX hXR hX' hX'R hη hη' hε hdata _ _
  have h1 := integrable_contrastExt hX hη
  have h2 := integrable_contrastExt hX' hη'
  have h1L := memLp_two_contrastExt hX hη2
  have h2L := memLp_two_contrastExt hX' hη2'
  have hLpF : (FourierTransform.fourier (h1L.toLp (contrastExt X η)) :
      Lp ℂ 2 (volume : Measure R3)) = FourierTransform.fourier (h2L.toLp (contrastExt X' η')) := by
    apply Lp.ext
    filter_upwards [FaddeevCGOInversionND.fourier_ae_eq_L2_Rd (d := 3) h1 h1L,
      FaddeevCGOInversionND.fourier_ae_eq_L2_Rd (d := 3) h2 h2L] with ζ e1 e2
    rw [← e1, ← e2, hF ζ]
  have hLp : h1L.toLp (contrastExt X η) = h2L.toLp (contrastExt X' η') :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective hLpF
  filter_upwards [h1L.coeFn_toLp, h2L.coeFn_toLp, Lp.ext_iff.mp hLp] with x e1 e2 e
  rw [← e1, ← e2, e]

end Tomography

/-! ### Section 6: homogeneous-ball witness — volume, centre, radius and contrast recovered -/

section BallWitness

/-- Volume of the ball in `ℝ³` as a real number: `(4π/3) ρ³`. -/
def ballVol (ρ : ℝ) : ℝ := 4 * Real.pi / 3 * ρ ^ 3

theorem measureReal_closedBall_R3 (c : R3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume : Measure R3).real (closedBall c ρ) = ballVol ρ := by
  rw [measureReal_def, HelmholtzVolumeScattering.volume_closedBall_R3 c hρ,
    ENNReal.toReal_ofReal (by positivity), ballVol]

theorem setIntegral_closedBall_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : R3) (ρ : ℝ) (f : R3 → E) :
    ∫ y in closedBall c ρ, f y = ∫ y in closedBall (0 : R3) ρ, f (y + c) := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
    ← integral_add_right_eq_self (fun y => (closedBall c ρ).indicator f y) c]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hiff : y + c ∈ closedBall c ρ ↔ y ∈ closedBall (0 : R3) ρ := by
    simp [mem_closedBall, dist_eq_norm]
  by_cases hy : y ∈ closedBall (0 : R3) ρ
  · simp [indicator_of_mem hy, indicator_of_mem (hiff.mpr hy)]
  · simp [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mp hy)]

theorem setIntegral_closedBall_zero_id (ρ : ℝ) : ∫ y in closedBall (0 : R3) ρ, y = 0 := by
  rw [← integral_indicator measurableSet_closedBall]
  have hodd : ∀ y : R3, (closedBall (0 : R3) ρ).indicator id (-y) =
      -(closedBall (0 : R3) ρ).indicator id y := fun y => by
    by_cases hy : y ∈ closedBall (0 : R3) ρ
    · have hy' : -y ∈ closedBall (0 : R3) ρ := by simpa using hy
      simp [indicator_of_mem hy, indicator_of_mem hy']
    · have hy' : -y ∉ closedBall (0 : R3) ρ := by simpa using hy
      simp [indicator_of_notMem hy, indicator_of_notMem hy']
  have h := integral_neg_eq_self (fun y => (closedBall (0 : R3) ρ).indicator id y) volume
  simp only [hodd, integral_neg] at h
  change ∫ x, (closedBall (0 : R3) ρ).indicator id x = 0
  have h2 : (2 : ℝ) • ∫ x, (closedBall (0 : R3) ρ).indicator id x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Radial second moment of the ball: `∫_{B(0,ρ)} ‖y‖² dy = 4π ρ⁵ / 5`. -/
theorem setIntegral_closedBall_norm_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ y in closedBall (0 : R3) ρ, ‖y‖ ^ 2 = 4 * Real.pi * ρ ^ 5 / 5 := by
  rw [← integral_indicator measurableSet_closedBall]
  have hfun : (closedBall (0 : R3) ρ).indicator (fun y => ‖y‖ ^ 2) =
      fun y => (Iic ρ).indicator (fun r : ℝ => r ^ 2) ‖y‖ := by
    ext y
    by_cases hy : ‖y‖ ≤ ρ
    · simp [indicator_of_mem (mem_closedBall_zero_iff.mpr hy),
        indicator_of_mem (Set.mem_Iic.mpr hy)]
    · simp [indicator_of_notMem (mt mem_closedBall_zero_iff.mp hy),
        indicator_of_notMem (mt Set.mem_Iic.mp hy)]
  rw [hfun, integral_fun_norm_addHaar]
  have hball : (volume : Measure R3).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [measureReal_def, HelmholtzVolumeScattering.volume_ball_R3 0 zero_le_one,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ R3 - 1) •
      (Iic ρ).indicator (fun r : ℝ => r ^ 2) y = ρ ^ 5 / 5 := by
    have hpt : (fun y : ℝ => y ^ (Module.finrank ℝ R3 - 1) •
        (Iic ρ).indicator (fun r : ℝ => r ^ 2) y) = (Iic ρ).indicator (fun r : ℝ => r ^ 4) := by
      ext y
      by_cases hy : y ∈ Iic ρ
      · simp [indicator_of_mem hy]; ring
      · simp [indicator_of_notMem hy]
    rw [hpt, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hρ, integral_pow]
    ring
  rw [hrad, hball, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

variable (c : R3) (η0 : ℝ)

/-- Monopole of the homogeneous ball `η ≡ η₀` on `B(c, ρ)`: `m₀ = η₀ · (4π/3) ρ³`. -/
theorem ball_monopole {ρ : ℝ} (hρ : 0 ≤ ρ) :
    monopole (closedBall c ρ) (fun _ => η0) = η0 * ballVol ρ := by
  rw [monopole, setIntegral_const, measureReal_closedBall_R3 c hρ, smul_eq_mul, mul_comm]

/-- Dipole of the homogeneous ball: `d = m₀ c` (the centroid is the centre). -/
theorem ball_dipole {ρ : ℝ} (hρ : 0 ≤ ρ) :
    dipole (closedBall c ρ) (fun _ => η0) = (η0 * ballVol ρ) • c := by
  have hint : IntegrableOn (fun y : R3 => y) (closedBall (0 : R3) ρ) :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)
  rw [dipole, setIntegral_closedBall_translate, integral_smul,
    integral_add hint (integrableOn_const measure_closedBall_lt_top.ne),
    setIntegral_closedBall_zero_id, setIntegral_const, measureReal_closedBall_R3 0 hρ, zero_add,
    smul_smul]

/-- Trace of the quadrupole of the homogeneous ball: `tr Q = m₀ (3ρ²/5 + ‖c‖²)`. -/
theorem ball_trace_quadrupole {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ i, quadrupole (closedBall c ρ) (fun _ => η0) i i =
      η0 * ballVol ρ * (3 / 5 * ρ ^ 2 + ‖c‖ ^ 2) := by
  have hsum : ∀ y : R3, ∑ i, η0 * (y i * y i) = η0 * ‖y‖ ^ 2 := fun y => by
    rw [← Finset.mul_sum, ← real_inner_self_eq_norm_sq, inner_eq_sum]
  have hint : ∀ i, IntegrableOn (fun y : R3 => η0 * (y i * y i)) (closedBall c ρ) := fun i =>
    (by fun_prop : Continuous fun y : R3 => η0 * (y i * y i)).continuousOn.integrableOn_compact
      (isCompact_closedBall c ρ)
  simp only [quadrupole]
  rw [← integral_finsetSum _ fun i _ => hint i]
  simp_rw [hsum]
  rw [integral_const_mul, setIntegral_closedBall_translate]
  have hexp : ∀ y : R3, ‖y + c‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, c⟫ + ‖c‖ ^ 2 := fun y =>
    norm_add_sq_real y c
  simp_rw [hexp]
  have hK : IsCompact (closedBall (0 : R3) ρ) := isCompact_closedBall 0 ρ
  have i1 : IntegrableOn (fun y : R3 => ‖y‖ ^ 2) (closedBall (0 : R3) ρ) :=
    (by fun_prop : Continuous fun y : R3 => ‖y‖ ^ 2).continuousOn.integrableOn_compact hK
  have i2 : IntegrableOn (fun y : R3 => 2 * ⟪y, c⟫) (closedBall (0 : R3) ρ) :=
    (by fun_prop : Continuous fun y : R3 => 2 * ⟪y, c⟫).continuousOn.integrableOn_compact hK
  have e1 := integral_add (i1.add i2)
    (integrableOn_const (C := ‖c‖ ^ 2) (μ := volume) measure_closedBall_lt_top.ne)
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, setIntegral_closedBall_norm_sq hρ, integral_const_mul, setIntegral_const,
    measureReal_closedBall_R3 0 hρ]
  have hzero : ∫ y in closedBall (0 : R3) ρ, ⟪y, c⟫ = 0 := by
    have h := integral_inner (𝕜 := ℝ) (show IntegrableOn (fun y : R3 => y) (closedBall 0 ρ)
      from continuous_id.continuousOn.integrableOn_compact hK) c
    rw [setIntegral_closedBall_zero_id, inner_zero_right] at h
    simpa [real_inner_comm] using h
  rw [hzero, ballVol, smul_eq_mul]
  ring

/-- **Ball witness: exact recovery of all three parameters.** For the homogeneous ball
`η ≡ η₀ ≠ 0` on `B(c, ρ)`, `ρ > 0`, the first three low-frequency coefficients (monopole `m₀`,
dipole `d`, quadrupole trace `tr Q`, each a `k → 0` limit of Born data by Section 4) determine the
centre, radius and contrast: `c = d / m₀`, `ρ² = (5/3)(tr Q / m₀ - ‖d / m₀‖²)`,
`η₀ = m₀ / ((4π/3) ρ³)`. -/
theorem ball_parameters_recovered {ρ : ℝ} (hρ : 0 < ρ) (hη0 : η0 ≠ 0) :
    centroid (closedBall c ρ) (fun _ => η0) = c ∧
    ρ ^ 2 = 5 / 3 * ((∑ i, quadrupole (closedBall c ρ) (fun _ => η0) i i) /
        monopole (closedBall c ρ) (fun _ => η0) -
      ‖centroid (closedBall c ρ) (fun _ => η0)‖ ^ 2) ∧
    η0 = monopole (closedBall c ρ) (fun _ => η0) / ballVol ρ := by
  have hV : ballVol ρ ≠ 0 := by rw [ballVol]; positivity
  have hm : η0 * ballVol ρ ≠ 0 := mul_ne_zero hη0 hV
  have hc : centroid (closedBall c ρ) (fun _ => η0) = c := by
    rw [centroid, ball_monopole c η0 hρ.le, ball_dipole c η0 hρ.le, smul_smul, inv_mul_cancel₀ hm,
      one_smul]
  refine ⟨hc, ?_, ?_⟩
  · rw [hc, ball_trace_quadrupole c η0 hρ.le, ball_monopole c η0 hρ.le]
    field_simp
    ring
  · rw [ball_monopole c η0 hρ.le]
    field_simp

/-- Nonvacuity: the homogeneous ball meets every hypothesis of Sections 2–5 with `R = ‖c‖ + ρ`. -/
theorem ball_witness_hyps {ρ : ℝ} :
    MeasurableSet (closedBall c ρ) ∧ closedBall c ρ ⊆ closedBall (0 : R3) (‖c‖ + ρ) ∧
      IntegrableOn (fun _ : R3 => η0) (closedBall c ρ) ∧
      MemLp (fun _ : R3 => η0) 2 ((volume : Measure R3).restrict (closedBall c ρ)) := by
  refine ⟨measurableSet_closedBall, fun y hy => ?_, integrableOn_const
    measure_closedBall_lt_top.ne, ?_⟩
  · rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + ρ := by linarith
  · have : IsFiniteMeasure ((volume : Measure R3).restrict (closedBall c ρ)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    exact memLp_const η0

end BallWitness

/-! ### Section 7: the nonlinear Lippmann–Schwinger amplitude at low frequency -/

section Nonlinear

variable {X : Set R3} {R : ℝ}

/-- `Γ_X = √(R/(2π)) · √|X|`: an `L¹(X)` bound for every translate `G_k(x - ·)` of the Green
kernel. -/
def greenL1 (X : Set R3) (R : ℝ) : ℝ :=
  Real.sqrt (R / (2 * Real.pi)) * Real.sqrt ((volume : Measure R3).real X)

theorem green_integrableOn_and_le (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXR : X ⊆ closedBall 0 R) {x : R3} (hx : x ∈ X) :
    IntegrableOn (fun y => helmholtzGreen3D k (x - y)) X ∧
      ∫ y in X, ‖helmholtzGreen3D k (x - y)‖ ≤ greenL1 X R := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG : Measurable fun y : R3 => helmholtzGreen3D k (x - y) :=
    (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
  have hfin : volume X < ∞ := (measure_mono hXR).trans_lt measure_closedBall_lt_top
  have hH : ∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ∂μX ≤ ENNReal.ofReal (greenL1 X R) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hG.eNorm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h1
    have hG2 : (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
      have hr2 : (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ)) =
          fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) := by
        ext y; exact ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (lintegral_eNorm_sq_helmholtzGreen3D_sub_le k hX hR hXR hx) (by norm_num)
        _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by rw [Real.sqrt_eq_rpow]
    have hV : (μX univ) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X)) := by
      rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hfin.ne, measureReal_def,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.sqrt_eq_rpow]
    calc ∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ∂μX
        ≤ _ := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
          ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X)) := by
        rw [hV]; gcongr
      _ = ENNReal.ofReal (greenL1 X R) := by
        rw [greenL1, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hint : IntegrableOn (fun y => helmholtzGreen3D k (x - y)) X :=
    ⟨hG.aestronglyMeasurable, lt_of_le_of_lt hH ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hG.aestronglyMeasurable]
  calc (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ∂μX).toReal
      ≤ (ENNReal.ofReal (greenL1 X R)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
    _ = greenL1 X R := ENNReal.toReal_ofReal (by rw [greenL1]; positivity)

/-- Volume potential `V_k f(x) = ∫_X G_k(x - y) f(y) dy`. -/
def volPot (X : Set R3) (k : ℝ) (f : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y in X, helmholtzGreen3D k (x - y) * f y

theorem volPot_integrable_and_le (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXR : X ⊆ closedBall 0 R) {x : R3} (hx : x ∈ X) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f ((volume : Measure R3).restrict X)) {F : ℝ} (hF : 0 ≤ F)
    (hfF : ∀ᵐ y ∂(volume : Measure R3).restrict X, ‖f y‖ ≤ F) :
    IntegrableOn (fun y => helmholtzGreen3D k (x - y) * f y) X ∧
      ‖volPot X k f x‖ ≤ greenL1 X R * F := by
  obtain ⟨hGi, hGle⟩ := green_integrableOn_and_le k hX hR hXR hx
  refine ⟨hGi.mul_bdd hf hfF, ?_⟩
  calc ‖volPot X k f x‖ ≤ ∫ y in X, ‖helmholtzGreen3D k (x - y)‖ * F := by
        refine norm_integral_le_of_norm_le (hGi.norm.mul_const F) ?_
        filter_upwards [hfF] with y hy
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = (∫ y in X, ‖helmholtzGreen3D k (x - y)‖) * F := integral_mul_const _ _
    _ ≤ greenL1 X R * F := mul_le_mul_of_nonneg_right hGle hF

/-- Low-frequency closeness of the Green kernels: `‖G_k(z) - G_0(z)‖ ≤ |k| / (4π)` for all `z`. -/
theorem norm_green_sub_green_zero_le (k : ℝ) (z : R3) :
    ‖helmholtzGreen3D k z - helmholtzGreen3D 0 z‖ ≤ |k| / (4 * Real.pi) := by
  unfold helmholtzGreen3D
  by_cases hz : ‖z‖ = 0
  · simp only [hz, mul_zero, Complex.ofReal_zero, div_zero, sub_self, norm_zero]
    positivity
  · have hr : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    rw [← sub_div, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have harg : Complex.I * (k : ℂ) * (‖z‖ : ℂ) = Complex.I * ((k * ‖z‖ : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, div_le_div_iff₀ (by positivity) (by positivity)]
    have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := k * ‖z‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr] at hb
    calc ‖cexp (I * ((k * ‖z‖ : ℝ) : ℂ)) - 1‖ * (4 * Real.pi)
        ≤ |k| * ‖z‖ * (4 * Real.pi) := by gcongr
      _ = |k| * (4 * Real.pi * ‖z‖) := by ring

/-- Nonlinear (full Lippmann–Schwinger) far-field amplitude
`A(k; θ → ω) = ∫_X e^{-ik⟨x, ω⟩} η(x) u(x) dx` of a total field `u`. -/
def nlAmp (X : Set R3) (η : R3 → ℝ) (u : R3 → ℂ) (k : ℝ) (ω : R3) : ℂ :=
  ∫ x in X, cexp (-(I * ((k * ⟪x, ω⟫ : ℝ) : ℂ))) * ((η x : ℂ) * u x)

/-- Static self-energy `S = ∫_X ∫_X η(x) η(y) / (4π |x - y|) dy dx` (the `k = 0` second Born
term). -/
def selfEnergy (X : Set R3) (η : R3 → ℝ) : ℂ :=
  ∫ x in X, (η x : ℂ) * volPot X 0 (fun y => (η y : ℂ)) x

theorem norm_cexp_neg_I_sub_one_le (k : ℝ) (hXR : X ⊆ closedBall 0 R) {x : R3} (hx : x ∈ X)
    (ω : R3) : ‖cexp (-(I * ((k * ⟪x, ω⟫ : ℝ) : ℂ))) - 1‖ ≤ |k| * R * ‖ω‖ := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(k * ⟪x, ω⟫))
  rw [show I * ((-(k * ⟪x, ω⟫) : ℝ) : ℂ) = -(I * ((k * ⟪x, ω⟫ : ℝ) : ℂ)) by push_cast; ring,
    Real.norm_eq_abs, abs_neg, abs_mul] at h
  calc _ ≤ |k| * |⟪x, ω⟫| := h
    _ ≤ |k| * (R * ‖ω‖) := by gcongr; exact abs_inner_le_of_mem hXR hx ω
    _ = |k| * R * ‖ω‖ := by ring

theorem norm_planeWaveFun_sub_one_le (k : ℝ) (hXR : X ⊆ closedBall 0 R) {x : R3} (hx : x ∈ X)
    (θ : R3) : ‖planeWaveFun k θ x - 1‖ ≤ |k| * R * ‖θ‖ := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := k * ⟪x, θ⟫)
  rw [Real.norm_eq_abs, abs_mul] at h
  rw [HelmholtzVolumeScattering.planeWaveFun,
    show I * (k : ℂ) * (⟪x, θ⟫ : ℂ) = I * ((k * ⟪x, θ⟫ : ℝ) : ℂ) by push_cast; ring]
  calc _ ≤ |k| * |⟪x, θ⟫| := h
    _ ≤ |k| * (R * ‖θ‖) := by gcongr; exact abs_inner_le_of_mem hXR hx θ
    _ = |k| * R * ‖θ‖ := by ring

/-- `O(|k|)` defect constant of the nonlinear amplitude
(see `norm_nlAmp_sub_born_sub_selfEnergy_le`). -/
def nlDefect (X : Set R3) (R B U k : ℝ) (θ ω : R3) : ℝ :=
  |k| * R * ‖ω‖ * (greenL1 X R * (B * U)) + |k| / (4 * Real.pi) * (B * U) *
      (volume : Measure R3).real X +
    greenL1 X R * (B * (k ^ 2 * (greenL1 X R * (B * U)) + |k| * R * ‖θ‖))

/-- **Nonlinear low-frequency amplitude: Born + static self-energy + `O(|k|³)`.** Let `X ⊆ B(0, R)`
be measurable, `η` measurable with `|η| ≤ B` on `X`, and `u` any total field on `X` with `|u| ≤ U`
a.e. solving the outgoing Lippmann–Schwinger equation
`u = e^{ik⟨·, θ⟩} + k² ∫_X G_k(· - y) η(y) u(y) dy` a.e. on `X`. Then
`‖A(k; θ → ω) - A_B(k, ω - θ) - k² S‖ ≤ k² · B · D(k) · |X|`, with `D(k) = nlDefect … = O(|k|)`. -/
theorem norm_nlAmp_sub_born_sub_selfEnergy_le (hX : MeasurableSet X) (hR : 0 < R)
    (hXR : X ⊆ closedBall 0 R) {η : R3 → ℝ} (hηm : Measurable η) {B : ℝ} (hB : 0 ≤ B)
    (hηB : ∀ y ∈ X, |η y| ≤ B) {u : R3 → ℂ}
    (hum : AEStronglyMeasurable u ((volume : Measure R3).restrict X)) {U : ℝ} (hU : 0 ≤ U)
    (huU : ∀ᵐ y ∂(volume : Measure R3).restrict X, ‖u y‖ ≤ U) (k : ℝ) (θ ω : R3)
    (hLS : ∀ᵐ x ∂(volume : Measure R3).restrict X, u x = planeWaveFun k θ x +
      ((k ^ 2 : ℝ) : ℂ) * volPot X k (fun y => (η y : ℂ) * u y) x) :
    ‖nlAmp X η u k ω - bornAmp X η k (ω - θ) - ((k ^ 2 : ℝ) : ℂ) * selfEnergy X η‖ ≤
      k ^ 2 * B * nlDefect X R B U k θ ω * (volume : Measure R3).real X := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set Γ := greenL1 X R
  have hfin : volume X < ∞ := (measure_mono hXR).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure μX := isFiniteMeasure_restrict.mpr hfin.ne
  have hΓ : 0 ≤ Γ := by simp only [Γ, greenL1]; positivity
  have hηc : Measurable fun y => (η y : ℂ) := Complex.measurable_ofReal.comp hηm
  have hηB' : ∀ᵐ y ∂μX, ‖(η y : ℂ)‖ ≤ B := (ae_restrict_iff' hX).mpr
    (Eventually.of_forall fun y hy => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hηB y hy)
  have hηu : ∀ᵐ y ∂μX, ‖(η y : ℂ) * u y‖ ≤ B * U := by
    filter_upwards [hηB', huU] with y h1 h2
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) hB
  have hηum : AEStronglyMeasurable (fun y => (η y : ℂ) * u y) μX :=
    hηc.aestronglyMeasurable.mul hum
  -- the scattered part is `O(k²)`, and `u - 1` is `O(|k|)`
  have hu1 : ∀ᵐ y ∂μX, ‖(η y : ℂ) * (u y - 1)‖ ≤ B * (k ^ 2 * (Γ * (B * U)) + |k| * R * ‖θ‖) := by
    filter_upwards [hLS, ae_restrict_mem hX, hηB'] with y hy hyX hηy
    have hV := (volPot_integrable_and_le k hX hR hXR hyX hηum (by positivity) hηu).2
    rw [norm_mul]
    refine mul_le_mul hηy ?_ (norm_nonneg _) hB
    rw [hy, show planeWaveFun k θ y + ((k ^ 2 : ℝ) : ℂ) * volPot X k (fun y => (η y : ℂ) * u y) y
        - 1 = ((k ^ 2 : ℝ) : ℂ) * volPot X k (fun y => (η y : ℂ) * u y) y +
          (planeWaveFun k θ y - 1) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_planeWaveFun_sub_one_le k hXR hyX θ))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
    exact mul_le_mul_of_nonneg_left hV (sq_nonneg k)
  -- integrability of the three amplitude integrands
  have hpw : Continuous fun x : R3 => cexp (-(I * ((k * ⟪x, ω⟫ : ℝ) : ℂ))) := by fun_prop
  have i1 : Integrable (fun x => cexp (-(I * ((k * ⟪x, ω⟫ : ℝ) : ℂ))) * ((η x : ℂ) * u x)) μX := by
    refine Integrable.of_bound (hpw.aestronglyMeasurable.mul hηum) (B * U) ?_
    filter_upwards [hηu] with x hx
    rw [norm_mul, show -(I * ((k * ⟪x, ω⟫ : ℝ) : ℂ)) = ((-(k * ⟪x, ω⟫) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hx
  have i2 : Integrable (fun x => (η x : ℂ) * cexp (-(I * ((k * ⟪x, ω - θ⟫ : ℝ) : ℂ)))) μX := by
    refine Integrable.of_bound (hηc.aestronglyMeasurable.mul (by fun_prop)) B ?_
    filter_upwards [hηB'] with x hx
    rw [norm_mul, show -(I * ((k * ⟪x, ω - θ⟫ : ℝ) : ℂ)) = ((-(k * ⟪x, ω - θ⟫) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hx
  have hV0m : StronglyMeasurable (fun x => volPot X 0 (fun y => (η y : ℂ)) x) := by
    refine StronglyMeasurable.integral_prod_right (f := fun x y =>
      helmholtzGreen3D 0 (x - y) * (η y : ℂ)) ?_
    exact (((measurable_helmholtzGreen3D 0).comp (measurable_fst.sub measurable_snd)).mul
      (hηc.comp measurable_snd)).stronglyMeasurable
  have i3 : Integrable (fun x => ((k ^ 2 : ℝ) : ℂ) *
      ((η x : ℂ) * volPot X 0 (fun y => (η y : ℂ)) x)) μX := by
    refine (Integrable.of_bound (hηc.aestronglyMeasurable.mul hV0m.aestronglyMeasurable)
      (B * (Γ * B)) ?_).const_mul _
    filter_upwards [hηB', ae_restrict_mem hX] with x hx hxX
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul hx (volPot_integrable_and_le 0 hX hR hXR hxX hηc.aestronglyMeasurable hB
      hηB').2 (norm_nonneg _) hB
  have i12 : Integrable (fun x => cexp (-(I * ((k * ⟪x, ω⟫ : ℝ) : ℂ))) * ((η x : ℂ) * u x) -
      (η x : ℂ) * cexp (-(I * ((k * ⟪x, ω - θ⟫ : ℝ) : ℂ)))) μX := i1.sub i2
  rw [nlAmp, bornAmp, selfEnergy, ← integral_const_mul, ← integral_sub i1 i2,
    ← integral_sub i12 i3]
  refine (norm_integral_le_of_norm_le_const (C := k ^ 2 * B * nlDefect X R B U k θ ω) ?_).trans
    (le_of_eq (by simp [μX]))
  filter_upwards [hLS, ae_restrict_mem hX, hηB'] with x hx hxX hηx
  set e : ℂ := cexp (-(I * ((k * ⟪x, ω⟫ : ℝ) : ℂ)))
  set p : ℂ := planeWaveFun k θ x
  set Vk := volPot X k (fun y => (η y : ℂ) * u y) x
  set V0u := volPot X 0 (fun y => (η y : ℂ) * u y) x
  set V0 := volPot X 0 (fun y => (η y : ℂ)) x
  have hep : e * p = cexp (-(I * ((k * ⟪x, ω - θ⟫ : ℝ) : ℂ))) := by
    simp only [e, p, HelmholtzVolumeScattering.planeWaveFun, ← Complex.exp_add, inner_sub_right]
    congr 1; push_cast; ring
  obtain ⟨hIk, hVk⟩ := volPot_integrable_and_le k hX hR hXR hxX hηum (by positivity) hηu
  obtain ⟨hI0, -⟩ := volPot_integrable_and_le 0 hX hR hXR hxX hηum (by positivity) hηu
  obtain ⟨hI0η, -⟩ := volPot_integrable_and_le 0 hX hR hXR hxX hηc.aestronglyMeasurable hB hηB'
  have hd1 : ‖Vk - V0u‖ ≤ |k| / (4 * Real.pi) * (B * U) * (volume : Measure R3).real X := by
    rw [show Vk - V0u = ∫ y in X, (helmholtzGreen3D k (x - y) - helmholtzGreen3D 0 (x - y)) *
        ((η y : ℂ) * u y) by
          simp only [Vk, V0u, volPot]; rw [← integral_sub hIk hI0]; simp only [sub_mul]]
    refine (norm_integral_le_of_norm_le_const (C := |k| / (4 * Real.pi) * (B * U)) ?_).trans
      (le_of_eq (by simp))
    filter_upwards [hηu] with y hy
    rw [norm_mul]
    exact mul_le_mul (norm_green_sub_green_zero_le k _) hy (norm_nonneg _) (by positivity)
  have hd2 : ‖V0u - V0‖ ≤ Γ * (B * (k ^ 2 * (Γ * (B * U)) + |k| * R * ‖θ‖)) := by
    rw [show V0u - V0 = volPot X 0 (fun y => (η y : ℂ) * (u y - 1)) x by
      simp only [V0u, V0, volPot]; rw [← integral_sub hI0 hI0η]; simp only [mul_sub, mul_one]]
    exact (volPot_integrable_and_le 0 hX hR hXR hxX (hηc.aestronglyMeasurable.mul
      (hum.sub aestronglyMeasurable_const)) (by positivity) hu1).2
  have hid : e * ((η x : ℂ) * u x) - (η x : ℂ) * (e * p) - ((k ^ 2 : ℝ) : ℂ) * ((η x : ℂ) * V0) =
      ((k ^ 2 : ℝ) : ℂ) * (η x : ℂ) * ((e - 1) * Vk + (Vk - V0u) + (V0u - V0)) := by
    rw [hx]; ring
  rw [← hep, hid, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg k)]
  have he := norm_cexp_neg_I_sub_one_le k hXR hxX ω
  have hsum : ‖(e - 1) * Vk + (Vk - V0u) + (V0u - V0)‖ ≤ nlDefect X R B U k θ ω := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) hd2).trans ?_
    rw [norm_mul, nlDefect]
    have := mul_le_mul he hVk (norm_nonneg _) (by positivity)
    linarith
  have hD : 0 ≤ nlDefect X R B U k θ ω := (norm_nonneg _).trans hsum
  calc k ^ 2 * ‖(η x : ℂ)‖ * ‖(e - 1) * Vk + (Vk - V0u) + (V0u - V0)‖
      ≤ k ^ 2 * B * nlDefect X R B U k θ ω := by gcongr

theorem integrableOn_of_bdd (hX : MeasurableSet X) (hXR : X ⊆ closedBall 0 R) {η : R3 → ℝ}
    (hηm : Measurable η) {B : ℝ} (hηB : ∀ y ∈ X, |η y| ≤ B) : IntegrableOn η X := by
  have hfin : volume X < ∞ := (measure_mono hXR).trans_lt measure_closedBall_lt_top
  exact IntegrableOn.of_bound hfin hηm.aestronglyMeasurable B
    ((ae_restrict_iff' hX).mpr (Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs]; exact hηB y hy))

/-- `|k|`-free constant of the nonlinear defect: `nlDefect ≤ |k| · nlConst` for `|k| ≤ 1`. -/
def nlConst (X : Set R3) (R B U : ℝ) (θ ω : R3) : ℝ :=
  R * ‖ω‖ * (greenL1 X R * (B * U)) + (B * U) * (volume : Measure R3).real X / (4 * Real.pi) +
    greenL1 X R * (B * (greenL1 X R * (B * U) + R * ‖θ‖))

theorem nlDefect_le (hR : 0 < R) {B U : ℝ} (hB : 0 ≤ B) (hU : 0 ≤ U) {k : ℝ} (hk : |k| ≤ 1)
    (θ ω : R3) : nlDefect X R B U k θ ω ≤ |k| * nlConst X R B U θ ω := by
  have hΓ : 0 ≤ greenL1 X R := by rw [greenL1]; positivity
  have hk2 : k ^ 2 ≤ |k| := by
    rw [← sq_abs]; nlinarith [abs_nonneg k]
  have h3 : greenL1 X R * (B * (k ^ 2 * (greenL1 X R * (B * U)))) ≤
      greenL1 X R * (B * (|k| * (greenL1 X R * (B * U)))) := by gcongr
  rw [nlDefect, nlConst]
  have hV : 0 ≤ (volume : Measure R3).real X := measureReal_nonneg
  have : |k| / (4 * Real.pi) * (B * U) * (volume : Measure R3).real X =
      |k| * ((B * U) * (volume : Measure R3).real X / (4 * Real.pi)) := by ring
  nlinarith [this, h3]

/-- **Rayleigh expansion of the nonlinear amplitude to `O(|k|³)`.** Under the hypotheses of
`norm_nlAmp_sub_born_sub_selfEnergy_le` and `|k| ≤ 1`, `|k| ‖ω - θ‖ R ≤ 1`:
`A(k) = m₀ - ik M₁(ω - θ) - (k²/2) M₂(ω - θ) + k² S + O(|k|³)` with the explicit constant below.
In particular the monopole and dipole of the nonlinear data are those of the Born data, and the
order-`k²` coefficient is `-½ M₂ + S` (quadrupole plus static self-energy). -/
theorem norm_nlAmp_sub_rayleigh_le (hX : MeasurableSet X) (hR : 0 < R)
    (hXR : X ⊆ closedBall 0 R) {η : R3 → ℝ} (hηm : Measurable η) {B : ℝ} (hB : 0 ≤ B)
    (hηB : ∀ y ∈ X, |η y| ≤ B) {u : R3 → ℂ}
    (hum : AEStronglyMeasurable u ((volume : Measure R3).restrict X)) {U : ℝ} (hU : 0 ≤ U)
    (huU : ∀ᵐ y ∂(volume : Measure R3).restrict X, ‖u y‖ ≤ U) {k : ℝ} (hk : |k| ≤ 1) (θ ω : R3)
    (hkξ : |k| * ‖ω - θ‖ * R ≤ 1)
    (hLS : ∀ᵐ x ∂(volume : Measure R3).restrict X, u x = planeWaveFun k θ x +
      ((k ^ 2 : ℝ) : ℂ) * volPot X k (fun y => (η y : ℂ) * u y) x) :
    ‖nlAmp X η u k ω - (bornTaylor X η 2 k (ω - θ) + ((k ^ 2 : ℝ) : ℂ) * selfEnergy X η)‖ ≤
      |k| ^ 3 * (B * nlConst X R B U θ ω * (volume : Measure R3).real X +
        (‖ω - θ‖ * R) ^ 3 / 3 * ∫ y in X, |η y|) := by
  have h1 := norm_nlAmp_sub_born_sub_selfEnergy_le hX hR hXR hηm hB hηB hum hU huU k θ ω hLS
  have h2 := norm_bornAmp_sub_bornTaylor_le hX hXR (integrableOn_of_bdd hX hXR hηm hηB) 2 k
    (ω - θ) (by linarith)
  have hD := nlDefect_le (X := X) hR hB hU hk θ ω
  have hV : 0 ≤ (volume : Measure R3).real X := measureReal_nonneg
  have hk2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
  have hbound1 : k ^ 2 * B * nlDefect X R B U k θ ω * (volume : Measure R3).real X ≤
      |k| ^ 3 * (B * nlConst X R B U θ ω * (volume : Measure R3).real X) := by
    rw [hk2]
    calc |k| ^ 2 * B * nlDefect X R B U k θ ω * (volume : Measure R3).real X
        ≤ |k| ^ 2 * B * (|k| * nlConst X R B U θ ω) * (volume : Measure R3).real X := by gcongr
      _ = _ := by ring
  have hbound2 : 2 * (|k| * ‖ω - θ‖ * R) ^ (2 + 1) / ((2 + 1)! : ℕ) * ∫ y in X, |η y| =
      |k| ^ 3 * ((‖ω - θ‖ * R) ^ 3 / 3 * ∫ y in X, |η y|) := by
    norm_num [Nat.factorial]; ring
  rw [hbound2] at h2
  calc _ = ‖(nlAmp X η u k ω - bornAmp X η k (ω - θ) - ((k ^ 2 : ℝ) : ℂ) * selfEnergy X η) +
        (bornAmp X η k (ω - θ) - bornTaylor X η 2 k (ω - θ))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (h1.trans hbound1) h2
    _ = _ := by ring

/-- Coefficient extraction from a cubic-remainder expansion along `k → 0`, `k ≠ 0`. -/
theorem tendsto_coeffs_of_cubic {A : ℝ → ℂ} {a₀ a₁ a₂ : ℂ} {C : ℝ}
    (h : ∀ᶠ k in 𝓝 (0 : ℝ), ‖A k - (a₀ + a₁ * k + a₂ * (k : ℂ) ^ 2)‖ ≤ C * |k| ^ 3) :
    Tendsto A (𝓝[≠] 0) (𝓝 a₀) ∧
    Tendsto (fun k : ℝ => (A k - a₀) / k) (𝓝[≠] 0) (𝓝 a₁) ∧
    Tendsto (fun k : ℝ => (A k - a₀ - a₁ * k) / (k : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 a₂) := by
  have hev : ∀ᶠ k in 𝓝[≠] (0 : ℝ), k ≠ 0 ∧ ‖A k - (a₀ + a₁ * k + a₂ * (k : ℂ) ^ 2)‖ ≤
      C * |k| ^ 3 :=
    (show ∀ᶠ k in 𝓝[≠] (0 : ℝ), k ≠ 0 from self_mem_nhdsWithin).and (nhdsWithin_le_nhds h)
  have hz : ∀ g : ℝ → ℝ, Continuous g → g 0 = 0 → Tendsto g (𝓝[≠] 0) (𝓝 0) := fun g hg h0 =>
    (h0 ▸ hg.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hz (fun k => ‖a₁‖ * |k| + ‖a₂‖ * |k| ^ 2 + C * |k| ^ 3) (by fun_prop) (by simp))
    filter_upwards [hev] with k ⟨_, hk⟩
    calc ‖A k - a₀‖ = ‖(A k - (a₀ + a₁ * k + a₂ * (k : ℂ) ^ 2)) + a₁ * k + a₂ * (k : ℂ) ^ 2‖ := by
          ring_nf
      _ ≤ ‖A k - (a₀ + a₁ * k + a₂ * (k : ℂ) ^ 2)‖ + ‖a₁ * k‖ + ‖a₂ * (k : ℂ) ^ 2‖ :=
          norm_add₃_le
      _ ≤ _ := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hz (fun k => ‖a₂‖ * |k| + C * |k| ^ 2) (by fun_prop) (by simp))
    filter_upwards [hev] with k ⟨hk0, hk⟩
    have hk0' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
    have hkpos : 0 < |k| := abs_pos.mpr hk0
    have heq : (A k - a₀) / k - a₁ = (A k - (a₀ + a₁ * k + a₂ * (k : ℂ) ^ 2)) / k + a₂ * k := by
      field_simp; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖A k - (a₀ + a₁ * ↑k + a₂ * ↑k ^ 2)‖ / |k| ≤ C * |k| ^ 2 := by
      rw [div_le_iff₀ hkpos]
      calc _ ≤ C * |k| ^ 3 := hk
        _ = C * |k| ^ 2 * |k| := by ring
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hz (fun k => C * |k|) (by fun_prop) (by simp))
    filter_upwards [hev] with k ⟨hk0, hk⟩
    have hk0' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
    have hkpos : 0 < |k| := abs_pos.mpr hk0
    have heq : (A k - a₀ - a₁ * k) / (k : ℂ) ^ 2 - a₂ =
        (A k - (a₀ + a₁ * k + a₂ * (k : ℂ) ^ 2)) / (k : ℂ) ^ 2 := by
      field_simp; ring
    rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ (by positivity)]
    calc _ ≤ C * |k| ^ 3 := hk
      _ = C * |k| * |k| ^ 2 := by ring

/-- **Nonlinear low-frequency moment tomography.** For a family of total fields `u_k` (`|k| ≤ 1`)
solving the Lippmann–Schwinger equation with a uniform bound `U`, the nonlinear far-field data
`A(k; θ → ω)` determine, as `k → 0`: the monopole `m₀ = ∫_X η`; the dipole `⟨d, ω - θ⟩`
(coefficient `-i⟨d, ξ⟩` of `k`); and the combination `-½ ∑ Q_{ij} ξ_i ξ_j + S` (coefficient of
`k²`), where `S` is the static self-energy: the quadrupole is *not* separable from `S` at this
order. -/
theorem nlAmp_lowFrequency_coefficients (hX : MeasurableSet X) (hR : 0 < R)
    (hXR : X ⊆ closedBall 0 R) {η : R3 → ℝ} (hηm : Measurable η) {B : ℝ} (hB : 0 ≤ B)
    (hηB : ∀ y ∈ X, |η y| ≤ B) {u : ℝ → R3 → ℂ} {U : ℝ} (hU : 0 ≤ U) (θ ω : R3)
    (hum : ∀ k : ℝ, |k| ≤ 1 → AEStronglyMeasurable (u k) ((volume : Measure R3).restrict X))
    (huU : ∀ k : ℝ, |k| ≤ 1 → ∀ᵐ y ∂(volume : Measure R3).restrict X, ‖u k y‖ ≤ U)
    (hLS : ∀ k : ℝ, |k| ≤ 1 → ∀ᵐ x ∂(volume : Measure R3).restrict X, u k x =
      planeWaveFun k θ x + ((k ^ 2 : ℝ) : ℂ) * volPot X k (fun y => (η y : ℂ) * u k y) x) :
    Tendsto (fun k => nlAmp X η (u k) k ω) (𝓝[≠] 0) (𝓝 (monopole X η : ℂ)) ∧
    Tendsto (fun k : ℝ => (nlAmp X η (u k) k ω - monopole X η) / k) (𝓝[≠] 0)
      (𝓝 (-(I * ⟪dipole X η, ω - θ⟫))) ∧
    Tendsto (fun k : ℝ => (nlAmp X η (u k) k ω - monopole X η -
        (-(I * ⟪dipole X η, ω - θ⟫)) * k) / (k : ℂ) ^ 2) (𝓝[≠] 0)
      (𝓝 (-((∑ i, ∑ j, quadrupole X η i j * ((ω - θ) i * (ω - θ) j) : ℝ) : ℂ) / 2 +
        selfEnergy X η)) := by
  have hηi := integrableOn_of_bdd hX hXR hηm hηB
  refine tendsto_coeffs_of_cubic (C := B * nlConst X R B U θ ω * (volume : Measure R3).real X +
    (‖ω - θ‖ * R) ^ 3 / 3 * ∫ y in X, |η y|) ?_
  have hsmall : ∀ᶠ k in 𝓝 (0 : ℝ), |k| ≤ 1 := by
    have := (continuous_abs.tendsto (0 : ℝ))
    simp only [abs_zero] at this
    exact this.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hsmall, eventually_small_freq (ω - θ) R] with k hk hkξ
  have h := norm_nlAmp_sub_rayleigh_le hX hR hXR hηm hB hηB (hum k hk) hU (huU k hk) hk θ ω hkξ
    (hLS k hk)
  have hT : bornTaylor X η 2 k (ω - θ) + ((k ^ 2 : ℝ) : ℂ) * selfEnergy X η =
      (monopole X η : ℂ) + -(I * ⟪dipole X η, ω - θ⟫) * k +
        (-((∑ i, ∑ j, quadrupole X η i j * ((ω - θ) i * (ω - θ) j) : ℝ) : ℂ) / 2 +
          selfEnergy X η) * (k : ℂ) ^ 2 := by
    rw [bornTaylor, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      moment_zero, moment_one hX hXR hηi, moment_two hX hXR hηi]
    push_cast
    norm_num [Nat.factorial]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hT, mul_comm _ (|k| ^ 3)]
  exact h

/-- Nonvacuity of the Lippmann–Schwinger hypothesis at `k = 0`: the incident field `u ≡ 1` solves it
(the static `k = 0` LS solution is the incident wave itself, so the scalar `k²η` model carries no
classical polarization tensor; its static correction is the self-energy `S`). -/
theorem lippmannSchwinger_zero_freq (X : Set R3) (η : R3 → ℝ) (θ : R3) (x : R3) :
    (fun _ : R3 => (1 : ℂ)) x = planeWaveFun 0 θ x +
      (((0 : ℝ) ^ 2 : ℝ) : ℂ) * volPot X 0 (fun y => (η y : ℂ) * (fun _ : R3 => (1 : ℂ)) y) x := by
  simp [HelmholtzVolumeScattering.planeWaveFun]

end Nonlinear

end MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D
