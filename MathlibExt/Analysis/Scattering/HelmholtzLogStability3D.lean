/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D
public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# `k`-explicit `L²` stability for the Schrödinger/Helmholtz boundary problem at wavenumber `k` (3D)

Rung R4 (assembly) of the `k`-explicit Helmholtz stability line
(plan: `helmholtz-incr-stab-3d/PLAN.md` §2b, §6). It **follows the argument of**
Krupchyk–Uhlmann 2019 §4 and Isakov 2011 (and the full-data argument of
Isakov–Nagayasu–Uhlmann–Wang 2014 with the sound `L^∞` remainder), with full weak Cauchy data
and an a priori `Ḣ^α` bound on `q₁ − q₂` in place of their hypotheses; the theorem is not
literally theirs. The mathematics is known; nothing here is new.

## Setting

`q_j = k² 1_X η_j` (`cgoPotential`) with `X ⊆ B(0, R)`, `2R < L`, `‖η_j‖_∞ ≤ M`, and
`f = k²(η₁ − η₂)`
(so `1_X f = q₁ − q₂`). The data hypothesis is the R2 weak Cauchy-data distance at wavenumber `k`,
`HasBoxDataDistLe (cgoFrame ξ) L k q₁ q₂ δ`, **for every frequency `ξ`**: the box `Q_L(cgoFrame ξ)`
is the cube of side `L` turned to the Sylvester–Uhlmann frame of `ξ`, so this asks for the data on
**every rotated cube of side `L`**, not on one fixed domain. No resonance assumption is made.
We assume an a priori `Ḣ^α` bound on `q₁ − q₂`, `∫ ‖ζ‖^{2α} |𝓕(1_X f)(ζ)|² ≤ S_H²` (weaker than
the `H^s` bounds on each `q_j` in INUW 2014, since it follows from them).

## Main results

* `norm_fourier_le_of_dataDist_band`: on the ball `‖ζ‖ ≤ ρ`, with `s = T/(8L)`,
  `|𝓕(1_X f)(ζ)| ≤ δ e^{T/2} (P₀ + P₁ T/(8L))² + C_E / T` (explicit `P₀ = helmP0 L k M`,
  `P₁ = helmP1 L`, `C_E = helmCE L k M`, all polynomial in `k`).
* `norm_contrastL2_le_of_dataDist_free`: the `L²` bound for a free parameter `T`,
  `‖1_X f‖_{L²} ≤ √(4π/3) δ e^{T/2} (P₀ + P₁ T/(8L))² ρ_T^{3/2}
    + (√(4π/3) C_E + S_H) T^{-2α/(2α+3)}`,
  `ρ_T = T^{2/(2α+3)}` (`bandRadius`).
* `helmholtz_log_stability`: schedule `T = log(1/δ)`:
  `‖q₁ − q₂‖_{L²} ≤ √(4π/3) √δ (P₀ + P₁ ℓ/(8L))² ℓ^{3/(2α+3)} + (√(4π/3) C_E + S_H) ℓ^{-2α/(2α+3)}`,
  `ℓ = log(1/δ)`: `k`-explicit logarithmic stability, constants polynomial in `k`.
* `helmholtz_increasing_stability_KU`: schedule `T = log(1/δ) + 8L|k|` (Krupchyk–Uhlmann type):
  data part `e^{4L|k|} √δ · poly`, error part `(√(4π/3) C_E + S_H) (log(1/δ) + 8L|k|)^{-2α/(2α+3)}`,
  **Read the `k`-behaviour in terms of a fixed potential bound `M_q`** (`‖q_j‖_∞ ≤ M_q`, i.e.
  `M = M_q / k²`): then `C_E = 48 L⁵ M_q² / π` and the `δ`-thresholds do not depend on `k`, `P₀` is
  polynomial in `k`, and the error part decreases as `|k|` grows. At a fixed bound `M` on `η` the
  error part grows with `k` (`C_E ∝ k⁴`). This is increasing stability **in the Krupchyk–Uhlmann
  sense** (exponential-in-`k` Hölder constant); it is not the polynomial-constant form printed in
  INUW 2014 Theorem 1.1 (whose proof step we could not justify).
* `helmholtz_log_stability_hyps_consistent`: the hypotheses hold together (with `η₁ = η₂`).
* `eightPiL_bandRadius_le`: the explicit threshold `T ≥ (8πL)^{(2α+3)/(2α+1)}` for the band
  condition, so all thresholds on `δ` are explicit.

## Scope (state it with the theorem)

**Limit:** the data hypothesis is on EVERY rotated cube `Q_L(cgoFrame ξ)` of side `L` centred at
`0`, one cube per frequency, not on one fixed domain. A fixed-domain version (data on the ball
`B(0, L/2)`, which lies in every such cube) needs R2's weak-data framework restated on a general
domain plus a frame-change lemma; it is not proved here.
Further: potentials of the form `k² 1_X η` (at `k = 0` both sides
vanish); an a priori `Ḣ^α` bound on `q₁ − q₂`; weak Cauchy data (no trace or DtN operator norm).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzLogStability3D

open MeasureTheory FourierTransform Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
open MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D
open MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D

/-! ### Section 1: `L²` from a Fourier bound on a ball (copy) -/

/-- Copy of `NoisyPlaneWaveLogRate3D.norm_contrastL2_le_of_fourier_ball` (that file is not in this
module's import closure): `|𝓕(1_X η)| ≤ E` on `closedBall 0 ρ` plus the Sobolev bound give
`‖1_X η‖_{L²} ≤ √(4π/3) E ρ^{3/2} + S_H / ρ^α`. -/
theorem norm_contrastL2_le_of_fourier_ball' {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {α S_H ρ E : ℝ}
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hρ : 0 < ρ) (hE : 0 ≤ E)
    (hF : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖𝓕 (contrastExt X η) ζ‖ ≤ E)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)‖ ≤
      Real.sqrt (4 * Real.pi / 3) * E * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α := by
  have hF0 : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖(fun _ : R3 => (0 : ℂ)) ζ - 𝓕 (contrastExt X η) ζ‖ ≤ E := by
    intro ζ hζ
    rw [zero_sub, norm_neg]
    exact hF ζ hζ
  have hband := norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hρ hE
    (aestronglyMeasurable_const) hF0
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hρ hsob_int
    hsob_le
  simp only at hband htail
  set hmem := memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hE
    (aestronglyMeasurable_const) hF0
  set η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
  set P := spectralProj (Metric.closedBall (0 : R3) ρ)
    (isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet) η_L2
  have hrec : ‖cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem‖ = 0 := by
    unfold cgoBandlimitedRecon
    rw [show ‖(𝓕⁻ (hmem.toLp ((Metric.closedBall (0 : R3) ρ).indicator
          (fun _ : R3 => (0 : ℂ)))) : L2R 3)‖ =
        ‖hmem.toLp ((Metric.closedBall (0 : R3) ρ).indicator (fun _ : R3 => (0 : ℂ)))‖ from
        (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map _]
    rw [Lp.norm_toLp]
    simp
  have hP : ‖P‖ ≤ Real.sqrt (4 * Real.pi / 3) * E * ρ ^ ((3 : ℝ) / 2) := by
    have h2 : ‖P‖ ≤ ‖cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem - P‖ +
        ‖cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem‖ := by
      have := norm_sub_le (cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem)
        (cgoBandlimitedRecon ρ (fun _ : R3 => (0 : ℂ)) hmem - P)
      rw [sub_sub_cancel] at this
      linarith
    rw [hrec, add_zero] at h2
    exact h2.trans hband
  calc ‖η_L2‖ = ‖(η_L2 - P) + P‖ := by rw [sub_add_cancel]
    _ ≤ ‖η_L2 - P‖ + ‖P‖ := norm_add_le _ _
    _ ≤ S_H / ρ ^ α + Real.sqrt (4 * Real.pi / 3) * E * ρ ^ ((3 : ℝ) / 2) := add_le_add htail hP
    _ = _ := add_comm _ _

/-! ### Section 2: explicit constants and scalar bounds -/

/-- `P₀ = L^{3/2} (2(1 + 3|k|) + 6 √(16 (L/2π)² (5 + k²)) k² M)`. -/
def helmP0 (L k M : ℝ) : ℝ :=
  Real.sqrt (L ^ 3) * (2 * (1 + 3 * |k|) +
    6 * Real.sqrt (16 * (L / (2 * Real.pi)) ^ 2 * (5 + k ^ 2)) * (k ^ 2 * M))

/-- `P₁ = 24 L^{3/2}`. -/
def helmP1 (L : ℝ) : ℝ := 24 * Real.sqrt (L ^ 3)

/-- `C_E = 48 L⁴ k² M (L k² M / π)`. -/
def helmCE (L k M : ℝ) : ℝ := 48 * L ^ 4 * k ^ 2 * M * (L * k ^ 2 * M / Real.pi)

/-- The band radius `ρ_T = (T⁻¹)^{-2/(2α+3)} = T^{2/(2α+3)}`. -/
def bandRadius (α T : ℝ) : ℝ := (T⁻¹) ^ (-(2 / (2 * α + 3)))

theorem helmP0_nonneg (L k M : ℝ) (hM : 0 ≤ M) : 0 ≤ helmP0 L k M := by
  unfold helmP0; positivity

theorem helmCE_nonneg {L k M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) : 0 ≤ helmCE L k M := by
  unfold helmCE; positivity

theorem bandRadius_pos {α T : ℝ} (hT : 0 < T) : 0 < bandRadius α T :=
  Real.rpow_pos_of_pos (inv_pos.mpr hT) _

/-- `ε = remEps L k M s ≤ (L k² M / π) / s ≤ 1` once `s ≥ L k² M / π`. -/
theorem remEps_le_of_ge {L k M s : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hs : 0 < s)
    (hsK : L * k ^ 2 * M / Real.pi ≤ s) :
    remEps L k M s ≤ L * k ^ 2 * M / Real.pi / s ∧ L * k ^ 2 * M / Real.pi / s ≤ 1 := by
  have hπ := Real.pi_pos
  have ha0 : 0 ≤ L * k ^ 2 * M := by positivity
  have hMs : L * k ^ 2 * M ≤ Real.pi * s := by rw [div_le_iff₀ hπ] at hsK; linarith
  have hden0 : 0 < Real.pi * s := by positivity
  refine ⟨?_, by rw [div_le_one hs]; exact hsK⟩
  unfold remEps
  calc L * k ^ 2 * M / (2 * Real.pi * s - L * k ^ 2 * M)
      ≤ L * k ^ 2 * M / (Real.pi * s) := div_le_div_of_nonneg_left ha0 hden0 (by nlinarith)
    _ = L * k ^ 2 * M / Real.pi / s := by rw [div_div]

/-- The gradient multiplier is bounded uniformly once `|β| ≤ 2s`, `s ≥ 1`. -/
theorem gradMult_le_of_le {L k β s : ℝ} (hs : 1 ≤ s) (hβ : |β| ≤ 2 * s) :
    gradMult L k β s ≤ 16 * (L / (2 * Real.pi)) ^ 2 * (5 + k ^ 2) := by
  have hπ := Real.pi_pos
  have hs0 : 0 < s := by linarith
  have hq : (L / (2 * Real.pi * s)) ^ 2 = (L / (2 * Real.pi)) ^ 2 / s ^ 2 := by
    field_simp
  have hβ2 : β ^ 2 ≤ 4 * s ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg β, neg_abs_le β]) (le_abs_self β |>.trans hβ)
    nlinarith [sq_abs β, abs_nonneg β]
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hk : k ^ 2 ≤ k ^ 2 * s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg k)]
  have hfrac : (β ^ 2 + k ^ 2) / s ^ 2 ≤ 4 + k ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold gradMult
  rw [hq]
  have hu : 0 ≤ (L / (2 * Real.pi)) ^ 2 := sq_nonneg _
  calc 16 * (L / (2 * Real.pi)) ^ 2 + 16 * (β ^ 2 + k ^ 2) * ((L / (2 * Real.pi)) ^ 2 / s ^ 2)
      = 16 * (L / (2 * Real.pi)) ^ 2 * (1 + (β ^ 2 + k ^ 2) / s ^ 2) := by ring
    _ ≤ 16 * (L / (2 * Real.pi)) ^ 2 * (1 + (4 + k ^ 2)) := by gcongr
    _ = 16 * (L / (2 * Real.pi)) ^ 2 * (5 + k ^ 2) := by ring

/-- **The explicit `H¹` size at `s = T/(8L)` on the band `‖ξ‖ ≤ 2s`:**
`S ≤ e^{T/4} (P₀ + P₁ s)`. -/
theorem cgoFrameH1Bound_le_band {L k M T : ℝ} (ξ : R3) (hL : 0 < L) (hM : 0 ≤ M)
    (hT1 : 8 * L ≤ T) (hT2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ T)
    (hξ : ‖ξ‖ ≤ 2 * (T / (8 * L))) :
    cgoFrameH1Bound L k ξ (T / (8 * L)) M ≤
      Real.exp (T / 4) * (helmP0 L k M + helmP1 L * (T / (8 * L))) := by
  set s := T / (8 * L) with hsdef
  have h8L : 0 < 8 * L := by positivity
  have hs1 : 1 ≤ s := by rw [hsdef, le_div_iff₀ h8L]; linarith
  have hs0 : 0 < s := by linarith
  have hsK : L * k ^ 2 * M / Real.pi ≤ s := by rw [hsdef, le_div_iff₀ h8L]; linarith
  obtain ⟨hε1, hε2⟩ := remEps_le_of_ge hL.le hM hs0 hsK
  have hε0 : 0 ≤ remEps L k M s := by
    unfold remEps
    have hπ := Real.pi_pos
    have : L * k ^ 2 * M ≤ Real.pi * s := by rw [div_le_iff₀ hπ] at hsK; linarith
    exact div_nonneg (by positivity) (by nlinarith)
  have hε : remEps L k M s ≤ 1 := hε1.trans hε2
  have hβ0 : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
  have hβ : cgoBeta ξ s ≤ 2 * s := by
    unfold cgoBeta
    rw [show 2 * s = Real.sqrt ((2 * s) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])
  have hβa : |cgoBeta ξ s| ≤ 2 * s := by rw [abs_of_nonneg hβ0]; exact hβ
  have hα : cgoAlpha k s ≤ s + |k| := by
    unfold cgoAlpha
    rw [show s + |k| = Real.sqrt ((s + |k|) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs k, abs_nonneg k])
  have hgm := gradMult_le_of_le (L := L) (k := k) hs1 hβa
  have hexp : Real.exp (|cgoBeta ξ s| * L) ≤ Real.exp (T / 4) := by
    refine Real.exp_le_exp.mpr ?_
    have : 2 * s * L = T / 4 := by rw [hsdef]; field_simp; ring
    nlinarith
  have hinner : (1 + 3 * (‖ξ‖ / 2 + cgoAlpha k s + |cgoBeta ξ s|)) * (1 + remEps L k M s) +
      3 * (Real.sqrt (gradMult L k (cgoBeta ξ s) s) *
        (k ^ 2 * M * remEps L k M s + k ^ 2 * M)) ≤
      2 * (1 + 3 * |k|) + 6 * Real.sqrt (16 * (L / (2 * Real.pi)) ^ 2 * (5 + k ^ 2)) *
        (k ^ 2 * M) + 24 * s := by
    have h1 : (1 + 3 * (‖ξ‖ / 2 + cgoAlpha k s + |cgoBeta ξ s|)) * (1 + remEps L k M s) ≤
        (1 + 3 * (s + (s + |k|) + 2 * s)) * 2 := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      have : ‖ξ‖ / 2 ≤ s := by linarith
      linarith
    have h2 : Real.sqrt (gradMult L k (cgoBeta ξ s) s) *
        (k ^ 2 * M * remEps L k M s + k ^ 2 * M) ≤
        Real.sqrt (16 * (L / (2 * Real.pi)) ^ 2 * (5 + k ^ 2)) * (2 * (k ^ 2 * M)) := by
      apply mul_le_mul (Real.sqrt_le_sqrt hgm) _ (by positivity) (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ k ^ 2 * M)]
    nlinarith
  unfold cgoFrameH1Bound cgoH1Bound
  calc Real.exp (|cgoBeta ξ s| * L) * Real.sqrt (L ^ 3) * _
      ≤ Real.exp (T / 4) * Real.sqrt (L ^ 3) *
          (2 * (1 + 3 * |k|) + 6 * Real.sqrt (16 * (L / (2 * Real.pi)) ^ 2 * (5 + k ^ 2)) *
            (k ^ 2 * M) + 24 * s) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)) hinner
          ?_ (by positivity)
        have hg0 : 0 ≤ Real.sqrt (gradMult L k (cgoBeta ξ s) s) := Real.sqrt_nonneg _
        have hα0 : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
        have hkM : 0 ≤ k ^ 2 * M := mul_nonneg (sq_nonneg k) hM
        exact add_nonneg (mul_nonneg (by linarith [abs_nonneg (cgoBeta ξ s), norm_nonneg ξ])
          (by linarith)) (mul_nonneg (by norm_num) (mul_nonneg hg0
            (add_nonneg (mul_nonneg hkM hε0) hkM)))
    _ = Real.exp (T / 4) * (helmP0 L k M + helmP1 L * s) := by
        unfold helmP0 helmP1; ring

/-! ### Section 3: pointwise bound on the band -/

variable {X : Set R3}

/-- **Pointwise Fourier bound on the band.** With `s = T/(8L)` and all frequencies `ζ` in
`closedBall 0 ρ`, `8πLρ ≤ T`, the data on every rotated cube give
`|𝓕(1_X k²(η₁ − η₂))(ζ)| ≤ δ e^{T/2} (P₀ + P₁ T/(8L))² + C_E / T`. -/
theorem norm_fourier_le_of_dataDist_band (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) {L M δ T ρ : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ : 0 ≤ δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hT1 : 8 * L ≤ T) (hT2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ T)
    (hT3 : 8 * Real.pi * L * ρ ≤ T) (ζ : R3) (hζ : ‖ζ‖ ≤ ρ) :
    ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ≤
      δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2 +
        helmCE L k M / T := by
  have hπ := Real.pi_pos
  have hL : 0 < L := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM₁
  have h8L : 0 < 8 * L := by positivity
  set s := T / (8 * L) with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef, le_div_iff₀ h8L]; linarith
  have hs0 : 0 < s := by linarith
  have hT0 : 0 < T := by linarith
  have hsK : L * k ^ 2 * M / Real.pi ≤ s := by rw [hsdef, le_div_iff₀ h8L]; linarith
  have hsM : L * k ^ 2 * M / (2 * Real.pi) < s := by
    have : L * k ^ 2 * M / (2 * Real.pi) = L * k ^ 2 * M / Real.pi / 2 := by
      field_simp
    rw [this]; linarith
  set ξ : R3 := (2 * Real.pi) • ζ with hξdef
  have hζeq : (2 * Real.pi)⁻¹ • ξ = ζ := by
    rw [hξdef, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hξ : ‖ξ‖ ≤ 2 * s := by
    rw [hξdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.pi * ρ ≤ s := by rw [hsdef, le_div_iff₀ h8L]; linarith
    nlinarith
  have h := norm_fourier_contrast_le_of_dataDist hX hR hXsub k η₁ η₂ ξ hs0 hRL hM₁ hM₂ hsM hδ
    (hdata ξ)
  rw [hζeq] at h
  have hS := cgoFrameH1Bound_le_band ξ hL hM0 hT1 hT2 hξ
  rw [← hsdef] at hS
  have hα : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
  have hS0 : 0 ≤ cgoFrameH1Bound L k ξ s M :=
    cgoH1Bound_nonneg hL.le (by positivity) hM0 hsM
  have hdataT : δ * cgoFrameH1Bound L k ξ s M ^ 2 ≤
      δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * s) ^ 2 := by
    have hsq := pow_le_pow_left₀ hS0 hS 2
    have he : (Real.exp (T / 4) * (helmP0 L k M + helmP1 L * s)) ^ 2 =
        Real.exp (T / 2) * (helmP0 L k M + helmP1 L * s) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq.trans he.le) hδ
  obtain ⟨hε1, hε2⟩ := remEps_le_of_ge hL.le hM0 hs0 hsK
  have hε0 : 0 ≤ remEps L k M s := by
    unfold remEps
    have : L * k ^ 2 * M ≤ Real.pi * s := by rw [div_le_iff₀ hπ] at hsK; linarith
    exact div_nonneg (by positivity) (by nlinarith)
  have hε : remEps L k M s ≤ 1 := hε1.trans hε2
  have herr : L ^ 3 * (2 * k ^ 2 * M) * (2 * remEps L k M s + remEps L k M s ^ 2) ≤
      helmCE L k M / T := by
    have hq : 2 * remEps L k M s + remEps L k M s ^ 2 ≤ 3 * (L * k ^ 2 * M / Real.pi / s) := by
      nlinarith
    have hC : 0 ≤ L ^ 3 * (2 * k ^ 2 * M) := by positivity
    calc _ ≤ L ^ 3 * (2 * k ^ 2 * M) * (3 * (L * k ^ 2 * M / Real.pi / s)) :=
          mul_le_mul_of_nonneg_left hq hC
      _ = helmCE L k M / T := by
          unfold helmCE; rw [hsdef]; field_simp; ring
  linarith

/-! ### Section 4: the `L²` bound with a free parameter `T` -/

/-- **`L²` stability with a free parameter `T`.** Under the data hypothesis on every rotated cube,
the a priori Sobolev bound, and `T ≥ 8L`, `T ≥ 8L(Lk²M/π)`, `T ≥ 8πL ρ_T`:
`‖1_X f‖_{L²} ≤ √(4π/3) δ e^{T/2} (P₀ + P₁ T/(8L))² ρ_T^{3/2}
  + (√(4π/3) C_E + S_H) (T⁻¹)^{2α/(2α+3)}`,
`f = k²(η₁ − η₂)`, `ρ_T = bandRadius α T`. -/
theorem norm_contrastL2_le_of_dataDist_free (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) {L M δ T α S_H : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ : 0 ≤ δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hT1 : 8 * L ≤ T) (hT2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ T)
    (hT3 : 8 * Real.pi * L * bandRadius α T ≤ T) :
    ‖(memLp_two_contrastExt hX hR hXsub (((k : ℂ) ^ 2) • (η₁ - η₂))).toLp
        (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂)))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2) *
          bandRadius α T ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) * (T⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM₁
  have hT0 : 0 < T := by linarith
  set ρ := bandRadius α T with hρdef
  have hρ : 0 < ρ := bandRadius_pos hT0
  set D := δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hCE := helmCE_nonneg (k := k) hL.le hM0
  have hE : 0 ≤ D + helmCE L k M / T := by positivity
  have hF : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ≤ D + helmCE L k M / T := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    exact norm_fourier_le_of_dataDist_band hX hR hXsub k η₁ η₂ hRL hM₁ hM₂ hδ hdata hT1 hT2
      hT3 ζ hζ
  have hL2 := norm_contrastL2_le_of_fourier_ball' hX hR hXsub _ hα hSH hρ hE hF hsob_int hsob_le
  have hbal := optimal_cutoff_balance (A := Real.sqrt (4 * Real.pi / 3) * helmCE L k M)
    (B := S_H) hα (inv_pos.mpr hT0)
  have hbal' : Real.sqrt (4 * Real.pi / 3) * helmCE L k M * T⁻¹ * ρ ^ ((3 : ℝ) / 2) +
      S_H / ρ ^ α = (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
        (T⁻¹) ^ (2 * α / (2 * α + 3)) := hbal
  calc _ ≤ Real.sqrt (4 * Real.pi / 3) * (D + helmCE L k M / T) * ρ ^ ((3 : ℝ) / 2) +
        S_H / ρ ^ α := hL2
    _ = Real.sqrt (4 * Real.pi / 3) * D * ρ ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M * T⁻¹ * ρ ^ ((3 : ℝ) / 2) +
          S_H / ρ ^ α) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hbal']

/-! ### Section 5: explicit threshold for the band condition -/

/-- **Explicit band threshold:** if `T ≥ (8πL)^{(2α+3)/(2α+1)}` (and `T > 0`), then
`8πL ρ_T ≤ T`. -/
theorem eightPiL_bandRadius_le {L α T : ℝ} (hL : 0 < L) (hα : 0 < α) (hT : 0 < T)
    (hTc : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ T) :
    8 * Real.pi * L * bandRadius α T ≤ T := by
  set c := 8 * Real.pi * L with hc
  have hc0 : 0 < c := by positivity
  set θ := 2 / (2 * α + 3) with hθ
  have hρ : bandRadius α T = T ^ θ := by
    unfold bandRadius; rw [Real.inv_rpow hT.le, ← Real.rpow_neg hT.le, neg_neg]
  have hp : (2 * α + 3) / (2 * α + 1) * (1 - θ) = 1 := by
    rw [hθ]; field_simp; ring
  have h1θ : 0 ≤ 1 - θ := by
    rw [hθ, sub_nonneg, div_le_one (by positivity)]; linarith
  have hcT : c ≤ T ^ (1 - θ) := by
    have := Real.rpow_le_rpow (by positivity) hTc h1θ
    rwa [← Real.rpow_mul hc0.le, hp, Real.rpow_one] at this
  have hsplit : T = T ^ θ * T ^ (1 - θ) := by
    rw [← Real.rpow_add hT, add_sub_cancel, Real.rpow_one]
  rw [hρ]
  calc c * T ^ θ ≤ T ^ (1 - θ) * T ^ θ :=
        mul_le_mul_of_nonneg_right hcT (Real.rpow_nonneg hT.le _)
    _ = T := by rw [mul_comm, ← hsplit]

/-! ### Section 6: the two schedules -/

theorem mul_exp_half_log_inv {δ : ℝ} (hδ : 0 < δ) :
    δ * Real.exp (Real.log (1 / δ) / 2) = Real.sqrt δ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hδ, one_div, Real.log_inv]
  conv_lhs => rw [← Real.exp_log hδ]
  rw [← Real.exp_add]
  congr 1
  rw [Real.log_exp]
  ring

/-- **`k`-explicit logarithmic `L²` stability at wavenumber `k`** (schedule `T = log(1/δ)`).
For `0 < δ < 1` with `ℓ = log(1/δ) ≥ max(8L, 8L(Lk²M/π), (8πL)^{(2α+3)/(2α+1)})`,
`‖q₁ − q₂‖_{L²} ≤ √(4π/3) √δ (P₀ + P₁ ℓ/(8L))² ρ_ℓ^{3/2} + (√(4π/3) C_E + S_H) (ℓ⁻¹)^{2α/(2α+3)}`,
`q₁ − q₂ = 1_X k²(η₁ − η₂)`. All constants explicit and polynomial in `k`; the data part is
`O(√δ · polylog)`, the error part `O((log 1/δ)^{-2α/(2α+3)})`.
Scope: data (weak Cauchy data at wavenumber `k`) on EVERY rotated cube `Q_L(cgoFrame ξ)`, not on
one fixed domain; a priori `Ḣ^α` bound `S_H` on `q₁ − q₂`; potentials `k² 1_X η`. -/
theorem helmholtz_log_stability (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) {L M δ α S_H : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    ‖(memLp_two_contrastExt hX hR hXsub (((k : ℂ) ^ 2) • (η₁ - η₂))).toLp
        (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂)))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (Real.sqrt δ * (helmP0 L k M + helmP1 L * (Real.log (1 / δ) / (8 * L))) ^ 2) *
          bandRadius α (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hℓ0 : 0 < Real.log (1 / δ) := by linarith
  have h := norm_contrastL2_le_of_dataDist_free hX hR hXsub k η₁ η₂ hRL hM₁ hM₂ hδ0.le hdata hα
    hSH hsob_int hsob_le hℓ1 hℓ2 (eightPiL_bandRadius_le hL hα hℓ0 hℓ3)
  rwa [mul_exp_half_log_inv hδ0] at h

/-- **Increasing stability of Krupchyk–Uhlmann type** (schedule `T = log(1/δ) + 8L|k|`).
Same hypotheses as `helmholtz_log_stability`. Then
`‖q₁ − q₂‖_{L²} ≤ √(4π/3) e^{4L|k|} √δ (P₀ + P₁ T/(8L))² ρ_T^{3/2} +
  (√(4π/3) C_E + S_H) (log(1/δ) + 8L|k|)^{-2α/(2α+3)}`:
at the price of a Hölder constant `e^{4L|k|}` (Krupchyk–Uhlmann type, cf. their Thm 1.2; NOT the
polynomial-constant form of INUW 2014, Thm 1.1). The `k`-gain must be read with a FIXED potential
bound `M_q` (`M = M_q / k²`, `k ≠ 0`): then `C_E = 48 L⁵ M_q² / π` and the thresholds are
`k`-free, and the error part decreases as `|k|` grows. With `M` (the bound on `η`) fixed instead,
`C_E` grows like `k⁴` and the error part grows with `k`. This substitution is not a separate Lean
statement here.
Scope as in `helmholtz_log_stability` (data on every rotated cube). -/
theorem helmholtz_increasing_stability_KU (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) {L M δ α S_H : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    ‖(memLp_two_contrastExt hX hR hXsub (((k : ℂ) ^ 2) • (η₁ - η₂))).toLp
        (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂)))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (Real.exp (4 * L * |k|) * Real.sqrt δ *
            (helmP0 L k M + helmP1 L * ((Real.log (1 / δ) + 8 * L * |k|) / (8 * L))) ^ 2) *
          bandRadius α (Real.log (1 / δ) + 8 * L * |k|) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ) + 8 * L * |k|)⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hℓ0 : 0 < Real.log (1 / δ) := by linarith
  have hk : 0 ≤ 8 * L * |k| := by positivity
  set T := Real.log (1 / δ) + 8 * L * |k| with hTdef
  have hT0 : 0 < T := by linarith
  have h := norm_contrastL2_le_of_dataDist_free hX hR hXsub k η₁ η₂ hRL hM₁ hM₂ hδ0.le hdata hα
    hSH hsob_int hsob_le (by linarith) (by linarith)
    (eightPiL_bandRadius_le hL hα hT0 (by linarith))
  have he : δ * Real.exp (T / 2) = Real.exp (4 * L * |k|) * Real.sqrt δ := by
    rw [← mul_exp_half_log_inv hδ0, hTdef, show (Real.log (1 / δ) + 8 * L * |k|) / 2 =
      Real.log (1 / δ) / 2 + 4 * L * |k| by ring, Real.exp_add]
    ring
  rwa [he] at h

/-- **The hypotheses of `helmholtz_log_stability` hold together** (with `η₁ = η₂`, so the
data, Sobolev and threshold hypotheses are not contradictory). Non-vacuity is shown only for
`η₁ = η₂`: no lemma here shows small `δ` for two different potentials. -/
theorem helmholtz_log_stability_hyps_consistent (hX : MeasurableSet X) (k : ℝ) (η : LInfR3 X)
    {L α : ℝ} (hL : 0 < L) :
    ∃ M δ S_H : ℝ, ‖η‖ ≤ M ∧ 0 < δ ∧ 0 ≤ S_H ∧
      (∀ ξ : R3,
        HasBoxDataDistLe (cgoFrame ξ) L k (cgoPotential k X η) (cgoPotential k X η) δ) ∧
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
        ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η - η))) ζ‖ ^ 2) volume ∧
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
        ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η - η))) ζ‖ ^ 2) ≤ S_H ^ 2 ∧
      8 * L ≤ Real.log (1 / δ) ∧
      8 * L * (L * k ^ 2 * ‖η‖ / Real.pi) ≤ Real.log (1 / δ) ∧
      (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ) := by
  set ℓ := 8 * L + 8 * L * (L * k ^ 2 * ‖η‖ / Real.pi) +
    (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) with hℓ
  have h1 : 0 ≤ 8 * L * (L * k ^ 2 * ‖η‖ / Real.pi) := by positivity
  have h2 : 0 ≤ (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) :=
    Real.rpow_nonneg (by positivity) _
  have hlog : Real.log (1 / Real.exp (-ℓ)) = ℓ := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hz : (((k : ℂ) ^ 2) • (η - η) : LInfR3 X) = 0 := by rw [sub_self, smul_zero]
  have hF : ∀ ζ : R3, 𝓕 (contrastExt X 0) ζ = 0 := by
    intro ζ
    have h0 : ((0 : LInfR3 X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] 0 :=
      Lp.coeFn_zero _ _ _
    have hae : contrastExt X 0 =ᵐ[volume] fun _ => (0 : ℂ) := by
      filter_upwards [(ae_restrict_iff' hX).mp h0] with x hx
      unfold contrastExt
      by_cases hxX : x ∈ X
      · rw [indicator_of_mem hxX, hx hxX]; rfl
      · rw [indicator_of_notMem hxX]
    rw [Real.fourier_eq]
    refine (integral_congr_ae ?_).trans (integral_zero R3 ℂ)
    filter_upwards [hae] with x hx
    simp [hx]
  refine ⟨‖η‖, Real.exp (-ℓ), 0, le_rfl, Real.exp_pos _, le_rfl,
    fun ξ => (hasBoxDataDistLe_self k _).mono (Real.exp_pos _).le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    simp only [hF, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact integrable_zero _ _ _
  · rw [hz]; simp [hF]
  · rw [hlog]; linarith
  · rw [hlog]; linarith
  · rw [hlog]; linarith

end MathlibExt.Analysis.Scattering.HelmholtzLogStability3D
