/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSeparationStatement3D
public import MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D

/-!
# Phase retrieval from one sphere: the frozen statements (3D)

**Theorem B** (a refinement of Novikov, arXiv 1502.02282, Theorem 2.3). A contrast `η` is
supported in `X ⊆ closedBall 0 ρ`. The scanner records only the intensity `|u(x, θ)|²` of the
total field at the points `x` of one sphere `‖x‖ = R_s`, for every incident plane-wave direction
`θ ∈ S²`, at one wavenumber `k > 0`, with no added reference wave. If `R_s > 3ρ`, the intensities
determine `η` (non-resonant contrasts, the standing hypothesis of main's fixed-`k` uniqueness
theorem `planeWave_farField_uniqueness`).

The total field at a point `x` is main's `totalWavefield3D`: the plane wave `e^{ik⟨x,θ⟩}` plus
`k² ∫_X G_k(x - y) η(y) u(y) dy`, with `u = (1 - G η)⁻¹ e^{ik⟨·,θ⟩}` main's `totalField`.

## Contents

* `sphereField`: the measured total field.
* `PhaselessSphereUniqueness`: **Theorem B**, frozen (a `Prop`), proved elsewhere.
* `phaselessSphere_hyp_nonempty`: the hypotheses hold for a **nonzero** contrast (a small
  constant on the unit ball, non-resonant by a Neumann series), so the statement is not about
  the zero contrast only.
* `PhaselessSeparation3`: the three-ball separation lemma that the proof needs (frozen), with
  `phaselessSeparation3_hyp_nonempty` (three nonzero sources).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation (totalWavefield3D)
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D (lInfToSupportedL2)
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D (totalField)
open MathlibExt.Analysis.Scattering.PhaselessSeparation3D

/-- The measured total field at `x` for incident direction `θ` and contrast `η ∈ L^∞(X)`. -/
abbrev sphereField (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : LInfR3 X) (θ x : R3) : ℂ :=
  totalWavefield3D k θ (lInfToSupportedL2 hX hρ hXsub η)
    (totalField k hX hρ hXsub (lInfToSupportedL2 hX hρ hXsub η) θ) x

/-- **Theorem B, frozen.** Two non-resonant contrasts on `X ⊆ closedBall 0 ρ` whose total-field
intensities agree at every point of the sphere `‖x‖ = R_s > 3ρ`, for every unit incident
direction, at one `k > 0`, are equal. -/
def PhaselessSphereUniqueness : Prop :=
  ∀ {k : ℝ}, 0 < k → ∀ {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η₁ η₂ : LInfR3 X),
    IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub (lInfToSupportedL2 hX hρ hXsub η₁)) →
    IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub (lInfToSupportedL2 hX hρ hXsub η₂)) →
    ∀ {Rs : ℝ}, 3 * ρ < Rs →
    (∀ x θ : R3, ‖x‖ = Rs → ‖θ‖ = 1 →
      ‖sphereField k hX hρ hXsub η₁ θ x‖ ^ 2 = ‖sphereField k hX hρ hXsub η₂ θ x‖ ^ 2) →
    η₁ = η₂

/-! ### Non-emptiness of Theorem B -/

/-- `1 - T` is a unit once `‖T‖ < 1` (Neumann series). -/
theorem isUnit_one_sub_of_norm_lt_one {X : Set R3} {T : LInfR3 X →L[ℂ] LInfR3 X}
    (hT : ‖T‖ < 1) : IsUnit (1 - T) :=
  (Units.oneSub T hT).isUnit

/-- A nonzero multiple of a nonzero `e` small enough that `1 - B (ι η)` is a unit. -/
theorem exists_small_of_clm {X : Set R3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] LInfR3 X →L[ℂ] LInfR3 X) (ι : LInfR3 X →L[ℂ] E) {e : LInfR3 X} (he : e ≠ 0) :
    ∃ η : LInfR3 X, η ≠ 0 ∧ IsUnit (1 - B (ι η)) := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ‖B‖ * ‖ι‖ * ‖e‖ + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  refine ⟨(((2 * M)⁻¹ : ℝ) : ℂ) • e, smul_ne_zero ?_ he, isUnit_one_sub_of_norm_lt_one ?_⟩
  · exact Complex.ofReal_ne_zero.2 (inv_ne_zero (by positivity))
  · have h2 : 0 < (2 * M)⁻¹ := inv_pos.2 (by positivity)
    calc ‖B (ι ((((2 * M)⁻¹ : ℝ) : ℂ) • e))‖
        ≤ ‖B‖ * ‖ι ((((2 * M)⁻¹ : ℝ) : ℂ) • e)‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (‖ι‖ * ‖(((2 * M)⁻¹ : ℝ) : ℂ) • e‖) := by gcongr; exact ι.le_opNorm _
      _ = (2 * M)⁻¹ * (‖B‖ * ‖ι‖ * ‖e‖) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]; ring
      _ < 1 := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        have : 0 ≤ ‖B‖ * ‖ι‖ * ‖e‖ := by positivity
        linarith

/-- **Non-emptiness of Theorem B.** At every `k > 0` there is a nonzero contrast on the closed
unit ball meeting every hypothesis of `PhaselessSphereUniqueness` (taken with `η₁ = η₂`,
`R_s = 4`). -/
theorem phaselessSphere_hyp_nonempty (k : ℝ) :
    ∃ (X : Set R3) (hX : MeasurableSet X) (ρ : ℝ) (hρ : 0 < ρ)
      (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : LInfR3 X) (Rs : ℝ),
      η ≠ 0 ∧
      IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub (lInfToSupportedL2 hX hρ hXsub η)) ∧
      3 * ρ < Rs ∧
      (∀ x θ : R3, ‖x‖ = Rs → ‖θ‖ = 1 →
        ‖sphereField k hX hρ hXsub η θ x‖ ^ 2 = ‖sphereField k hX hρ hXsub η θ x‖ ^ 2) := by
  set X : Set R3 := closedBall (0 : R3) 1
  have hX : MeasurableSet X := measurableSet_closedBall
  have hXsub : X ⊆ closedBall (0 : R3) 1 := subset_rfl
  have hfin : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  set e : LInfR3 X := (memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))
  have hpos : (volume : Measure R3) X ≠ 0 := (measure_closedBall_pos _ _ one_pos).ne'
  have he : e ≠ 0 := by
    intro h0
    have h1 : (fun _ : R3 => (1 : ℂ)) =ᵐ[(volume : Measure R3).restrict X] 0 := by
      rw [← MemLp.toLp_eq_toLp_iff (memLp_const (1 : ℂ)) MemLp.zero, MemLp.toLp_zero]
      exact h0
    have hμ : (volume : Measure R3).restrict X ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]; exact hpos
    have := ae_neBot.2 hμ
    obtain ⟨x, hx⟩ := h1.exists
    simp at hx
  refine ⟨X, hX, 1, one_pos, hXsub, ?_⟩
  obtain ⟨η, hη0, hηu⟩ := exists_small_of_clm (helmholtzVolumeBilin k hX one_pos hXsub)
    (lInfToSupportedL2 hX one_pos hXsub) he
  exact ⟨η, 4, hη0, hηu, by norm_num, fun _ _ _ _ => rfl⟩

/-! ### The three-ball separation lemma -/

/-- **Frozen statement (three-ball separation).** Sources `s₁, s₂, s₃ ∈ L¹ ∩ L²` with
`s_j = 0` outside `closedBall c_j r_j`, the centres on one line (`c₃ - c₁ = t • (c₂ - c₁)`), and
the first ball disjoint from the other two: if the far field of `s₁ + s₂ + s₃` vanishes on the
unit sphere at `k > 0`, then so does the far field of `s₁`. (Balls 2 and 3 may overlap.) -/
def PhaselessSeparation3 : Prop :=
  ∀ (k : ℝ) (s₁ s₂ s₃ : R3 → ℂ) (c₁ c₂ c₃ : R3) (r₁ r₂ r₃ t : ℝ), 0 < k →
    Integrable s₁ → Integrable s₂ → Integrable s₃ → MemLp s₁ 2 → MemLp s₂ 2 → MemLp s₃ 2 →
    (∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0) → (∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0) →
    (∀ y : R3, r₃ < ‖y - c₃‖ → s₃ y = 0) →
    r₁ + r₂ < ‖c₁ - c₂‖ → r₁ + r₃ < ‖c₁ - c₃‖ → c₃ - c₁ = t • (c₂ - c₁) →
    (∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂ + s₃) ω = 0) →
    ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k s₁ ω = 0

/-- **Non-emptiness (three balls):** three nonzero non-radiating bumps at `0`, `3 e₀`, `6 e₀`. -/
theorem phaselessSeparation3_hyp_nonempty {k : ℝ} (hk : 0 < k) :
    ∃ (s₁ s₂ s₃ : R3 → ℂ) (c₁ c₂ c₃ : R3) (r₁ r₂ r₃ t : ℝ),
      s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧
      Integrable s₁ ∧ Integrable s₂ ∧ Integrable s₃ ∧ MemLp s₁ 2 ∧ MemLp s₂ 2 ∧ MemLp s₃ 2 ∧
      (∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0) ∧ (∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0) ∧
      (∀ y : R3, r₃ < ‖y - c₃‖ → s₃ y = 0) ∧
      r₁ + r₂ < ‖c₁ - c₂‖ ∧ r₁ + r₃ < ‖c₁ - c₃‖ ∧ c₃ - c₁ = t • (c₂ - c₁) ∧
      (∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂ + s₃) ω = 0) := by
  set b : R3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  set c₂ : R3 := (3 : ℝ) • b
  set c₃ : R3 := (6 : ℝ) • b
  let f₁ : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f₂ : ContDiffBump c₂ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f₃ : ContDiffBump c₃ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨nrSource k f₁, nrSource k f₂, nrSource k f₃, 0, c₂, c₃, 1, 1, 1, 2,
    nrSource_ne_zero hk f₁, nrSource_ne_zero hk f₂, nrSource_ne_zero hk f₃,
    integrable_nrSource k f₁, integrable_nrSource k f₂, integrable_nrSource k f₃,
    memLp_nrSource k f₁, memLp_nrSource k f₂, memLp_nrSource k f₃,
    fun y hy => nrSource_eq_zero k f₁ hy, fun y hy => nrSource_eq_zero k f₂ hy,
    fun y hy => nrSource_eq_zero k f₃ hy, ?_, ?_, ?_, fun ω hω => ?_⟩
  · rw [zero_sub, norm_neg, norm_smul, hb]; norm_num
  · rw [zero_sub, norm_neg, norm_smul, hb]; norm_num
  · simp only [c₂, c₃, sub_zero, smul_smul]; norm_num
  · have hpw : ∀ {c : R3} (f : ContDiffBump c), Integrable (fun y : R3 =>
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * nrSource k f y) := fun f =>
      ((contDiff_planeWave k ω (n := 0)).continuous.mul
        (continuous_nrSource k f)).integrable_of_hasCompactSupport
        (hasCompactSupport_nrSource k f).mul_left
    rw [farFieldInt]
    simp only [Pi.add_apply, mul_add]
    have h12 := integral_add ((hpw f₁).add (hpw f₂)) (hpw f₃)
    simp only [Pi.add_apply] at h12
    rw [h12, integral_add (hpw f₁) (hpw f₂)]
    have h1 := farFieldInt_nrSource k f₁ hω
    have h2 := farFieldInt_nrSource k f₂ hω
    have h3 := farFieldInt_nrSource k f₃ hω
    rw [farFieldInt] at h1 h2 h3
    rw [h1, h2, h3, add_zero, add_zero]

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
