/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQChainR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseBall3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseSize3D

/-!
# The phase (Hölder) term of the good-frame `q̂` bound, in terms of the phase

Row q3 of Haberman's Theorem A. The first summand of `exists_qHat_le_smallQ_unif`'s bound is the
Hölder term `‖g₀‖₃‖w‖_{3/2} + ∑ⱼ (‖gⱼ‖₃‖∂ⱼw‖_{3/2} + 2π|kⱼ| ‖gⱼ‖₃‖w‖_{3/2})` of the canonical
remainder `w = a₁a₂ ē_k − 1`. When `a₁a₂ = e^{-iΦ} e_k` on `B₁` with `Φ = Φ_U[gs]`,
`|e^{-iΦ}| ≤ K` and `|Φ| ≤ S`, it is at most
`max K 1 · ((‖g₀‖₃ + ∑ⱼ 2πr ‖gⱼ‖₃) A_Φ + ∑ⱼ ‖gⱼ‖₃ ‖∂ⱼΦ‖_{3/2})`, `A_Φ = (C‖gs‖₁)^{2/3} S^{1/3}`
(`holder_phase_le`).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolderR3D

open MeasureTheory Filter Metric Set
open scoped ENNReal SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseBall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseSize3D

/-- `Im Φ ≤ max (log K) 0` from `|e^{-iΦ}| ≤ K`. -/
theorem im_le_of_norm_exp_le {z : ℂ} {K : ℝ} (h : ‖Complex.exp (-Complex.I * z)‖ ≤ K) :
    z.im ≤ max (Real.log K) 0 := by
  have e : ‖Complex.exp (-Complex.I * z)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  rw [e] at h
  have hK : 0 < K := (Real.exp_pos _).trans_le h
  exact le_max_of_le_left ((Real.le_log_iff_exp_le hK).2 h)

theorem norm_smul_rot_apply_le {r : ℝ} (hr : 0 ≤ r) (U : Rot) (j : Fin 3) :
    ‖(r • rotU U (bv 2)) j‖ ≤ r := by
  calc ‖(r • rotU U (bv 2)) j‖ ≤ ‖r • rotU U (bv 2)‖ := PiLp.norm_apply_le _ j
    _ = r := by rw [norm_smul, LinearIsometryEquiv.norm_map, norm_bv, mul_one,
        Real.norm_of_nonneg hr]

/-- **The Hölder term in terms of the phase.** -/
theorem holder_phase_le {P₁ P₂ : MagPot} {a₁ a₂ : 𝓢(R3, ℂ)} {U : Rot} {r : ℝ} (hr : 0 ≤ r)
    {gs : R3 → ℂ} (hgs : ContDiff ℝ (⊤ : ℕ∞) gs) {ρg : ℝ} (hρg : ∀ z, ρg < ‖z‖ → gs z = 0)
    {K S : ℝ} (hK : ∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K)
    (hS : ∀ x, ‖cauchyPhase (rotFrameZ U) gs x‖ ≤ S)
    (hamp : ∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x =
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) :
    eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB *
            eLpNorm (qDW a₁ a₂ (r • rotU U (bv 2)) j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖(r • rotU U (bv 2)) j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB *
              eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB)) ≤
      ENNReal.ofReal (Real.exp (max (Real.log K) 0)) *
        (eLpNorm (g0Diff P₁ P₂) 3 μB * (ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((∫ z, ‖gs z‖) *
            ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * ρg), ‖w‖⁻¹)) ^ (2 / 3 : ℝ) *
            ENNReal.ofReal S ^ (1 / 3 : ℝ)) +
          ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB *
              eLpNorm (pd j (cauchyPhase (rotFrameZ U) gs)) (3 / 2) μB +
            ENNReal.ofReal (2 * Real.pi * r) * (eLpNorm (gDiff P₁ P₂ j) 3 μB *
              (ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((∫ z, ‖gs z‖) *
                ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * ρg), ‖w‖⁻¹)) ^ (2 / 3 : ℝ) *
                ENNReal.ofReal S ^ (1 / 3 : ℝ))))) := by
  set Φ := cauchyPhase (rotFrameZ U) gs with hΦdef
  have hgc : HasCompactSupport gs :=
    UnboundedMagneticQPhaseAvg3D.hasCompactSupport_of_radius hρg
  have hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_cauchyPhase (isUnitCR_rotFrameZ U) hgs hgc
  have hΦ1 : ContDiff ℝ 1 Φ := hΦs.of_le (by simp)
  have hK0 : (0 : ℝ) ≤ max (Real.log K) 0 := le_max_right _ _
  have him : ∀ x, (Φ x).im ≤ max (Real.log K) 0 := fun x => im_le_of_norm_exp_le (hK x)
  set e := ENNReal.ofReal (Real.exp (max (Real.log K) 0))
  set A := ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((∫ z, ‖gs z‖) *
    ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * ρg), ‖w‖⁻¹)) ^ (2 / 3 : ℝ) *
    ENNReal.ofReal S ^ (1 / 3 : ℝ)
  have hW : eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB ≤ e * A :=
    (eLpNorm_qW_le hΦs.continuous hamp hK0 him).trans (by
      gcongr; exact eLpNorm_cauchyPhase_rot_le U hgs.continuous hρg hS)
  have hDW : ∀ j, eLpNorm (qDW a₁ a₂ (r • rotU U (bv 2)) j) (3 / 2) μB ≤
      e * eLpNorm (pd j Φ) (3 / 2) μB := fun j => eLpNorm_qDW_le hΦ1 hamp hK0 him j
  have hk : ∀ j, ENNReal.ofReal (2 * Real.pi * ‖(r • rotU U (bv 2)) j‖) ≤
      ENNReal.ofReal (2 * Real.pi * r) := fun j =>
    ENNReal.ofReal_le_ofReal (by gcongr; exact norm_smul_rot_apply_le hr U j)
  calc _ ≤ eLpNorm (g0Diff P₁ P₂) 3 μB * (e * A) +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * (e * eLpNorm (pd j Φ) (3 / 2) μB) +
          ENNReal.ofReal (2 * Real.pi * r) * (eLpNorm (gDiff P₁ P₂ j) 3 μB * (e * A))) := by
        gcongr with j
        · exact hDW j
        · exact norm_smul_rot_apply_le hr U j
    _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolderR3D
