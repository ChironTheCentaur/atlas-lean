/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D

/-!
# The q-hat chain with only the q-data facts of the class (any A-support radius)

Row q3 of Haberman's Theorem A. `integral_qPart_planeW`, `enorm_integral_qPart_sub_qHat_le`,
`enorm_qHat_le_frame`, `enorm_qHat_le_frame_w` and `exists_qHat_le_small` take `HabMagClass`, but use
only its q-data facts (`MemLp g₀ 3`, `MemLp gⱼ 3`, both vanishing off `B̄_{3/4}`). Here
`HabQFacts P` holds exactly those (in the same tuple positions, so the proofs are copied unchanged),
it follows from `HabMagClass` and from `HabMagClassR R` (`habQFacts_of_class`,
`habQFacts_of_classR`), and the five results are restated with it (suffix `Q`). The gauged
potential `P₂′` of the q step vanishes only off `B̄_{4/5}`, so it is in `HabMagClassR (4/5)` only.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQChainR3D

open MeasureTheory Metric
open scoped FourierTransform InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D
open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D
open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D
open scoped SchwartzMap ENNReal LineDeriv FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D
open MeasureTheory Filter Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ}

/-- The q-data facts of `HabMagClass`, in the same tuple positions (the other entries `True`). -/
def HabQFacts (P : MagPot) : Prop :=
  True ∧ True ∧ True ∧ MemLp P.g0 3 volume ∧ (∀ j, MemLp (P.g j) 3 volume) ∧
  (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g0 x = 0) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g j x = 0) ∧ True

theorem habQFacts_of_class {ε₀ s t M : ℝ} {P : MagPot} (h : HabMagClass ε₀ s t M P) :
    HabQFacts P :=
  ⟨trivial, trivial, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, trivial⟩

theorem habQFacts_of_classR {R ε₀ s t M : ℝ} {P : MagPot} (h : HabMagClassR R ε₀ s t M P) :
    HabQFacts P :=
  ⟨trivial, trivial, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, trivial⟩

theorem integrable_g0Q {P : MagPot} (hP : HabQFacts P) : Integrable P.g0 :=
  integrable_of_ball (R := 3 / 4) hP.2.2.2.1 hP.2.2.2.2.2.1

theorem integrable_gQ {P : MagPot} (hP : HabQFacts P) (j : Fin 3) : Integrable (P.g j) :=
  integrable_of_ball (R := 3 / 4) (hP.2.2.2.2.1 j) (hP.2.2.2.2.2.2.1 j)

theorem eLpNorm_g0Diff_ne_topQ {P₁ P₂ : MagPot} (h₁ : HabQFacts P₁) (h₂ : HabQFacts P₂) :
    eLpNorm (g0Diff P₁ P₂) 3 μB ≠ ⊤ :=
  (lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self)
    (h₁.2.2.2.1.sub h₂.2.2.2.1 : MemLp (g0Diff P₁ P₂) 3 volume)).ne

theorem eLpNorm_gDiff_ne_topQ {P₁ P₂ : MagPot} (h₁ : HabQFacts P₁) (h₂ : HabQFacts P₂)
    (j : Fin 3) : eLpNorm (gDiff P₁ P₂ j) 3 μB ≠ ⊤ :=
  (lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self)
    ((h₁.2.2.2.2.1 j).sub (h₂.2.2.2.2.1 j) : MemLp (gDiff P₁ P₂ j) 3 volume)).ne

theorem integral_qPart_planeWQ {P₁ P₂ : MagPot} (h₁ : HabQFacts P₁)
    (h₂ : HabQFacts P₂) (k : R3) {f₁ f₂ : R3 → ℂ} {Df₁ Df₂ : Fin 3 → R3 → ℂ}
    (hf : ∀ x, f₁ x * f₂ x = planeW k x)
    (hD : ∀ j x, Df₁ j x * f₂ x + f₁ x * Df₂ j x =
      -(2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)) * planeW k x) :
    ∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB = qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k := by
  have hi0 : Integrable (g0Diff P₁ P₂) := (integrable_g0Q h₁).sub (integrable_g0Q h₂)
  have hij : ∀ j, Integrable (gDiff P₁ P₂ j) := fun j => (integrable_gQ h₁ j).sub (integrable_gQ h₂ j)
  have hpt : ∀ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x = g0Diff P₁ P₂ x * planeW k x +
      ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (gDiff P₁ P₂ j x * planeW k x) := by
    intro x
    simp only [qPart, hf, hD, g0Diff, gDiff, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hz : ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x = 0 := by
    filter_upwards [h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.1, h₁.2.2.2.2.2.2.1 0, h₂.2.2.2.2.2.2.1 0,
      h₁.2.2.2.2.2.2.1 1, h₂.2.2.2.2.2.2.1 1, h₁.2.2.2.2.2.2.1 2, h₂.2.2.2.2.2.2.1 2]
      with x a1 a2 b1 b2 c1 c2 d1 d2 hx
    have hx' : x ∉ closedBall (0 : R3) (3 / 4) := fun h =>
      hx (closedBall_subset_ball (by norm_num) h)
    simp only [qPart, Fin.sum_univ_three, a1 hx', a2 hx', b1 hx', b2 hx', c1 hx', c2 hx', d1 hx',
      d2 hx', sub_self, zero_mul, add_zero]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  simp only [hpt]
  rw [integral_add (integrable_mul_planeW hi0 k)
      (integrable_finsetSum _ fun j _ => (integrable_mul_planeW (hij j) k).const_mul _),
    integral_finsetSum _ fun j _ => (integrable_mul_planeW (hij j) k).const_mul _,
    integral_mul_planeW, qHat]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_planeW]

theorem enorm_integral_qPart_sub_qHat_leQ {P₁ P₂ : MagPot}
    (h₁ : HabQFacts P₁) (h₂ : HabQFacts P₂) (k : R3) {f₁ f₂ : R3 → ℂ}
    {Df₁ Df₂ : Fin 3 → R3 → ℂ} {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (hf : ∀ x, f₁ x * f₂ x = planeW k x * (1 + w x))
    (hD : ∀ j x, Df₁ j x * f₂ x + f₁ x * Df₂ j x =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (1 + w x)))
    (hw : AEStronglyMeasurable w μB) (hDw : ∀ j, AEStronglyMeasurable (Dw j) μB)
    (hwf : eLpNorm w (3 / 2) μB ≠ ⊤) (hDwf : ∀ j, eLpNorm (Dw j) (3 / 2) μB ≠ ⊤) :
    ‖(∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm w (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (Dw j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm w (3 / 2) μB)) := by
  set c : Fin 3 → ℂ := fun j => 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) with hc
  set FA := qPart P₁ P₂ (planeW k) (fun j x => -(c j) * planeW k x) (fun _ => 1) (fun _ _ => 0)
  set FB := qPart P₁ P₂ (fun x => planeW k x * w x)
    (fun j x => planeW k x * (Dw j x - c j * w x)) (fun _ => 1) (fun _ _ => 0)
  have hsplit : ∀ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x = FA x + FB x := by
    intro x; simp only [FA, FB, qPart, hf x, hD _ x, Fin.sum_univ_three, c]; ring
  have hi0 : Integrable (g0Diff P₁ P₂) := (integrable_g0Q h₁).sub (integrable_g0Q h₂)
  have hij : ∀ j, Integrable (gDiff P₁ P₂ j) := fun j =>
    (integrable_gQ h₁ j).sub (integrable_gQ h₂ j)
  have hFA : Integrable FA μB := by
    have e : FA = fun x => g0Diff P₁ P₂ x * planeW k x +
        ∑ j, c j * (gDiff P₁ P₂ j x * planeW k x) := funext fun x => by
      simp only [FA, qPart, g0Diff, gDiff, Fin.sum_univ_three]; ring
    rw [e]
    exact ((integrable_mul_planeW hi0 k).add (integrable_finsetSum _ fun j _ =>
      (integrable_mul_planeW (hij j) k).const_mul _)).restrict
  have hA0 : ∫ x, FA x ∂μB = qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k :=
    integral_qPart_planeWQ h₁ h₂ k (fun x => mul_one _) (fun j x => by simp only [c]; ring)
  have hfB : ∀ x, planeW k x * w x * 1 = planeW k x * w x := fun x => mul_one _
  have hDB : ∀ j x, planeW k x * (Dw j x - c j * w x) * 1 + planeW k x * w x * 0 =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * w x) := fun j x => by
    simp only [c]; ring
  have hg0 : AEStronglyMeasurable (g0Diff P₁ P₂) μB := hi0.aestronglyMeasurable.restrict
  have hg : ∀ j, AEStronglyMeasurable (gDiff P₁ P₂ j) μB := fun j =>
    (hij j).aestronglyMeasurable.restrict
  have hFBm : AEStronglyMeasurable FB μB := by
    have hp : AEStronglyMeasurable (planeW k) μB := (continuous_planeW k).aestronglyMeasurable
    have hg0' : AEStronglyMeasurable (fun x => P₁.g0 x - P₂.g0 x) μB := hg0
    have hg' : ∀ j, AEStronglyMeasurable (fun x => P₁.g j x - P₂.g j x) μB := hg
    have e : FB = fun x => (P₁.g0 x - P₂.g0 x) * (planeW k x * w x * 1) -
        ∑ j, (P₁.g j x - P₂.g j x) * (planeW k x * (Dw j x - c j * w x) * 1 +
          planeW k x * w x * 0) := rfl
    rw [e]
    refine (hg0'.mul ((hp.mul hw).mul aestronglyMeasurable_const)).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hg' j).mul ?_)
    exact ((hp.mul ((hDw j).sub (aestronglyMeasurable_const.mul hw))).mul
      aestronglyMeasurable_const).add ((hp.mul hw).mul aestronglyMeasurable_const)
  have hFB : Integrable FB μB := by
    refine ⟨hFBm, lt_of_le_of_lt (lintegral_enorm_qPart_le P₁ P₂ k hfB hDB hg0 hg hw hDw) ?_⟩
    refine lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (eLpNorm_g0Diff_ne_topQ h₁ h₂) hwf, ENNReal.sum_ne_top.2 fun j _ => ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (eLpNorm_gDiff_ne_topQ h₁ h₂ j) (hDwf j), ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (eLpNorm_gDiff_ne_topQ h₁ h₂ j) hwf)⟩⟩)
  have hsum : ∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB = (∫ x, FA x ∂μB) + ∫ x, FB x ∂μB := by
    rw [← integral_add hFA hFB]
    exact integral_congr_ae (Filter.Eventually.of_forall hsplit)
  rw [hsum, hA0, add_sub_cancel_left]
  exact enorm_integral_qPart_le P₁ P₂ k hfB hDB hg0 hg hw hDw

theorem enorm_qHat_le_frameQ {δ : ℝ} (hc₁ : HabQFacts P₁)
    (hc₂ : HabQFacts P₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    (hδ : MagDataErrLe P₁ P₂ δ) (hτ : 1 ≤ τ) (U : Rot)
    {Φ₁ : HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {DΦ₁ : R3 → HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {Φ₂ : HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ (rotHabFrame U) Φ₁ DΦ₁) (hR₂ : HabRealise6 τ (rotHabFrame U).neg Φ₂ DΦ₂)
    {B : HabXDotSp τ (rotHabFrame U) →L[ℂ] HabXDotSp τ (rotHabFrame U).neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ (rotHabFrame U) u) (habEmbedDot τ (rotHabFrame U).neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ (rotHabFrame U)) (ψ₂ : HabXDotSp τ (rotHabFrame U).neg)
    (hu₁ : IsMagSolB P₁ (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
      (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)))
    (hu₂ : IsMagSolB P₂.negA (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
      (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)))
    (k : R3) {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (hf : ∀ x, a₁ x * a₂ x = planeW k x * (1 + w x))
    (hD : ∀ j x, sGrad a₁ j x * a₂ x + a₁ x * sGrad a₂ j x =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (1 + w x)))
    (hw : AEStronglyMeasurable w μB) (hDw : ∀ j, AEStronglyMeasurable (Dw j) μB)
    (hwf : eLpNorm w (3 / 2) μB ≠ ⊤) (hDwf : ∀ j, eLpNorm (Dw j) (3 / 2) μB ≠ ⊤) :
    ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      (eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm w (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (Dw j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm w (3 / 2) μB))) +
      ENNReal.ofReal (δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
            (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
          h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
            (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) +
        2 * τ * ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ +
        ‖∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ +
        ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
          ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖)) := by
  have hτ0 : 0 < τ := by linarith
  have h₁ := magCoeff_qOnly hP₁
  have h₂ := magCoeff_qOnly hP₂
  set f₁ := cgoF Φ₁ a₁ ψ₁
  set f₂ := cgoF Φ₂ a₂ ψ₂
  set Df₁ := cgoDF DΦ₁ a₁ ψ₁
  set Df₂ := cgoDF DΦ₂ a₂ ψ₂
  -- the amplitude pieces
  obtain ⟨hqa, hma⟩ := integrable_magPart_of (μ := μB)
    (integrable_stepZeroIntegrand hP₁.magIntCoeff hP₂.magIntCoeff a₁ a₂).integrableOn
    (integrable_stepZeroIntegrand h₁.magIntCoeff h₂.magIntCoeff a₁ a₂).integrableOn
  -- the full pieces
  have hsplit := integral_stepZero_cgoF_split hR₁ hR₂ hP₁ hP₂ a₁ a₂ ψ₁ ψ₂
  obtain ⟨hqf, hmf⟩ := integrable_magPart_of (μ := μB) hsplit.1.integrableOn
    (integral_stepZero_cgoF_split hR₁ hR₂ h₁ h₂ a₁ a₂ ψ₁ ψ₂).1.integrableOn
  have hg3 : MemLp (jDot U (potDiff P₁ P₂)) 3 μB := (memLp_jDot hP₁ hP₂ U le_rfl).restrict _
  have ha₁6 : MemLp (⇑a₁) 6 μB := (a₁.memLp 6 volume).restrict _
  have hw₁ := memLp_Phi_μB hR₁ ψ₁
  have hw₂ := memLp_Phi_μB hR₂ ψ₂
  have hf₁6 : MemLp f₁ 6 μB := ha₁6.add hw₁.2
  have hf₂2 : MemLp f₂ 2 μB := (((a₂.memLp 2 volume).restrict _).add hw₂.1)
  have hm : Integrable (fun x => jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x)) μB :=
    (integrable_mul3 hg3 hf₁6 hf₂2).congr (Eventually.of_forall fun x => by dsimp only; ring)
  have hQ := habQ_identity P₁ P₂ τ U hm hmf hqf
  -- s(f) − s(a)
  have es : ‖(∫ x, stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) -
      ∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ ≤
      ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
    rw [integral_μB_stepZero hP₁ hP₂ hR, integral_μB_stepZero hP₁ hP₂ hR, hsplit.2]
    obtain ⟨e1, e2, e3⟩ := stepZero_pieces_le hR₁ hR₂ hP₁ hP₂ hB a₁ a₂ ψ₁ ψ₂
    have hs4 : ∀ a b c d : ℂ, a + b + c + d - a = b + c + d := fun _ _ _ _ => by ring
    rw [hs4]
    refine (norm_add₃_le).trans ?_
    have := norm_nonneg B
    nlinarith [e1, e2, e3]
  have hX := norm_stepZero_le hA₁ hA₂ hg0₁ hg₁ hg0₂ hg₂ hδ hu₁ hu₂
  -- the identity for ∫_B qPart(a)
  set Ia := ∫ x, qPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Ma := ∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Sa := ∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Sf := ∫ x, stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB
  set SC := ∫ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
    (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x ∂μB
  set J := ∫ x, jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x) ∂μB
  have eSa : Sa = Ma + Ia := integral_s_eq hqa hma
  have eSf : Sf = (∫ x, magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) +
      ∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB := integral_s_eq hqf hmf
  have eIa : Ia = SC + 2 * Complex.I * τ * J - (Sf - Sa) - Ma := by
    rw [eSf, hQ, eSa]; ring
  have hIa : ‖Ia‖ ≤ δ * h1NormB (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁) *
        h1NormB (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) + 2 * τ * ‖J‖ + ‖Ma‖ +
      ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
    have hn : ‖2 * Complex.I * (τ : ℂ) * J‖ = 2 * τ * ‖J‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hτ0]; ring
    rw [eIa]
    have t1 := norm_sub_le (SC + 2 * Complex.I * τ * J - (Sf - Sa)) Ma
    have t2 := norm_sub_le (SC + 2 * Complex.I * τ * J) (Sf - Sa)
    have t3 := norm_add_le SC (2 * Complex.I * τ * J)
    linarith [hX, es, hn]
  -- the phase step
  have hph := enorm_integral_qPart_sub_qHat_leQ hc₁ hc₂ k (f₁ := ⇑a₁) (f₂ := ⇑a₂)
    (Df₁ := sGrad a₁) (Df₂ := sGrad a₂) hf hD hw hDw hwf hDwf
  have htri : ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      ‖Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ + ‖Ia‖ₑ := by
    have e : qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k =
        Ia - (Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k) := by ring
    calc ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ
        = ‖Ia - (Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k)‖ₑ := by rw [← e]
      _ ≤ ‖Ia‖ₑ + ‖Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ := enorm_sub_le
      _ = _ := add_comm _ _
  refine htri.trans (add_le_add hph ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hIa

theorem enorm_qHat_le_frame_wQ {δ : ℝ} (hc₁ : HabQFacts P₁)
    (hc₂ : HabQFacts P₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    (hδ : MagDataErrLe P₁ P₂ δ) (hτ : 1 ≤ τ) (U : Rot)
    {Φ₁ : HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {DΦ₁ : R3 → HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {Φ₂ : HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ (rotHabFrame U) Φ₁ DΦ₁) (hR₂ : HabRealise6 τ (rotHabFrame U).neg Φ₂ DΦ₂)
    {B : HabXDotSp τ (rotHabFrame U) →L[ℂ] HabXDotSp τ (rotHabFrame U).neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ (rotHabFrame U) u) (habEmbedDot τ (rotHabFrame U).neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ (rotHabFrame U)) (ψ₂ : HabXDotSp τ (rotHabFrame U).neg)
    (hu₁ : IsMagSolB P₁ (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
      (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)))
    (hu₂ : IsMagSolB P₂.negA (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
      (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)))
    (k : R3)
    (hDw : ∀ j, AEStronglyMeasurable (qDW a₁ a₂ k j) μB)
    (hwf : eLpNorm (qW a₁ a₂ k) (3 / 2) μB ≠ ⊤)
    (hDwf : ∀ j, eLpNorm (qDW a₁ a₂ k j) (3 / 2) μB ≠ ⊤) :
    ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      (eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm (qW a₁ a₂ k) (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (qDW a₁ a₂ k j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (qW a₁ a₂ k) (3 / 2) μB))) +
      ENNReal.ofReal (δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
            (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
          h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
            (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) +
        2 * τ * ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ +
        ‖∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ +
        ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
          ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖)) := by
  refine enorm_qHat_le_frameQ hc₁ hc₂ hP₁ hP₂ hR hA₁ hA₂ hg0₁ hg₁ hg0₂ hg₂ hδ hτ U hR₁ hR₂ hB
    a₁ a₂ ψ₁ ψ₂ hu₁ hu₂ k (fun x => ?_) (fun j x => ?_)
    (continuous_qW a₁ a₂ k).aestronglyMeasurable hDw hwf hDwf
  · have h := planeW_mul_conj k x
    simp only [qW]
    linear_combination (-(a₁ x * a₂ x)) * h
  · have h := planeW_mul_conj k x
    simp only [qDW]
    linear_combination (-(sGrad a₁ j x * a₂ x + a₁ x * sGrad a₂ j x)) * h

theorem exists_qHat_le_smallQ {P₁ P₂ : MagPot} {R₀ : ℝ}
    (hc₁ : HabQFacts P₁) (hc₂ : HabQFacts P₂) (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (U : Rot) (r δ ε₀ εj ε₁ ε₂ S M : ℝ), 0 ≤ δ → 0 ≤ ε₀ →
      0 ≤ εj → 0 ≤ ε₁ → 0 ≤ ε₂ → 0 ≤ S → 0 ≤ M → MagDataErrLe P₁ P₂ δ →
      C * ε₁ ≤ 1 / 2 → C * ε₂ ≤ 1 / 2 →
      HabStepZeroSmall τ (rotHabFrame U) P₁ P₂ (ENNReal.ofReal (ε₀ ^ 2)) →
      HabStepZeroSmall τ (rotHabFrame U) (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (εj ^ 2)) →
      HabMagBilinSmall τ (rotHabFrame U) P₁ (ENNReal.ofReal (ε₁ ^ 2)) →
      HabMagBilinSmall τ (rotHabFrame U).neg P₂.negA (ENNReal.ofReal (ε₂ ^ 2)) →
      ∀ a₁ a₂ : 𝓢(R3, ℂ),
      HabMagSrcSmallLoc τ (rotHabFrame U) hP₁.magIntCoeff a₁ θ (ENNReal.ofReal (S ^ 2)) →
      HabMagSrcSmallLoc τ (rotHabFrame U).neg (magCoeff_negA hP₂).magIntCoeff a₂ θ
        (ENNReal.ofReal (S ^ 2)) →
      (eLpNorm a₁ 2 μB).toReal ≤ M → (eLpNorm a₂ 2 μB).toReal ≤ M →
      (∀ j, (eLpNorm (fun x => pd j a₁ x) 2 μB).toReal ≤ M) →
      (∀ j, (eLpNorm (fun x => pd j a₂ x) 2 μB).toReal ≤ M) →
      (ampM a₁).toReal ≤ M ^ 2 → (ampM a₂).toReal ≤ M ^ 2 →
      (eLpNorm (⇑a₁) 6 μB).toReal ≤ M → (eLpNorm (⇑a₂) 6 μB).toReal ≤ M →
      ∀ {gs : R3 → ℂ} {K : ℝ},
      (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K) →
      (∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x =
        Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) →
      ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) (r • rotU U (bv 2))‖ₑ ≤
        (eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB +
          ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB *
              eLpNorm (qDW a₁ a₂ (r • rotU U (bv 2)) j) (3 / 2) μB +
            ENNReal.ofReal (2 * Real.pi * ‖(r • rotU U (bv 2)) j‖) *
              (eLpNorm (gDiff P₁ P₂ j) 3 μB *
                eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB))) +
        ENNReal.ofReal (δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
              3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
          2 * τ * (K * (∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB) +
            (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal *
              (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) + C * εj * (2 * (C * S)) ^ 2) +
          ‖∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ +
          C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2)) := by
  have hθ1 : ∀ x ∈ ball (0 : R3) 1, θ x = 1 := fun x hx =>
    hθ x (ball_subset_ball (by norm_num) hx)
  have hθc : HasCompactSupport ⇑θ := HasCompactSupport.intro (isCompact_closedBall 0 Rθ)
    fun x hx => hθs x (by simpa [mem_closedBall_zero_iff, not_le] using hx)
  obtain ⟨C1, hC1, hcgo1⟩ := exists_magCGO_sol_src_loc_unif hP₁ hθ hθs
  obtain ⟨C2, hC2, hcgo2⟩ := exists_magCGO_sol_src_loc_unif (magCoeff_negA hP₂) hθ hθs
  obtain ⟨CB, hCB, hBil⟩ := exists_stepZeroBilin_dot_unif R₀
  obtain ⟨Cj, hCj, hjww⟩ := norm_integral_jDot_ww_le hP₁ hP₂ hR
  obtain ⟨Ch, hCh, hh1⟩ := exists_h1NormB_cgo_le
  obtain ⟨CΦ, hCΦ, hcut⟩ := eLpNorm_cut_Phi_le θ hθc
  set C := C1 + C2 + CB + Cj + Ch + CΦ with hCdef
  have l1 : C1 ≤ C := by linarith
  have l2 : C2 ≤ C := by linarith
  have lB : CB ≤ C := by linarith
  have lj : Cj ≤ C := by linarith
  have lh : Ch ≤ C := by linarith
  have lΦ : CΦ ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC0, fun τ hτ U r δ ε₀ εj ε₁ ε₂ S M hδ hε₀ hεj hε₁ hε₂ hS hM hdat h1c h2c
    hsz hszj hbil1 hbil2 a₁ a₂ hsrc1 hsrc2 hm1 hm2 hp1 hp2 ham1 ham2 h61 h62 gs K hK
    hamp => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  set Ψ := 2 * (C * S) with hΨ
  have hΨ0 : 0 ≤ Ψ := by positivity
  obtain ⟨Φ₁, DΦ₁, hR₁, hsol1⟩ := hcgo1 τ hτ (rotHabFrame U) ε₁ hε₁
    ((mul_le_mul_of_nonneg_right l1 hε₁).trans h1c) hbil1
  obtain ⟨ψ₁, hψ₁, hu₁⟩ := hsol1 a₁ S hS hsrc1
  obtain ⟨Φ₂, DΦ₂, hR₂, hsol2⟩ := hcgo2 τ hτ (rotHabFrame U).neg ε₂ hε₂
    ((mul_le_mul_of_nonneg_right l2 hε₂).trans h2c) hbil2
  obtain ⟨ψ₂, hψ₂, hu₂⟩ := hsol2 a₂ S hS hsrc2
  have hψ₁' : ‖ψ₁‖ ≤ Ψ := hψ₁.trans (by rw [hΨ]; gcongr)
  have hψ₂' : ‖ψ₂‖ ≤ Ψ := hψ₂.trans (by rw [hΨ]; gcongr)
  obtain ⟨B, hBn, hB⟩ := hBil hP₁.magIntCoeff hP₂.magIntCoeff hP₁.A0 hP₁.g00 hP₁.gj0 hP₂.A0
    hP₂.g00 hP₂.gj0 τ hτ (rotHabFrame U) ε₀ hε₀ hsz
  have hBn' : ‖B‖ ≤ C * ε₀ := hBn.trans (mul_le_mul_of_nonneg_right lB hε₀)
  set k : R3 := r • rotU U (bv 2)
  have hq := enorm_qHat_le_frame_wQ hc₁ hc₂ hP₁ hP₂ hR (fun j => (hP₁.A3 j).restrict _)
    (fun j => (hP₂.A3 j).restrict _) hg0₁ hg₁ hg0₂ hg₂ hdat hτ U hR₁ hR₂ hB a₁ a₂ ψ₁ ψ₂ hu₁ hu₂ k
    (fun j => (continuous_qDW a₁ a₂ k j).aestronglyMeasurable)
    (eLpNorm_ball_ne_top_of_bound (continuous_qW a₁ a₂ k) (norm_qW_le a₁ a₂ k) _)
    (fun j => eLpNorm_ball_ne_top_of_bound (continuous_qDW a₁ a₂ k j) (norm_qDW_le a₁ a₂ k j) _)
  refine hq.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  -- the real part, as in `exists_habJ_le_small`
  set H := Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * Ψ) + 3 * (M + C * Real.sqrt τ * Ψ))
    with hHdef
  have hH0 : 0 ≤ H := by positivity
  have hh : ∀ (G : HabFrame) (Φ : HabXDotSp τ G → R3 → ℂ) (DΦ : R3 → HabXDotSp τ G → R3 → ℂ),
      HabRealise6 τ G Φ DΦ → ∀ (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ G), ‖ψ‖ ≤ Ψ →
      (eLpNorm a 2 μB).toReal ≤ M → (∀ j, (eLpNorm (fun x => pd j a x) 2 μB).toReal ≤ M) →
      h1NormB (cgoU τ G (cgoF Φ a ψ)) (cgoG τ G (cgoF Φ a ψ) (cgoDF DΦ a ψ)) ≤ H := by
    intro G Φ DΦ hRG a ψ hψ ha hpa
    refine (hh1 τ hτ G Φ DΦ hRG a ψ).trans ?_
    have hc1 : Ch / Real.sqrt τ * ‖ψ‖ ≤ C / Real.sqrt τ * Ψ := by gcongr
    have hc2 : Ch * Real.sqrt τ * ‖ψ‖ ≤ C * Real.sqrt τ * Ψ := by gcongr
    rw [hHdef]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hc1)
      (by positivity)) ?_) (Real.exp_pos τ).le
    calc ∑ j, ((eLpNorm (fun x => pd j a x) 2 μB).toReal + Ch * Real.sqrt τ * ‖ψ‖)
          ≤ ∑ _j : Fin 3, (M + C * Real.sqrt τ * Ψ) :=
            Finset.sum_le_sum fun j _ => add_le_add (hpa j) hc2
        _ = 3 * (M + C * Real.sqrt τ * Ψ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hΦ : ∀ (G : HabFrame) (Φ : HabXDotSp τ G → R3 → ℂ) (DΦ : R3 → HabXDotSp τ G → R3 → ℂ),
      HabRealise6 τ G Φ DΦ → ∀ ψ : HabXDotSp τ G, ‖ψ‖ ≤ Ψ →
      (eLpNorm (Φ ψ) 2 μB).toReal ≤ C / Real.sqrt τ * Ψ := by
    intro G Φ DΦ hRG ψ hψ
    have h := toReal_eLpNorm_μB_le_cut hθ1 (hcut τ hτ G Φ DΦ hRG ψ) (by positivity)
    exact h.trans (by gcongr)
  have hT := hjww U τ hτ (rotHabFrame U) εj hεj hszj Φ₁ DΦ₁ Φ₂ DΦ₂ hR₁ hR₂ ψ₁ ψ₂
  have hsq1 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) ≤ Real.sqrt ((1 + 4 * τ) * M ^ 2) := by
    rw [abs_of_pos hτ0]; gcongr
  have hsq2 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) ≤ Real.sqrt ((1 + 4 * τ) * M ^ 2) := by
    rw [abs_of_pos hτ0]; gcongr
  have e1 : δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
        (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
      h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
        (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) ≤ δ * H ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh _ Φ₁ DΦ₁ hR₁ a₁ ψ₁ hψ₁' hm1 hp1) hδ)
      (hh _ Φ₂ DΦ₂ hR₂ a₂ ψ₂ hψ₂' hm2 hp2) (h1NormB_nonneg _ _) (by positivity)
  have e2 : ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) ≤
      C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2) := by
    have h3 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖ ≤
        2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2 := by
      have := mul_le_mul hsq1 hψ₂' (norm_nonneg _) (Real.sqrt_nonneg _)
      have := mul_le_mul hψ₁' hsq2 (Real.sqrt_nonneg _) hΨ0
      have := mul_le_mul hψ₁' hψ₂' (norm_nonneg _) hΨ0
      rw [show 2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2 =
        Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ * Real.sqrt ((1 + 4 * τ) * M ^ 2) + Ψ * Ψ by ring]
      linarith
    exact mul_le_mul hBn' h3 (by positivity) (by positivity)
  have e3 : (eLpNorm (⇑a₁) 6 μB).toReal * (eLpNorm (Φ₂ ψ₂) 2 μB).toReal +
      (eLpNorm (⇑a₂) 6 μB).toReal * (eLpNorm (Φ₁ ψ₁) 2 μB).toReal ≤
      2 * M * (C / Real.sqrt τ * Ψ) := by
    have := mul_le_mul h61 (hΦ _ Φ₂ DΦ₂ hR₂ ψ₂ hψ₂') ENNReal.toReal_nonneg hM
    have := mul_le_mul h62 (hΦ _ Φ₁ DΦ₁ hR₁ ψ₁ hψ₁') ENNReal.toReal_nonneg hM
    linarith
  have e4 : ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ ≤ C * εj * Ψ ^ 2 := by
    refine hT.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
  have hK' : ∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x‖ ≤ K :=
    fun x => by rw [norm_mul, norm_jKer, mul_one]; exact hK x
  have eJ := norm_J_cgoF_le hP₁ hP₂ hR₁ hR₂ a₁ a₂ ψ₁ ψ₂ hK' hamp
  have hg3n : 0 ≤ (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal := ENNReal.toReal_nonneg
  have eJ' : ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ ≤
      K * (∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB) +
        (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal * (2 * M * (C / Real.sqrt τ * Ψ)) +
        C * εj * Ψ ^ 2 := by
    have := mul_le_mul_of_nonneg_left e3 hg3n
    linarith
  have h2τ : 0 ≤ 2 * τ := by linarith
  have := mul_le_mul_of_nonneg_left eJ' h2τ
  linarith


/-- `exists_qHat_le_smallQ` with the constant chosen before the pair (it depends on `R₀`, `θ` only). -/
theorem exists_qHat_le_smallQ_unif {R₀ : ℝ} (hR : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P₁ P₂ : MagPot} (hc₁ : HabQFacts P₁) (hc₂ : HabQFacts P₂)
      (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀),
      MemLp P₁.g0 3 μB → (∀ j, MemLp (P₁.g j) 3 μB) →
      MemLp P₂.g0 3 μB → (∀ j, MemLp (P₂.g j) 3 μB) → ∀ τ : ℝ, 1 ≤ τ → ∀ (U : Rot) (r δ ε₀ εj ε₁ ε₂ S M : ℝ), 0 ≤ δ → 0 ≤ ε₀ →
      0 ≤ εj → 0 ≤ ε₁ → 0 ≤ ε₂ → 0 ≤ S → 0 ≤ M → MagDataErrLe P₁ P₂ δ →
      C * ε₁ ≤ 1 / 2 → C * ε₂ ≤ 1 / 2 →
      HabStepZeroSmall τ (rotHabFrame U) P₁ P₂ (ENNReal.ofReal (ε₀ ^ 2)) →
      HabStepZeroSmall τ (rotHabFrame U) (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (εj ^ 2)) →
      HabMagBilinSmall τ (rotHabFrame U) P₁ (ENNReal.ofReal (ε₁ ^ 2)) →
      HabMagBilinSmall τ (rotHabFrame U).neg P₂.negA (ENNReal.ofReal (ε₂ ^ 2)) →
      ∀ a₁ a₂ : 𝓢(R3, ℂ),
      HabMagSrcSmallLoc τ (rotHabFrame U) hP₁.magIntCoeff a₁ θ (ENNReal.ofReal (S ^ 2)) →
      HabMagSrcSmallLoc τ (rotHabFrame U).neg (magCoeff_negA hP₂).magIntCoeff a₂ θ
        (ENNReal.ofReal (S ^ 2)) →
      (eLpNorm a₁ 2 μB).toReal ≤ M → (eLpNorm a₂ 2 μB).toReal ≤ M →
      (∀ j, (eLpNorm (fun x => pd j a₁ x) 2 μB).toReal ≤ M) →
      (∀ j, (eLpNorm (fun x => pd j a₂ x) 2 μB).toReal ≤ M) →
      (ampM a₁).toReal ≤ M ^ 2 → (ampM a₂).toReal ≤ M ^ 2 →
      (eLpNorm (⇑a₁) 6 μB).toReal ≤ M → (eLpNorm (⇑a₂) 6 μB).toReal ≤ M →
      ∀ {gs : R3 → ℂ} {K : ℝ},
      (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K) →
      (∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x =
        Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) →
      ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) (r • rotU U (bv 2))‖ₑ ≤
        (eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB +
          ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB *
              eLpNorm (qDW a₁ a₂ (r • rotU U (bv 2)) j) (3 / 2) μB +
            ENNReal.ofReal (2 * Real.pi * ‖(r • rotU U (bv 2)) j‖) *
              (eLpNorm (gDiff P₁ P₂ j) 3 μB *
                eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB))) +
        ENNReal.ofReal (δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
              3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
          2 * τ * (K * (∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB) +
            (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal *
              (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) + C * εj * (2 * (C * S)) ^ 2) +
          ‖∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ +
          C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2)) := by
  have hθ1 : ∀ x ∈ ball (0 : R3) 1, θ x = 1 := fun x hx =>
    hθ x (ball_subset_ball (by norm_num) hx)
  have hθc : HasCompactSupport ⇑θ := HasCompactSupport.intro (isCompact_closedBall 0 Rθ)
    fun x hx => hθs x (by simpa [mem_closedBall_zero_iff, not_le] using hx)
  obtain ⟨C1, hC1, hcgo⟩ := exists_magCGO_sol_src_loc_unif' R₀ hθ hθs
  set C2 := C1 with hC2def
  have hC2 : 0 ≤ C2 := hC1
  obtain ⟨CB, hCB, hBil⟩ := exists_stepZeroBilin_dot_unif R₀
  obtain ⟨Cj, hCj, hjww⟩ := norm_integral_jDot_ww_le_unif hR
  obtain ⟨Ch, hCh, hh1⟩ := exists_h1NormB_cgo_le
  obtain ⟨CΦ, hCΦ, hcut⟩ := eLpNorm_cut_Phi_le θ hθc
  set C := C1 + C2 + CB + Cj + Ch + CΦ with hCdef
  have l1 : C1 ≤ C := by linarith
  have l2 : C2 ≤ C := by linarith
  have lB : CB ≤ C := by linarith
  have lj : Cj ≤ C := by linarith
  have lh : Ch ≤ C := by linarith
  have lΦ : CΦ ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC0, fun {P₁ P₂} hc₁ hc₂ hP₁ hP₂ hg0₁ hg₁ hg0₂ hg₂ τ hτ U r δ ε₀ εj ε₁ ε₂ S M hδ hε₀ hεj hε₁ hε₂ hS hM hdat h1c h2c
    hsz hszj hbil1 hbil2 a₁ a₂ hsrc1 hsrc2 hm1 hm2 hp1 hp2 ham1 ham2 h61 h62 gs K hK
    hamp => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  set Ψ := 2 * (C * S) with hΨ
  have hΨ0 : 0 ≤ Ψ := by positivity
  obtain ⟨Φ₁, DΦ₁, hR₁, hsol1⟩ := hcgo hP₁ τ hτ (rotHabFrame U) ε₁ hε₁
    ((mul_le_mul_of_nonneg_right l1 hε₁).trans h1c) hbil1
  obtain ⟨ψ₁, hψ₁, hu₁⟩ := hsol1 a₁ S hS hsrc1
  obtain ⟨Φ₂, DΦ₂, hR₂, hsol2⟩ := hcgo (magCoeff_negA hP₂) τ hτ (rotHabFrame U).neg ε₂ hε₂
    ((mul_le_mul_of_nonneg_right l2 hε₂).trans h2c) hbil2
  obtain ⟨ψ₂, hψ₂, hu₂⟩ := hsol2 a₂ S hS hsrc2
  have hψ₁' : ‖ψ₁‖ ≤ Ψ := hψ₁.trans (by rw [hΨ]; gcongr)
  have hψ₂' : ‖ψ₂‖ ≤ Ψ := hψ₂.trans (by rw [hΨ]; gcongr)
  obtain ⟨B, hBn, hB⟩ := hBil hP₁.magIntCoeff hP₂.magIntCoeff hP₁.A0 hP₁.g00 hP₁.gj0 hP₂.A0
    hP₂.g00 hP₂.gj0 τ hτ (rotHabFrame U) ε₀ hε₀ hsz
  have hBn' : ‖B‖ ≤ C * ε₀ := hBn.trans (mul_le_mul_of_nonneg_right lB hε₀)
  set k : R3 := r • rotU U (bv 2)
  have hq := enorm_qHat_le_frame_wQ hc₁ hc₂ hP₁ hP₂ hR (fun j => (hP₁.A3 j).restrict _)
    (fun j => (hP₂.A3 j).restrict _) hg0₁ hg₁ hg0₂ hg₂ hdat hτ U hR₁ hR₂ hB a₁ a₂ ψ₁ ψ₂ hu₁ hu₂ k
    (fun j => (continuous_qDW a₁ a₂ k j).aestronglyMeasurable)
    (eLpNorm_ball_ne_top_of_bound (continuous_qW a₁ a₂ k) (norm_qW_le a₁ a₂ k) _)
    (fun j => eLpNorm_ball_ne_top_of_bound (continuous_qDW a₁ a₂ k j) (norm_qDW_le a₁ a₂ k j) _)
  refine hq.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  -- the real part, as in `exists_habJ_le_small`
  set H := Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * Ψ) + 3 * (M + C * Real.sqrt τ * Ψ))
    with hHdef
  have hH0 : 0 ≤ H := by positivity
  have hh : ∀ (G : HabFrame) (Φ : HabXDotSp τ G → R3 → ℂ) (DΦ : R3 → HabXDotSp τ G → R3 → ℂ),
      HabRealise6 τ G Φ DΦ → ∀ (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ G), ‖ψ‖ ≤ Ψ →
      (eLpNorm a 2 μB).toReal ≤ M → (∀ j, (eLpNorm (fun x => pd j a x) 2 μB).toReal ≤ M) →
      h1NormB (cgoU τ G (cgoF Φ a ψ)) (cgoG τ G (cgoF Φ a ψ) (cgoDF DΦ a ψ)) ≤ H := by
    intro G Φ DΦ hRG a ψ hψ ha hpa
    refine (hh1 τ hτ G Φ DΦ hRG a ψ).trans ?_
    have hc1 : Ch / Real.sqrt τ * ‖ψ‖ ≤ C / Real.sqrt τ * Ψ := by gcongr
    have hc2 : Ch * Real.sqrt τ * ‖ψ‖ ≤ C * Real.sqrt τ * Ψ := by gcongr
    rw [hHdef]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hc1)
      (by positivity)) ?_) (Real.exp_pos τ).le
    calc ∑ j, ((eLpNorm (fun x => pd j a x) 2 μB).toReal + Ch * Real.sqrt τ * ‖ψ‖)
          ≤ ∑ _j : Fin 3, (M + C * Real.sqrt τ * Ψ) :=
            Finset.sum_le_sum fun j _ => add_le_add (hpa j) hc2
        _ = 3 * (M + C * Real.sqrt τ * Ψ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hΦ : ∀ (G : HabFrame) (Φ : HabXDotSp τ G → R3 → ℂ) (DΦ : R3 → HabXDotSp τ G → R3 → ℂ),
      HabRealise6 τ G Φ DΦ → ∀ ψ : HabXDotSp τ G, ‖ψ‖ ≤ Ψ →
      (eLpNorm (Φ ψ) 2 μB).toReal ≤ C / Real.sqrt τ * Ψ := by
    intro G Φ DΦ hRG ψ hψ
    have h := toReal_eLpNorm_μB_le_cut hθ1 (hcut τ hτ G Φ DΦ hRG ψ) (by positivity)
    exact h.trans (by gcongr)
  have hT := hjww hP₁ hP₂ U τ hτ (rotHabFrame U) εj hεj hszj Φ₁ DΦ₁ Φ₂ DΦ₂ hR₁ hR₂ ψ₁ ψ₂
  have hsq1 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) ≤ Real.sqrt ((1 + 4 * τ) * M ^ 2) := by
    rw [abs_of_pos hτ0]; gcongr
  have hsq2 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) ≤ Real.sqrt ((1 + 4 * τ) * M ^ 2) := by
    rw [abs_of_pos hτ0]; gcongr
  have e1 : δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
        (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
      h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
        (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) ≤ δ * H ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh _ Φ₁ DΦ₁ hR₁ a₁ ψ₁ hψ₁' hm1 hp1) hδ)
      (hh _ Φ₂ DΦ₂ hR₂ a₂ ψ₂ hψ₂' hm2 hp2) (h1NormB_nonneg _ _) (by positivity)
  have e2 : ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) ≤
      C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2) := by
    have h3 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖ ≤
        2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2 := by
      have := mul_le_mul hsq1 hψ₂' (norm_nonneg _) (Real.sqrt_nonneg _)
      have := mul_le_mul hψ₁' hsq2 (Real.sqrt_nonneg _) hΨ0
      have := mul_le_mul hψ₁' hψ₂' (norm_nonneg _) hΨ0
      rw [show 2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2 =
        Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ * Real.sqrt ((1 + 4 * τ) * M ^ 2) + Ψ * Ψ by ring]
      linarith
    exact mul_le_mul hBn' h3 (by positivity) (by positivity)
  have e3 : (eLpNorm (⇑a₁) 6 μB).toReal * (eLpNorm (Φ₂ ψ₂) 2 μB).toReal +
      (eLpNorm (⇑a₂) 6 μB).toReal * (eLpNorm (Φ₁ ψ₁) 2 μB).toReal ≤
      2 * M * (C / Real.sqrt τ * Ψ) := by
    have := mul_le_mul h61 (hΦ _ Φ₂ DΦ₂ hR₂ ψ₂ hψ₂') ENNReal.toReal_nonneg hM
    have := mul_le_mul h62 (hΦ _ Φ₁ DΦ₁ hR₁ ψ₁ hψ₁') ENNReal.toReal_nonneg hM
    linarith
  have e4 : ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ ≤ C * εj * Ψ ^ 2 := by
    refine hT.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
  have hK' : ∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x‖ ≤ K :=
    fun x => by rw [norm_mul, norm_jKer, mul_one]; exact hK x
  have eJ := norm_J_cgoF_le hP₁ hP₂ hR₁ hR₂ a₁ a₂ ψ₁ ψ₂ hK' hamp
  have hg3n : 0 ≤ (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal := ENNReal.toReal_nonneg
  have eJ' : ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ ≤
      K * (∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB) +
        (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal * (2 * M * (C / Real.sqrt τ * Ψ)) +
        C * εj * Ψ ^ 2 := by
    have := mul_le_mul_of_nonneg_left e3 hg3n
    linarith
  have h2τ : 0 ≤ 2 * τ := by linarith
  have := mul_le_mul_of_nonneg_left eJ' h2τ
  linarith

end MathlibExt.Analysis.Scattering.UnboundedMagneticQChainR3D
