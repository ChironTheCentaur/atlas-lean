/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D
public import MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D

/-!
# Thin tests and the face data of the swapped current (SS4e, part 2)

Rung SS4e of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/S4E_PLAN.md`).
The DtN pairing sees only boundary values (`weakAnisoDtNPairing_congr_bdry`), so the one-sided
normal profiles `chiN`, `patchCutoff` of the edge and patch tests can be replaced by the two-sided
thin profile `thinP L w = band (L/2) (L/2) w`, which puts the outputs inside `edgeN` (S4b) and
`nearN` (SS3). `face_patch_weak` turns SS3 (original conductivities, input a patch test on the
Dirichlet face) into the weak face smallness of the swapped current difference that S4d needs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchEdgeTests3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
open MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D hiding contDiff_one_of_top
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.SlabFacePairing3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D
open MathlibExt.Analysis.Scattering.AffineLayerFullData3D
open MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D hiding R3
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

variable {L z ρ : ℝ}

open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

local notation "pdN" => MathlibExt.Analysis.PDE.SchrodingerCarleman3D.pd
open MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
open MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D
open MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D
open MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D (swap01_apply swap01_swap01)
open MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D (nearN)

/-! ## Separated tests and their boundary values -/

theorem sepOut_apply (χ η₁ η₂ : ℝ → ℝ) (x : R3) :
    (sepTest χ η₁ η₂ ∘ (faceIso 0 true).symm) x = χ (x 0) * η₁ (x 1) * η₂ (x 2) := by
  simp [sepTest, faceIso_symm_apply]

theorem sepIn_apply (χ η₁ η₂ : ℝ → ℝ) (x : R3) :
    (sepTest χ η₁ η₂ ∘ (faceIso 1 true).symm) x = χ (x 1) * η₁ (x 0) * η₂ (x 2) := by
  simp [sepTest, faceIso_symm_apply, Equiv.swap_apply_def]

theorem coord_eq_of_abs {L : ℝ} (hL : 0 ≤ L) {t : ℝ} (h : |t| = L / 2) :
    t = L / 2 ∨ t = -(L / 2) := (abs_eq (by linarith)).1 h

/-- Profiles agreeing at `±L/2`, bumps vanishing at `±L/2`: the same boundary values. -/
theorem sepOut_bdry_congr {L : ℝ} (hL : 0 ≤ L) {χ χ' η₁ η₂ : ℝ → ℝ} (h1 : χ (L / 2) = χ' (L / 2))
    (h2 : χ (-(L / 2)) = χ' (-(L / 2))) (hη₁ : η₁ (L / 2) = 0 ∧ η₁ (-(L / 2)) = 0)
    (hη₂ : η₂ (L / 2) = 0 ∧ η₂ (-(L / 2)) = 0) :
    ∀ x, IsBoxBdryPoint L x → (sepTest χ η₁ η₂ ∘ (faceIso 0 true).symm) x =
      (sepTest χ' η₁ η₂ ∘ (faceIso 0 true).symm) x := by
  rintro x ⟨-, k, hk⟩
  rw [sepOut_apply, sepOut_apply]
  fin_cases k
  · rcases coord_eq_of_abs hL hk with h | h <;> simp only [Fin.zero_eta] at h <;>
      simp only [h, h1, h2]
  · rcases coord_eq_of_abs hL hk with h | h <;> simp only [Fin.mk_one] at h <;>
      simp [h, hη₁.1, hη₁.2]
  · rcases coord_eq_of_abs hL hk with h | h <;> simp only [Fin.reduceFinMk] at h <;>
      simp [h, hη₂.1, hη₂.2]

theorem sepIn_bdry_congr {L : ℝ} (hL : 0 ≤ L) {χ χ' η₁ η₂ : ℝ → ℝ} (h1 : χ (L / 2) = χ' (L / 2))
    (h2 : χ (-(L / 2)) = χ' (-(L / 2))) (hη₁ : η₁ (L / 2) = 0 ∧ η₁ (-(L / 2)) = 0)
    (hη₂ : η₂ (L / 2) = 0 ∧ η₂ (-(L / 2)) = 0) :
    ∀ x, IsBoxBdryPoint L x → (sepTest χ η₁ η₂ ∘ (faceIso 1 true).symm) x =
      (sepTest χ' η₁ η₂ ∘ (faceIso 1 true).symm) x := by
  rintro x ⟨-, k, hk⟩
  rw [sepIn_apply, sepIn_apply]
  fin_cases k
  · rcases coord_eq_of_abs hL hk with h | h <;> simp only [Fin.zero_eta] at h <;>
      simp [h, hη₁.1, hη₁.2]
  · rcases coord_eq_of_abs hL hk with h | h <;> simp only [Fin.mk_one] at h <;>
      simp only [h, h1, h2]
  · rcases coord_eq_of_abs hL hk with h | h <;> simp only [Fin.reduceFinMk] at h <;>
      simp [h, hη₂.1, hη₂.2]

/-- The thin two-sided normal profile. -/
def thinP (L w : ℝ) : ℝ → ℝ := band (L / 2) (L / 2) w

theorem thinP_half {L w : ℝ} (hw : 0 < w) : thinP L w (L / 2) = 1 :=
  band_eq_one hw le_rfl le_rfl

theorem thinP_neg {L w : ℝ} (hw : 0 < w) (hwL : w ≤ L) : thinP L w (-(L / 2)) = 0 :=
  band_eq_zero hw (Or.inl (by linarith))

theorem contDiff_thinP (L w : ℝ) : ContDiff ℝ ∞ (thinP L w) := contDiff_band _ _ _

theorem thinP_eq_zero {L w t : ℝ} (hw : 0 < w) (ht : t ≤ L / 2 - w) : thinP L w t = 0 :=
  band_eq_zero hw (Or.inl ht)

theorem tsupport_thinP {L w : ℝ} (hw : 0 < w) :
    tsupport (thinP L w) ⊆ Icc (L / 2 - w) (L / 2 + w) := tsupport_band_subset hw

theorem tsupport_bumpTest_subset {r y : ℝ} (hr : 0 < r) :
    tsupport (bumpTest r y) ⊆ Icc (y - r) (y + r) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hn
  rw [mem_Icc, not_and_or, not_le, not_le] at hn
  refine ht (SlabFacePairing3D.bumpTest_eq_zero hr ?_)
  rcases hn with h | h
  · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem bumpTest_edges {L r y : ℝ} (hr : 0 < r) (h : |y| + r ≤ L / 2) :
    bumpTest r y (L / 2) = 0 ∧ bumpTest r y (-(L / 2)) = 0 := by
  have h1 := le_abs_self y
  have h2 := neg_abs_le y
  constructor <;> refine SlabFacePairing3D.bumpTest_eq_zero hr ?_
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- The support of a separated output. -/
theorem tsupport_sepOut_subset {χ η₁ η₂ : ℝ → ℝ} {A B C : Set ℝ} (hχ : tsupport χ ⊆ A)
    (h₁ : tsupport η₁ ⊆ B) (h₂ : tsupport η₂ ⊆ C) :
    tsupport (sepTest χ η₁ η₂ ∘ (faceIso 0 true).symm) ⊆ {x : R3 | x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ C} := by
  have e : (sepTest χ η₁ η₂ ∘ (faceIso 0 true).symm) =
      fun x : R3 => (χ (x 0) * η₁ (x 1)) * η₂ (x 2) := funext fun x => sepOut_apply χ η₁ η₂ x
  rw [e]
  intro x hx
  have hA := tsupport_mul_subset_left hx
  have hC := tsupport_mul_subset_right hx
  have hA0 := tsupport_mul_subset_left hA
  have hB0 := tsupport_mul_subset_right hA
  exact ⟨hχ (tsupport_comp_subset_preimage _ (continuous_coord 0) hA0),
    h₁ (tsupport_comp_subset_preimage _ (continuous_coord 1) hB0),
    h₂ (tsupport_comp_subset_preimage _ (continuous_coord 2) hC)⟩

/-- The face integral of a separated output with bump factors is its profile value at `L/2`. -/
theorem integral_face_sepOut_bump {L r₁ r₂ y₁ y₂ : ℝ} {χ : ℝ → ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : |y₁| + r₁ ≤ L / 2) (h₂ : |y₂| + r₂ ≤ L / 2) :
    ∫ y in boxCube 2 L, |(sepTest χ (bumpTest r₁ y₁) (bumpTest r₂ y₂) ∘ (faceIso 0 true).symm)
      (boxPoint b3 0 (L / 2) y)| = |χ (L / 2)| := by
  rw [MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.setIntegral_boxCube_two]
  have hpt : ∀ p : ℝ × ℝ, |(sepTest χ (bumpTest r₁ y₁) (bumpTest r₂ y₂) ∘ (faceIso 0 true).symm)
      (boxPoint b3 0 (L / 2) (MeasurableEquiv.finTwoArrow.symm p))| =
        |χ (L / 2)| * (bumpTest r₁ y₁ p.1 * bumpTest r₂ y₂ p.2) := by
    intro p
    rw [SeparatePatchFaceContinuation3D.bp_finTwoArrow_symm, sepOut_apply]
    simp only [SlabFaceAssembly3D.faceAt]
    rw [abs_mul, abs_mul, abs_of_nonneg (bumpTest_nonneg hr₁ _ _),
      abs_of_nonneg (bumpTest_nonneg hr₂ _ _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  simp only [hpt]
  rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod_mul (fun t => bumpTest r₁ y₁ t)
    (fun t => bumpTest r₂ y₂ t)]
  have a1 := le_abs_self y₁; have a2 := neg_abs_le y₁
  have b1 := le_abs_self y₂; have b2 := neg_abs_le y₂
  rw [SeparatePatchFaceContinuation3D.setIntegral_Ioc_bumpTest hr₁ (by linarith) (by linarith),
    SeparatePatchFaceContinuation3D.setIntegral_Ioc_bumpTest hr₂ (by linarith) (by linarith)]
  ring

/-- The `H¹` norm is invariant under the swap of the first two coordinates. -/
theorem boxNorm_comp_swap01 {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g) :
    boxNorm L (embH1 L hL (g ∘ swap01) (contDiff_comp_faceIso 1 true hg)) =
      boxNorm L (embH1 L hL g hg) := by
  rw [AnyFaceTinyPatchLogStability3D.boxNorm_eq_norm,
    AnyFaceTinyPatchLogStability3D.boxNorm_eq_norm]
  have := norm_pullbackH1Face hL 1 true (embH1 L hL g hg)
  rw [pullbackH1Face_embH1] at this
  exact this

end MathlibExt.Analysis.Scattering.SeparatePatchEdgeTests3D
