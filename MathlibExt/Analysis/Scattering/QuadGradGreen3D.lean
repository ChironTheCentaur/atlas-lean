/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradForward3DLink

/-!
# Green identity on the cube (Lemma G)

Rung R2 of `quadgrad-stab-3d` (`PAPER_STEP.md` §3, Lemma G). Green's second identity on
`Q = (0,π)³` for functions `C²` up to the boundary, from Mathlib's divergence theorem on boxes:
`∫_Q (Δu·w − u·Δw) = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) (∂ᵢu·w − u·∂ᵢw)`.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-! ### Regularity up to the boundary -/

lemma cubeQc_eq_Icc : cubeQc = Icc (0 : R3) (fun _ => π) := by
  rw [cubeQc, ← Set.pi_univ_Icc]; rfl

lemma uniqueDiffOn_cubeQc : UniqueDiffOn ℝ cubeQc := by
  refine uniqueDiffOn_convex (convex_pi fun _ _ => convex_Icc 0 π) ⟨fun _ => π / 2, ?_⟩
  refine interior_mono cubeQ_subset_cubeQc (isOpen_cubeQ.interior_eq.symm ▸ ?_)
  intro i _
  exact ⟨by positivity, by linarith [Real.pi_pos]⟩

lemma contDiffOn_pdW {n : ℕ} {u : R3 → ℝ} (hu : ContDiffOn ℝ (n + 1) u cubeQc) (i : Fin 3) :
    ContDiffOn ℝ n (pdW i u) cubeQc :=
  (hu.fderivWithin uniqueDiffOn_cubeQc le_rfl).clm_apply contDiffOn_const

lemma continuousOn_pdW {u : R3 → ℝ} (hu : ContDiffOn ℝ 2 u cubeQc) (i : Fin 3) :
    ContinuousOn (pdW i u) cubeQc :=
  (contDiffOn_pdW (n := 1) hu i).continuousOn

lemma continuousOn_lapW {u : R3 → ℝ} (hu : ContDiffOn ℝ 2 u cubeQc) :
    ContinuousOn (lapW u) cubeQc := by
  unfold lapW
  exact continuousOn_finsetSum _ fun i _ =>
    (contDiffOn_pdW (n := 0) (contDiffOn_pdW (n := 1) hu i) i).continuousOn

lemma differentiableAt_pd {u : R3 → ℝ} {x : R3} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    DifferentiableAt ℝ (pd i u) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

lemma pdW_eventuallyEq (i : Fin 3) (u : R3 → ℝ) {x : R3} (hx : x ∈ cubeQ) :
    pdW i u =ᶠ[𝓝 x] pd i u :=
  Filter.eventually_of_mem (isOpen_cubeQ.mem_nhds hx) fun _ hy => pdW_eq_pd i u hy

/-! ### Green's second identity -/

/-- The flux `∂ᵢu·w − u·∂ᵢw` (one-sided derivatives on the faces). -/
def gFlux (u w : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ := pdW i u x * w x - u x * pdW i w x

/-- The same flux with free derivatives (equal to `gFlux` inside `Q`). -/
def gFluxI (u w : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ := pd i u x * w x - u x * pd i w x

lemma fderiv_gFluxI_apply {u w : R3 → ℝ} {x : R3} (hu : ContDiffAt ℝ 2 u x)
    (hw : ContDiffAt ℝ 2 w x) (i : Fin 3) :
    fderiv ℝ (gFluxI u w i) x (Pi.single i 1) =
      pd i (pd i u) x * w x - u x * pd i (pd i w) x := by
  have hu1 := hu.differentiableAt (by norm_num)
  have hw1 := hw.differentiableAt (by norm_num)
  have hpu := differentiableAt_pd hu i
  have hpw := differentiableAt_pd hw i
  have e : gFluxI u w i = fun y => pd i u y * w y - u y * pd i w y := rfl
  have H : HasFDerivAt (fun y => pd i u y * w y - u y * pd i w y)
      ((pd i u x • fderiv ℝ w x + w x • fderiv ℝ (pd i u) x) -
        (u x • fderiv ℝ (pd i w) x + pd i w x • fderiv ℝ u x)) x :=
    (hpu.hasFDerivAt.mul hw1.hasFDerivAt).sub (hu1.hasFDerivAt.mul hpw.hasFDerivAt)
  rw [e, H.fderiv]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change pd i u x * pd i w x + w x * pd i (pd i u) x -
      (u x * pd i (pd i w) x + pd i w x * pd i u x) = _
  ring

/-- **Green's second identity on the cube.** For `u, w ∈ C²(Q̄)`:
`∫_Q (Δu·w − u·Δw) = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) (∂ᵢu·w − u·∂ᵢw)`. -/
theorem green_cube {u w : R3 → ℝ} (hu : ContDiffOn ℝ 2 u cubeQc) (hw : ContDiffOn ℝ 2 w cubeQc) :
    ∫ x in cubeQ, (lapW u x * w x - u x * lapW w x) =
      ∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gFlux u w i (Fin.insertNth i π y)) -
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gFlux u w i (Fin.insertNth i 0 y)) := by
  set h : R3 → ℝ := fun x => lapW u x * w x - u x * lapW w x
  set f' : Fin 3 → R3 → R3 →L[ℝ] ℝ := fun i x => fderiv ℝ (gFluxI u w i) x
  have hcQ : ∀ x ∈ cubeQ, ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 w x := fun x hx =>
    ⟨hu.contDiffAt (cubeQc_mem_nhds hx), hw.contDiffAt (cubeQc_mem_nhds hx)⟩
  have hdiv : ∀ x ∈ cubeQ, ∑ i, f' i x (Pi.single i 1) = h x := by
    intro x hx
    obtain ⟨hux, hwx⟩ := hcQ x hx
    simp only [f', fderiv_gFluxI_apply hux hwx, h, lapW_eq_lap _ hx, lap]
    rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  have hpi : (Set.pi univ fun i => Ioo ((0 : R3) i) ((fun _ => π : R3) i)) = cubeQ := rfl
  have hcont : ContinuousOn h cubeQc :=
    ((continuousOn_lapW hu).mul hw.continuousOn).sub (hu.continuousOn.mul (continuousOn_lapW hw))
  have hhint : MeasureTheory.IntegrableOn h cubeQc :=
    hcont.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hae : cubeQ =ᵐ[MeasureTheory.volume] Icc (0 : R3) (fun _ => π) := by
    rw [← hpi]; exact MeasureTheory.Measure.univ_pi_Ioo_ae_eq_Icc
  have hmeas : MeasurableSet cubeQ := isOpen_cubeQ.measurableSet
  have Hi : MeasureTheory.IntegrableOn (fun x => ∑ i, f' i x (Pi.single i 1))
      (Icc (0 : R3) (fun _ => π)) := by
    rw [← MeasureTheory.integrableOn_congr_set_ae hae]
    exact ((hhint.mono_set cubeQ_subset_cubeQc).congr_fun (fun x hx => (hdiv x hx).symm) hmeas)
  have key := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' (0 : R3)
    (fun _ => π) (fun _ => Real.pi_pos.le) (gFlux u w) f' ∅ Set.countable_empty
    (fun i => by
      rw [← cubeQc_eq_Icc]
      exact ((continuousOn_pdW hu i).mul hw.continuousOn).sub
        (hu.continuousOn.mul (continuousOn_pdW hw i)))
    (fun x hx i => by
      rw [Set.sdiff_empty, hpi] at hx
      obtain ⟨hux, hwx⟩ := hcQ x hx
      have hd : DifferentiableAt ℝ (gFluxI u w i) x :=
        ((differentiableAt_pd hux i).mul (hwx.differentiableAt (by norm_num))).sub
          ((hux.differentiableAt (by norm_num)).mul (differentiableAt_pd hwx i))
      refine hd.hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [pdW_eventuallyEq i u hx, pdW_eventuallyEq i w hx] with y h1 h2
      simp only [gFlux, gFluxI, h1, h2])
    Hi
  rw [MeasureTheory.setIntegral_congr_set hae.symm,
    MeasureTheory.setIntegral_congr_fun hmeas hdiv] at key
  rw [key]
  rfl

end MathlibExt.Analysis.Scattering.QuadGradForward3D
