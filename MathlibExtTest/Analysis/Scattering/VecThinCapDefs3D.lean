/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapDefs3D
import MathlibExt.Analysis.Scattering.FlatCapCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecThinCapDefs3D`

Axiom guards, and the instances at the parameters the later pieces use: the flat amplitude is
`δᵢⱼ` on both sheets for the straight chord maps; the scalar flat estimate holds on the shell
`r - 2η` that `V6Statement` uses (the shell `r - η` of #1600 is where it stops holding); the exit
version of #1579's hypothesis is #1579's at `R' = R`.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D

/-- The straight chord maps give the amplitude `δᵢⱼ` on both sheets, for any exit time. -/
example (r₀ R : ℝ) (exitT : E3 → E3 → ℝ) (x₁ : E3) (ρ : ℝ) (b : Bool) (i j : Fin 3) :
    AmpBounds x₁ ρ 0 (if i = j then 1 else 0)
      (vecAmp euclid3D (euclidChordFlow r₀ R).DΦ₂ (flatChordMaps exitT) b i j) :=
  ampBounds_vecAmp_euclid r₀ R _ (flatChordMaps_hyp exitT) x₁ ρ b i j

/-- Off the diagonal the flat amplitude is computed, not set by the convention. -/
example (r₀ R : ℝ) (exitT : E3 → E3 → ℝ) (z y : E3) :
    vecAmp euclid3D (euclidChordFlow r₀ R).DΦ₂ (flatChordMaps exitT) false 0 1 (z, y) = 0 :=
  vecAmp_euclid r₀ R _ (flatChordMaps_hyp exitT) false 0 1 (z, y)

/-- The scalar flat estimate on the shell `r - 2η` of `V6Statement`: its side condition
`r₀ < r - η` holds with room `η`. -/
example {R r d η : ℝ} {x₀ : E3} (hR : 0 < R) (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hη : 0 < η) (hr₀ : 0 ≤ r - 2 * η) :
    LensCapCoercivity euclidG euclidDg (r - 2 * η) R x₀ d r η :=
  lensCapCoercivity_euclid hR hrR hx hd hr₀ (by linarith)

/-- The cap lies above the shell's inner sphere `r - 2η` by at least `η`. -/
example {p z : E3} {d r η : ℝ} (hp : ‖p‖ = r) (hd : 0 ≤ d) (hz : z ∈ lensCap p d r η) :
    r - 2 * η + η < ‖z‖ := by
  linarith [lensCap_gap hp hd hz]

example (g₁ : Form3D) (Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R : ℝ)
    (h : CollarGradInjectivity g₁ Dg₁ DΦ₂ r₀ R) : CollarGradInjectivityExit g₁ Dg₁ DΦ₂ r₀ R R :=
  (collarGradInjectivityExit_self g₁ Dg₁ DΦ₂ r₀ R).2 h

/-- On the backward sheet the weight is read at time `τ⁻ + t`: the amplitude is `e^{t} δᵢⱼ`. -/
example (exitT : E3 → E3 → ℝ) (z y : E3) (h : z ≠ y) :
    vecAmp euclid3D expWeight (flatChordMaps exitT) false 2 2 (z, y) = Real.exp ‖y - z‖ := by
  rw [vecAmp_expWeight _ (flatChordMaps_hyp exitT) false 2 2 (z, y) h]
  simp [flatChordMaps]

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.vecAmp_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecAmp_euclid

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.vecAmp_expWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecAmp_expWeight

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.projP_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms projP_smul

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.ampBounds_vecAmp_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampBounds_vecAmp_euclid

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.lensCap_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lensCap_gap

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.v1_hyps_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms v1_hyps_euclid

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.v7_hyps_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms v7_hyps_euclid

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.collarGradInjectivityExit_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collarGradInjectivityExit_self

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.normAmp_euclid_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normAmp_euclid_snd

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapDefs3D.projP_euclid_projP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms projP_euclid_projP
