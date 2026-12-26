/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighDiv3D

open MeasureTheory LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

/-! Statement freeze for assembly rung A2-3c-1 (dyadic piece in divergence form). -/

example (η : R3) : lpPhiS η = (lpPhi η : ℂ) := lpPhiS_apply η

example (c : ℝ) (A : R3 → ℂ) (j : Fin 3) :
    hPiece c A j = mcut (lpSym j) c (fun y => (c : ℂ)⁻¹ * A y) := rfl

example {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A) (x : R3) :
    ∑ j, mcutD (lpSym j) c (fun y => (c : ℂ)⁻¹ * A y) j x = mcut lpPhiS c A x :=
  sum_mcutD_hPiece hc hA x

example {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A) (ψ : 𝓢(R3, ℂ))
    {b : R3 → ℂ} (hbd : Differentiable ℝ b) {B B' : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (hB' : ∀ x, ‖fderiv ℝ b x‖ ≤ B') (v : 𝓢(R3, ℂ)) :
    tri (fun x => ψ x * mcut lpPhiS c A x) b v =
      qPair (fun x => -∑ j, pd j ψ x * hPiece c A j x) (fun j x => ψ x * hPiece c A j x) b v :=
  tri_piece_eq_qPair hc hA ψ hbd hB hB' v
