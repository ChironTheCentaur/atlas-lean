/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D`
-/

open MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open Real

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.AnisoAdm.integrable_anisoIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.integrable_anisoIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.AnisoAdm.integrand_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.integrand_ge

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.AnisoAdm.form_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.form_ge

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.formS_frame_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms formS_frame_lower

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.tanPart_le_conjM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanPart_le_conjM

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.frob_le_conjM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frob_le_conjM

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.anisoConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anisoConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.AnisoAdm.lower_of_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.lower_of_low

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.AnisoAdm.lower_of_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.lower_of_high

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.AnisoAdm.aniso_tensor_symbol_augmented_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.aniso_tensor_symbol_augmented_lower

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.aniso_cutoff_tensor_symbol_augmented_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_cutoff_tensor_symbol_augmented_lower

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.not_lower_of_zero_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_lower_of_zero_frame

/--
info: 'MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D.not_lower_of_singular_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_lower_of_singular_frame

/-! Smoke tests: a genuinely anisotropic, non-orthogonal frame and a non-constant `κ`. -/

/-- The shear frame `A = [[1, 1], [0, 2]]` (det 2, not orthogonal) is admissible. -/
example : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
  simp [Matrix.det_fin_two]

/-- Headline at `λ = 1`, `κ(θ) = 2 + cos θ ∈ [1, 3]`, shear frame, `C_c^∞` cut-off. -/
example (ξ : E3) {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm) :
    anisoConst 1 1 3 !![1, 1; 0, 2] / √(1 + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
      anisoTensorForm 1 (fun θ => 2 + Real.cos θ) (gaussCutoff (by norm_num : (0 : ℝ) < 3))
        !![1, 1; 0, 2] ξ H + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) :=
  aniso_cutoff_tensor_symbol_augmented_lower one_pos (by fun_prop)
    one_pos (fun θ => by linarith [Real.neg_one_le_cos θ])
    (fun θ => by linarith [Real.cos_le_one θ]) (by simp [Matrix.det_fin_two]) hH ξ

/-- The constant is positive in that instance (the bound is not vacuous). -/
example : 0 < anisoConst 1 1 3 !![1, 1; 0, 2] := anisoConst_pos one_pos one_pos (by norm_num) _

/-! Control: the frame must be invertible. -/

example : ¬ ∃ c > 0, ∀ (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ), H.IsSymm →
    c / √(1 + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
      anisoTensorForm 1 (fun _ => 1) (fun s => Real.exp (-s ^ 2)) 0 ξ H +
        mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) :=
  not_lower_of_zero_frame 1 one_pos _ _

/-- Control: a NONZERO singular frame `[[1, 1], [1, 1]]` fails too. -/
example : ¬ ∃ c > 0, ∀ (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ), H.IsSymm →
    c / √(1 + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
      anisoTensorForm 1 (fun _ => 1) (fun s => Real.exp (-s ^ 2)) !![1, 1; 1, 1] ξ H +
        mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) :=
  not_lower_of_singular_frame 1 one_pos _ _ (by simp [Matrix.det_fin_two])
