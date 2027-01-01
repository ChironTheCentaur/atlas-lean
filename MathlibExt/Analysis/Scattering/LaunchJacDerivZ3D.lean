/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacDeriv3D
public import MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D

/-!
# The `Z`-half of the density: the true Jacobian (K2B-4c, step 3, part l)

The density is `det U′(Z, Δ)` with `U′ = ∂_Δ U` (`LaunchDensDeriv3D`). Its `Δ`-derivative is done
(`LaunchJacDeriv3D.box_hess_le`). Here the launch point moves, `z(Z) = boxMapA a t c Z`, at fixed
`Δ`, and the `Z`-derivative of the TRUE Jacobian is computed and bounded:
* `boxUZΔ`: `(h, k) ↦ diag(s)⁻¹ D²ψ(z, z + D)((H, H), (0, K))`, `H = diag(s) h`, `K = diag(s) k`;
  `hasFDerivAt_boxU'_Z`: it is the `Z`-derivative of `Z ↦ U′(z(Z), Δ)`.
* `norm_boxUZΔ_apply_le`: `‖boxUZΔ h k‖ ≤ (M₃/a) t ‖Δ‖ ‖h‖ ‖k‖`. Along the diagonal
  `D²ψ(z, z)((H, H), (0, K)) = 0` (`LaunchCoordDerivZ3D.diag_facts`, from `ψ(x, x) = 0` and
  `∂_yψ(x, x) = id` near `z`), so only the mean-value remainder `M₃ ‖D‖` is left
  (`LaunchJacDeriv3D.norm_d2_sub_le`). It is `O(t ‖Δ‖)`, with `M₃` only.

Not yet done (HANDOFF_K2B4C_STEP3H): the FROZEN Jacobian's `Z`-derivative (through the own bend
coefficients' `z`-derivatives, a `D³ψ` term of the same size), and the joint `(Z, Δ)` `Cmp` pairs
of the entries, then `rel_det3` on `E3 × E3`.
-/

@[expose] public section

noncomputable section

open Set Filter

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (boxU')
open MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D (dg dg_apply dS abs_boxScaleA_le
  abs_boxScaleA_inv_le)
open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D (Φ boxU'_eq norm_d2_sub_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D

/-- The mixed derivative `∂_Z ∂_Δ U`: `h ↦ Φ(D²ψ(z, z + D)(H, H))`. -/
def boxUZΔ (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  (Φ a t).comp ((fderiv ℝ (fderiv ℝ ψ) (z, z + diagLin (boxScaleA a t) Δ)).comp (dg.comp (dS a t)))

theorem boxUZΔ_apply (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ h k : E3) :
    boxUZΔ ψ z a t Δ h k = diagLin (fun i => (boxScaleA a t i)⁻¹)
      (fderiv ℝ (fderiv ℝ ψ) (z, z + diagLin (boxScaleA a t) Δ)
        (diagLin (boxScaleA a t) h, diagLin (boxScaleA a t) h)
        ((0 : E3), diagLin (boxScaleA a t) k)) := rfl

/-- **The `Z`-derivative of the true Jacobian.** -/
theorem hasFDerivAt_boxU'_Z {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t : ℝ}
    (hψ : DifferentiableAt ℝ (fderiv ℝ ψ)
      (boxMapA a t c Z, boxMapA a t c Z + diagLin (boxScaleA a t) Δ)) :
    HasFDerivAt (fun Z => boxU' ψ (boxMapA a t c Z) a t Δ)
      (boxUZΔ ψ (boxMapA a t c Z) a t Δ) Z := by
  have hin : HasFDerivAt (fun Z : E3 => ((boxMapA a t c Z, boxMapA a t c Z +
      diagLin (boxScaleA a t) Δ) : E3 × E3)) (dg.comp (dS a t)) Z := by
    have := ((dg.comp (dS a t)).hasFDerivAt (x := Z)).const_add
      ((c, c + diagLin (boxScaleA a t) Δ) : E3 × E3)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    ext <;> simp [boxMapA, dg_apply, dS]; abel
  exact (Φ a t).hasFDerivAt.comp Z (hψ.hasFDerivAt.comp Z hin)

/-- **The true Jacobian's `Z`-derivative is `O(t ‖Δ‖)`**, with `M₃` only. -/
theorem norm_boxUZΔ_apply_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (z, z) (k, k) ((0 : E3), v) = 0)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (h k : E3) :
    ‖boxUZΔ ψ z a t Δ h k‖ ≤ M₃ / a * t * ‖Δ‖ * ‖h‖ * ‖k‖ := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  set H := diagLin (boxScaleA a t) h with hHdef
  set K := diagLin (boxScaleA a t) k with hKdef
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hs := abs_boxScaleA_le ha ht hat
  have hD : ‖D‖ ≤ t * ‖Δ‖ := BoxCurveTaylor3D.norm_diagLin_le hs Δ
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le hs h
  have hK : ‖K‖ ≤ t * ‖k‖ := BoxCurveTaylor3D.norm_diagLin_le hs k
  have hinv : ∀ i, |(boxScaleA a t i)⁻¹| ≤ (a * t ^ 2)⁻¹ := abs_boxScaleA_inv_le ha ht hat
  set R₂ := fderiv ℝ (fderiv ℝ ψ) (z, z + D) - fderiv ℝ (fderiv ℝ ψ) (z, z) with hR₂
  have hR₂n : ‖R₂‖ ≤ M₃ * ‖D‖ := norm_d2_sub_le hψ hM₃
  have hval : fderiv ℝ (fderiv ℝ ψ) (z, z + D) (H, H) ((0 : E3), K) = R₂ (H, H) ((0 : E3), K) := by
    simp [R₂, hG1]
  have hRv : ‖R₂ (H, H) ((0 : E3), K)‖ ≤ M₃ * ‖D‖ * ‖H‖ * ‖K‖ := by
    have hn1 : ‖((H, H) : E3 × E3)‖ = ‖H‖ := by simp [Prod.norm_def]
    have hn2 : ‖((0 : E3), K)‖ = ‖K‖ := by simp [Prod.norm_def]
    calc _ ≤ ‖R₂ (H, H)‖ * ‖((0 : E3), K)‖ := (R₂ (H, H)).le_opNorm _
      _ ≤ ‖R₂‖ * ‖((H, H) : E3 × E3)‖ * ‖((0 : E3), K)‖ := by
          gcongr; exact R₂.le_opNorm _
      _ ≤ M₃ * ‖D‖ * ‖H‖ * ‖K‖ := by rw [hn1, hn2]; gcongr
  rw [boxUZΔ_apply, ← hDdef, ← hHdef, ← hKdef, hval]
  have hat2 : 0 < a * t ^ 2 := by positivity
  calc _ ≤ (a * t ^ 2)⁻¹ * ‖R₂ (H, H) ((0 : E3), K)‖ := BoxCurveTaylor3D.norm_diagLin_le hinv _
    _ ≤ (a * t ^ 2)⁻¹ * (M₃ * (t * ‖Δ‖) * (t * ‖h‖) * (t * ‖k‖)) := by
        gcongr
        exact hRv.trans (by gcongr)
    _ = M₃ / a * t * ‖Δ‖ * ‖h‖ * ‖k‖ := by field_simp

end MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D
