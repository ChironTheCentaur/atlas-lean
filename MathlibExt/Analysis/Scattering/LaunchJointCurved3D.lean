/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacJoint3D
public import MathlibExt.Analysis.Scattering.LaunchBoxCurved3D

/-!
# The joint `(Z, Δ)` factors on the curved model box (K2B-4c, step 3, part n: non-vacuity)

Every hypothesis of the joint Jacobian comparison (`LaunchJacJoint3D.rel_jointJac_det`) and of
its inverse (`cmp_jointJac_det_inv`, the `launchDens` factor) is met at one point of the curved
model box `curvPsi 1` (`LaunchBoxCurved3D`), with numbers.

* `curv_diag`: `D²ψ(z, z)((k, k), (0, v)) = 0` and `Dψ(z, z)(k, k) = 0` for `curvPsi k`
  (it depends only on `y − x`), the diagonal identities the `Z`-halves need.
* `joint_det_instance`: `ψ = curvPsi 1`, box centre `c = 0`, `p = (Z, Δ) = (0, e₁)`, `a = 1/2`,
  `t = 2⁻²²`, `M₂ = 16`, `M₃ = 0`. Then `K = 4`, `ε = 64 t = 2⁻¹⁶`, `G = 10 + 2⁻¹⁶`, and the
  inverse's smallness `3ε · 6G³ ≤ 1/2` holds (`≈ 0.275`); the inverse determinants are a `Cmp`
  pair against `1` on `E3 × E3` with value error `≤ 2` and frozen value `1`.

The smallness is crude (the `6G³` envelope of `rel_det3` against a determinant that is exactly `1`)
but it is met with a fixed `t`, independent of `F`.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA e0)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat modelMat det_modelMat)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (BoxHyp)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (flatL Δ₁)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi T T_apply P_apply
  fderiv_curvPsi fderiv_fderiv_curvPsi T_diag_zero curved_boxHyp ownA₁_curv ownA₂_curv ownB_curv)
open MathlibExt.Analysis.Scattering.LaunchJacJoint3D (rel_jointJac_det cmp_jointJac_det_inv)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchJointCurved3D

theorem T_diag_left (k : ℝ) (x : E3) (q : E3 × E3) : T k (x, x) q = 0 := by
  rw [T_diag_zero]; rfl

/-- **The diagonal identities for the curved model.** -/
theorem curv_diag (k : ℝ) (z : E3) :
    (∀ u : E3, fderiv ℝ (curvPsi k) (z, z) (u, u) = 0) ∧
    (∀ u v : E3, fderiv ℝ (fderiv ℝ (curvPsi k)) (z, z) (u, u) ((0 : E3), v) = 0) := by
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · rw [fderiv_curvPsi]; simp [T_diag_zero, flatL]
  · rw [fderiv_fderiv_curvPsi]
    simp only [FunLike.coe_neg, Pi.neg_apply, T_diag_left, neg_zero]

/-- **Non-vacuity of the joint density comparison, with numbers.** -/
theorem joint_det_instance :
    ∃ (f' g' : E3 × E3 →L[ℝ] ℝ) (η η' B L : ℝ),
      Cmp (fun p : E3 × E3 =>
          ((boxJacMat (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 p.1) (1 / 2) (1 / 4194304)
            p.2).det)⁻¹)
        (fun p : E3 × E3 =>
          ((modelMat (ownA₁ (1 / 2) (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 p.1))
          (ownA₂ (1 / 2) (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 p.1))
          (ownB (1 / 2) (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 p.1)) p.2).det)⁻¹)
        f' g' ((0 : E3), Δ₁) η η' B L ∧ η ≤ 2 ∧ B ≤ 1 := by
  have hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]
  set z := boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3)
  have hB := curved_boxHyp 1 z Δ₁ (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num)
    (by norm_num)
  rw [abs_one, mul_one] at hB
  obtain ⟨D₁, D₀, r⟩ := rel_jointJac_det (ψ := curvPsi 1) (c := 0) (Z := 0) (Δ := Δ₁)
    hB.ha hB.ht hB.hat hB.hψ1 (curv_diag 1 z).2 hB.hM₂ hB.hψ hB.hM₃
  simp only [ownA₁_curv, ownA₂_curv, ownB_curv, hΔ] at r
  have hsmall : (1 / 4194304 * (4 * 16 * 1 + 0 / (1 / 2) * 1 ^ 2) +
      1 / 4194304 * (4 * 16 * 1 + 0 / (1 / 2) * 1 ^ 2) +
      1 / 4194304 * (4 * 16 * 1 + 0 / (1 / 2) * 1 ^ 2)) *
      (6 * ((1 + 2 * (|1 / (1 / 2)| + 2 * |(0 : ℝ)| + |1 / (1 / 2)|) * 1 +
        1 / 4194304 * (4 * 16 * 1 + 0 / (1 / 2) * 1 ^ 2) + 1) *
        (1 + 2 * (|1 / (1 / 2)| + 2 * |(0 : ℝ)| + |1 / (1 / 2)|) * 1 +
        1 / 4194304 * (4 * 16 * 1 + 0 / (1 / 2) * 1 ^ 2) + 1) *
        (1 + 2 * (|1 / (1 / 2)| + 2 * |(0 : ℝ)| + |1 / (1 / 2)|) * 1 +
        1 / 4194304 * (4 * 16 * 1 + 0 / (1 / 2) * 1 ^ 2) + 1))) ≤ 1 / 2 := by
    norm_num [abs_of_pos]
  have hinv := cmp_jointJac_det_inv r (det_modelMat _ _ _ _) hsmall
  simp only [ownA₁_curv, ownA₂_curv, ownB_curv]
  exact ⟨_, _, _, _, _, _, hinv, by linarith, by norm_num⟩

end MathlibExt.Analysis.Scattering.LaunchJointCurved3D
