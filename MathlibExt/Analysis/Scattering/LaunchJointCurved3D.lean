/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacJoint3D
public import MathlibExt.Analysis.Scattering.LaunchBoxCurved3D
public import MathlibExt.Analysis.Scattering.LaunchCoordJoint3D
public import MathlibExt.Analysis.Scattering.LaunchBendJoint3D
public import MathlibExt.Analysis.Scattering.LaunchWeightConj3D
public import MathlibExt.Analysis.Scattering.LaunchTensorJoint3D

/-!
# The joint `(Z, Δ)` factors on the curved model box (K2B-4c, step 3, part n: non-vacuity)

Every hypothesis of the joint Jacobian comparison (`LaunchJacJoint3D.rel_jointJac_det`) and of
its inverse (`cmp_jointJac_det_inv`; the `launchDens` factor is the determinant itself, review of
#1793 02:54Z) is met at one point of the curved
model box `curvPsi 1` (`LaunchBoxCurved3D`), with numbers.

* `curv_diag`: `D²ψ(z, z)((k, k), (0, v)) = 0` and `Dψ(z, z)(k, k) = 0` for `curvPsi k`
  (it depends only on `y − x`), the diagonal identities the `Z`-halves need.
* `joint_det_instance`: `ψ = curvPsi 1`, box centre `c = 0`, `p = (Z, Δ) = (0, e₁)`, `a = 1/2`,
  `t = 2⁻²²`, `M₂ = 16`, `M₃ = 0`. Then `K = 4`, `ε = 64 t = 2⁻¹⁶`, `G = 10 + 2⁻¹⁶`, and the
  inverse's smallness `3ε · 6G³ ≤ 1/2` holds (`≈ 0.275`); the inverse determinants are a `Cmp`
  pair against `1` on `E3 × E3` with value error `≤ 2` and frozen value `1`.

* `joint_coord_instance`: at the same point (with `t = 2⁻²²`) every hypothesis of
  `LaunchCoordJoint3D.joint_coord_cmps` holds (`BoxHyp`, both diagonal identities, `s = 1`,
  `δ = 32 t ≤ s/2`), so the joint `λ`, `s` and direction pairs exist there.

* `joint_weightConj_instance`: at that point the joint bend (`LaunchBendJoint3D.cmp_jointBend`,
  own coefficients at `z(Z)`), the joint slope (passed as both `λ` and `μ`, second review W1) and
  the joint radius feed `LaunchWeightConj3D.rel_weightConj` on `E3 × E3` with floor `m = 2`:
  frozen bend `2`, bend error `≤ 3·4·(128 t) ≤ 1 = m/2`; the explicit value error is `≤ 1/100`.

* `joint_tensor_instance`: at that point every entry of the launch tensor
  `kernelTensorVec (λ, ω₁, ω₂)` is a joint `Rel` pair (`LaunchTensorJoint3D.rel_tensor_of_cmps`).

The smallness is crude (the `6G³` envelope of `rel_det3` against a determinant that is exactly `1`)
but it is met with a fixed `t`, independent of `F`.
-/

@[expose] public section

noncomputable section

open Set Real

open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA e0)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat modelMat det_modelMat)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (BoxHyp)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (flatL Δ₁)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi T T_apply P_apply
  fderiv_curvPsi fderiv_fderiv_curvPsi T_diag_zero curved_boxHyp ownA₁_curv ownA₂_curv ownB_curv)
open MathlibExt.Analysis.Scattering.LaunchJacJoint3D (rel_jointJac_det cmp_jointJac_det_inv)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (sqrt_Δ₁)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv joint_coord_cmps)
open MathlibExt.Analysis.Scattering.LaunchBendJoint3D (cmp_jointBend)
open MathlibExt.Analysis.Scattering.LaunchWeightConj3D (rel_weightConj)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (boxV_Δ₁)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The launch point of the instance, `z(0)` for `c = 0`, `a = 1/2`, `t = 2⁻²²`. -/
local notation "zc" => boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3)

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

/-- **Non-vacuity of the joint launch-coordinate pairs.** -/
theorem joint_coord_instance :
    let U := jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304)
    let V := jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304)
    let p : E3 × E3 := ((0 : E3), Δ₁)
    (∃ (f' g' : E3 × E3 →L[ℝ] ℝ) (η η' B L : ℝ),
      Cmp (fun y => cylL (U y)) (fun y => cylL (V y)) f' g' p η η' B L) ∧
    (∃ (f' g' : E3 × E3 →L[ℝ] ℝ) (η η' B L : ℝ),
      Cmp (fun y => cylS (U y)) (fun y => cylS (V y)) f' g' p η η' B L) ∧
    ∀ i : Fin 3, i ≠ 0 → ∃ (f' g' : E3 × E3 →L[ℝ] ℝ) (η η' B L : ℝ),
      Cmp (fun y => U y i / cylS (U y)) (fun y => V y i / cylS (V y)) f' g' p η η' B L := by
  intro U V p
  have hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]
  set z := boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3)
  have hB := curved_boxHyp 1 z Δ₁ (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num)
    (by norm_num)
  rw [abs_one, mul_one] at hB
  obtain ⟨h1, h2, h3⟩ := joint_coord_cmps (c := 0) (Z := 0) hB (curv_diag 1 z).1
    (curv_diag 1 z).2 (by rw [sqrt_Δ₁]; norm_num) (by rw [sqrt_Δ₁, hΔ]; norm_num)
  exact ⟨⟨_, _, _, _, _, _, h1⟩, ⟨_, _, _, _, _, _, h2⟩, fun i hi => ⟨_, _, _, _, _, _, h3 i hi⟩⟩

/-- **Non-vacuity of the joint `W′ ·` conjugation factor on `E3 × E3`, with the floor `m = 2`,
and its value error is SMALL** (review W1): `η ≤ 1/100` for the explicit `η` of `rel_weightConj`
(frozen slope `λ = −2`, `δ = 32 t`, bend error `≤ 48 δ`, `e^{1/2} ≤ 2`). -/
theorem joint_weightConj_instance :
    let U := jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304)
    let V := jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304)
    let A₁ := fun y : E3 × E3 => ownA₁ (1 / 2) (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 y.1)
    let A₂ := fun y : E3 × E3 => ownA₂ (1 / 2) (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 y.1)
    let B := fun y : E3 × E3 => ownB (1 / 2) (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 y.1)
    let κ₁ := fun y => bendForm (A₁ y) (A₂ y) (B y) (U y 1 / cylS (U y)) (U y 2 / cylS (U y))
    let κ₀ := fun y => bendForm (A₁ y) (A₂ y) (B y) (V y 1 / cylS (V y)) (V y 2 / cylS (V y))
    ∃ (W₁' W₀' : E3 × E3 →L[ℝ] ℝ) (G η η' L : ℝ),
      Rel (fun y => ownBendWeight 1 1 (fun _ => 1) (κ₁ y) (cylL (U y)) *
          rexp (-1 * (cylL (U y) * cylS (U y) + κ₁ y * (cylS (U y) * cylS (U y)))))
        (fun y => ownBendWeight 1 1 (fun _ => 1) (κ₀ y) (cylL (V y)) *
          rexp (-1 * (cylL (V y) * cylS (V y) + κ₀ y * (cylS (V y) * cylS (V y)))))
        W₁' W₀' ((0 : E3), Δ₁) G η η' L ∧ η ≤ 1 / 100 := by
  intro U V A₁ A₂ B κ₁ κ₀
  have hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]
  have hz0 : boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3) = 0 := by
    simp [MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.boxMapA]
  have hB := curved_boxHyp 1 zc Δ₁ (a := 1 / 2) (t := 1 / 4194304) (by norm_num)
    (by norm_num) (by norm_num)
  rw [abs_one, mul_one] at hB
  have hs1 : √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2) = 1 := sqrt_Δ₁
  obtain ⟨hl, hr, -⟩ := joint_coord_cmps (c := 0) (Z := 0) hB (curv_diag 1 zc).1
    (curv_diag 1 zc).2 (by rw [hs1]; norm_num) (by rw [hs1, hΔ]; norm_num)
  obtain ⟨κ₁', κ₀', ηκ, ηκ', Bκ, Lκ, hκ, hηκ, -, hBκ, -⟩ := cmp_jointBend (c := 0) (Z := 0) hB
    (curv_diag 1 zc).1 (curv_diag 1 zc).2 (by rw [hs1]; norm_num)
    (by rw [hs1, hΔ]; norm_num) (by rw [hs1, hΔ]; norm_num)
  have hV : V ((0 : E3), Δ₁) = LaunchBoxFeed3D.boxV (curvPsi 1) 0 (1 / 2) Δ₁ := by
    change LaunchBoxFeed3D.boxV (curvPsi 1) zc (1 / 2) Δ₁ = _
    rw [hz0]
  obtain ⟨v1, v2⟩ := boxV_Δ₁ 1 (1 / 2)
  have hsV : cylS (LaunchBoxFeed3D.boxV (curvPsi 1) 0 (1 / 2) Δ₁) = 1 := by
    unfold cylS; rw [v1, v2]; norm_num
  have hκ0 : κ₀ ((0 : E3), Δ₁) = 2 := by
    change bendForm (ownA₁ (1 / 2) (curvPsi 1) zc) (ownA₂ (1 / 2) (curvPsi 1) zc)
      (ownB (1 / 2) (curvPsi 1) zc) (V ((0 : E3), Δ₁) 1 / cylS (V ((0 : E3), Δ₁)))
      (V ((0 : E3), Δ₁) 2 / cylS (V ((0 : E3), Δ₁))) = 2
    rw [hV, hsV, v1, v2, ownA₁_curv, ownA₂_curv, ownB_curv]
    simp [bendForm]
  have hK : 3 * (|ownA₁ (1 / 2) (curvPsi 1) zc| +
      2 * |ownB (1 / 2) (curvPsi 1) zc| +
      |ownA₂ (1 / 2) (curvPsi 1) zc|) = 12 := by
    rw [ownA₁_curv, ownA₂_curv, ownB_curv]; norm_num
  rw [hK, hs1, hΔ] at hηκ
  obtain ⟨W₁', W₀', G, hR, -⟩ := rel_weightConj (F := 1) (S := 1) (χ₀ := 1)
    (χ := fun _ => 1) (m := 2) (by norm_num) (by norm_num) continuous_const
    (fun _ _ => by norm_num) hκ hl hl hr (by norm_num)
    (show (2 : ℝ) ≤ |κ₀ ((0 : E3), Δ₁)| by rw [hκ0]; norm_num) (by linarith)
  refine ⟨W₁', W₀', G, _, _, _, hR, ?_⟩
  -- the numbers: frozen slope `λ = −2`, `‖Δ‖ = s = 1`, `M₃ = 0`, `e^{1/2} ≤ 2`
  have hlam : |cylL (V ((0 : E3), Δ₁))| = 2 := by
    rw [hV]; unfold cylL; rw [hsV]
    simp [LaunchBoxFeed3D.boxV, MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.frozenPsi,
      MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.bendQ, e0, Δ₁, ownA₁_curv, ownA₂_curv,
      ownB_curv, bendForm]
  have hK4 : |ownA₁ (1 / 2) (curvPsi 1) zc| + 2 * |ownB (1 / 2) (curvPsi 1) zc| +
      |ownA₂ (1 / 2) (curvPsi 1) zc| = 4 := by
    rw [ownA₁_curv, ownA₂_curv, ownB_curv]; norm_num
  rw [hK4] at hBκ
  have he : rexp (1 * 1 ^ 2 / 2 * (2 / 2)) ≤ 2 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : rexp (1 / 2) * rexp (1 / 2) = rexp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos (1 / 2)
    norm_num
    nlinarith
  have hep := Real.exp_pos (1 * 1 ^ 2 / 2 * (2 / 2))
  have e0 := hκ.eta_nonneg
  have b0 := hκ.B_nonneg
  simp only [show |cylL (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁))| = 2 from hlam,
    hs1, hΔ]
  norm_num at hηκ ⊢
  nlinarith [mul_le_mul he hηκ e0 (by norm_num), mul_le_mul hηκ hηκ e0 (by norm_num)]

/-- **Non-vacuity of the joint tensor entries**: every entry of `kernelTensorVec (λ, ω₁, ω₂)`
(slope and the two directions of the true and frozen launch vectors) is a joint `Rel` pair at the
curved-box point. -/
theorem joint_tensor_instance (i : Fin 6) :
    let U := jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304)
    let V := jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304)
    let p : E3 × E3 := ((0 : E3), Δ₁)
    ∃ (D₁ D₀ : E3 × E3 →L[ℝ] ℝ) (G η η' L : ℝ),
      Rel (fun y => kernelTensorVec (cylL (U y)) (U y 1 / cylS (U y)) (U y 2 / cylS (U y)) i)
        (fun y => kernelTensorVec (cylL (V y)) (V y 1 / cylS (V y)) (V y 2 / cylS (V y)) i)
        D₁ D₀ p G η η' L := by
  intro U V p
  obtain ⟨⟨_, _, _, _, _, _, hl⟩, -, hd⟩ := joint_coord_instance
  obtain ⟨_, _, _, _, _, _, h1⟩ := hd 1 (by decide)
  obtain ⟨_, _, _, _, _, _, h2⟩ := hd 2 (by decide)
  obtain ⟨D₁, D₀, r⟩ := LaunchTensorJoint3D.rel_tensor_of_cmps hl h1 h2 i
  exact ⟨D₁, D₀, _, _, _, _, r⟩

end MathlibExt.Analysis.Scattering.LaunchJointCurved3D
