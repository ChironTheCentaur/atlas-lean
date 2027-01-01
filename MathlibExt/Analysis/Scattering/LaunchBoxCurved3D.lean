/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchBoxFlat3D

/-!
# A real curved box with a positive bend floor (K2B-4c, step 3, part j: non-vacuity)

Second review of #1788, N1: the flat instance (`LaunchBoxFlat3D`) meets `BoxHyp` but has own bend
`0`, so the floor `m > 0` of `rel_ownBendWeight` / `rel_weightConj` fails there. This file gives a
box where BOTH hold.

The model is the osculating paraboloid of a strictly convex level set,
  `curvPsi k (x, y) = (y − x) − k ((y − x)₁² + (y − x)₂²) e₀`,
written as `flatL p − ½ T_k p p` with the symmetric bilinear `T_k` (`T_apply`). It is quadratic,
so `D³ = 0` (`M₃ = 0`) and `‖D²‖ ≤ 16 |k|` (`norm_T_le`). Its own bend coefficients are
`ownA₁ = ownA₂ = k/a`, `ownB = 0` (`ownA₁_curv`, `ownA₂_curv`, `ownB_curv`).

`curved_instance`: at `k = 1`, `z = 0`, `Δ = e₁`, `a = 1/2`, `t = 1/4096`, `M₂ = 16`, `M₃ = 0`,
every hypothesis of `box_coord_cmps` holds (`δ = 1/128 ≤ s/2 = 1/2`); the frozen bend is `2`
(floor `m = 2`), and the bend pair's error `4K′η = 1/2` is `≤ m/2 = 1`. So the hypotheses `hm`,
`hgm`, `hηκ` of `rel_weightConj` are met by `box_bend_cmp` at this box (the test file applies it).

Scope: `curvPsi` is the second-order model of the round-ball chart at a cap point (flat metric,
spheres of curvature `k`), not the polar cap chart `PolarCapScatChart3D.Ψ` itself, whose `ψ` has
`M₃ ≠ 0`. It shows the floor and the box hypotheses are jointly satisfiable, with numbers.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA frozenPsi e0 bendQ)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ei bil bil_apply ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (BoxHyp boxV)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (flatL Δ₁ sqrt_Δ₁)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchBoxCurved3D

/-- The component functional `p ↦ (y − x)ᵢ`. -/
def P (i : Fin 3) : E3 × E3 →L[ℝ] ℝ := (innerSL ℝ (ei i)).comp flatL

theorem P_apply (i : Fin 3) (p : E3 × E3) : P i p = flatL p i := by
  simp [P, ei, EuclideanSpace.inner_single_left]

theorem norm_flatL_le : ‖flatL‖ ≤ 2 := by
  unfold flatL
  calc _ ≤ ‖ContinuousLinearMap.snd ℝ E3 E3‖ + ‖ContinuousLinearMap.fst ℝ E3 E3‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (ContinuousLinearMap.norm_snd_le _ _ _)
        (ContinuousLinearMap.norm_fst_le _ _ _)
    _ = 2 := by norm_num

theorem norm_P_le (i : Fin 3) : ‖P i‖ ≤ 2 := by
  calc ‖P i‖ ≤ ‖innerSL ℝ (ei i)‖ * ‖flatL‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 2 := by
        rw [innerSL_apply_norm]; gcongr
        · simp [ei]
        · exact norm_flatL_le
    _ = 2 := by norm_num

/-- `T_k = 2k (P₁ ⊗ P₁ + P₂ ⊗ P₂) e₀`. -/
def T (k : ℝ) : E3 × E3 →L[ℝ] E3 × E3 →L[ℝ] E3 :=
  (2 * k) • ((P 1).smulRight ((P 1).smulRight e0) + (P 2).smulRight ((P 2).smulRight e0))

theorem T_apply (k : ℝ) (p q : E3 × E3) :
    T k p q = (2 * k * (P 1 p * P 1 q + P 2 p * P 2 q)) • e0 := by
  simp only [T, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, ContinuousLinearMap.smulRight_apply]
  module

theorem T_symm (k : ℝ) (p q : E3 × E3) : T k p q = T k q p := by
  rw [T_apply, T_apply]; congr 1; ring

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem norm_T_le (k : ℝ) : ‖T k‖ ≤ 16 * |k| := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun p q => ?_
  have hP : ∀ (i : Fin 3) (x : E3 × E3), |P i x| ≤ 2 * ‖x‖ := fun i x =>
    ((P i).le_opNorm x).trans (by gcongr; exact norm_P_le i)
  rw [T_apply, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have h1 := hP 1 p; have h2 := hP 2 p; have h3 := hP 1 q; have h4 := hP 2 q
  have hs : |P 1 p * P 1 q + P 2 p * P 2 q| ≤ 8 * (‖p‖ * ‖q‖) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := norm_nonneg p; have := norm_nonneg q
    nlinarith [abs_nonneg (P 1 p), abs_nonneg (P 2 p), abs_nonneg (P 1 q), abs_nonneg (P 2 q),
      mul_le_mul h1 h3 (abs_nonneg _) (by positivity),
      mul_le_mul h2 h4 (abs_nonneg _) (by positivity)]
  calc 2 * |k| * |P 1 p * P 1 q + P 2 p * P 2 q| ≤ 2 * |k| * (8 * (‖p‖ * ‖q‖)) := by gcongr
    _ = 16 * |k| * ‖p‖ * ‖q‖ := by ring

/-- **The curved model** `ψ(x, y) = (y − x) − k |(y − x)′|² e₀`. -/
def curvPsi (k : ℝ) (p : E3 × E3) : E3 := flatL p - (1 / 2 : ℝ) • T k p p

theorem curvPsi_eq (k : ℝ) (x y : E3) :
    curvPsi k (x, y) = (y - x) - (k * ((y - x) 1 ^ 2 + (y - x) 2 ^ 2)) • e0 := by
  rw [curvPsi, T_apply, smul_smul, P_apply, P_apply]
  simp only [flatL, sub_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst']
  congr 2; ring

theorem hasFDerivAt_curvPsi (k : ℝ) (p : E3 × E3) :
    HasFDerivAt (curvPsi k) (flatL - T k p) p := by
  have h := (T k).hasFDerivAt_of_bilinear (hasFDerivAt_id p) (hasFDerivAt_id p)
  have := (flatL.hasFDerivAt (x := p)).sub (h.const_smul (1 / 2 : ℝ))
  convert this using 1
  · funext y; simp [curvPsi]
  apply ContinuousLinearMap.ext
  intro v
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_id, id_eq, T_symm k v p]
  module

theorem fderiv_curvPsi (k : ℝ) : fderiv ℝ (curvPsi k) = fun p => flatL - T k p :=
  funext fun p => (hasFDerivAt_curvPsi k p).fderiv

theorem fderiv_fderiv_curvPsi (k : ℝ) : fderiv ℝ (fderiv ℝ (curvPsi k)) = fun _ => -T k := by
  rw [fderiv_curvPsi]
  funext p
  have : HasFDerivAt (fun p => flatL - T k p) (0 - T k) p :=
    (hasFDerivAt_const flatL p).sub (T k).hasFDerivAt
  rw [this.fderiv]; exact zero_sub (T k)

theorem iteratedFDeriv2_curv (k : ℝ) (p : E3 × E3) :
    ‖iteratedFDeriv ℝ 2 (curvPsi k) p‖ ≤ 16 * |k| := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, fderiv_fderiv_curvPsi, norm_neg]
  exact norm_T_le k

theorem iteratedFDeriv3_curv (k : ℝ) (p : E3 × E3) : ‖iteratedFDeriv ℝ 3 (curvPsi k) p‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
    fderiv_fderiv_curvPsi]
  simp

theorem contDiff_curvPsi (k : ℝ) : ContDiff ℝ 3 (curvPsi k) := by
  unfold curvPsi
  exact flatL.contDiff.sub (((T k).isBoundedBilinearMap.contDiff.comp
    (contDiff_id.prodMk contDiff_id)).const_smul _)

theorem T_diag_zero (k : ℝ) (z : E3) : T k (z, z) = 0 := by
  refine ContinuousLinearMap.ext fun q => ?_
  rw [T_apply]
  simp [P_apply, flatL]

/-- **Every box hypothesis holds for the curved model**, with `M₂ = 16|k|`, `M₃ = 0`. -/
theorem curved_boxHyp (k : ℝ) (z Δ : E3) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a * t ≤ 1) :
    BoxHyp (curvPsi k) z Δ a t (16 * |k|) 0 where
  ha := ha
  ht := ht
  hat := hat
  hψ0 := by rw [curvPsi, T_diag_zero]; simp [flatL]
  hψ1 v := by simp only [fderiv_curvPsi, T_diag_zero]; simp [flatL]
  hM₂ := iteratedFDeriv2_curv k _
  hψ _ _ := (contDiff_curvPsi k).contDiffAt
  hM₃ _ _ := (iteratedFDeriv3_curv k _).le

theorem bil_curv (k : ℝ) (z u v : E3) :
    bil (curvPsi k) z u v = -((2 * k * (u 1 * v 1 + u 2 * v 2)) • e0) := by
  rw [bil_apply, fderiv_fderiv_curvPsi]
  simp only [FunLike.coe_neg, Pi.neg_apply]
  rw [T_apply]
  simp [P_apply, flatL]

theorem ownA₁_curv (k a : ℝ) (z : E3) : ownA₁ a (curvPsi k) z = k / a := by
  rw [ownA₁, bil_curv]; simp [ei, e0]; field_simp

theorem ownA₂_curv (k a : ℝ) (z : E3) : ownA₂ a (curvPsi k) z = k / a := by
  rw [ownA₂, bil_curv]; simp [ei, e0]; field_simp

theorem ownB_curv (k a : ℝ) (z : E3) : ownB a (curvPsi k) z = 0 := by
  rw [ownB, bil_curv, bil_curv]; simp [ei]

theorem boxV_Δ₁ (k a : ℝ) : boxV (curvPsi k) 0 a Δ₁ 1 = 1 ∧ boxV (curvPsi k) 0 a Δ₁ 2 = 0 := by
  simp [boxV, frozenPsi, e0, Δ₁]

/-- **A curved box meeting the box hypotheses AND the bend floor, with numbers:** `k = 1`, `z = 0`,
`Δ = e₁` (`s = 1`), `a = 1/2`, `t = 1/4096`, `M₂ = 16`, `M₃ = 0`, so `δ = 1/128 ≤ s/2`; the own
coefficients are `A₁ = A₂ = 2`, `B = 0`, the frozen bend at the launch direction is `2 = m`, and
the bend pair's error `4 K′ (4δ/s) = 1/2 ≤ m/2`. -/
theorem curved_instance :
    BoxHyp (curvPsi 1) 0 Δ₁ (1 / 2) (1 / 4096) 16 0 ∧ 0 < √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2) ∧
      (1 / 4096 : ℝ) * (2 * 16 * ‖Δ₁‖ ^ 2 + 0 / (2 * (1 / 2)) * ‖Δ₁‖ ^ 3) ≤
        √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2) / 2 ∧
      ownA₁ (1 / 2) (curvPsi 1) 0 = 2 ∧ ownA₂ (1 / 2) (curvPsi 1) 0 = 2 ∧
      ownB (1 / 2) (curvPsi 1) 0 = 0 ∧
      bendForm 2 2 0 (boxV (curvPsi 1) 0 (1 / 2) Δ₁ 1 / cylS (boxV (curvPsi 1) 0 (1 / 2) Δ₁))
        (boxV (curvPsi 1) 0 (1 / 2) Δ₁ 2 / cylS (boxV (curvPsi 1) 0 (1 / 2) Δ₁)) = 2 ∧
      4 * (|(2 : ℝ)| + |(0 : ℝ)| + |(2 : ℝ)|) *
          (4 * ((1 / 4096 : ℝ) * (2 * 16 * ‖Δ₁‖ ^ 2 + 0 / (2 * (1 / 2)) * ‖Δ₁‖ ^ 3)) /
            √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2)) ≤ 2 / 2 := by
  have hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]
  obtain ⟨h1, h2⟩ := boxV_Δ₁ 1 (1 / 2)
  have hs : cylS (boxV (curvPsi 1) 0 (1 / 2) Δ₁) = 1 := by
    unfold cylS; rw [h1, h2]; norm_num
  have hB := curved_boxHyp 1 0 Δ₁ (a := 1 / 2) (t := 1 / 4096) (by norm_num) (by norm_num)
    (by norm_num)
  rw [abs_one, mul_one] at hB
  refine ⟨hB, by rw [sqrt_Δ₁]; norm_num, by rw [sqrt_Δ₁, hΔ]; norm_num, ?_, ?_, ownB_curv _ _ _,
    ?_, ?_⟩
  · rw [ownA₁_curv]; norm_num
  · rw [ownA₂_curv]; norm_num
  · rw [hs, h1, h2]; simp [bendForm]
  · rw [sqrt_Δ₁, hΔ]; norm_num

end MathlibExt.Analysis.Scattering.LaunchBoxCurved3D
