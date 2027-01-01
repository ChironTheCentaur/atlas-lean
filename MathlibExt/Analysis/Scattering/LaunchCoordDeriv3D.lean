/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCoordCompare3D

/-!
# Derivatives of the launch coordinates, true versus frozen (rung K2B-4c, step 3, item 1)

`launchKernel` reads its amplitude at `cylInv(u) = (θ, λ, s)`: `s = |u′|`, `λ = u₀/s`,
`(cos θ, sin θ) = u′/s`. `LaunchCoordCompare3D` compares the VALUES at the true launch vector `u`
and the frozen one `v`. This module compares their DERIVATIVES, for any two launch maps
`U, V : X → E3` (`X` any normed space: the kernel's `(Z, Y)` or the box offset `Δ`).

* `sD v`, `lD v`, `dirD v i`: the derivatives of `s`, `λ`, `v_i/s` at `v` (`s(v) > 0`), with
  `hasFDerivAt_cylS`, `hasFDerivAt_cylL`, `hasFDerivAt_dir`.
* Sizes: `‖sD v‖ ≤ 1`, `‖lD v‖ ≤ (1 + |λ|)/s`, `‖dirD v i‖ ≤ 2/s`.
* Lipschitz in the base point (`‖u − v‖ ≤ s(v)/2`): `‖sD u − sD v‖ ≤ 8‖u − v‖/s`,
  `‖lD u − lD v‖ ≤ 32 (1 + |λ|) ‖u − v‖/s²`, `‖dirD u i − dirD v i‖ ≤ 48 ‖u − v‖/s²`.
* `norm_comp_sub_comp_le`: `‖A ∘ U′ − B ∘ V′‖ ≤ ‖A − B‖ ‖U′‖ + ‖B‖ ‖U′ − V′‖`.
* Headlines `launch_cylS_fderiv`, `launch_cylL_fderiv`, `launch_dir_fderiv`: from
  `‖U p − V p‖ ≤ δ ≤ s(V p)/2`, `‖V′‖ ≤ L`, `‖U′ − V′‖ ≤ δ′` the coordinate maps are
  differentiable at `p` and their derivatives differ by, e.g. for `λ`,
  `32 (1 + |λ|) δ/s² · (L + δ′) + (1 + |λ|)/s · δ′`: the steep factor `1 + |λ|` and one more
  `1/s` than the values (handoff STEP3C item 1).
* `box_launch_fderiv_le` (the `Δ`-half, concrete): for `U(Δ) = diag(s)⁻¹ ψ(z, z + diag(s) Δ)` and
  `V(Δ) = frozenPsi(own) 0 Δ`, `U′ − V′` is bounded by `BoxModelOwnBend3D.box_model_fderiv_le`,
  `‖V′‖ ≤ 1 + 2K‖Δ‖`. The `Z`-half (how `U` and the own coefficients move with the launch point)
  is NOT proved here: a consumer supplies `‖U′ − V′‖ ≤ δ′` in `Z` as a hypothesis.
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (cylS_nonneg abs_cylS_sub_le
  abs_cylL_sub_le abs_dir_sub_le abs_apply_le_cylS)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (abs_apply_le ownA₁ ownA₂ ownB box_model_le
  box_model_fderiv_le bendPol fderiv_bendQ_apply norm_e0)
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0 bendQ frozenPsi
  differentiable_bendQ)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (frozen_cylS)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D

/-- The coordinate functional `v ↦ v i`. -/
abbrev pr (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

theorem pr_apply (i : Fin 3) (h : E3) : pr i h = h i := rfl

theorem norm_pr_le (i : Fin 3) : ‖pr i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    rw [pr_apply, Real.norm_eq_abs, one_mul]; exact abs_apply_le h i

/-- Derivative of `s = |v′|` at `v`. -/
def sD (v : E3) : E3 →L[ℝ] ℝ := (v 1 / cylS v) • pr 1 + (v 2 / cylS v) • pr 2

/-- Derivative of `λ = v₀/s` at `v`. -/
def lD (v : E3) : E3 →L[ℝ] ℝ := (cylS v)⁻¹ • pr 0 - (cylL v / cylS v) • sD v

/-- Derivative of the direction component `v i / s` at `v`. -/
def dirD (v : E3) (i : Fin 3) : E3 →L[ℝ] ℝ := (cylS v)⁻¹ • pr i - (v i / cylS v ^ 2) • sD v

theorem sD_apply (v h : E3) : sD v h = v 1 / cylS v * h 1 + v 2 / cylS v * h 2 := by
  simp [sD]

theorem lD_apply (v h : E3) : lD v h = h 0 / cylS v - cylL v / cylS v * sD v h := by
  simp [lD, div_eq_inv_mul]

theorem dirD_apply (v h : E3) (i : Fin 3) :
    dirD v i h = h i / cylS v - v i / cylS v ^ 2 * sD v h := by
  simp [dirD, div_eq_inv_mul]

theorem cylS_eq (v : E3) : cylS v = √(v 1 ^ 2 + v 2 ^ 2) := rfl

theorem cylS_sq (v : E3) : cylS v ^ 2 = v 1 ^ 2 + v 2 ^ 2 := by
  rw [cylS_eq, Real.sq_sqrt (by positivity)]

/-! ## Differentiability -/

theorem hasFDerivAt_cylS {v : E3} (hv : 0 < cylS v) : HasFDerivAt cylS (sD v) v := by
  have hq : HasFDerivAt (fun w : E3 => w 1 ^ 2 + w 2 ^ 2)
      ((2 * v 1) • pr 1 + (2 * v 2) • pr 2) v := by
    have h1 := ((pr 1).hasFDerivAt (x := v)).pow 2
    have h2 := ((pr 2).hasFDerivAt (x := v)).pow 2
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp
  have hne : v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by
    rw [← cylS_sq]; exact (pow_pos hv 2).ne'
  refine (hq.sqrt hne).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  have hs : √(v 1 ^ 2 + v 2 ^ 2) = cylS v := rfl
  simp only [sD_apply, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, pr_apply, hs]
  field_simp

theorem hasFDerivAt_div_cylS {v : E3} (hv : 0 < cylS v) (i : Fin 3) :
    HasFDerivAt (fun w : E3 => w i / cylS w)
      ((cylS v)⁻¹ • pr i - (v i / cylS v ^ 2) • sD v) v := by
  have hinv : HasFDerivAt (fun w : E3 => (cylS w)⁻¹) (-(cylS v ^ 2)⁻¹ • sD v) v := by
    refine ((hasDerivAt_inv hv.ne').comp_hasFDerivAt v (hasFDerivAt_cylS hv)).congr_fderiv
      (ContinuousLinearMap.ext fun h => ?_)
    simp
  have hm := ((pr i).hasFDerivAt (x := v)).fun_mul hinv
  have hf : (fun w : E3 => w i / cylS w) = fun w => pr i w * (cylS w)⁻¹ := by
    funext w; simp [div_eq_mul_inv]
  rw [hf]
  refine hm.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, pr_apply, neg_smul, Pi.neg_apply]
  field_simp
  ring

theorem hasFDerivAt_cylL {v : E3} (hv : 0 < cylS v) : HasFDerivAt cylL (lD v) v := by
  refine (hasFDerivAt_div_cylS hv 0).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp only [lD_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, pr_apply, cylL]
  field_simp

theorem hasFDerivAt_dir {v : E3} (hv : 0 < cylS v) (i : Fin 3) :
    HasFDerivAt (fun w : E3 => w i / cylS w) (dirD v i) v :=
  hasFDerivAt_div_cylS hv i

/-! ## Sizes -/

theorem abs_dir_le {v : E3} (hv : 0 < cylS v) (i : Fin 3) (hi : i ≠ 0) :
    |v i / cylS v| ≤ 1 := by
  rw [abs_div, abs_of_pos hv, div_le_one hv]; exact abs_apply_le_cylS v i hi

theorem abs_sD_apply_le {v : E3} (hv : 0 < cylS v) (h : E3) : |sD v h| ≤ ‖h‖ := by
  rw [sD_apply]
  have hcs : (v 1 * h 1 + v 2 * h 2) ^ 2 ≤ (v 1 ^ 2 + v 2 ^ 2) * (h 1 ^ 2 + h 2 ^ 2) := by
    nlinarith [sq_nonneg (v 1 * h 2 - v 2 * h 1)]
  have hhs : cylS h ≤ ‖h‖ := MathlibExt.Analysis.Scattering.LaunchCoordCompare3D.cylS_le_norm h
  have key : |v 1 * h 1 + v 2 * h 2| ≤ cylS v * cylS h := by
    rw [← Real.sqrt_sq_eq_abs, cylS_eq, cylS_eq, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hcs
  have : v 1 / cylS v * h 1 + v 2 / cylS v * h 2 = (v 1 * h 1 + v 2 * h 2) / cylS v := by
    field_simp
  rw [this, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  nlinarith [cylS_nonneg h]

theorem norm_sD_le {v : E3} (hv : 0 < cylS v) : ‖sD v‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    rw [Real.norm_eq_abs, one_mul]; exact abs_sD_apply_le hv h

theorem norm_lD_le {v : E3} (hv : 0 < cylS v) : ‖lD v‖ ≤ (1 + |cylL v|) / cylS v := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [lD_apply, Real.norm_eq_abs]
  have h0 := abs_apply_le h 0
  have hs := abs_sD_apply_le hv h
  calc _ ≤ |h 0 / cylS v| + |cylL v / cylS v * sD v h| := abs_sub _ _
    _ = |h 0| / cylS v + |cylL v| / cylS v * |sD v h| := by
        rw [abs_div, abs_mul, abs_div, abs_of_pos hv]
    _ ≤ ‖h‖ / cylS v + |cylL v| / cylS v * ‖h‖ := by gcongr
    _ = _ := by ring

theorem norm_dirD_le {v : E3} (hv : 0 < cylS v) (i : Fin 3) (hi : i ≠ 0) :
    ‖dirD v i‖ ≤ 2 / cylS v := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [dirD_apply, Real.norm_eq_abs]
  have hh := abs_apply_le h i
  have hs := abs_sD_apply_le hv h
  have hd := abs_dir_le hv i hi
  have : v i / cylS v ^ 2 * sD v h = (v i / cylS v) * (sD v h / cylS v) := by
    field_simp
  rw [this]
  calc _ ≤ |h i / cylS v| + |v i / cylS v| * |sD v h / cylS v| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul]
    _ = |h i| / cylS v + |v i / cylS v| * (|sD v h| / cylS v) := by
        rw [abs_div (h i), abs_div (sD v h), abs_of_pos hv]
    _ ≤ ‖h‖ / cylS v + 1 * (‖h‖ / cylS v) := by gcongr
    _ = _ := by ring

/-! ## Lipschitz in the base point -/

theorem cylS_half {u v : E3} (hδ : ‖u - v‖ ≤ cylS v / 2) : cylS v / 2 ≤ cylS u := by
  have := (abs_le.1 (abs_cylS_sub_le u v)).1; linarith

theorem abs_inv_sub_le {u v : E3} (hv : 0 < cylS v) (hδ : ‖u - v‖ ≤ cylS v / 2) :
    |(cylS u)⁻¹ - (cylS v)⁻¹| ≤ 2 * ‖u - v‖ / cylS v ^ 2 := by
  have hsu := cylS_half hδ
  have hu : 0 < cylS u := by linarith
  rw [inv_sub_inv hu.ne' hv.ne', abs_div, abs_of_pos (mul_pos hu hv), abs_sub_comm]
  calc |cylS u - cylS v| / (cylS u * cylS v) ≤ ‖u - v‖ / (cylS v / 2 * cylS v) := by
        gcongr; exact abs_cylS_sub_le u v
    _ = _ := by field_simp

theorem norm_sD_sub_le {u v : E3} (hv : 0 < cylS v) (hδ : ‖u - v‖ ≤ cylS v / 2) :
    ‖sD u - sD v‖ ≤ 8 * ‖u - v‖ / cylS v := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [sub_apply, sD_apply, sD_apply, Real.norm_eq_abs]
  have d1 := abs_dir_sub_le hv hδ 1 (by decide)
  have d2 := abs_dir_sub_le hv hδ 2 (by decide)
  have h1 := abs_apply_le h 1
  have h2 := abs_apply_le h 2
  have key : u 1 / cylS u * h 1 + u 2 / cylS u * h 2 - (v 1 / cylS v * h 1 + v 2 / cylS v * h 2) =
      (u 1 / cylS u - v 1 / cylS v) * h 1 + (u 2 / cylS u - v 2 / cylS v) * h 2 := by ring
  rw [key]
  calc _ ≤ |u 1 / cylS u - v 1 / cylS v| * |h 1| + |u 2 / cylS u - v 2 / cylS v| * |h 2| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ 4 * ‖u - v‖ / cylS v * ‖h‖ + 4 * ‖u - v‖ / cylS v * ‖h‖ := by gcongr
    _ = _ := by ring

theorem norm_lD_sub_le {u v : E3} (hv : 0 < cylS v) (hδ : ‖u - v‖ ≤ cylS v / 2) :
    ‖lD u - lD v‖ ≤ 32 * (1 + |cylL v|) * ‖u - v‖ / cylS v ^ 2 := by
  set δ := ‖u - v‖
  have hsu := cylS_half hδ
  have hu : 0 < cylS u := by linarith
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hi := abs_inv_sub_le hv hδ
  have hl := abs_cylL_sub_le hv hδ
  have hSu := norm_sD_le hu
  have hSS := norm_sD_sub_le hv hδ
  -- λu/su − λv/sv
  have hq : |cylL u / cylS u - cylL v / cylS v| ≤ 8 * (1 + |cylL v|) * δ / cylS v ^ 2 := by
    have key : cylL u / cylS u - cylL v / cylS v =
        (cylL u - cylL v) * (cylS u)⁻¹ + cylL v * ((cylS u)⁻¹ - (cylS v)⁻¹) := by
      simp only [div_eq_mul_inv]; ring
    have hiu : (cylS u)⁻¹ ≤ 2 / cylS v := by
      rw [inv_le_comm₀ hu (by positivity)]; rw [inv_div]; linarith
    rw [key]
    calc _ ≤ |cylL u - cylL v| * (cylS u)⁻¹ + |cylL v| * |(cylS u)⁻¹ - (cylS v)⁻¹| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hu)]
      _ ≤ 2 * (1 + |cylL v|) * δ / cylS v * (2 / cylS v) +
          |cylL v| * (2 * δ / cylS v ^ 2) := by gcongr
      _ ≤ 8 * (1 + |cylL v|) * δ / cylS v ^ 2 := by
          have : 2 * (1 + |cylL v|) * δ / cylS v * (2 / cylS v) + |cylL v| * (2 * δ / cylS v ^ 2) =
              (4 * (1 + |cylL v|) + 2 * |cylL v|) * δ / cylS v ^ 2 := by field_simp; ring
          rw [this]; gcongr; linarith [abs_nonneg (cylL v)]
  have key : lD u - lD v = ((cylS u)⁻¹ - (cylS v)⁻¹) • pr 0 -
      (cylL u / cylS u - cylL v / cylS v) • sD u - (cylL v / cylS v) • (sD u - sD v) := by
    simp only [lD]; module
  rw [key]
  have hP := norm_pr_le 0
  calc _ ≤ ‖((cylS u)⁻¹ - (cylS v)⁻¹) • pr 0‖ + ‖(cylL u / cylS u - cylL v / cylS v) • sD u‖ +
        ‖(cylL v / cylS v) • (sD u - sD v)‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
    _ = |(cylS u)⁻¹ - (cylS v)⁻¹| * ‖pr 0‖ + |cylL u / cylS u - cylL v / cylS v| * ‖sD u‖ +
        |cylL v| / cylS v * ‖sD u - sD v‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_div, abs_of_pos hv]
    _ ≤ 2 * δ / cylS v ^ 2 * 1 + 8 * (1 + |cylL v|) * δ / cylS v ^ 2 * 1 +
        |cylL v| / cylS v * (8 * δ / cylS v) := by gcongr
    _ ≤ _ := by
        have : 2 * δ / cylS v ^ 2 * 1 + 8 * (1 + |cylL v|) * δ / cylS v ^ 2 * 1 +
            |cylL v| / cylS v * (8 * δ / cylS v) = (10 + 16 * |cylL v|) * δ / cylS v ^ 2 := by
          field_simp; ring
        rw [this]; gcongr; linarith [abs_nonneg (cylL v)]

theorem norm_dirD_sub_le {u v : E3} (hv : 0 < cylS v) (hδ : ‖u - v‖ ≤ cylS v / 2) (i : Fin 3)
    (hi : i ≠ 0) :
    ‖dirD u i - dirD v i‖ ≤ 48 * ‖u - v‖ / cylS v ^ 2 := by
  set δ := ‖u - v‖
  have hsu := cylS_half hδ
  have hu : 0 < cylS u := by linarith
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hinv := abs_inv_sub_le hv hδ
  have hd := abs_dir_sub_le hv hδ i hi
  have hdv := abs_dir_le hv i hi
  have hSu := norm_sD_le hu
  have hSS := norm_sD_sub_le hv hδ
  have hiu : (cylS u)⁻¹ ≤ 2 / cylS v := by
    rw [inv_le_comm₀ hu (by positivity)]; rw [inv_div]; linarith
  -- v_i/s² = (v_i/s)·(1/s)
  have hq : |u i / cylS u ^ 2 - v i / cylS v ^ 2| ≤ 10 * δ / cylS v ^ 2 := by
    have key : u i / cylS u ^ 2 - v i / cylS v ^ 2 =
        (u i / cylS u - v i / cylS v) * (cylS u)⁻¹ + v i / cylS v * ((cylS u)⁻¹ - (cylS v)⁻¹) := by
      field_simp; ring
    rw [key]
    calc _ ≤ |u i / cylS u - v i / cylS v| * (cylS u)⁻¹ +
          |v i / cylS v| * |(cylS u)⁻¹ - (cylS v)⁻¹| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hu)]
      _ ≤ 4 * δ / cylS v * (2 / cylS v) + 1 * (2 * δ / cylS v ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have key : dirD u i - dirD v i = ((cylS u)⁻¹ - (cylS v)⁻¹) • pr i -
      (u i / cylS u ^ 2 - v i / cylS v ^ 2) • sD u - (v i / cylS v ^ 2) • (sD u - sD v) := by
    simp only [dirD]; module
  rw [key]
  have hP := norm_pr_le i
  have hvi : |v i / cylS v ^ 2| ≤ 1 / cylS v := by
    have : v i / cylS v ^ 2 = (v i / cylS v) * (1 / cylS v) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / cylS v)]
    calc _ ≤ 1 * (1 / cylS v) := by gcongr
      _ = _ := one_mul _
  calc _ ≤ ‖((cylS u)⁻¹ - (cylS v)⁻¹) • pr i‖ + ‖(u i / cylS u ^ 2 - v i / cylS v ^ 2) • sD u‖ +
        ‖(v i / cylS v ^ 2) • (sD u - sD v)‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
    _ = |(cylS u)⁻¹ - (cylS v)⁻¹| * ‖pr i‖ + |u i / cylS u ^ 2 - v i / cylS v ^ 2| * ‖sD u‖ +
        |v i / cylS v ^ 2| * ‖sD u - sD v‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 2 * δ / cylS v ^ 2 * 1 + 10 * δ / cylS v ^ 2 * 1 + 1 / cylS v * (8 * δ / cylS v) := by
        gcongr
    _ = 20 * δ / cylS v ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

/-! ## Chain rule comparison and the headlines -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem norm_comp_sub_comp_le (A B : E3 →L[ℝ] ℝ) (U' V' : X →L[ℝ] E3) :
    ‖A.comp U' - B.comp V'‖ ≤ ‖A - B‖ * ‖U'‖ + ‖B‖ * ‖U' - V'‖ := by
  have key : A.comp U' - B.comp V' = (A - B).comp U' + B.comp (U' - V') := by
    ext x; simp
  rw [key]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

/-- **Item 1 for `s = |u′|`.** -/
theorem launch_cylS_fderiv {U V : X → E3} {U' V' : X →L[ℝ] E3} {p : X} {δ δ' L : ℝ}
    (hU : HasFDerivAt U U' p) (hV : HasFDerivAt V V' p) (hv : 0 < cylS (V p))
    (hδ : ‖U p - V p‖ ≤ δ) (hδs : δ ≤ cylS (V p) / 2) (hL : ‖V'‖ ≤ L) (hδ' : ‖U' - V'‖ ≤ δ') :
    HasFDerivAt (fun y => cylS (U y)) ((sD (U p)).comp U') p ∧
    HasFDerivAt (fun y => cylS (V y)) ((sD (V p)).comp V') p ∧
    ‖(sD (U p)).comp U' - (sD (V p)).comp V'‖ ≤ 8 * δ / cylS (V p) * (L + δ') + δ' := by
  have hδ2 := hδ.trans hδs
  have hu : 0 < cylS (U p) := by linarith [cylS_half hδ2]
  refine ⟨(hasFDerivAt_cylS hu).comp p hU, (hasFDerivAt_cylS hv).comp p hV, ?_⟩
  have hU' : ‖U'‖ ≤ L + δ' := by
    calc ‖U'‖ = ‖V' + (U' - V')‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hL hδ')
  have h0 : 0 ≤ δ' := (norm_nonneg _).trans hδ'
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  refine (norm_comp_sub_comp_le _ _ _ _).trans ?_
  have hA : ‖sD (U p) - sD (V p)‖ ≤ 8 * δ / cylS (V p) :=
    (norm_sD_sub_le hv hδ2).trans (by gcongr)
  have hB : ‖sD (V p)‖ * ‖U' - V'‖ ≤ δ' :=
    (mul_le_mul (norm_sD_le hv) hδ' (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  exact add_le_add (mul_le_mul hA hU' (norm_nonneg _) (by positivity)) hB

/-- **Item 1 for `λ = u₀/s`: the steep factor and one more `1/s`.** -/
theorem launch_cylL_fderiv {U V : X → E3} {U' V' : X →L[ℝ] E3} {p : X} {δ δ' L : ℝ}
    (hU : HasFDerivAt U U' p) (hV : HasFDerivAt V V' p) (hv : 0 < cylS (V p))
    (hδ : ‖U p - V p‖ ≤ δ) (hδs : δ ≤ cylS (V p) / 2) (hL : ‖V'‖ ≤ L) (hδ' : ‖U' - V'‖ ≤ δ') :
    HasFDerivAt (fun y => cylL (U y)) ((lD (U p)).comp U') p ∧
    HasFDerivAt (fun y => cylL (V y)) ((lD (V p)).comp V') p ∧
    ‖(lD (U p)).comp U' - (lD (V p)).comp V'‖ ≤
      32 * (1 + |cylL (V p)|) * δ / cylS (V p) ^ 2 * (L + δ') +
        (1 + |cylL (V p)|) / cylS (V p) * δ' := by
  have hδ2 := hδ.trans hδs
  have hu : 0 < cylS (U p) := by linarith [cylS_half hδ2]
  refine ⟨(hasFDerivAt_cylL hu).comp p hU, (hasFDerivAt_cylL hv).comp p hV, ?_⟩
  have hU' : ‖U'‖ ≤ L + δ' := by
    calc ‖U'‖ = ‖V' + (U' - V')‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hL hδ')
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  refine (norm_comp_sub_comp_le _ _ _ _).trans ?_
  have hA : ‖lD (U p) - lD (V p)‖ ≤ 32 * (1 + |cylL (V p)|) * δ / cylS (V p) ^ 2 :=
    (norm_lD_sub_le hv hδ2).trans (by gcongr)
  have hB : ‖lD (V p)‖ * ‖U' - V'‖ ≤ (1 + |cylL (V p)|) / cylS (V p) * δ' :=
    mul_le_mul (norm_lD_le hv) hδ' (norm_nonneg _) (by positivity)
  exact add_le_add (mul_le_mul hA hU' (norm_nonneg _) (by positivity)) hB

/-- **Item 1 for the direction `u_i/s` (`i = 1, 2`: `cos θ`, `sin θ`).** -/
theorem launch_dir_fderiv {U V : X → E3} {U' V' : X →L[ℝ] E3} {p : X} {δ δ' L : ℝ}
    (hU : HasFDerivAt U U' p) (hV : HasFDerivAt V V' p) (hv : 0 < cylS (V p))
    (hδ : ‖U p - V p‖ ≤ δ) (hδs : δ ≤ cylS (V p) / 2) (hL : ‖V'‖ ≤ L) (hδ' : ‖U' - V'‖ ≤ δ')
    (i : Fin 3) (hi : i ≠ 0) :
    HasFDerivAt (fun y => U y i / cylS (U y)) ((dirD (U p) i).comp U') p ∧
    HasFDerivAt (fun y => V y i / cylS (V y)) ((dirD (V p) i).comp V') p ∧
    ‖(dirD (U p) i).comp U' - (dirD (V p) i).comp V'‖ ≤
      48 * δ / cylS (V p) ^ 2 * (L + δ') + 2 / cylS (V p) * δ' := by
  have hδ2 := hδ.trans hδs
  have hu : 0 < cylS (U p) := by linarith [cylS_half hδ2]
  refine ⟨(hasFDerivAt_dir hu i).comp p hU, (hasFDerivAt_dir hv i).comp p hV, ?_⟩
  have hU' : ‖U'‖ ≤ L + δ' := by
    calc ‖U'‖ = ‖V' + (U' - V')‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hL hδ')
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  refine (norm_comp_sub_comp_le _ _ _ _).trans ?_
  have hA : ‖dirD (U p) i - dirD (V p) i‖ ≤ 48 * δ / cylS (V p) ^ 2 :=
    (norm_dirD_sub_le hv hδ2 i hi).trans (by gcongr)
  have hB : ‖dirD (V p) i‖ * ‖U' - V'‖ ≤ 2 / cylS (V p) * δ' :=
    mul_le_mul (norm_dirD_le hv i hi) hδ' (norm_nonneg _) (by positivity)
  exact add_le_add (mul_le_mul hA hU' (norm_nonneg _) (by positivity)) hB

/-! ## The `Δ`-half in box units (concrete) -/

/-- The true launch vector in box units, `U(Δ) = diag(s)⁻¹ ψ(z, z + diag(s) Δ)`. -/
def boxU (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : E3 :=
  diagLin (fun i => (boxScaleA a t i)⁻¹) (ψ (z, z + diagLin (boxScaleA a t) Δ))

/-- Its `Δ`-derivative `h ↦ diag(s)⁻¹ ∂_yψ(z, z + diag(s)Δ) diag(s) h`. -/
def boxU' (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : E3 →L[ℝ] E3 :=
  (LinearMap.toContinuousLinearMap (diagLin (fun i => (boxScaleA a t i)⁻¹))).comp
    ((fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)).comp
      ((ContinuousLinearMap.inr ℝ E3 E3).comp
        (LinearMap.toContinuousLinearMap (diagLin (boxScaleA a t)))))

/-- The frozen launch vector's derivative `h ↦ h − D(bendQ)(Δ) h · e₀`. -/
def frozenV' (a₁ a₂ b : ℝ) (Δ : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (fderiv ℝ (bendQ a₁ a₂ b) Δ).smulRight e0

theorem hasFDerivAt_boxU {ψ : E3 × E3 → E3} {z Δ : E3} {a t : ℝ}
    (hψ : DifferentiableAt ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)) :
    HasFDerivAt (boxU ψ z a t) (boxU' ψ z a t Δ) Δ := by
  set D := LinearMap.toContinuousLinearMap (diagLin (boxScaleA a t))
  have hin : HasFDerivAt (fun Δ : E3 => ((z, z + diagLin (boxScaleA a t) Δ) : E3 × E3))
      ((ContinuousLinearMap.inr ℝ E3 E3).comp D) Δ := by
    have := (((ContinuousLinearMap.inr ℝ E3 E3).comp D).hasFDerivAt (x := Δ)).const_add
      ((z, z) : E3 × E3)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    ext <;> simp [D]
  exact (LinearMap.toContinuousLinearMap
    (diagLin (fun i => (boxScaleA a t i)⁻¹))).hasFDerivAt.comp Δ (hψ.hasFDerivAt.comp Δ hin)

theorem hasFDerivAt_frozenV (a₁ a₂ b : ℝ) (Δ : E3) :
    HasFDerivAt (fun Δ => frozenPsi a₁ a₂ b 0 Δ) (frozenV' a₁ a₂ b Δ) Δ := by
  have h := (hasFDerivAt_id Δ).sub
    ((differentiable_bendQ a₁ a₂ b Δ).hasFDerivAt.smul_const e0)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp [frozenPsi]

theorem abs_bendPol_le (a₁ a₂ b : ℝ) (Δ h : E3) :
    |bendPol a₁ a₂ b Δ h| ≤ 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ * ‖h‖ := by
  unfold bendPol
  have d1 := abs_apply_le Δ 1
  have d2 := abs_apply_le Δ 2
  have e1 := abs_apply_le h 1
  have e2 := abs_apply_le h 2
  have hn := norm_nonneg Δ
  have hh := norm_nonneg h
  calc _ ≤ |2 * a₁ * Δ 1 * h 1| + |2 * b * (Δ 1 * h 2 + Δ 2 * h 1)| + |2 * a₂ * Δ 2 * h 2| :=
        abs_add_three _ _ _
    _ ≤ 2 * |a₁| * |Δ 1| * |h 1| + 2 * |b| * (|Δ 1| * |h 2| + |Δ 2| * |h 1|) +
        2 * |a₂| * |Δ 2| * |h 2| := by
        gcongr
        · simp only [abs_mul, abs_two]; rfl
        · rw [abs_mul, abs_mul, abs_two]
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
        · simp only [abs_mul, abs_two]; rfl
    _ ≤ 2 * |a₁| * ‖Δ‖ * ‖h‖ + 2 * |b| * (‖Δ‖ * ‖h‖ + ‖Δ‖ * ‖h‖) + 2 * |a₂| * ‖Δ‖ * ‖h‖ := by
        gcongr
    _ = _ := by ring

theorem norm_frozenV'_le (a₁ a₂ b : ℝ) (Δ : E3) :
    ‖frozenV' a₁ a₂ b Δ‖ ≤ 1 + 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  simp only [frozenV', sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_bendQ_apply]
  calc _ ≤ ‖h‖ + ‖bendPol a₁ a₂ b Δ h • e0‖ := norm_sub_le _ _
    _ = ‖h‖ + |bendPol a₁ a₂ b Δ h| := by rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    _ ≤ ‖h‖ + 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ * ‖h‖ := by
        gcongr; exact abs_bendPol_le _ _ _ _ _
    _ = _ := by ring

/-- `‖U′ − V′‖ ≤ t (4 M₂ ‖Δ‖ + M₃/a ‖Δ‖²)`: `box_model_fderiv_le` as an operator norm. -/
theorem norm_boxU'_sub_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) :
    ‖boxU' ψ z a t Δ - frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ‖ ≤
      t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) := by
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have := box_model_fderiv_le ha ht hat hψ1 hM₂ hψ hM₃ h
  simpa [boxU', frozenV'] using this

/-- **Item 1, `Δ`-half, headline.** In box units, off the normal axis and with
`δ = t (2 M₂ |Δ|² + M₃/(2a) |Δ|³) ≤ |Δ′|/2` (the hypothesis of `launch_lam_le`), the true and
frozen slopes `λ` are differentiable in `Δ` and their derivatives differ by
`32 (1 + |λ|) δ/|Δ′|² · (1 + 2K|Δ| + δ′) + (1 + |λ|)/|Δ′| · δ′`,
`δ′ = t (4 M₂ |Δ| + M₃/a |Δ|²)`, `K = |A₁| + 2|B| + |A₂|` the own bend's coefficients. -/
theorem box_launch_lam_fderiv_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1) (hψ0 : ψ (z, z) = 0)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0)
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2) :
    HasFDerivAt (fun Δ => cylL (boxU ψ z a t Δ)) ((lD (boxU ψ z a t Δ)).comp (boxU' ψ z a t Δ)) Δ ∧
    HasFDerivAt (fun Δ => cylL (frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ))
      ((lD (frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ)).comp
        (frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ)) Δ ∧
    ‖(lD (boxU ψ z a t Δ)).comp (boxU' ψ z a t Δ) -
        (lD (frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ)).comp
          (frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ)‖ ≤
      32 * (1 + |cylL (frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ)|) *
          (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) / (Δ 1 ^ 2 + Δ 2 ^ 2) *
          (1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖ +
            t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)) +
        (1 + |cylL (frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ)|) /
          √(Δ 1 ^ 2 + Δ 2 ^ 2) * (t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)) := by
  have hpt : (z, z) + (1 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) =
      (z, z + diagLin (boxScaleA a t) Δ) := by ext <;> simp
  have hd : DifferentiableAt ℝ ψ (z, z + diagLin (boxScaleA a t) Δ) := by
    have := hψ 1 ⟨zero_le_one, le_rfl⟩
    rw [hpt] at this
    exact this.differentiableAt (by norm_num)
  have hsv := frozen_cylS (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ
  have hrp : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))
  have hsq : √(Δ 1 ^ 2 + Δ 2 ^ 2) ^ 2 = Δ 1 ^ 2 + Δ 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hδ := box_model_le ha ht hat hψ0 hψ1 hM₂ hψ hM₃
  have h := launch_cylL_fderiv (hasFDerivAt_boxU hd) (hasFDerivAt_frozenV _ _ _ Δ)
    (hsv ▸ hrp) hδ (hsv ▸ hsmall) (norm_frozenV'_le _ _ _ Δ)
    (norm_boxU'_sub_le ha ht hat hψ1 hM₂ hψ hM₃)
  rw [hsv, hsq] at h
  exact h

end MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D
