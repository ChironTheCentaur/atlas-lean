/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D

/-!
# The derivative of the inverse cap chart (`BR-13`, piece `A4`)

`unchart h c ζ = (√h ζ₀, √h ζ₁, √(arg ζ))` with `arg ζ = 2 h ζ₂ + c² - h (ζ₀² + ζ₁²)`.
Where `arg ζ > 0`:

* `hasFDerivAt_unchart`, `contDiffAt_one_unchart`: its derivative is `unchartD h c ζ`, with rows
  `√h e₀*`, `√h e₁*`, `h (-ζ₀, -ζ₁, 1) / √(arg ζ)`;
* `inner_unchart_unchartD`: `⟪unchart h c ζ, unchartD h c ζ v⟫ = h v₂` (for `0 ≤ h`);
* `norm_unchartD_le`: if `0 < h`, `0 < m ≤ (unchart h c ζ) 2` and `‖unchart h c ζ‖ ≤ R`,
  then `‖unchartD h c ζ‖ ≤ √h (1 + (√h + R) / m)` (no upper bound on `h` is needed).
-/

@[expose] public section

open Set Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D

open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The argument of the square root in `unchart`. -/
def argU (h c : ℝ) (ζ : E3) : ℝ := 2 * h * ζ 2 + c ^ 2 - h * tanSq ζ

/-- The tangential projection `v ↦ (v₀, v₁, 0)`. -/
def tanP : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1)

/-- The derivative of `argU`: `v ↦ h (2 v₂ - 2 ζ₀ v₀ - 2 ζ₁ v₁)`. -/
def argD (h : ℝ) (ζ : E3) : E3 →L[ℝ] ℝ :=
  h • ((2 : ℝ) • EuclideanSpace.proj (2 : Fin 3) - (2 * ζ 0) • EuclideanSpace.proj (0 : Fin 3) -
    (2 * ζ 1) • EuclideanSpace.proj (1 : Fin 3))

/-- **The derivative of the inverse chart**: rows `√h e₀*`, `√h e₁*`,
`h (-ζ₀, -ζ₁, 1) / √(arg ζ)`. -/
def unchartD (h c : ℝ) (ζ : E3) : E3 →L[ℝ] E3 :=
  √h • tanP + (1 / (2 * √(argU h c ζ))) • (argD h ζ).smulRight (EuclideanSpace.single 2 1)

@[simp] theorem tanP_apply (v : E3) (i : Fin 3) :
    tanP v i = if i = 2 then 0 else v i := by
  fin_cases i <;> simp [tanP]

theorem argD_apply (h : ℝ) (ζ v : E3) :
    argD h ζ v = h * (2 * v 2 - 2 * ζ 0 * v 0 - 2 * ζ 1 * v 1) := by
  simp [argD]

theorem unchartD_apply (h c : ℝ) (ζ v : E3) :
    unchartD h c ζ v = √h • tanP v +
      (h * (v 2 - ζ 0 * v 0 - ζ 1 * v 1) / √(argU h c ζ)) • EuclideanSpace.single 2 1 := by
  simp only [unchartD, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, argD_apply, smul_smul]
  congr 2
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem unchart_eq (h c : ℝ) (ζ : E3) :
    unchart h c ζ = √h • tanP ζ + √(argU h c ζ) • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [unchart, argU]

theorem hasFDerivAt_argU (h c : ℝ) (ζ : E3) : HasFDerivAt (argU h c) (argD h ζ) ζ := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun x : E3 => x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) ζ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).hasFDerivAt
  have h1 := (((hp 2).const_mul (2 * h)).add_const (c ^ 2)).sub
    ((((hp 0).pow 2).add ((hp 1).pow 2)).const_mul h)
  have e : argU h c = (fun x : E3 => 2 * h * x 2 + c ^ 2) -
      fun y => h * ((fun x : E3 => x 0 ^ 2) + fun x : E3 => x 1 ^ 2) y := by
    funext x; simp [argU, tanSq]
  rw [e]
  refine h1.congr_fderiv ?_
  ext v
  simp [argD_apply]
  ring

/-- **The derivative of `unchart`** where the square root is positive. -/
theorem hasFDerivAt_unchart {h c : ℝ} {ζ : E3} (hζ : 0 < argU h c ζ) :
    HasFDerivAt (unchart h c) (unchartD h c ζ) ζ := by
  have h1 : HasFDerivAt (fun x : E3 => √h • tanP x) (√h • tanP) ζ :=
    (tanP.hasFDerivAt).const_smul √h
  have h2 : HasFDerivAt (fun x : E3 => √(argU h c x))
      ((1 / (2 * √(argU h c ζ))) • argD h ζ) ζ :=
    (Real.hasDerivAt_sqrt hζ.ne').comp_hasFDerivAt ζ (hasFDerivAt_argU h c ζ)
  have h3 := h1.add (h2.smul_const (EuclideanSpace.single 2 1 : E3))
  have e : unchart h c = fun x => √h • tanP x + √(argU h c x) • EuclideanSpace.single 2 1 :=
    funext (unchart_eq h c)
  rw [e]
  refine h3.congr_fderiv ?_
  ext v i
  simp [unchartD, ContinuousLinearMap.smulRight_apply, smul_smul]

/-- `unchart` is `C¹` where the square root is positive. -/
theorem contDiffAt_one_unchart {h c : ℝ} {ζ : E3} (hζ : 0 < argU h c ζ) :
    ContDiffAt ℝ 1 (unchart h c) ζ := by
  have hp : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun x : E3 => x i) ζ := fun i => by fun_prop
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simpa [unchart] using contDiffAt_const.mul (hp 0)
  · simpa [unchart] using contDiffAt_const.mul (hp 1)
  · have h1 : ContDiffAt ℝ 1 (fun x : E3 => 2 * h * x 2 + c ^ 2 - h * tanSq x) ζ := by
      unfold tanSq; fun_prop
    simpa [unchart] using h1.sqrt hζ.ne'

/-- **The cancellation**: `⟪unchart ζ, unchartD ζ v⟫ = h v₂`. -/
theorem inner_unchart_unchartD {h c : ℝ} (hh : 0 ≤ h) {ζ : E3} (hζ : 0 < argU h c ζ) (v : E3) :
    inner ℝ (unchart h c ζ) (unchartD h c ζ v) = h * v 2 := by
  have hs : √(argU h c ζ) ≠ 0 := (Real.sqrt_pos.2 hζ).ne'
  have hh2 : √h * √h = h := Real.mul_self_sqrt hh
  have q0 : unchart h c ζ 0 = √h * ζ 0 := by simp [unchart]
  have q1 : unchart h c ζ 1 = √h * ζ 1 := by simp [unchart]
  have q2 : unchart h c ζ 2 = √(argU h c ζ) := by simp [unchart, argU]
  rw [unchartD_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, q0, q1, q2,
    PiLp.add_apply, PiLp.smul_apply, tanP_apply, PiLp.single_apply, smul_eq_mul]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_one, zero_add]
  field_simp
  linear_combination (v 0 * ζ 0 + v 1 * ζ 1) * hh2

/-- **The norm bound** near a cap: `‖unchartD‖ ≤ √h (1 + (√h + R) / m)`. -/
theorem norm_unchartD_le {h c m R : ℝ} (hh : 0 < h) (hm : 0 < m) {ζ : E3}
    (hq : m ≤ unchart h c ζ 2) (hR : ‖unchart h c ζ‖ ≤ R) :
    ‖unchartD h c ζ‖ ≤ √h * (1 + (√h + R) / m) := by
  have hq2 : unchart h c ζ 2 = √(argU h c ζ) := by simp [unchart, argU]
  have hsa : m ≤ √(argU h c ζ) := hq2 ▸ hq
  have hsa0 : 0 < √(argU h c ζ) := hm.trans_le hsa
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hh2 : √h * √h = h := Real.mul_self_sqrt hh.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv2 : |v 2| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 2
  have htan : ‖tanP v‖ ≤ ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_three, tanP_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Real.norm_eq_abs, sq_abs]
    norm_num
    positivity
  -- the tangential part of `q` against `v`
  have hqt : |√h * (ζ 0 * v 0 + ζ 1 * v 1)| ≤ R * ‖v‖ := by
    have e : √h * (ζ 0 * v 0 + ζ 1 * v 1) = inner ℝ (unchart h c ζ) (tanP v) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      simp [unchart]; ring
    rw [e]
    calc |inner ℝ (unchart h c ζ) (tanP v)| ≤ ‖unchart h c ζ‖ * ‖tanP v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ R * ‖v‖ := by gcongr
  have hthird : |h * (v 2 - ζ 0 * v 0 - ζ 1 * v 1)| ≤ √h * (√h + R) * ‖v‖ := by
    have e : h * (v 2 - ζ 0 * v 0 - ζ 1 * v 1) =
        h * v 2 - √h * (√h * (ζ 0 * v 0 + ζ 1 * v 1)) := by
      linear_combination (ζ 0 * v 0 + ζ 1 * v 1) * hh2
    rw [e]
    calc |h * v 2 - √h * (√h * (ζ 0 * v 0 + ζ 1 * v 1))|
        ≤ |h * v 2| + |√h * (√h * (ζ 0 * v 0 + ζ 1 * v 1))| := abs_sub _ _
      _ = h * |v 2| + √h * |√h * (ζ 0 * v 0 + ζ 1 * v 1)| := by
          rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_pos hs]
      _ ≤ h * ‖v‖ + √h * (R * ‖v‖) := by gcongr
      _ = √h * (√h + R) * ‖v‖ := by linear_combination (-‖v‖) * hh2
  rw [unchartD_apply]
  calc ‖√h • tanP v + (h * (v 2 - ζ 0 * v 0 - ζ 1 * v 1) / √(argU h c ζ)) •
        (EuclideanSpace.single 2 1 : E3)‖
      ≤ ‖√h • tanP v‖ + ‖(h * (v 2 - ζ 0 * v 0 - ζ 1 * v 1) / √(argU h c ζ)) •
        (EuclideanSpace.single 2 1 : E3)‖ := norm_add_le _ _
    _ = √h * ‖tanP v‖ + |h * (v 2 - ζ 0 * v 0 - ζ 1 * v 1)| / √(argU h c ζ) := by
        rw [norm_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg hs.le, Real.norm_eq_abs, abs_div, abs_of_pos hsa0]
    _ ≤ √h * ‖v‖ + √h * (√h + R) * ‖v‖ / m := by
        gcongr
    _ = √h * (1 + (√h + R) / m) * ‖v‖ := by field_simp

end MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D
