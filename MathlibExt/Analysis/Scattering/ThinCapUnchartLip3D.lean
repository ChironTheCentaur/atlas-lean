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

For the cap point `capZ O x₁ d h c ζ = O⁻¹ (unchart h c ζ) - d x₁` (`unZ` of
`ThinCapDifferenceKernel3D`), with `‖x₁‖ = ρ > 0`, `O x₁ = ρ e₂`, `0 < d ≤ 1`, `0 < h ≤ 1` and
`‖capZ ζ - x₁‖ ≤ ρ/4`: `cap_upper` (G1), `capZ_good` (G2), `capZ_deriv` (G3: derivative `capZD`,
`C¹`, `‖capZD‖ ≤ √h (7 + 2/ρ)`, cancellation), `capZ_pair` (G4) and `continuous_capZ` (G5).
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

/-! ## The cap point `Z ζ = O⁻¹ (unchart h c ζ) - d x₁` -/

section Cap

variable {O : E3 ≃ₗᵢ[ℝ] E3} {x₁ : E3} {ρ d h c : ℝ}

/-- The point of the cap at a chart point (`unZ` of `ThinCapDifferenceKernel3D`, by `rfl`). -/
def capZ (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d h c : ℝ) (ζ : E3) : E3 :=
  O.symm (unchart h c ζ) - d • x₁

/-- Its derivative. -/
def capZD (O : E3 ≃ₗᵢ[ℝ] E3) (h c : ℝ) (ζ : E3) : E3 →L[ℝ] E3 :=
  O.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (unchartD h c ζ)

theorem capZD_apply (O : E3 ≃ₗᵢ[ℝ] E3) (h c : ℝ) (ζ v : E3) :
    capZD O h c ζ v = O.symm (unchartD h c ζ v) := rfl

theorem norm_capZD_apply (O : E3 ≃ₗᵢ[ℝ] E3) (h c : ℝ) (ζ v : E3) :
    ‖capZD O h c ζ v‖ = ‖unchartD h c ζ v‖ := by
  rw [capZD_apply, LinearIsometryEquiv.norm_map]

theorem capZ_add (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d h c : ℝ) (ζ : E3) :
    capZ O x₁ d h c ζ + d • x₁ = O.symm (unchart h c ζ) := by
  simp [capZ]

/-- **(G1)** Near `x₁` the lifted point is in the upper region, at height `≥ ρ/2`. -/
theorem cap_upper (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ) (hO : O x₁ = ρ • EuclideanSpace.single 2 1)
    (hd : 0 < d) (hd1 : d ≤ 1) {z : E3} (hz : ‖z - x₁‖ ≤ ρ / 4) :
    ρ / 2 ≤ O (z + d • x₁) 2 ∧ ‖O (z + d • x₁)‖ ≤ 3 * ρ := by
  have e : O (z + d • x₁) = O (z - x₁) + (1 + d) • O x₁ := by
    rw [← map_smul, ← map_add]; congr 1; module
  have h2 : |O (z - x₁) 2| ≤ ρ / 4 :=
    calc |O (z - x₁) 2| ≤ ‖O (z - x₁)‖ := by simpa using PiLp.norm_apply_le (O (z - x₁)) 2
      _ = ‖z - x₁‖ := O.norm_map _
      _ ≤ ρ / 4 := hz
  have h3 : O x₁ 2 = ρ := by rw [hO]; simp
  refine ⟨?_, ?_⟩
  · rw [e]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h3]
    nlinarith [(abs_le.1 h2).1]
  · rw [O.norm_map]
    calc ‖z + d • x₁‖ = ‖(z - x₁) + (1 + d) • x₁‖ := by congr 1; module
      _ ≤ ‖z - x₁‖ + (1 + d) * ‖x₁‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      _ ≤ 3 * ρ := by rw [hx]; nlinarith

/-- **(G2)** Near `x₁` the chart point is good: `arg > 0`, height `≥ ρ/2`, size `≤ 3ρ`, and the
chart inverts `capZ`. -/
theorem capZ_good (hh : 0 < h) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ)
    (hO : O x₁ = ρ • EuclideanSpace.single 2 1) (hd : 0 < d) (hd1 : d ≤ 1) {ζ : E3}
    (hζ : ‖capZ O x₁ d h c ζ - x₁‖ ≤ ρ / 4) :
    0 < argU h c ζ ∧ ρ / 2 ≤ unchart h c ζ 2 ∧ ‖unchart h c ζ‖ ≤ 3 * ρ ∧
      O (capZ O x₁ d h c ζ + d • x₁) = unchart h c ζ ∧
      chart h c (O (capZ O x₁ d h c ζ + d • x₁)) = ζ := by
  have e : O (capZ O x₁ d h c ζ + d • x₁) = unchart h c ζ := by
    rw [capZ_add, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨h1, h2⟩ := cap_upper hρ hx hO hd hd1 hζ
  rw [e] at h1 h2
  have hq2 : unchart h c ζ 2 = √(argU h c ζ) := by simp [unchart, argU]
  have hpos : 0 < unchart h c ζ 2 := by linarith
  refine ⟨?_, h1, h2, e, ?_⟩
  · rw [hq2] at hpos; exact Real.sqrt_pos.1 hpos
  · rw [e]; exact chart_unchart hh hpos

theorem hasFDerivAt_capZ {ζ : E3} (hA : 0 < argU h c ζ) :
    HasFDerivAt (capZ O x₁ d h c) (capZD O h c ζ) ζ :=
  ((O.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp ζ
    (hasFDerivAt_unchart hA)).sub_const (d • x₁)

theorem contDiffAt_one_capZ {ζ : E3} (hA : 0 < argU h c ζ) :
    ContDiffAt ℝ 1 (capZ O x₁ d h c) ζ :=
  (O.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp ζ
    (contDiffAt_one_unchart hA)).sub contDiffAt_const

theorem norm_capZD_le' {m R : ℝ} (hh : 0 < h) (hm : 0 < m) {ζ : E3}
    (hq : m ≤ unchart h c ζ 2) (hR : ‖unchart h c ζ‖ ≤ R) :
    ‖capZD O h c ζ‖ ≤ √h * (1 + (√h + R) / m) := by
  have hb := norm_unchartD_le hh hm hq hR
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) fun v => ?_
  rw [norm_capZD_apply]
  exact (ContinuousLinearMap.le_opNorm _ v).trans (by gcongr)

theorem inner_capZ_capZD (hh : 0 ≤ h) {ζ : E3} (hA : 0 < argU h c ζ) (v : E3) :
    inner ℝ (capZ O x₁ d h c ζ + d • x₁) (capZD O h c ζ v) = h * v 2 := by
  rw [capZ_add, capZD_apply, LinearIsometryEquiv.inner_map_map]
  exact inner_unchart_unchartD hh hA v

/-- **(G3)** Derivative, `C¹`, the norm bound `√h (7 + 2/ρ)` and the cancellation for `capZ`
near `x₁`. -/
theorem capZ_deriv (hh : 0 < h) (hh1 : h ≤ 1) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ)
    (hO : O x₁ = ρ • EuclideanSpace.single 2 1) (hd : 0 < d) (hd1 : d ≤ 1) {ζ : E3}
    (hζ : ‖capZ O x₁ d h c ζ - x₁‖ ≤ ρ / 4) :
    HasFDerivAt (capZ O x₁ d h c) (capZD O h c ζ) ζ ∧ ContDiffAt ℝ 1 (capZ O x₁ d h c) ζ ∧
      ‖capZD O h c ζ‖ ≤ √h * (7 + 2 / ρ) ∧
      ∀ v : E3, inner ℝ (capZ O x₁ d h c ζ + d • x₁) (capZD O h c ζ v) = h * v 2 := by
  obtain ⟨hA, h1, h2, -, -⟩ := capZ_good (c := c) hh hρ hx hO hd hd1 hζ
  refine ⟨hasFDerivAt_capZ hA, contDiffAt_one_capZ hA, ?_, inner_capZ_capZD hh.le hA⟩
  refine (norm_capZD_le' hh (by positivity) h1 h2).trans ?_
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have e : (√h + 3 * ρ) / (ρ / 2) = 2 * √h / ρ + 6 := by field_simp; ring
  have : 2 * √h / ρ ≤ 2 / ρ := by gcongr; linarith
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [e]; linarith

/-- **(G4)** The pair map `(v, v') ↦ (DZ ζ v, DZ ζ' v')`: its norm, and the cancellation of its
difference against `z + d x₁`. -/
theorem capZ_pair (hh : 0 < h) (hh1 : h ≤ 1) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ)
    (hO : O x₁ = ρ • EuclideanSpace.single 2 1) (hd : 0 < d) (hd1 : d ≤ 1) {ζ ζ' : E3}
    (hζ : ‖capZ O x₁ d h c ζ - x₁‖ ≤ ρ / 4) (hζ' : ‖capZ O x₁ d h c ζ' - x₁‖ ≤ ρ / 4) :
    ‖(capZD O h c ζ).prodMap (capZD O h c ζ')‖ ≤ √h * (7 + 2 / ρ) ∧
      ∀ v : E3 × E3, |inner ℝ (capZ O x₁ d h c ζ + d • x₁)
        ((ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)
          ((capZD O h c ζ).prodMap (capZD O h c ζ') v))| ≤
        (2 * h + ‖capZ O x₁ d h c ζ' - capZ O x₁ d h c ζ‖ * (√h * (7 + 2 / ρ))) * ‖v‖ := by
  obtain ⟨-, -, hB, hI⟩ := capZ_deriv (c := c) hh hh1 hρ hx hO hd hd1 hζ
  obtain ⟨-, -, hB', hI'⟩ := capZ_deriv (c := c) hh hh1 hρ hx hO hd hd1 hζ'
  set B := √h * (7 + 2 / ρ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have pm : ∀ w : E3 × E3, (capZD O h c ζ).prodMap (capZD O h c ζ') w =
      (capZD O h c ζ w.1, capZD O h c ζ' w.2) := fun _ => rfl
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hB0 fun v => ?_, fun v => ?_⟩
  · rw [pm]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact ((capZD O h c ζ).le_opNorm v.1).trans
        (mul_le_mul hB (norm_fst_le v) (norm_nonneg _) hB0)
    · exact ((capZD O h c ζ').le_opNorm v.2).trans
        (mul_le_mul hB' (norm_snd_le v) (norm_nonneg _) hB0)
  · set z := capZ O x₁ d h c ζ
    set y := capZ O x₁ d h c ζ'
    have hv1 : |v.1 2| ≤ ‖v‖ := by
      simpa using (PiLp.norm_apply_le v.1 2).trans (norm_fst_le v)
    have hv2 : |v.2 2| ≤ ‖v‖ := by
      simpa using (PiLp.norm_apply_le v.2 2).trans (norm_snd_le v)
    have e : inner ℝ (z + d • x₁) ((ContinuousLinearMap.snd ℝ E3 E3 -
        ContinuousLinearMap.fst ℝ E3 E3) ((capZD O h c ζ).prodMap (capZD O h c ζ') v)) =
        h * v.2 2 - inner ℝ (y - z) (capZD O h c ζ' v.2) - h * v.1 2 := by
      have hz : z + d • x₁ = (y + d • x₁) - (y - z) := by abel
      simp only [sub_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', pm,
        inner_sub_right]
      rw [hI v.1, hz, inner_sub_left, hI' v.2]
    have hyz : |inner ℝ (y - z) (capZD O h c ζ' v.2)| ≤ ‖y - z‖ * (B * ‖v‖) :=
      (abs_real_inner_le_norm _ _).trans (by
        gcongr
        exact ((capZD O h c ζ').le_opNorm v.2).trans
          (mul_le_mul hB' (norm_snd_le v) (norm_nonneg _) hB0))
    rw [e]
    calc |h * v.2 2 - inner ℝ (y - z) (capZD O h c ζ' v.2) - h * v.1 2|
        ≤ |h * v.2 2| + |inner ℝ (y - z) (capZD O h c ζ' v.2)| + |h * v.1 2| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ h * ‖v‖ + ‖y - z‖ * (B * ‖v‖) + h * ‖v‖ := by
          rw [abs_mul, abs_mul, abs_of_pos hh]
          gcongr
      _ = (2 * h + ‖y - z‖ * B) * ‖v‖ := by ring

theorem continuous_unchart (h c : ℝ) : Continuous (unchart h c) := by
  have e : unchart h c = fun x => √h • tanP x + √(argU h c x) • EuclideanSpace.single 2 1 :=
    funext (unchart_eq h c)
  have hA : Continuous (argU h c) := by unfold argU tanSq; fun_prop
  rw [e]
  exact (tanP.continuous.const_smul √h).add
    ((Real.continuous_sqrt.comp hA).smul (continuous_const (y := (EuclideanSpace.single 2 1 : E3))))

/-- **(G5)** `capZ` is continuous everywhere. -/
theorem continuous_capZ (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d h c : ℝ) :
    Continuous (capZ O x₁ d h c) :=
  (O.symm.continuous.comp (continuous_unchart h c)).sub continuous_const

end Cap

end MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D
