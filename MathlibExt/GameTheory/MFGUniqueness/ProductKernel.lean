/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import MathlibExt.GameTheory.MFGUniqueness.BoundaryKernel

/-!
# Product heat kernels on `Fin d → ℝ`

A product `∏ⱼ gⱼ(xⱼ, τ)` of one-dimensional solutions of the heat equation `∂_τ g = ∂_a² g` solves
the `d`-dimensional heat equation `∂_τ f = Δf` (`prod_heat_eq`). Applied to

* the Gaussian `Γ_d(z, τ) = ∏ⱼ Γ₁(zⱼ, τ)` (`heatD`), and
* the half-space boundary kernel in direction `i`,
  `Kᵢ(z, τ) = k(-zᵢ, τ) ∏_{j ≠ i} Γ₁(zⱼ, τ)` (`kerD`), where `k = bdryK` is the one-dimensional
  boundary kernel of `BoundaryKernel.lean`,

this gives that `(x, t) ↦ Kᵢ(x - y, t - s)` solves the forward heat equation in `(x, t)` for `t > s`
(`kerD_heat_eq_shift`), in the `pderiv`/`grad`/`divergence` language of the maximum principle
(`MaxPrinciple.lean`). With `z = x - y` and `y` on the hyperplane `yᵢ = R`, `-zᵢ = R - xᵢ > 0` is
the distance of `x` to the face, so `Kᵢ ≥ 0` on the side `xᵢ < R` (`kerD_nonneg`).

This is rung V3b (part 1) of the unconditional MFG uniqueness route (`U4_SCOPE`, update section).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory Finset
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### Partial derivatives of product functions -/

/-- The partial derivative of a product of one-variable functions of the coordinates: only the
`i`-th factor is differentiated. -/
theorem pderiv_prod_apply (G G' : Fin d → ℝ → ℝ) (hG : ∀ j a, HasDerivAt (G j) (G' j a) a)
    (i : Fin d) (x : Fin d → ℝ) :
    pderiv i (fun y => ∏ j, G j (y j)) x = G' i (x i) * ∏ j ∈ univ.erase i, G j (x j) := by
  classical
  have hj : ∀ j ∈ (univ : Finset (Fin d)), HasFDerivAt (fun y : Fin d → ℝ => G j (y j))
      ((G' j (x j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x := by
    intro j _
    have h1 := (hG j (x j)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Fin d → ℝ => y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x :=
      hasFDerivAt_apply j x
    refine (h1.comp x h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [mul_comm]
  have hp := HasFDerivAt.finsetProd hj
  unfold pderiv
  rw [hp.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb
    simp [hb]
  · simp

/-- As functions: the `i`-th partial derivative of a product replaces the `i`-th factor by its
derivative. -/
theorem pderiv_prod (G G' : Fin d → ℝ → ℝ) (hG : ∀ j a, HasDerivAt (G j) (G' j a) a)
    (i : Fin d) :
    pderiv i (fun y => ∏ j, G j (y j)) =
      fun y => ∏ j, (Function.update G i (G' i)) j (y j) := by
  classical
  funext x
  rw [pderiv_prod_apply G G' hG i x, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The Laplacian of a product of one-dimensional `C²` profiles. -/
theorem laplacian_prod (G G1 G2 : Fin d → ℝ → ℝ) (h1 : ∀ j a, HasDerivAt (G j) (G1 j a) a)
    (h2 : ∀ j a, HasDerivAt (G1 j) (G2 j a) a) (x : Fin d → ℝ) :
    divergence (grad fun y => ∏ j, G j (y j)) x =
      ∑ i, G2 i (x i) * ∏ j ∈ univ.erase i, G j (x j) := by
  classical
  unfold divergence grad
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => pderiv i (fun y => ∏ j, G j (y j)) y) =
      fun y => ∏ j, (Function.update G i (G1 i)) j (y j) from pderiv_prod G G1 h1 i]
  have hU : ∀ j a, HasDerivAt ((Function.update G i (G1 i)) j)
      ((Function.update G1 i (G2 i)) j a) a := by
    intro j a
    by_cases hji : j = i
    · subst hji; simpa using h2 j a
    · simpa [Function.update_of_ne hji] using h1 j a
  rw [pderiv_prod_apply _ _ hU i x]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Products of one-dimensional heat solutions solve the heat equation.** If each profile
`gⱼ(·, τ)` has space derivatives `g1ⱼ`, `g2ⱼ` and time derivative `g2ⱼ` at `τ` (the
one-dimensional heat equation), then `∂_τ ∏ⱼ gⱼ(xⱼ, τ) = Δ ∏ⱼ gⱼ(xⱼ, τ)`. -/
theorem prod_heat_eq (g g1 g2 : Fin d → ℝ → ℝ → ℝ) (τ : ℝ)
    (h1 : ∀ j a, HasDerivAt (fun a => g j a τ) (g1 j a τ) a)
    (h2 : ∀ j a, HasDerivAt (fun a => g1 j a τ) (g2 j a τ) a)
    (ht : ∀ j a, HasDerivAt (fun τ => g j a τ) (g2 j a τ) τ) (x : Fin d → ℝ) :
    deriv (fun τ => ∏ j, g j (x j) τ) τ =
      divergence (grad fun y => ∏ j, g j (y j) τ) x := by
  classical
  have hT := HasDerivAt.fun_finsetProd (u := univ) (x := τ)
    (f := fun j τ => g j (x j) τ) (f' := fun j => g2 j (x j) τ) fun j _ => ht j (x j)
  rw [hT.deriv, laplacian_prod (fun j a => g j a τ) (fun j a => g1 j a τ) (fun j a => g2 j a τ)
    h1 h2 x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_eq_mul, mul_comm]

/-! ### The Gaussian and the half-space boundary kernel in `d` dimensions -/

/-- Space derivative of `Γ₁` as a named function. -/
noncomputable def heat1' (a τ : ℝ) : ℝ := -(a / (2 * τ)) * heat1 a τ

/-- Second space derivative (= time derivative) of `Γ₁`. -/
noncomputable def heat1'' (a τ : ℝ) : ℝ := heat1 a τ * (a ^ 2 / (4 * τ ^ 2) - (2 * τ)⁻¹)

/-- The reflected boundary kernel `a ↦ k(-a, τ)`; for `a < 0` it is the boundary kernel at
distance `-a`. -/
noncomputable def bdryKr (a τ : ℝ) : ℝ := bdryK (-a) τ

/-- Space derivative of the reflected boundary kernel. -/
noncomputable def bdryKr' (a τ : ℝ) : ℝ := -(τ⁻¹ * heat1 (-a) τ * (1 - (-a) ^ 2 / (2 * τ)))

/-- Second space derivative (= time derivative) of the reflected boundary kernel. -/
noncomputable def bdryKr'' (a τ : ℝ) : ℝ :=
  -a * heat1 (-a) τ * (τ⁻¹ * ((-a) ^ 2 / (4 * τ ^ 2) - (2 * τ)⁻¹) - (τ ^ 2)⁻¹)

lemma hasDerivAt_bdryKr (a τ : ℝ) : HasDerivAt (fun a => bdryKr a τ) (bdryKr' a τ) a := by
  have := (hasDerivAt_bdryK_space (-a) τ).comp a (hasDerivAt_neg a)
  simpa [bdryKr, bdryKr', Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using this

lemma hasDerivAt_bdryKr' (a τ : ℝ) : HasDerivAt (fun a => bdryKr' a τ) (bdryKr'' a τ) a := by
  have := ((hasDerivAt_bdryK_space2 (-a) τ).comp a (hasDerivAt_neg a)).neg
  have h : HasDerivAt (fun a => bdryKr' a τ)
      (-(-a * heat1 (-a) τ * (τ⁻¹ * ((-a) ^ 2 / (4 * τ ^ 2) - (2 * τ)⁻¹) - (τ ^ 2)⁻¹) * -1)) a :=
    this
  refine h.congr_deriv ?_
  unfold bdryKr''
  ring

lemma hasDerivAt_bdryKr_time (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => bdryKr a τ) (bdryKr'' a τ) τ := by
  have := hasDerivAt_bdryK_time (-a) hτ
  unfold bdryKr bdryKr''
  convert this using 1

/-- The `d`-dimensional Gaussian heat kernel `Γ_d(z, τ) = ∏ⱼ Γ₁(zⱼ, τ)`. -/
noncomputable def heatD (z : Fin d → ℝ) (τ : ℝ) : ℝ := ∏ j, heat1 (z j) τ

/-- The profile family of the half-space boundary kernel in direction `i`. -/
noncomputable def kerProf (i : Fin d) : Fin d → ℝ → ℝ → ℝ :=
  Function.update (fun _ => heat1) i bdryKr

/-- The half-space boundary kernel of the heat equation in direction `i`:
`Kᵢ(z, τ) = k(-zᵢ, τ) ∏_{j ≠ i} Γ₁(zⱼ, τ) = (-zᵢ/τ) Γ_d(z, τ)`. -/
noncomputable def kerD (i : Fin d) (z : Fin d → ℝ) (τ : ℝ) : ℝ := ∏ j, kerProf i j (z j) τ

lemma kerD_eq (i : Fin d) (z : Fin d → ℝ) (τ : ℝ) :
    kerD i z τ = bdryK (-z i) τ * ∏ j ∈ univ.erase i, heat1 (z j) τ := by
  classical
  unfold kerD
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp [kerProf, bdryKr]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [kerProf, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma heatD_nonneg (z : Fin d → ℝ) (τ : ℝ) : 0 ≤ heatD z τ :=
  Finset.prod_nonneg fun _ _ => heat1_nonneg _ _

/-- The boundary kernel is nonnegative on the side `zᵢ ≤ 0` (i.e. `xᵢ ≤ yᵢ = R`). -/
lemma kerD_nonneg (i : Fin d) {z : Fin d → ℝ} {τ : ℝ} (hz : z i ≤ 0) (hτ : 0 ≤ τ) :
    0 ≤ kerD i z τ := by
  rw [kerD_eq]
  exact mul_nonneg (bdryK_nonneg (by linarith) hτ)
    (Finset.prod_nonneg fun j _ => heat1_nonneg _ _)

/-- `Kᵢ = (-zᵢ/τ) Γ_d`. -/
lemma kerD_eq_mul_heatD (i : Fin d) (z : Fin d → ℝ) (τ : ℝ) :
    kerD i z τ = -z i * τ⁻¹ * heatD z τ := by
  classical
  rw [kerD_eq, heatD, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  unfold bdryK heat1
  simp only [neg_sq]
  ring

/-! ### The heat equations -/

lemma hasDerivAt_heat1_space' (a τ : ℝ) : HasDerivAt (fun a => heat1 a τ) (heat1' a τ) a :=
  hasDerivAt_heat1_space a τ

lemma hasDerivAt_heat1'_space (a τ : ℝ) : HasDerivAt (fun a => heat1' a τ) (heat1'' a τ) a :=
  hasDerivAt_heat1_space2 a τ

/-- `Γ_d` solves the heat equation `∂_τ Γ_d = Δ_z Γ_d` for `τ > 0`. -/
theorem heatD_heat_eq (z : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun τ => heatD z τ) τ = divergence (grad fun y => heatD y τ) z := by
  exact prod_heat_eq (fun _ => heat1) (fun _ => heat1') (fun _ => heat1'') τ
    (fun _ a => hasDerivAt_heat1_space' a τ) (fun _ a => hasDerivAt_heat1'_space a τ)
    (fun _ a => hasDerivAt_heat1_time a hτ) z

/-- The space/time derivative families of the profiles of `Kᵢ`. -/
noncomputable def kerProf' (i : Fin d) : Fin d → ℝ → ℝ → ℝ :=
  Function.update (fun _ => heat1') i bdryKr'

noncomputable def kerProf'' (i : Fin d) : Fin d → ℝ → ℝ → ℝ :=
  Function.update (fun _ => heat1'') i bdryKr''

lemma kerProf_space (i j : Fin d) (a τ : ℝ) :
    HasDerivAt (fun a => kerProf i j a τ) (kerProf' i j a τ) a := by
  by_cases h : j = i
  · subst h; simp only [kerProf, kerProf', Function.update_self]; exact hasDerivAt_bdryKr a τ
  · simp only [kerProf, kerProf', Function.update_of_ne h]; exact hasDerivAt_heat1_space' a τ

lemma kerProf'_space (i j : Fin d) (a τ : ℝ) :
    HasDerivAt (fun a => kerProf' i j a τ) (kerProf'' i j a τ) a := by
  by_cases h : j = i
  · subst h; simp only [kerProf', kerProf'', Function.update_self]; exact hasDerivAt_bdryKr' a τ
  · simp only [kerProf', kerProf'', Function.update_of_ne h]; exact hasDerivAt_heat1'_space a τ

lemma kerProf_time (i j : Fin d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => kerProf i j a τ) (kerProf'' i j a τ) τ := by
  by_cases h : j = i
  · subst h; simp only [kerProf, kerProf'', Function.update_self]; exact hasDerivAt_bdryKr_time a hτ
  · simp only [kerProf, kerProf'', Function.update_of_ne h]; exact hasDerivAt_heat1_time a hτ

/-- `Kᵢ` solves the heat equation `∂_τ Kᵢ = Δ_z Kᵢ` for `τ > 0`. -/
theorem kerD_heat_eq (i : Fin d) (z : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun τ => kerD i z τ) τ = divergence (grad fun y => kerD i y τ) z :=
  prod_heat_eq (kerProf i) (kerProf' i) (kerProf'' i) τ (fun j a => kerProf_space i j a τ)
    (fun j a => kerProf'_space i j a τ) (fun j a => kerProf_time i j a hτ) z

/-- **Heat equation in the physical variables.** For fixed `(y, s)`, the function
`(x, t) ↦ Kᵢ(x - y, t - s)` solves `∂ₜ w = Δₓ w` at every `t > s`. -/
theorem kerD_heat_eq_shift (i : Fin d) (y : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) {t : ℝ}
    (hts : s < t) :
    deriv (fun t => kerD i (x - y) (t - s)) t =
      divergence (grad fun x' => kerD i (x' - y) (t - s)) x := by
  have hτ : 0 < t - s := sub_pos.mpr hts
  -- the shifted profiles
  have key := prod_heat_eq (fun j a τ => kerProf i j (a - y j) (τ - s))
    (fun j a τ => kerProf' i j (a - y j) (τ - s)) (fun j a τ => kerProf'' i j (a - y j) (τ - s)) t
    (fun j a => (kerProf_space i j (a - y j) (t - s)).comp_sub_const a (y j))
    (fun j a => (kerProf'_space i j (a - y j) (t - s)).comp_sub_const a (y j))
    (fun j a => (kerProf_time i j (a - y j) hτ).comp_sub_const t s) x
  simpa [kerD] using key

/-- The same for the Gaussian. -/
theorem heatD_heat_eq_shift (y : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) {t : ℝ} (hts : s < t) :
    deriv (fun t => heatD (x - y) (t - s)) t =
      divergence (grad fun x' => heatD (x' - y) (t - s)) x := by
  have hτ : 0 < t - s := sub_pos.mpr hts
  have key := prod_heat_eq (fun j a τ => heat1 (a - y j) (τ - s))
    (fun j a τ => heat1' (a - y j) (τ - s)) (fun j a τ => heat1'' (a - y j) (τ - s)) t
    (fun j a => (hasDerivAt_heat1_space' (a - y j) (t - s)).comp_sub_const a (y j))
    (fun j a => (hasDerivAt_heat1'_space (a - y j) (t - s)).comp_sub_const a (y j))
    (fun j a => (hasDerivAt_heat1_time (a - y j) hτ).comp_sub_const t s) x
  simpa [heatD] using key

end MathlibExt.GameTheory.MFGUniqueness
