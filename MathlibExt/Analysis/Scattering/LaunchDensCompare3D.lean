/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxModelOwnBend3D

/-!
# The launch density's Jacobian factor in box units (rung K2B-4c, step 3, item 2)

`launchDens` carries `|det e′(ψ y)|`, and `e′(ψ y) = (∂_y ψ)⁻¹` (`det_fderiv_inv_mul`). The frozen
model's inverse is the shear `frozenPsi`, of determinant `1`. In box units
(`y = z + diag(s) Δ`, `s = (a t², t, t)`) `box_model_fderiv_le` gives
`diag(s)⁻¹ ∂_yψ diag(s) = (I − e₀ ⊗ Dbend(Δ)) + O(ε)`, `ε = t (4 M₂ |Δ| + M₃/a |Δ|²)`, so

* `abs_det3_sub_le`: on `3 × 3` real matrices, entries `≤ m` and entrywise differences `≤ ε` give
  `|det A − det B| ≤ 18 m² ε`;
* `det_boxJacMat`: the box-unit matrix `diag(s)⁻¹ [∂_yψ] diag(s)` has the determinant of `∂_yψ`;
* `det_modelMat`: the shear model has determinant `1`;
* `box_det_sub_le` (headline): `|det ∂_yψ(z, z + diag(s)Δ) − 1| ≤ 18 (1 + 2K|Δ| + ε)² ε`,
  `K = |A₁| + 2|B| + |A₂|` for the own-bend coefficients.
* `det_fderiv_inv_mul`: from `e ∘ ψ_z = id` near `y`, `det e′(ψ_z y) · det ∂ψ_z(y) = 1`.

So `|det e′(ψ y)|` is `1 + O(ε)` relative, with `ε = O(t|Δ|)` (times a polynomial in `|Δ|`):
no steep-endpoint factor in this factor (unlike `λ` and `s²`, `LaunchCoordCompare3D`).
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB bendPol
  box_model_fderiv_le fderiv_bendQ_apply)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchDensCompare3D

/-! ## Determinant of a `3 × 3` matrix is Lipschitz on bounded entries -/

theorem abs_mul3_sub_le {a b c a' b' c' m ε : ℝ} (hm : 0 ≤ m)
    (hb : |b| ≤ m) (hc : |c| ≤ m) (ha' : |a'| ≤ m) (hb' : |b'| ≤ m)
    (hda : |a - a'| ≤ ε) (hdb : |b - b'| ≤ ε) (hdc : |c - c'| ≤ ε) :
    |a * b * c - a' * b' * c'| ≤ 3 * m ^ 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hda
  have key : a * b * c - a' * b' * c' =
      (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') := by ring
  rw [key]
  calc _ ≤ |(a - a') * b * c| + |a' * (b - b') * c| + |a' * b' * (c - c')| :=
        abs_add_three _ _ _
    _ = |a - a'| * |b| * |c| + |a'| * |b - b'| * |c| + |a'| * |b'| * |c - c'| := by
        simp only [abs_mul]
    _ ≤ ε * m * m + m * ε * m + m * m * ε := by gcongr
    _ = _ := by ring

/-- **`det` is Lipschitz on `3 × 3` matrices with bounded entries:** `|A i j|, |B i j| ≤ m` and
`|A i j − B i j| ≤ ε` give `|det A − det B| ≤ 18 m² ε`. -/
theorem abs_det3_sub_le {A B : Matrix (Fin 3) (Fin 3) ℝ} {m ε : ℝ} (hm : 0 ≤ m)
    (hA : ∀ i j, |A i j| ≤ m) (hB : ∀ i j, |B i j| ≤ m) (hAB : ∀ i j, |A i j - B i j| ≤ ε) :
    |A.det - B.det| ≤ 18 * m ^ 2 * ε := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  have t := fun (i j k l p q : Fin 3) =>
    abs_mul3_sub_le hm (hA k l) (hA p q) (hB i j) (hB k l) (hAB i j) (hAB k l) (hAB p q)
  have key : A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 -
      (B 0 0 * B 1 1 * B 2 2 - B 0 0 * B 1 2 * B 2 1 - B 0 1 * B 1 0 * B 2 2 +
      B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 1 0 * B 2 1 - B 0 2 * B 1 1 * B 2 0) =
      (A 0 0 * A 1 1 * A 2 2 - B 0 0 * B 1 1 * B 2 2) -
      (A 0 0 * A 1 2 * A 2 1 - B 0 0 * B 1 2 * B 2 1) -
      (A 0 1 * A 1 0 * A 2 2 - B 0 1 * B 1 0 * B 2 2) +
      (A 0 1 * A 1 2 * A 2 0 - B 0 1 * B 1 2 * B 2 0) +
      (A 0 2 * A 1 0 * A 2 1 - B 0 2 * B 1 0 * B 2 1) -
      (A 0 2 * A 1 1 * A 2 0 - B 0 2 * B 1 1 * B 2 0) := by ring
  rw [key]
  have h1 := t 0 0 1 1 2 2
  have h2 := t 0 0 1 2 2 1
  have h3 := t 0 1 1 0 2 2
  have h4 := t 0 1 1 2 2 0
  have h5 := t 0 2 1 0 2 1
  have h6 := t 0 2 1 1 2 0
  set X1 := A 0 0 * A 1 1 * A 2 2 - B 0 0 * B 1 1 * B 2 2
  set X2 := A 0 0 * A 1 2 * A 2 1 - B 0 0 * B 1 2 * B 2 1
  set X3 := A 0 1 * A 1 0 * A 2 2 - B 0 1 * B 1 0 * B 2 2
  set X4 := A 0 1 * A 1 2 * A 2 0 - B 0 1 * B 1 2 * B 2 0
  set X5 := A 0 2 * A 1 0 * A 2 1 - B 0 2 * B 1 0 * B 2 1
  set X6 := A 0 2 * A 1 1 * A 2 0 - B 0 2 * B 1 1 * B 2 0
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-! ## The box-unit Jacobian matrix -/

/-- The box-unit matrix of `∂_yψ(z, z + diag(s)Δ)`: column `j` is
`diag(s)⁻¹ ∂ψ (0, diag(s) e_j)`. -/
def boxJacMat (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => diagLin (fun k => (boxScaleA a t k)⁻¹)
    (fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)
      ((0 : E3), diagLin (boxScaleA a t) (EuclideanSpace.single j 1))) i

/-- The shear model `h ↦ h − Dbend(Δ)h e₀` as a matrix. -/
def modelMat (a₁ a₂ b : ℝ) (Δ : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    (EuclideanSpace.single j (1 : ℝ) - bendPol a₁ a₂ b Δ (EuclideanSpace.single j 1) • e0) i

theorem diagLin_single (d : Fin 3 → ℝ) (j : Fin 3) :
    diagLin d (EuclideanSpace.single j 1) = d j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [diagLin_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The `y`-derivative of `ψ` at `p`, as a continuous linear map. -/
def dY (ψ : E3 × E3 → E3) (p : E3 × E3) : E3 →L[ℝ] E3 :=
  (fderiv ℝ ψ p).comp (ContinuousLinearMap.inr ℝ E3 E3)

theorem boxScaleA_ne {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (i : Fin 3) : boxScaleA a t i ≠ 0 := by
  fin_cases i <;> simp [boxScaleA, ha.ne', ht.ne']

/-- **The box-unit matrix has the determinant of `∂_yψ`** (conjugation by `diag(s)`). -/
theorem det_boxJacMat (ψ : E3 × E3 → E3) (z : E3) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (Δ : E3) :
    (boxJacMat ψ z a t Δ).det =
      LinearMap.det (dY ψ (z, z + diagLin (boxScaleA a t) Δ) : E3 →ₗ[ℝ] E3) := by
  set s := boxScaleA a t
  set P := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (dY ψ (z, z + diagLin s Δ) : E3 →ₗ[ℝ] E3)
  have hM : boxJacMat ψ z a t Δ =
      Matrix.diagonal (fun k => (s k)⁻¹) * P * Matrix.diagonal s := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [boxJacMat, P, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, diagLin_apply, diagLin_single]
    have : ((0 : E3), s j • EuclideanSpace.single j (1 : ℝ)) =
        s j • ((0 : E3), EuclideanSpace.single j (1 : ℝ)) := by simp
    rw [this, map_smul]
    simp [s, dY, EuclideanSpace.basisFun_repr]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    LinearMap.det_toMatrix]
  have hne : ∀ k, s k ≠ 0 := boxScaleA_ne ha ht
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  field_simp [hne 0, hne 1, hne 2]

/-- **The shear model has determinant `1`.** -/
theorem det_modelMat (a₁ a₂ b : ℝ) (Δ : E3) : (modelMat a₁ a₂ b Δ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [modelMat, e0, bendPol]

theorem abs_modelMat_le (a₁ a₂ b : ℝ) (Δ : E3) (i j : Fin 3) :
    |modelMat a₁ a₂ b Δ i j| ≤ 1 + 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by
  have h1 : |Δ 1| ≤ ‖Δ‖ := by simpa using PiLp.norm_apply_le Δ 1
  have h2 : |Δ 2| ≤ ‖Δ‖ := by simpa using PiLp.norm_apply_le Δ 2
  have hn := norm_nonneg Δ
  have hA1 := abs_nonneg a₁
  have hA2 := abs_nonneg a₂
  have hB := abs_nonneg b
  have p1 : |2 * a₁ * Δ 1 + 2 * b * Δ 2| ≤ 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by
    calc _ ≤ |2 * a₁ * Δ 1| + |2 * b * Δ 2| := abs_add_le _ _
      _ = 2 * |a₁| * |Δ 1| + 2 * |b| * |Δ 2| := by simp [abs_mul]
      _ ≤ 2 * |a₁| * ‖Δ‖ + 2 * |b| * ‖Δ‖ := by gcongr
      _ ≤ _ := by nlinarith
  have p2 : |2 * b * Δ 1 + 2 * a₂ * Δ 2| ≤ 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by
    calc _ ≤ |2 * b * Δ 1| + |2 * a₂ * Δ 2| := abs_add_le _ _
      _ = 2 * |b| * |Δ 1| + 2 * |a₂| * |Δ 2| := by simp [abs_mul]
      _ ≤ 2 * |b| * ‖Δ‖ + 2 * |a₂| * ‖Δ‖ := by gcongr
      _ ≤ _ := by nlinarith
  have hK : 0 ≤ 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by positivity
  have h00 : modelMat a₁ a₂ b Δ 0 0 = 1 := by simp [modelMat, e0, bendPol]
  have h10 : modelMat a₁ a₂ b Δ 1 0 = 0 := by simp [modelMat, e0, bendPol]
  have h20 : modelMat a₁ a₂ b Δ 2 0 = 0 := by simp [modelMat, e0, bendPol]
  have h01 : modelMat a₁ a₂ b Δ 0 1 = -(2 * a₁ * Δ 1 + 2 * b * Δ 2) := by
    simp [modelMat, e0, bendPol]
  have h11 : modelMat a₁ a₂ b Δ 1 1 = 1 := by simp [modelMat, e0, bendPol]
  have h21 : modelMat a₁ a₂ b Δ 2 1 = 0 := by simp [modelMat, e0, bendPol]
  have h02 : modelMat a₁ a₂ b Δ 0 2 = -(2 * b * Δ 1 + 2 * a₂ * Δ 2) := by
    simp [modelMat, e0, bendPol]
  have h12 : modelMat a₁ a₂ b Δ 1 2 = 0 := by simp [modelMat, e0, bendPol]
  have h22 : modelMat a₁ a₂ b Δ 2 2 = 1 := by simp [modelMat, e0, bendPol]
  fin_cases i <;> fin_cases j
  · change |modelMat a₁ a₂ b Δ 0 0| ≤ _; rw [h00, abs_one]; linarith
  · change |modelMat a₁ a₂ b Δ 0 1| ≤ _; rw [h01, abs_neg]; linarith
  · change |modelMat a₁ a₂ b Δ 0 2| ≤ _; rw [h02, abs_neg]; linarith
  · change |modelMat a₁ a₂ b Δ 1 0| ≤ _; rw [h10, abs_zero]; linarith
  · change |modelMat a₁ a₂ b Δ 1 1| ≤ _; rw [h11, abs_one]; linarith
  · change |modelMat a₁ a₂ b Δ 1 2| ≤ _; rw [h12, abs_zero]; linarith
  · change |modelMat a₁ a₂ b Δ 2 0| ≤ _; rw [h20, abs_zero]; linarith
  · change |modelMat a₁ a₂ b Δ 2 1| ≤ _; rw [h21, abs_one]; linarith
  · change |modelMat a₁ a₂ b Δ 2 2| ≤ _; rw [h22, abs_zero]; linarith

/-- **Headline (item 2): the Jacobian factor of the launch density is `1 + O(ε)`.** Under the
hypotheses of `box_model_fderiv_le`, `ε = t (4 M₂ |Δ| + M₃/a |Δ|²)`:
`|det ∂_yψ(z, z + diag(s)Δ) − 1| ≤ 18 (1 + 2K|Δ| + ε)² ε`. -/
theorem box_det_sub_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) :
    |LinearMap.det (dY ψ (z, z + diagLin (boxScaleA a t) Δ) : E3 →ₗ[ℝ] E3) - 1| ≤
      18 * (1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖ +
        t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)) ^ 2 * (t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)) := by
  set ε := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
  set m := 1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖
  set A := boxJacMat ψ z a t Δ
  set B := modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hε : 0 ≤ ε := by positivity
  have hm : 0 ≤ m := by positivity
  have hAB : ∀ i j, |A i j - B i j| ≤ ε := by
    intro i j
    have h := box_model_fderiv_le ha ht hat hψ1 hM₂ hψ hM₃ (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one, mul_one, fderiv_bendQ_apply] at h
    have hc := PiLp.norm_apply_le (diagLin (fun i => (boxScaleA a t i)⁻¹)
        (fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)
          ((0 : E3), diagLin (boxScaleA a t) (EuclideanSpace.single j 1))) -
        (EuclideanSpace.single j 1 -
          bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ (EuclideanSpace.single j 1) • e0)) i
    rw [Real.norm_eq_abs] at hc
    simpa [A, B, boxJacMat, modelMat] using hc.trans h
  have hBm : ∀ i j, |B i j| ≤ m := fun i j => abs_modelMat_le _ _ _ Δ i j
  have hAm : ∀ i j, |A i j| ≤ m + ε := fun i j => by
    have := abs_sub_abs_le_abs_sub (A i j) (B i j)
    linarith [hAB i j, hBm i j]
  have hBm' : ∀ i j, |B i j| ≤ m + ε := fun i j => (hBm i j).trans (by linarith)
  have h := abs_det3_sub_le (by positivity) hAm hBm' hAB
  rwa [det_boxJacMat ψ z ha ht, det_modelMat] at h

/-- **The exponential's Jacobian is the inverse of `ψ`'s:** `e ∘ ψ_z = id` near `y` gives
`det e′(ψ_z y) · det ∂ψ_z(y) = 1`. -/
theorem det_fderiv_inv_mul {e ψz : E3 → E3} {y : E3} {E' P : E3 →L[ℝ] E3}
    (he : HasFDerivAt e E' (ψz y)) (hψ : HasFDerivAt ψz P y)
    (hid : e ∘ ψz =ᶠ[nhds y] id) :
    LinearMap.det (E' : E3 →ₗ[ℝ] E3) * LinearMap.det (P : E3 →ₗ[ℝ] E3) = 1 := by
  have h1 : HasFDerivAt (e ∘ ψz) (E'.comp P) y := he.comp y hψ
  have h2 : HasFDerivAt (e ∘ ψz) (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq hid
  have hEP : E'.comp P = ContinuousLinearMap.id ℝ E3 := h1.unique h2
  rw [← LinearMap.det_comp,
    show (E' : E3 →ₗ[ℝ] E3) ∘ₗ (P : E3 →ₗ[ℝ] E3) = ((E'.comp P : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
      from rfl, hEP]
  simp

end MathlibExt.Analysis.Scattering.LaunchDensCompare3D
