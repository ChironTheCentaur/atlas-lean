/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Analysis.Scattering.LaunchDensCompare3D

/-!
# The shear form of the determinant (K2B-4c, step 3, part v; review of #1793, paper check AGREE)

The frozen Jacobian is a shear `V = I − e₀ gᵀ` with `g₀ = 0` (`modelMat`, `g_j = D bend(Δ) e_j`),
so `V⁻¹ = I + e₀ gᵀ` and `det V = 1`. For the true Jacobian `U = V + E`,
`det U = det (I + F)` with `F = E + e₀ (gᵀ E)`: the large `g` meets only rows `1, 2` of `E`
(`(gᵀ E)_j = g₁ E₁ⱼ + g₂ E₂ⱼ`), which carry an extra `t` and no `1/a`
(`LaunchRowSplit3D`).

* `shearMat g`: `I − e₀ gᵀ`.
* `shearF g E`: `E + e₀ (g₁ E₁ + g₂ E₂)`.
* `det_shear_add`: `det (shearMat g + E) = det (1 + shearF g E)` when `g 0 = 0`.
* `modelMat_eq_shearMat`: the frozen Jacobian matrix IS such a shear, `g_j = bendPol(Δ)(e_j)`,
  `g₀ = 0`; so `det boxJacMat = det (1 + shearF g (boxJacMat − modelMat))` (`det_boxJac_shear`).
* `abs_det_one_add_sub_le`: `|det (I + F) − 1| ≤ 3φ + 6φ² + 6φ³` for `|Fᵢⱼ| ≤ φ`.
* `abs_shearF_le`, `abs_det_boxJac_sub_one_le`: with the row split, `φ = ε₀ + 2γε₁`, so the
  determinant error is `O(ε₀ + γ ε₁)`: at `‖Δ‖ ≤ t^{−2/5}`, `ε₀ = O(t‖Δ‖²)` (the `(M₃/a)` row `0`)
  and `γ ε₁ = O(‖Δ‖ · t‖Δ‖)`, so `O(t^{1/5})` (value part; the derivative is the next step).
-/

@[expose] public section

noncomputable section

open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (e0)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (bendPol)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat modelMat)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchShearDet3D

/-- The shear `I − e₀ gᵀ`. -/
def shearMat (g : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (if i = j then 1 else 0) - (if i = 0 then g j else 0)

/-- The conjugated error `E + e₀ (g₁ E₁ + g₂ E₂)` (rows `1, 2` of `E` against `g`). -/
def shearF (g : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => E i j + (if i = 0 then g 1 * E 1 j + g 2 * E 2 j else 0)

theorem det_shearMat (g : Fin 3 → ℝ) (hg : g 0 = 0) : (shearMat g).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [shearMat, hg]

/-- **Shear form of the determinant.** -/
theorem det_shear_add (g : Fin 3 → ℝ) (hg : g 0 = 0) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    (shearMat g + E).det = (1 + shearF g E).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [shearMat, shearF, hg]
  ring

/-- The shear vector of the frozen Jacobian. -/
def modelG (a₁ a₂ b : ℝ) (Δ : E3) : Fin 3 → ℝ :=
  fun j => bendPol a₁ a₂ b Δ (EuclideanSpace.single j 1)

theorem modelG_zero (a₁ a₂ b : ℝ) (Δ : E3) : modelG a₁ a₂ b Δ 0 = 0 := by
  simp [modelG, bendPol]

theorem modelMat_eq_shearMat (a₁ a₂ b : ℝ) (Δ : E3) :
    modelMat a₁ a₂ b Δ = shearMat (modelG a₁ a₂ b Δ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [modelMat, shearMat, modelG, e0, bendPol]

/-- **The true box Jacobian's determinant in shear form**: with `E = boxJacMat − modelMat` and
`g = modelG`, `det boxJacMat = det (1 + shearF g E)`. -/
theorem det_boxJac_shear (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) (a₁ a₂ b : ℝ) :
    (boxJacMat ψ z a t Δ).det =
      (1 + shearF (modelG a₁ a₂ b Δ) (boxJacMat ψ z a t Δ - modelMat a₁ a₂ b Δ)).det := by
  rw [← det_shear_add _ (modelG_zero a₁ a₂ b Δ), ← modelMat_eq_shearMat]
  congr 1
  abel

/-- **The size of `det (I + F) − 1`** from an entrywise bound `|Fᵢⱼ| ≤ φ`:
`≤ 3φ + 6φ² + 6φ³` (trace, the three principal `2 × 2` minors, `det F`). -/
theorem abs_det_one_add_sub_le (F : Matrix (Fin 3) (Fin 3) ℝ) {φ : ℝ}
    (hF : ∀ i j, |F i j| ≤ φ) :
    |(1 + F).det - 1| ≤ 3 * φ + 6 * φ ^ 2 + 6 * φ ^ 3 := by
  have hφ : 0 ≤ φ := (abs_nonneg _).trans (hF 0 0)
  have e : (1 + F).det - 1 =
      (F 0 0 + F 1 1 + F 2 2) +
      ((F 0 0 * F 1 1 - F 0 1 * F 1 0) + (F 0 0 * F 2 2 - F 0 2 * F 2 0) +
        (F 1 1 * F 2 2 - F 1 2 * F 2 1)) + F.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  have p2 : ∀ i j k l, |F i j * F k l| ≤ φ ^ 2 := fun i j k l => by
    rw [abs_mul, sq]; exact mul_le_mul (hF i j) (hF k l) (abs_nonneg _) hφ
  have p3 : ∀ i j k l m n, |F i j * F k l * F m n| ≤ φ ^ 3 := fun i j k l m n => by
    rw [abs_mul, pow_succ]; exact mul_le_mul (p2 i j k l) (hF m n) (abs_nonneg _) (by positivity)
  have hdet : |F.det| ≤ 6 * φ ^ 3 := by
    rw [Matrix.det_fin_three]
    have q1 := abs_le.mp (p3 0 0 1 1 2 2); have q2 := abs_le.mp (p3 0 0 1 2 2 1)
    have q3 := abs_le.mp (p3 0 1 1 0 2 2); have q4 := abs_le.mp (p3 0 1 1 2 2 0)
    have q5 := abs_le.mp (p3 0 2 1 0 2 1); have q6 := abs_le.mp (p3 0 2 1 1 2 0)
    rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2,
      q5.1, q5.2, q6.1, q6.2]
  rw [e]
  have l1 := abs_le.mp (hF 0 0); have l2 := abs_le.mp (hF 1 1); have l3 := abs_le.mp (hF 2 2)
  have r1 := abs_le.mp (p2 0 0 1 1); have r2 := abs_le.mp (p2 0 1 1 0)
  have r3 := abs_le.mp (p2 0 0 2 2); have r4 := abs_le.mp (p2 0 2 2 0)
  have r5 := abs_le.mp (p2 1 1 2 2); have r6 := abs_le.mp (p2 1 2 2 1)
  have d := abs_le.mp hdet
  rw [abs_le]; constructor <;> linarith [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, r1.1, r1.2, r2.1,
    r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2, d.1, d.2]

/-- Entries of the conjugated error: `|Fᵢⱼ| ≤ ε₀ + 2γ ε₁` when every entry of `E` is `≤ ε₀`,
rows `1, 2` are `≤ ε₁`, and `|g₁|, |g₂| ≤ γ`. -/
theorem abs_shearF_le {g : Fin 3 → ℝ} {E : Matrix (Fin 3) (Fin 3) ℝ} {ε₀ ε₁ γ : ℝ}
    (hE : ∀ i j, |E i j| ≤ ε₀) (hE₁ : ∀ i j, i ≠ 0 → |E i j| ≤ ε₁)
    (hg1 : |g 1| ≤ γ) (hg2 : |g 2| ≤ γ) (i j : Fin 3) :
    |shearF g E i j| ≤ ε₀ + 2 * γ * ε₁ := by
  have hγ : 0 ≤ γ := (abs_nonneg _).trans hg1
  have hε₁ : 0 ≤ ε₁ := (abs_nonneg _).trans (hE₁ 1 0 (by decide))
  by_cases hi : i = 0
  · subst hi
    simp only [shearF, ite_true]
    have a1 : |g 1 * E 1 j| ≤ γ * ε₁ := by
      rw [abs_mul]; exact mul_le_mul hg1 (hE₁ 1 j (by decide)) (abs_nonneg _) hγ
    have a2 : |g 2 * E 2 j| ≤ γ * ε₁ := by
      rw [abs_mul]; exact mul_le_mul hg2 (hE₁ 2 j (by decide)) (abs_nonneg _) hγ
    calc _ ≤ |E 0 j| + |g 1 * E 1 j + g 2 * E 2 j| := abs_add_le _ _
      _ ≤ |E 0 j| + (|g 1 * E 1 j| + |g 2 * E 2 j|) := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith [hE 0 j]
  · simp only [shearF, hi, ite_false, add_zero]
    have := hE i j
    nlinarith [mul_nonneg hγ hε₁]

/-- **Shear-form determinant bound**: `|det boxJacMat − 1| ≤ 3φ + 6φ² + 6φ³`,
`φ = ε₀ + 2γε₁`, where `ε₀` bounds every entry of `E = boxJacMat − modelMat`, `ε₁` its rows
`1, 2` (the row split), and `γ` the shear vector's entries `1, 2`. -/
theorem abs_det_boxJac_sub_one_le (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3)
    (a₁ a₂ b : ℝ) {ε₀ ε₁ γ : ℝ}
    (hE : ∀ i j, |(boxJacMat ψ z a t Δ - modelMat a₁ a₂ b Δ) i j| ≤ ε₀)
    (hE₁ : ∀ i j, i ≠ 0 → |(boxJacMat ψ z a t Δ - modelMat a₁ a₂ b Δ) i j| ≤ ε₁)
    (hg1 : |modelG a₁ a₂ b Δ 1| ≤ γ) (hg2 : |modelG a₁ a₂ b Δ 2| ≤ γ) :
    |(boxJacMat ψ z a t Δ).det - 1| ≤
      3 * (ε₀ + 2 * γ * ε₁) + 6 * (ε₀ + 2 * γ * ε₁) ^ 2 + 6 * (ε₀ + 2 * γ * ε₁) ^ 3 := by
  rw [det_boxJac_shear ψ z a t Δ a₁ a₂ b]
  exact abs_det_one_add_sub_le _ (abs_shearF_le hE hE₁ hg1 hg2)

end MathlibExt.Analysis.Scattering.LaunchShearDet3D
