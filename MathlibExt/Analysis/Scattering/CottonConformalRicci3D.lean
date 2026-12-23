/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightNecessity3D
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conformal invariance of the 3D Cotton tensor, part 1: Christoffel and Ricci (AH83, rung N4)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The conformally rescaled metric `g' = u g`, `g'⁻¹ = v g⁻¹` (`u v = 1`), same coordinates. -/
def Metric3.conformal (M : Metric3 R) (u v : R) (huv : u * v = 1) : Metric3 R where
  d := M.d
  g := u • M.g
  ginv := v • M.ginv
  mul_ginv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, M.mul_ginv, smul_smul, huv, one_smul]

@[simp] lemma Metric3.conformal_d (M : Metric3 R) (u v : R) (huv : u * v = 1) :
    (M.conformal u v huv).d = M.d := rfl

@[simp] lemma Metric3.conformal_g (M : Metric3 R) (u v : R) (huv : u * v = 1) (i j : Fin 3) :
    (M.conformal u v huv).g i j = u * M.g i j := rfl

@[simp] lemma Metric3.conformal_ginv (M : Metric3 R) (u v : R) (huv : u * v = 1) (i j : Fin 3) :
    (M.conformal u v huv).ginv i j = v * M.ginv i j := rfl

lemma derivation_ofNat (D : Derivation ℝ R R) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : R) = 0 := by
  have h := D.map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

/-- `2 (Γ' - Γ)` for `g' = u g`: `v g^{kl} (∂_i u g_jl + ∂_j u g_il - ∂_l u g_ij)`. -/
def tconf (M : Metric3 R) (u v : R) (k i j : Fin 3) : R :=
  v * ∑ l, M.ginv k l * (M.d i u * M.g j l + M.d j u * M.g i l - M.d l u * M.g i j)

/-- Christoffel symbols of the rescaled metric. -/
theorem chr2_conformal (M : Metric3 R) (u v : R) (huv : u * v = 1) (k i j : Fin 3) :
    chr2 (M.conformal u v huv) k i j = chr2 M k i j + tconf M u v k i j := by
  have : chr2 (M.conformal u v huv) k i j = (u * v) * chr2 M k i j + tconf M u v k i j := by
    simp only [chr2, tconf, Metric3.conformal_d, Metric3.conformal_g, Metric3.conformal_ginv,
      Derivation.leibniz, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [this, huv, one_mul]

/-- `∂ v = -v² ∂u` when `u v = 1`. -/
theorem d_inv (D : Derivation ℝ R R) (u v : R) (huv : u * v = 1) :
    D v = -(v * v * D u) := by
  have h : D (u * v) = 0 := by rw [huv]; exact D.map_one_eq_zero
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  linear_combination v * h - D v * huv

/-! ### Basic facts about a symmetric metric -/

theorem Metric3.ginv_mul (M : Metric3 R) : M.ginv * M.g = 1 :=
  mul_eq_one_comm.mp M.mul_ginv

theorem Metric3.ginv_symm (M : Metric3 R) (hg : M.GSymm) (i j : Fin 3) :
    M.ginv i j = M.ginv j i := by
  have hT : M.g.transpose = M.g := Matrix.ext fun a b => hg b a
  have h1 : M.ginv.transpose * M.g = 1 := by
    rw [← hT, ← Matrix.transpose_mul, M.mul_ginv, Matrix.transpose_one]
  have h2 : M.ginv.transpose = M.ginv := by
    calc M.ginv.transpose = M.ginv.transpose * (M.g * M.ginv) := by rw [M.mul_ginv, Matrix.mul_one]
      _ = (M.ginv.transpose * M.g) * M.ginv := by rw [Matrix.mul_assoc]
      _ = M.ginv := by rw [h1, Matrix.one_mul]
  simpa [Matrix.transpose_apply] using (congrFun (congrFun h2 i) j).symm

/-- `Σ_p g_ap g^{pb} = δ_ab`, diagonal. -/
theorem rho_diag (M : Metric3 R) (a : Fin 3) :
    M.g a 0 * M.ginv 0 a + M.g a 1 * M.ginv 1 a + M.g a 2 * M.ginv 2 a = 1 := by
  have := congrFun (congrFun M.mul_ginv a) a
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using this

/-- `Σ_p g_ap g^{pb} = δ_ab`, off-diagonal. -/
theorem rho_off (M : Metric3 R) (a b : Fin 3) (h : a ≠ b) :
    M.g a 0 * M.ginv 0 b + M.g a 1 * M.ginv 1 b + M.g a 2 * M.ginv 2 b = 0 := by
  have := congrFun (congrFun M.mul_ginv a) b
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h] using this

/-- `Σ_p g_kp (2Γ)^p_ij = ∂_i g_jk + ∂_j g_ik - ∂_k g_ij`. -/
theorem sum_g_chr2 (M : Metric3 R) (k i j : Fin 3) :
    ∑ p, M.g k p * chr2 M p i j = M.d i (M.g j k) + M.d j (M.g i k) - M.d k (M.g i j) := by
  have hρ : ∀ l, ∑ p, M.g k p * M.ginv p l = if k = l then 1 else 0 := fun l => by
    have := congrFun (congrFun M.mul_ginv k) l
    rw [Matrix.mul_apply] at this; rw [this, Matrix.one_apply]
  simp only [chr2, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hρ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **Metric compatibility** (`∇g = 0`), 2-scaled. -/
theorem two_mul_d_g (M : Metric3 R) (hg : M.GSymm) (i j k : Fin 3) :
    2 * M.d i (M.g j k) = ∑ p, (chr2 M p i j * M.g p k + chr2 M p i k * M.g j p) := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ p, chr2 M p i j * M.g p k = ∑ p, M.g k p * chr2 M p i j :=
    Finset.sum_congr rfl fun p _ => by rw [hg p k]; ring
  have h2 : ∑ p, chr2 M p i k * M.g j p = ∑ p, M.g j p * chr2 M p i k :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [h1, h2, sum_g_chr2, sum_g_chr2, hg k j]
  ring

/-- `Σ_p g^{ap} g_pb = δ_ab`, diagonal. -/
theorem rhoT_diag (M : Metric3 R) (a : Fin 3) :
    M.ginv a 0 * M.g 0 a + M.ginv a 1 * M.g 1 a + M.ginv a 2 * M.g 2 a = 1 := by
  have := congrFun (congrFun M.ginv_mul a) a
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using this

/-- `Σ_p g^{ap} g_pb = δ_ab`, off-diagonal. -/
theorem rhoT_off (M : Metric3 R) (a b : Fin 3) (h : a ≠ b) :
    M.ginv a 0 * M.g 0 b + M.ginv a 1 * M.g 1 b + M.ginv a 2 * M.g 2 b = 0 := by
  have := congrFun (congrFun M.ginv_mul a) b
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h] using this

/-- Derivative of `g g⁻¹ = 1`, expanded. -/
theorem d_rho (M : Metric3 R) (i a b : Fin 3) :
    M.d i (M.g a 0) * M.ginv 0 b + M.g a 0 * M.d i (M.ginv 0 b) +
      (M.d i (M.g a 1) * M.ginv 1 b + M.g a 1 * M.d i (M.ginv 1 b)) +
      (M.d i (M.g a 2) * M.ginv 2 b + M.g a 2 * M.d i (M.ginv 2 b)) = 0 := by
  have h : M.d i (M.g a 0 * M.ginv 0 b + M.g a 1 * M.ginv 1 b + M.g a 2 * M.ginv 2 b) = 0 := by
    by_cases hab : a = b
    · subst hab; rw [rho_diag]; exact M.d i |>.map_one_eq_zero
    · rw [rho_off M a b hab]; exact map_zero _
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  linear_combination h

lemma cancel_nat (K : ℕ) (hK : K ≠ 0) {a b : R} (h : (K : R) * a = (K : R) * b) : a = b := by
  have hu : IsUnit (K : R) := by
    have : (K : R) = algebraMap ℝ R (K : ℝ) := by simp
    rw [this]; exact (IsUnit.mk0 _ (by exact_mod_cast hK)).map _
  exact hu.mul_left_cancel h

/-- Metric compatibility, expanded form. -/
theorem two_mul_d_g_x (M : Metric3 R) (hg : M.GSymm) (i j k : Fin 3) :
    2 * M.d i (M.g j k) = chr2 M 0 i j * M.g 0 k + chr2 M 0 i k * M.g j 0 +
      (chr2 M 1 i j * M.g 1 k + chr2 M 1 i k * M.g j 1) +
      (chr2 M 2 i j * M.g 2 k + chr2 M 2 i k * M.g j 2) := by
  rw [two_mul_d_g M hg, Fin.sum_univ_three]

set_option maxHeartbeats 4000000 in
-- The generated `linear_combination` certificates are large.
/-- **Compatibility for the inverse metric** (`∇g⁻¹ = 0`), 2-scaled. -/
theorem two_mul_d_ginv_x (M : Metric3 R) (hg : M.GSymm) (i j k : Fin 3) :
    2 * M.d i (M.ginv j k) = -(chr2 M j i 0 * M.ginv 0 k + chr2 M k i 0 * M.ginv j 0 +
      (chr2 M j i 1 * M.ginv 1 k + chr2 M k i 1 * M.ginv j 1) +
      (chr2 M j i 2 * M.ginv 2 k + chr2 M k i 2 * M.ginv j 2)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · change 2 * M.d 0 (M.ginv 0 0) = -(chr2 M 0 0 0 * M.ginv 0 0 + chr2 M 0 0 0 * M.ginv 0 0 +
      (chr2 M 0 0 1 * M.ginv 1 0 + chr2 M 0 0 1 * M.ginv 0 1) +
      (chr2 M 0 0 2 * M.ginv 2 0 + chr2 M 0 0 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 0 0 0)
      + (2 * (M.ginv 0 1)) * (d_rho M 0 1 0) + (2 * (M.ginv 0 2)) * (d_rho M 0 2 0)
      + (- 2 * (M.d 0 (M.ginv 0 0))) * (rhoT_diag M 0)
      + (- 2 * (M.d 0 (M.ginv 1 0))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 0 (M.ginv 2 0))) * (rhoT_off M 0 2 (by decide)) + ((M.ginv 0 0) * (M.ginv 1 0)
      - (M.ginv 0 0) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 1 0))
      + ((M.ginv 0 2) * (M.d 0 (M.g 1 2)) + (M.ginv 0 2) * (M.d 1 (M.g 0 2))
      + (M.ginv 0 0) * (M.d 1 (M.g 0 0)) - (M.ginv 0 2) * (M.d 2 (M.g 0 1))
      - (M.d 0 (M.g 1 1)) * (M.ginv 0 1) - 2 * (M.ginv 0 2) * (M.d 0 (M.g 2 1))
      - 2 * (M.ginv 0 0) * (M.d 0 (M.g 0 1))) * (M.ginv_symm hg 1 0) + ((M.ginv 0 0) * (M.ginv 2 0)
      - (M.ginv 0 2) * (M.ginv 0 0)) * (congrArg (M.d 0) (hg 2 0)) + ((M.ginv 2 0) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 0 0) + (M.d 2 (M.g 0 1)) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.d 0 (M.g 2 2)) - (M.d 0 (M.g 1 2)) * (M.ginv 0 1)
      - (M.d 1 (M.g 0 2)) * (M.ginv 0 1)
      - 2 * (M.d 0 (M.g 0 2)) * (M.ginv 0 0)) * (M.ginv_symm hg 2 0)
  · change 2 * M.d 0 (M.ginv 0 1) = -(chr2 M 0 0 0 * M.ginv 0 1 + chr2 M 1 0 0 * M.ginv 0 0 +
      (chr2 M 0 0 1 * M.ginv 1 1 + chr2 M 1 0 1 * M.ginv 0 1) +
      (chr2 M 0 0 2 * M.ginv 2 1 + chr2 M 1 0 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 0 0 1)
      + (2 * (M.ginv 0 1)) * (d_rho M 0 1 1) + (2 * (M.ginv 0 2)) * (d_rho M 0 2 1)
      + (- 2 * (M.d 0 (M.ginv 0 1))) * (rhoT_diag M 0)
      + (- 2 * (M.d 0 (M.ginv 1 1))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 0 (M.ginv 2 1))) * (rhoT_off M 0 2 (by decide)) + (- 2 * (M.ginv 0 1)^2
      + (M.ginv 0 0) * (M.ginv 1 1) + (M.ginv 1 0) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 1 0))
      + ((M.ginv 0 2) * (M.d 2 (M.g 0 0)) + (M.ginv 0 2) * (M.d 0 (M.g 2 0))
      + (M.ginv 0 0) * (M.d 0 (M.g 0 0)) + (M.ginv 0 1) * (M.d 1 (M.g 0 0))
      - (M.ginv 0 2) * (M.d 0 (M.g 0 2))) * (M.ginv_symm hg 1 0) + ((M.ginv 0 0) * (M.ginv 2 1)
      - (M.ginv 0 2) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 2 0)) + ((M.ginv 2 1) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 1)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 0 0) + (M.d 2 (M.g 0 1)) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.d 0 (M.g 2 2)) - (M.d 0 (M.g 1 2)) * (M.ginv 0 1)
      - (M.d 1 (M.g 0 2)) * (M.ginv 0 1)
      - 2 * (M.d 0 (M.g 0 2)) * (M.ginv 0 0)) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 0 (M.ginv 0 2) = -(chr2 M 0 0 0 * M.ginv 0 2 + chr2 M 2 0 0 * M.ginv 0 0 +
      (chr2 M 0 0 1 * M.ginv 1 2 + chr2 M 2 0 1 * M.ginv 0 1) +
      (chr2 M 0 0 2 * M.ginv 2 2 + chr2 M 2 0 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 0 0 2)
      + (2 * (M.ginv 0 1)) * (d_rho M 0 1 2) + (2 * (M.ginv 0 2)) * (d_rho M 0 2 2)
      + (- 2 * (M.d 0 (M.ginv 0 2))) * (rhoT_diag M 0)
      + (- 2 * (M.d 0 (M.ginv 1 2))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 0 (M.ginv 2 2))) * (rhoT_off M 0 2 (by decide)) + ((M.ginv 0 0) * (M.ginv 1 2)
      + (M.ginv 2 0) * (M.ginv 0 1)
      - 2 * (M.ginv 0 2) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 1 0)) + (- 2 * (M.ginv 0 2)^2
      + (M.ginv 0 2) * (M.ginv 2 0) + (M.ginv 0 0) * (M.ginv 2 2)) * (congrArg (M.d 0) (hg 2 0))
      + ((M.ginv 0 2) * (M.ginv 2 1) + (M.ginv 2 2) * (M.ginv 0 1)
      - 2 * (M.ginv 0 2) * (M.ginv 1 2)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.ginv 0 2) * (M.d 2 (M.g 0 0)) + (M.ginv 0 0) * (M.d 0 (M.g 0 0))
      + (M.ginv 0 1) * (M.d 1 (M.g 0 0))) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 2) * (M.d 0 (M.g 1 2)) + (M.ginv 0 2) * (M.d 2 (M.g 0 1))
      + (M.d 0 (M.g 1 1)) * (M.ginv 0 1) - (M.ginv 0 2) * (M.d 1 (M.g 0 2))
      - (M.ginv 0 0) * (M.d 1 (M.g 0 0))
      + 2 * (M.ginv 0 0) * (M.d 0 (M.g 0 1))) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 0 (M.ginv 1 0) = -(chr2 M 1 0 0 * M.ginv 0 0 + chr2 M 0 0 0 * M.ginv 1 0 +
      (chr2 M 1 0 1 * M.ginv 1 0 + chr2 M 0 0 1 * M.ginv 1 1) +
      (chr2 M 1 0 2 * M.ginv 2 0 + chr2 M 0 0 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 0 0 0)
      + (2 * (M.ginv 1 1)) * (d_rho M 0 1 0) + (2 * (M.ginv 1 2)) * (d_rho M 0 2 0)
      + (- 2 * (M.d 0 (M.ginv 0 0))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 0 (M.ginv 1 0))) * (rhoT_diag M 1)
      + (- 2 * (M.d 0 (M.ginv 2 0))) * (rhoT_off M 1 2 (by decide)) + ((M.ginv 1 0)^2
      - (M.ginv 0 0) * (M.ginv 1 1)) * (congrArg (M.d 0) (hg 1 0))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 2 0) + (M.d 0 (M.g 1 2)) * (M.ginv 1 2)
      + (M.d 1 (M.g 0 2)) * (M.ginv 1 2) + (M.ginv 1 0) * (M.d 1 (M.g 0 0))
      + (M.d 0 (M.g 2 0)) * (M.ginv 2 0) - (M.ginv 0 2) * (M.d 2 (M.g 0 0))
      - (M.d 0 (M.g 1 1)) * (M.ginv 1 1) - (M.d 2 (M.g 0 1)) * (M.ginv 1 2)
      - 3 * (M.d 0 (M.g 0 2)) * (M.ginv 2 0) - 2 * (M.ginv 1 0) * (M.d 0 (M.g 0 1))
      - 2 * (M.d 0 (M.g 2 1)) * (M.ginv 1 2)
      + 2 * (M.ginv 0 2) * (M.d 0 (M.g 0 2))) * (M.ginv_symm hg 1 0) + ((M.ginv 2 0) * (M.ginv 0 1)
      - (M.ginv 0 0) * (M.ginv 1 2)) * (congrArg (M.d 0) (hg 2 0)) + ((M.ginv 2 0) * (M.ginv 1 1)
      - (M.ginv 1 2) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 0 1) + (M.d 2 (M.g 0 1)) * (M.ginv 1 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 1 1) - (M.d 1 (M.g 0 2)) * (M.ginv 1 1)
      - (M.d 0 (M.g 2 2)) * (M.ginv 1 2)
      - 2 * (M.d 0 (M.g 0 2)) * (M.ginv 0 1)) * (M.ginv_symm hg 2 0)
  · change 2 * M.d 0 (M.ginv 1 1) = -(chr2 M 1 0 0 * M.ginv 0 1 + chr2 M 1 0 0 * M.ginv 1 0 +
      (chr2 M 1 0 1 * M.ginv 1 1 + chr2 M 1 0 1 * M.ginv 1 1) +
      (chr2 M 1 0 2 * M.ginv 2 1 + chr2 M 1 0 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 0 0 1)
      + (2 * (M.ginv 1 1)) * (d_rho M 0 1 1) + (2 * (M.ginv 1 2)) * (d_rho M 0 2 1)
      + (- 2 * (M.d 0 (M.ginv 0 1))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 0 (M.ginv 1 1))) * (rhoT_diag M 1)
      + (- 2 * (M.d 0 (M.ginv 2 1))) * (rhoT_off M 1 2 (by decide))
      + (- 2 * (M.ginv 1 1) * (M.ginv 0 1)
      + 2 * (M.ginv 1 0) * (M.ginv 1 1)) * (congrArg (M.d 0) (hg 1 0))
      + ((M.d 0 (M.g 0 2)) * (M.ginv 1 2) + (M.d 2 (M.g 0 0)) * (M.ginv 2 1)
      + (M.ginv 1 0) * (M.d 0 (M.g 0 0)) + (M.d 0 (M.g 2 0)) * (M.ginv 1 2)
      + (M.d 0 (M.g 2 0)) * (M.ginv 2 1) + (M.ginv 1 1) * (M.d 1 (M.g 0 0))
      - 3 * (M.d 0 (M.g 0 2)) * (M.ginv 2 1)) * (M.ginv_symm hg 1 0) + ((M.ginv 2 1) * (M.ginv 0 1)
      - (M.ginv 1 2) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 2 0)) + ((M.ginv 1 1) * (M.ginv 2 1)
      - (M.ginv 1 1) * (M.ginv 1 2)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 0 1) + (M.d 2 (M.g 0 1)) * (M.ginv 1 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 1 1) - (M.d 1 (M.g 0 2)) * (M.ginv 1 1)
      - (M.d 0 (M.g 2 2)) * (M.ginv 1 2)
      - 2 * (M.d 0 (M.g 0 2)) * (M.ginv 0 1)) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 0 (M.ginv 1 2) = -(chr2 M 1 0 0 * M.ginv 0 2 + chr2 M 2 0 0 * M.ginv 1 0 +
      (chr2 M 1 0 1 * M.ginv 1 2 + chr2 M 2 0 1 * M.ginv 1 1) +
      (chr2 M 1 0 2 * M.ginv 2 2 + chr2 M 2 0 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 0 0 2)
      + (2 * (M.ginv 1 1)) * (d_rho M 0 1 2) + (2 * (M.ginv 1 2)) * (d_rho M 0 2 2)
      + (- 2 * (M.d 0 (M.ginv 0 2))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 0 (M.ginv 1 2))) * (rhoT_diag M 1)
      + (- 2 * (M.d 0 (M.ginv 2 2))) * (rhoT_off M 1 2 (by decide)) + ((M.ginv 1 0) * (M.ginv 1 2)
      + (M.ginv 2 0) * (M.ginv 1 1)
      - 2 * (M.ginv 0 2) * (M.ginv 1 1)) * (congrArg (M.d 0) (hg 1 0))
      + ((M.d 0 (M.g 2 0)) * (M.ginv 2 2) + (M.ginv 2 0) * (M.d 0 (M.g 0 0))
      + (M.ginv 1 2) * (M.d 1 (M.g 0 0)) - (M.ginv 0 2) * (M.d 0 (M.g 0 0))
      - (M.d 0 (M.g 0 2)) * (M.ginv 2 2) - (M.ginv 2 1) * (M.d 1 (M.g 0 0))
      - 2 * (M.ginv 1 2) * (M.d 0 (M.g 0 1))
      + 2 * (M.ginv 2 1) * (M.d 0 (M.g 0 1))) * (M.ginv_symm hg 1 0) + ((M.ginv 2 0) * (M.ginv 1 2)
      + (M.ginv 2 2) * (M.ginv 0 1)
      - 2 * (M.ginv 0 2) * (M.ginv 1 2)) * (congrArg (M.d 0) (hg 2 0)) + (- 2 * (M.ginv 1 2)^2
      + (M.ginv 1 1) * (M.ginv 2 2) + (M.ginv 1 2) * (M.ginv 2 1)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 1 2) + (M.ginv 1 1) * (M.d 1 (M.g 0 0))
      + (M.d 0 (M.g 0 0)) * (M.ginv 0 1)) * (M.ginv_symm hg 2 0)
      + ((M.d 0 (M.g 1 1)) * (M.ginv 1 1) + (M.d 0 (M.g 1 2)) * (M.ginv 1 2)
      + (M.d 2 (M.g 0 1)) * (M.ginv 1 2) - (M.d 1 (M.g 0 2)) * (M.ginv 1 2)
      - (M.ginv 0 1) * (M.d 1 (M.g 0 0))
      + 2 * (M.ginv 0 1) * (M.d 0 (M.g 0 1))) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 0 (M.ginv 2 0) = -(chr2 M 2 0 0 * M.ginv 0 0 + chr2 M 0 0 0 * M.ginv 2 0 +
      (chr2 M 2 0 1 * M.ginv 1 0 + chr2 M 0 0 1 * M.ginv 2 1) +
      (chr2 M 2 0 2 * M.ginv 2 0 + chr2 M 0 0 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 0 0 0)
      + (2 * (M.ginv 2 1)) * (d_rho M 0 1 0) + (2 * (M.ginv 2 2)) * (d_rho M 0 2 0)
      + (- 2 * (M.d 0 (M.ginv 0 0))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 0 (M.ginv 1 0))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 0 (M.ginv 2 0))) * (rhoT_diag M 2) + ((M.ginv 1 0) * (M.ginv 2 0)
      - (M.ginv 0 0) * (M.ginv 2 1)) * (congrArg (M.d 0) (hg 1 0))
      + ((M.d 0 (M.g 1 2)) * (M.ginv 2 2) + (M.d 1 (M.g 0 2)) * (M.ginv 2 2)
      + (M.ginv 2 0) * (M.d 1 (M.g 0 0)) - (M.d 0 (M.g 1 1)) * (M.ginv 2 1)
      - (M.d 2 (M.g 0 1)) * (M.ginv 2 2) - 2 * (M.d 0 (M.g 2 1)) * (M.ginv 2 2)
      - 2 * (M.ginv 2 0) * (M.d 0 (M.g 0 1))) * (M.ginv_symm hg 1 0) + ((M.ginv 2 0)^2
      - (M.ginv 0 0) * (M.ginv 2 2)) * (congrArg (M.d 0) (hg 2 0)) + ((M.ginv 2 0) * (M.ginv 2 1)
      - (M.ginv 2 2) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 2 0) + (M.d 2 (M.g 0 1)) * (M.ginv 2 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 2 1) - (M.d 1 (M.g 0 2)) * (M.ginv 2 1)
      - (M.d 0 (M.g 2 2)) * (M.ginv 2 2)
      - 2 * (M.d 0 (M.g 0 2)) * (M.ginv 2 0)) * (M.ginv_symm hg 2 0)
  · change 2 * M.d 0 (M.ginv 2 1) = -(chr2 M 2 0 0 * M.ginv 0 1 + chr2 M 1 0 0 * M.ginv 2 0 +
      (chr2 M 2 0 1 * M.ginv 1 1 + chr2 M 1 0 1 * M.ginv 2 1) +
      (chr2 M 2 0 2 * M.ginv 2 1 + chr2 M 1 0 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 0 0 1)
      + (2 * (M.ginv 2 1)) * (d_rho M 0 1 1) + (2 * (M.ginv 2 2)) * (d_rho M 0 2 1)
      + (- 2 * (M.d 0 (M.ginv 0 1))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 0 (M.ginv 1 1))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 0 (M.ginv 2 1))) * (rhoT_diag M 2) + ((M.ginv 1 0) * (M.ginv 2 1)
      + (M.ginv 2 0) * (M.ginv 1 1)
      - 2 * (M.ginv 2 1) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 1 0))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 2 2) + (M.d 0 (M.g 2 0)) * (M.ginv 2 2)
      + (M.ginv 2 0) * (M.d 0 (M.g 0 0)) + (M.ginv 2 1) * (M.d 1 (M.g 0 0))
      - (M.d 0 (M.g 0 2)) * (M.ginv 2 2)) * (M.ginv_symm hg 1 0) + ((M.ginv 2 0) * (M.ginv 2 1)
      - (M.ginv 2 2) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 2 0)) + ((M.ginv 2 1)^2
      - (M.ginv 1 1) * (M.ginv 2 2)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 2 1) - (M.d 2 (M.g 0 0)) * (M.ginv 1 2)
      - 2 * (M.d 0 (M.g 0 2)) * (M.ginv 2 1)
      + 2 * (M.d 0 (M.g 0 2)) * (M.ginv 1 2)) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 2) * (M.d 2 (M.g 0 0)) + (M.d 2 (M.g 0 1)) * (M.ginv 2 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 2 1) - (M.d 1 (M.g 0 2)) * (M.ginv 2 1)
      - (M.d 0 (M.g 2 2)) * (M.ginv 2 2)
      - 2 * (M.ginv 0 2) * (M.d 0 (M.g 0 2))) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 0 (M.ginv 2 2) = -(chr2 M 2 0 0 * M.ginv 0 2 + chr2 M 2 0 0 * M.ginv 2 0 +
      (chr2 M 2 0 1 * M.ginv 1 2 + chr2 M 2 0 1 * M.ginv 2 1) +
      (chr2 M 2 0 2 * M.ginv 2 2 + chr2 M 2 0 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 0 0 2)
      + (2 * (M.ginv 2 1)) * (d_rho M 0 1 2) + (2 * (M.ginv 2 2)) * (d_rho M 0 2 2)
      + (- 2 * (M.d 0 (M.ginv 0 2))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 0 (M.ginv 1 2))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 0 (M.ginv 2 2))) * (rhoT_diag M 2) + ((M.ginv 2 0) * (M.ginv 1 2)
      + (M.ginv 2 0) * (M.ginv 2 1)
      - 2 * (M.ginv 0 2) * (M.ginv 2 1)) * (congrArg (M.d 0) (hg 1 0))
      + (- 2 * (M.ginv 0 2) * (M.ginv 2 2)
      + 2 * (M.ginv 2 0) * (M.ginv 2 2)) * (congrArg (M.d 0) (hg 2 0))
      + (- 2 * (M.ginv 1 2) * (M.ginv 2 2)
      + 2 * (M.ginv 2 1) * (M.ginv 2 2)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 2 2) + (M.ginv 2 0) * (M.d 0 (M.g 0 0))
      + (M.ginv 1 2) * (M.d 1 (M.g 0 0)) - 2 * (M.ginv 1 2) * (M.d 0 (M.g 0 1))
      + 2 * (M.ginv 2 1) * (M.d 0 (M.g 0 1))) * (M.ginv_symm hg 2 0)
      + ((M.d 0 (M.g 1 1)) * (M.ginv 2 1) + (M.d 0 (M.g 1 2)) * (M.ginv 2 2)
      + (M.d 2 (M.g 0 1)) * (M.ginv 2 2) - (M.ginv 0 2) * (M.d 1 (M.g 0 0))
      - (M.d 1 (M.g 0 2)) * (M.ginv 2 2)
      + 2 * (M.ginv 0 2) * (M.d 0 (M.g 0 1))) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 1 (M.ginv 0 0) = -(chr2 M 0 1 0 * M.ginv 0 0 + chr2 M 0 1 0 * M.ginv 0 0 +
      (chr2 M 0 1 1 * M.ginv 1 0 + chr2 M 0 1 1 * M.ginv 0 1) +
      (chr2 M 0 1 2 * M.ginv 2 0 + chr2 M 0 1 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 1 0 0)
      + (2 * (M.ginv 0 1)) * (d_rho M 1 1 0) + (2 * (M.ginv 0 2)) * (d_rho M 1 2 0)
      + (- 2 * (M.d 1 (M.ginv 0 0))) * (rhoT_diag M 0)
      + (- 2 * (M.d 1 (M.ginv 1 0))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 1 (M.ginv 2 0))) * (rhoT_off M 0 2 (by decide))
      + (- (M.ginv 0 2) * (M.d 2 (M.g 1 1)) - (M.d 0 (M.g 1 1)) * (M.ginv 0 0)
      - (M.d 1 (M.g 1 1)) * (M.ginv 0 1) - 2 * (M.ginv 0 2) * (M.d 1 (M.g 2 1))
      - 2 * (M.d 1 (M.g 0 1)) * (M.ginv 0 0) + 2 * (M.ginv 0 2) * (M.d 1 (M.g 1 2))
      + 2 * (M.ginv 0 0) * (M.d 1 (M.g 1 0))) * (M.ginv_symm hg 1 0)
      + ((M.ginv 0 0) * (M.d 2 (M.g 1 0)) + (M.ginv 0 0) * (M.d 1 (M.g 2 0))
      + (M.d 2 (M.g 1 1)) * (M.ginv 0 1) + (M.d 1 (M.g 2 1)) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.d 1 (M.g 2 2)) - (M.ginv 0 0) * (M.d 0 (M.g 1 2))
      - 3 * (M.d 1 (M.g 1 2)) * (M.ginv 0 1)
      - 2 * (M.ginv 0 0) * (M.d 1 (M.g 0 2))) * (M.ginv_symm hg 2 0)
  · change 2 * M.d 1 (M.ginv 0 1) = -(chr2 M 0 1 0 * M.ginv 0 1 + chr2 M 1 1 0 * M.ginv 0 0 +
      (chr2 M 0 1 1 * M.ginv 1 1 + chr2 M 1 1 1 * M.ginv 0 1) +
      (chr2 M 0 1 2 * M.ginv 2 1 + chr2 M 1 1 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 1 0 1)
      + (2 * (M.ginv 0 1)) * (d_rho M 1 1 1) + (2 * (M.ginv 0 2)) * (d_rho M 1 2 1)
      + (- 2 * (M.d 1 (M.ginv 0 1))) * (rhoT_diag M 0)
      + (- 2 * (M.d 1 (M.ginv 1 1))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 1 (M.ginv 2 1))) * (rhoT_off M 0 2 (by decide))
      + ((M.ginv 0 2) * (M.d 2 (M.g 1 0)) + (M.ginv 0 2) * (M.d 1 (M.g 2 0))
      + (M.ginv 0 0) * (M.d 1 (M.g 0 0)) - (M.ginv 0 2) * (M.d 0 (M.g 1 2))
      - (M.d 0 (M.g 1 1)) * (M.ginv 0 1)
      + 2 * (M.d 1 (M.g 1 0)) * (M.ginv 0 1)) * (M.ginv_symm hg 1 0)
      + ((M.ginv 0 0) * (M.d 2 (M.g 1 0)) + (M.ginv 0 0) * (M.d 1 (M.g 2 0))
      + (M.d 2 (M.g 1 1)) * (M.ginv 0 1) + (M.d 1 (M.g 2 1)) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.d 1 (M.g 2 2)) - (M.ginv 0 0) * (M.d 0 (M.g 1 2))
      - 3 * (M.d 1 (M.g 1 2)) * (M.ginv 0 1)
      - 2 * (M.ginv 0 0) * (M.d 1 (M.g 0 2))) * (M.ginv_symm hg 2 1) + (- (M.ginv 0 1)^2
      + (M.ginv 0 0) * (M.ginv 1 1)) * (congrArg (M.d 1) (hg 1 0)) + ((M.ginv 0 0) * (M.ginv 1 2)
      - (M.ginv 0 2) * (M.ginv 0 1)) * (congrArg (M.d 1) (hg 2 0)) + ((M.ginv 1 2) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 1)) * (congrArg (M.d 1) (hg 2 1))
  · change 2 * M.d 1 (M.ginv 0 2) = -(chr2 M 0 1 0 * M.ginv 0 2 + chr2 M 2 1 0 * M.ginv 0 0 +
      (chr2 M 0 1 1 * M.ginv 1 2 + chr2 M 2 1 1 * M.ginv 0 1) +
      (chr2 M 0 1 2 * M.ginv 2 2 + chr2 M 2 1 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 1 0 2)
      + (2 * (M.ginv 0 1)) * (d_rho M 1 1 2) + (2 * (M.ginv 0 2)) * (d_rho M 1 2 2)
      + (- 2 * (M.d 1 (M.ginv 0 2))) * (rhoT_diag M 0)
      + (- 2 * (M.d 1 (M.ginv 1 2))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 1 (M.ginv 2 2))) * (rhoT_off M 0 2 (by decide))
      + ((M.ginv 0 2) * (M.d 2 (M.g 1 0)) + (M.ginv 0 2) * (M.d 1 (M.g 2 0))
      + (M.ginv 0 0) * (M.d 1 (M.g 0 0)) - (M.ginv 0 2) * (M.d 0 (M.g 1 2))
      - (M.d 0 (M.g 1 1)) * (M.ginv 0 1)
      + 2 * (M.d 1 (M.g 1 0)) * (M.ginv 0 1)) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 2) * (M.d 2 (M.g 1 1)) + (M.ginv 0 2) * (M.d 1 (M.g 2 1))
      + (M.d 0 (M.g 1 1)) * (M.ginv 0 0) + (M.d 1 (M.g 0 1)) * (M.ginv 0 0)
      + (M.d 1 (M.g 1 1)) * (M.ginv 0 1) - (M.ginv 0 2) * (M.d 1 (M.g 1 2))
      - (M.ginv 0 0) * (M.d 1 (M.g 1 0))) * (M.ginv_symm hg 2 1) + ((M.ginv 0 0) * (M.ginv 1 2)
      - (M.ginv 0 2) * (M.ginv 0 1)) * (congrArg (M.d 1) (hg 1 0)) + (- (M.ginv 0 2)^2
      + (M.ginv 0 0) * (M.ginv 2 2)) * (congrArg (M.d 1) (hg 2 0)) + ((M.ginv 2 2) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 2)) * (congrArg (M.d 1) (hg 2 1))
  · change 2 * M.d 1 (M.ginv 1 0) = -(chr2 M 1 1 0 * M.ginv 0 0 + chr2 M 0 1 0 * M.ginv 1 0 +
      (chr2 M 1 1 1 * M.ginv 1 0 + chr2 M 0 1 1 * M.ginv 1 1) +
      (chr2 M 1 1 2 * M.ginv 2 0 + chr2 M 0 1 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 1 0 0)
      + (2 * (M.ginv 1 1)) * (d_rho M 1 1 0) + (2 * (M.ginv 1 2)) * (d_rho M 1 2 0)
      + (- 2 * (M.d 1 (M.ginv 0 0))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 1 (M.ginv 1 0))) * (rhoT_diag M 1)
      + (- 2 * (M.d 1 (M.ginv 2 0))) * (rhoT_off M 1 2 (by decide))
      + ((M.ginv 0 2) * (M.d 0 (M.g 1 2)) + (M.ginv 0 2) * (M.d 1 (M.g 0 2))
      + (M.ginv 2 0) * (M.d 2 (M.g 1 0)) + (M.ginv 2 0) * (M.d 1 (M.g 2 0))
      + (M.d 1 (M.g 1 0)) * (M.ginv 0 1) - (M.ginv 0 2) * (M.d 2 (M.g 1 0))
      - (M.d 0 (M.g 1 1)) * (M.ginv 1 0) - (M.d 1 (M.g 0 1)) * (M.ginv 0 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 2 0) - (M.ginv 1 1) * (M.d 1 (M.g 1 1))
      - (M.ginv 1 2) * (M.d 2 (M.g 1 1)) - 2 * (M.d 1 (M.g 0 1)) * (M.ginv 1 0)
      - 2 * (M.d 1 (M.g 0 2)) * (M.ginv 2 0) - 2 * (M.ginv 1 2) * (M.d 1 (M.g 2 1))
      + 2 * (M.ginv 1 0) * (M.d 1 (M.g 1 0))
      + 2 * (M.ginv 1 2) * (M.d 1 (M.g 1 2))) * (M.ginv_symm hg 1 0)
      + ((M.ginv 1 1) * (M.d 2 (M.g 1 1)) + (M.ginv 1 1) * (M.d 1 (M.g 2 1))
      + (M.d 2 (M.g 1 0)) * (M.ginv 0 1) + (M.d 1 (M.g 2 0)) * (M.ginv 0 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 0 1) - (M.ginv 1 2) * (M.d 1 (M.g 2 2))
      - 3 * (M.ginv 1 1) * (M.d 1 (M.g 1 2))
      - 2 * (M.d 1 (M.g 0 2)) * (M.ginv 0 1)) * (M.ginv_symm hg 2 0) + ((M.ginv 0 1)^2
      - (M.ginv 0 0) * (M.ginv 1 1)) * (congrArg (M.d 1) (hg 1 0)) + ((M.ginv 0 2) * (M.ginv 0 1)
      - (M.ginv 0 0) * (M.ginv 1 2)) * (congrArg (M.d 1) (hg 2 0)) + ((M.ginv 0 2) * (M.ginv 1 1)
      - (M.ginv 1 2) * (M.ginv 0 1)) * (congrArg (M.d 1) (hg 2 1))
  · change 2 * M.d 1 (M.ginv 1 1) = -(chr2 M 1 1 0 * M.ginv 0 1 + chr2 M 1 1 0 * M.ginv 1 0 +
      (chr2 M 1 1 1 * M.ginv 1 1 + chr2 M 1 1 1 * M.ginv 1 1) +
      (chr2 M 1 1 2 * M.ginv 2 1 + chr2 M 1 1 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 1 0 1)
      + (2 * (M.ginv 1 1)) * (d_rho M 1 1 1) + (2 * (M.ginv 1 2)) * (d_rho M 1 2 1)
      + (- 2 * (M.d 1 (M.ginv 0 1))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 1 (M.ginv 1 1))) * (rhoT_diag M 1)
      + (- 2 * (M.d 1 (M.ginv 2 1))) * (rhoT_off M 1 2 (by decide))
      + ((M.d 1 (M.g 0 2)) * (M.ginv 1 2) + (M.ginv 1 0) * (M.d 1 (M.g 0 0))
      + (M.ginv 1 2) * (M.d 1 (M.g 2 0)) + (M.ginv 2 1) * (M.d 2 (M.g 1 0))
      + (M.ginv 2 1) * (M.d 1 (M.g 2 0)) - (M.d 0 (M.g 1 1)) * (M.ginv 1 1)
      - (M.d 1 (M.g 0 1)) * (M.ginv 1 1) - (M.d 0 (M.g 1 2)) * (M.ginv 2 1)
      - 2 * (M.d 1 (M.g 0 2)) * (M.ginv 2 1)
      + 3 * (M.ginv 1 1) * (M.d 1 (M.g 1 0))) * (M.ginv_symm hg 1 0)
      + ((M.ginv 1 1) * (M.d 2 (M.g 1 1)) + (M.ginv 1 1) * (M.d 1 (M.g 2 1))
      + (M.d 2 (M.g 1 0)) * (M.ginv 0 1) + (M.d 1 (M.g 2 0)) * (M.ginv 0 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 0 1) - (M.ginv 1 2) * (M.d 1 (M.g 2 2))
      - 3 * (M.ginv 1 1) * (M.d 1 (M.g 1 2))
      - 2 * (M.d 1 (M.g 0 2)) * (M.ginv 0 1)) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 1 (M.ginv 1 2) = -(chr2 M 1 1 0 * M.ginv 0 2 + chr2 M 2 1 0 * M.ginv 1 0 +
      (chr2 M 1 1 1 * M.ginv 1 2 + chr2 M 2 1 1 * M.ginv 1 1) +
      (chr2 M 1 1 2 * M.ginv 2 2 + chr2 M 2 1 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 1 0 2)
      + (2 * (M.ginv 1 1)) * (d_rho M 1 1 2) + (2 * (M.ginv 1 2)) * (d_rho M 1 2 2)
      + (- 2 * (M.d 1 (M.ginv 0 2))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 1 (M.ginv 1 2))) * (rhoT_diag M 1)
      + (- 2 * (M.d 1 (M.ginv 2 2))) * (rhoT_off M 1 2 (by decide))
      + ((M.d 0 (M.g 1 1)) * (M.ginv 2 1) + (M.d 1 (M.g 0 1)) * (M.ginv 2 1)
      + (M.ginv 2 0) * (M.d 1 (M.g 0 0)) + (M.ginv 2 2) * (M.d 1 (M.g 2 0))
      - (M.ginv 0 2) * (M.d 1 (M.g 0 0)) - (M.d 0 (M.g 1 1)) * (M.ginv 1 2)
      - (M.d 1 (M.g 0 2)) * (M.ginv 2 2) - (M.ginv 2 1) * (M.d 1 (M.g 1 0))
      - 2 * (M.d 1 (M.g 0 1)) * (M.ginv 1 2)
      + 2 * (M.ginv 1 2) * (M.d 1 (M.g 1 0))) * (M.ginv_symm hg 1 0)
      + ((M.ginv 1 2) * (M.d 2 (M.g 1 0)) + (M.ginv 1 2) * (M.d 1 (M.g 2 0))
      + (M.ginv 0 1) * (M.d 1 (M.g 0 0)) - (M.d 0 (M.g 1 1)) * (M.ginv 1 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 1 2)
      + 2 * (M.ginv 1 1) * (M.d 1 (M.g 1 0))) * (M.ginv_symm hg 2 0)
      + ((M.d 0 (M.g 1 1)) * (M.ginv 0 1) + (M.d 1 (M.g 0 1)) * (M.ginv 0 1)
      + (M.ginv 1 1) * (M.d 1 (M.g 1 1)) + (M.ginv 1 2) * (M.d 2 (M.g 1 1))
      + (M.ginv 1 2) * (M.d 1 (M.g 2 1)) - (M.ginv 1 2) * (M.d 1 (M.g 1 2))
      - (M.d 1 (M.g 1 0)) * (M.ginv 0 1)) * (M.ginv_symm hg 2 1) + ((M.ginv 1 2) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 1)) * (congrArg (M.d 1) (hg 1 0)) + ((M.ginv 2 2) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 2)) * (congrArg (M.d 1) (hg 2 0)) + (- (M.ginv 1 2)^2
      + (M.ginv 1 1) * (M.ginv 2 2)) * (congrArg (M.d 1) (hg 2 1))
  · change 2 * M.d 1 (M.ginv 2 0) = -(chr2 M 2 1 0 * M.ginv 0 0 + chr2 M 0 1 0 * M.ginv 2 0 +
      (chr2 M 2 1 1 * M.ginv 1 0 + chr2 M 0 1 1 * M.ginv 2 1) +
      (chr2 M 2 1 2 * M.ginv 2 0 + chr2 M 0 1 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 1 0 0)
      + (2 * (M.ginv 2 1)) * (d_rho M 1 1 0) + (2 * (M.ginv 2 2)) * (d_rho M 1 2 0)
      + (- 2 * (M.d 1 (M.ginv 0 0))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 1 (M.ginv 1 0))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 1 (M.ginv 2 0))) * (rhoT_diag M 2) + (- (M.d 0 (M.g 1 1)) * (M.ginv 2 0)
      - (M.ginv 2 1) * (M.d 1 (M.g 1 1)) - (M.ginv 2 2) * (M.d 2 (M.g 1 1))
      - 2 * (M.d 1 (M.g 0 1)) * (M.ginv 2 0) - 2 * (M.ginv 2 2) * (M.d 1 (M.g 2 1))
      + 2 * (M.ginv 2 0) * (M.d 1 (M.g 1 0))
      + 2 * (M.ginv 2 2) * (M.d 1 (M.g 1 2))) * (M.ginv_symm hg 1 0)
      + ((M.ginv 0 2) * (M.d 1 (M.g 2 0)) + (M.ginv 2 0) * (M.d 2 (M.g 1 0))
      + (M.ginv 2 0) * (M.d 1 (M.g 2 0)) + (M.ginv 2 1) * (M.d 2 (M.g 1 1))
      + (M.ginv 2 1) * (M.d 1 (M.g 2 1)) + (M.d 1 (M.g 1 0)) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.d 1 (M.g 0 2)) - (M.d 1 (M.g 0 1)) * (M.ginv 0 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 2 0) - (M.ginv 2 2) * (M.d 1 (M.g 2 2))
      - 3 * (M.ginv 2 1) * (M.d 1 (M.g 1 2))
      - 2 * (M.d 1 (M.g 0 2)) * (M.ginv 2 0)) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 2) * (M.d 1 (M.g 2 1)) + (M.d 1 (M.g 0 1)) * (M.ginv 0 0)
      - (M.ginv 0 2) * (M.d 1 (M.g 1 2)) - (M.ginv 0 0) * (M.d 1 (M.g 1 0))) * (M.ginv_symm hg 2 1)
      + ((M.ginv 0 2) * (M.ginv 0 1) - (M.ginv 0 0) * (M.ginv 1 2)) * (congrArg (M.d 1) (hg 1 0))
      + ((M.ginv 0 2)^2 - (M.ginv 0 0) * (M.ginv 2 2)) * (congrArg (M.d 1) (hg 2 0))
      + ((M.ginv 0 2) * (M.ginv 1 2) - (M.ginv 2 2) * (M.ginv 0 1)) * (congrArg (M.d 1) (hg 2 1))
  · change 2 * M.d 1 (M.ginv 2 1) = -(chr2 M 2 1 0 * M.ginv 0 1 + chr2 M 1 1 0 * M.ginv 2 0 +
      (chr2 M 2 1 1 * M.ginv 1 1 + chr2 M 1 1 1 * M.ginv 2 1) +
      (chr2 M 2 1 2 * M.ginv 2 1 + chr2 M 1 1 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 1 0 1)
      + (2 * (M.ginv 2 1)) * (d_rho M 1 1 1) + (2 * (M.ginv 2 2)) * (d_rho M 1 2 1)
      + (- 2 * (M.d 1 (M.ginv 0 1))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 1 (M.ginv 1 1))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 1 (M.ginv 2 1))) * (rhoT_diag M 2) + ((M.ginv 2 0) * (M.d 1 (M.g 0 0))
      + (M.ginv 2 2) * (M.d 2 (M.g 1 0)) + (M.ginv 2 2) * (M.d 1 (M.g 2 0))
      - (M.d 0 (M.g 1 1)) * (M.ginv 2 1) - (M.d 0 (M.g 1 2)) * (M.ginv 2 2)
      + 2 * (M.ginv 2 1) * (M.d 1 (M.g 1 0))) * (M.ginv_symm hg 1 0)
      + ((M.d 0 (M.g 1 2)) * (M.ginv 1 2) + (M.d 1 (M.g 0 2)) * (M.ginv 1 2)
      + (M.ginv 1 1) * (M.d 1 (M.g 1 0)) + (M.ginv 2 1) * (M.d 2 (M.g 1 0))
      + (M.ginv 2 1) * (M.d 1 (M.g 2 0)) - (M.d 1 (M.g 0 1)) * (M.ginv 1 1)
      - (M.d 0 (M.g 1 2)) * (M.ginv 2 1) - (M.ginv 1 2) * (M.d 2 (M.g 1 0))
      - 2 * (M.d 1 (M.g 0 2)) * (M.ginv 2 1)) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 2) * (M.d 2 (M.g 1 0)) + (M.ginv 0 2) * (M.d 1 (M.g 2 0))
      + (M.d 1 (M.g 0 1)) * (M.ginv 0 1) + (M.ginv 1 2) * (M.d 1 (M.g 2 1))
      + (M.ginv 2 1) * (M.d 2 (M.g 1 1)) + (M.ginv 2 1) * (M.d 1 (M.g 2 1))
      - (M.ginv 0 2) * (M.d 0 (M.g 1 2)) - (M.ginv 1 2) * (M.d 1 (M.g 1 2))
      - (M.ginv 2 2) * (M.d 1 (M.g 2 2)) - (M.d 1 (M.g 1 0)) * (M.ginv 0 1)
      - 3 * (M.ginv 2 1) * (M.d 1 (M.g 1 2))
      - 2 * (M.ginv 0 2) * (M.d 1 (M.g 0 2))) * (M.ginv_symm hg 2 1) + ((M.ginv 0 2) * (M.ginv 1 1)
      - (M.ginv 1 2) * (M.ginv 0 1)) * (congrArg (M.d 1) (hg 1 0)) + ((M.ginv 0 2) * (M.ginv 1 2)
      - (M.ginv 2 2) * (M.ginv 0 1)) * (congrArg (M.d 1) (hg 2 0)) + ((M.ginv 1 2)^2
      - (M.ginv 1 1) * (M.ginv 2 2)) * (congrArg (M.d 1) (hg 2 1))
  · change 2 * M.d 1 (M.ginv 2 2) = -(chr2 M 2 1 0 * M.ginv 0 2 + chr2 M 2 1 0 * M.ginv 2 0 +
      (chr2 M 2 1 1 * M.ginv 1 2 + chr2 M 2 1 1 * M.ginv 2 1) +
      (chr2 M 2 1 2 * M.ginv 2 2 + chr2 M 2 1 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 1 0 2)
      + (2 * (M.ginv 2 1)) * (d_rho M 1 1 2) + (2 * (M.ginv 2 2)) * (d_rho M 1 2 2)
      + (- 2 * (M.d 1 (M.ginv 0 2))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 1 (M.ginv 1 2))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 1 (M.ginv 2 2))) * (rhoT_diag M 2) + ((M.d 1 (M.g 0 1)) * (M.ginv 2 1)
      + (M.ginv 2 0) * (M.d 1 (M.g 0 0)) + (M.ginv 2 1) * (M.d 1 (M.g 1 0))
      + (M.ginv 2 2) * (M.d 2 (M.g 1 0)) - (M.d 0 (M.g 1 1)) * (M.ginv 1 2)
      - (M.d 0 (M.g 1 2)) * (M.ginv 2 2) - (M.d 1 (M.g 0 2)) * (M.ginv 2 2)
      - 2 * (M.d 1 (M.g 0 1)) * (M.ginv 1 2) + 2 * (M.ginv 1 2) * (M.d 1 (M.g 1 0))
      + 2 * (M.ginv 2 2) * (M.d 1 (M.g 2 0))) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 2) * (M.d 0 (M.g 1 1)) + (M.ginv 2 1) * (M.d 1 (M.g 1 1))
      + (M.ginv 2 2) * (M.d 2 (M.g 1 1)) - 2 * (M.ginv 0 2) * (M.d 1 (M.g 1 0))
      - 2 * (M.ginv 2 2) * (M.d 1 (M.g 1 2)) + 2 * (M.ginv 0 2) * (M.d 1 (M.g 0 1))
      + 2 * (M.ginv 2 2) * (M.d 1 (M.g 2 1))) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 2 (M.ginv 0 0) = -(chr2 M 0 2 0 * M.ginv 0 0 + chr2 M 0 2 0 * M.ginv 0 0 +
      (chr2 M 0 2 1 * M.ginv 1 0 + chr2 M 0 2 1 * M.ginv 0 1) +
      (chr2 M 0 2 2 * M.ginv 2 0 + chr2 M 0 2 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 2 0 0)
      + (2 * (M.ginv 0 1)) * (d_rho M 2 1 0) + (2 * (M.ginv 0 2)) * (d_rho M 2 2 0)
      + (- 2 * (M.d 2 (M.ginv 0 0))) * (rhoT_diag M 0)
      + (- 2 * (M.d 2 (M.ginv 1 0))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 2 (M.ginv 2 0))) * (rhoT_off M 0 2 (by decide))
      + ((M.ginv 0 2) * (M.d 1 (M.g 2 2)) + (M.ginv 0 2) * (M.d 2 (M.g 1 2))
      + (M.ginv 0 0) * (M.d 2 (M.g 1 0)) + (M.ginv 0 0) * (M.d 1 (M.g 2 0))
      - (M.ginv 0 0) * (M.d 0 (M.g 2 1)) - (M.d 2 (M.g 1 1)) * (M.ginv 0 1)
      - 3 * (M.ginv 0 2) * (M.d 2 (M.g 2 1))
      - 2 * (M.ginv 0 0) * (M.d 2 (M.g 0 1))) * (M.ginv_symm hg 1 0)
      + (- (M.ginv 0 2) * (M.d 2 (M.g 2 2)) - (M.ginv 0 0) * (M.d 0 (M.g 2 2))
      - (M.d 1 (M.g 2 2)) * (M.ginv 0 1) - 2 * (M.ginv 0 0) * (M.d 2 (M.g 0 2))
      - 2 * (M.d 2 (M.g 1 2)) * (M.ginv 0 1) + 2 * (M.ginv 0 0) * (M.d 2 (M.g 2 0))
      + 2 * (M.ginv 0 1) * (M.d 2 (M.g 2 1))) * (M.ginv_symm hg 2 0)
  · change 2 * M.d 2 (M.ginv 0 1) = -(chr2 M 0 2 0 * M.ginv 0 1 + chr2 M 1 2 0 * M.ginv 0 0 +
      (chr2 M 0 2 1 * M.ginv 1 1 + chr2 M 1 2 1 * M.ginv 0 1) +
      (chr2 M 0 2 2 * M.ginv 2 1 + chr2 M 1 2 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 2 0 1)
      + (2 * (M.ginv 0 1)) * (d_rho M 2 1 1) + (2 * (M.ginv 0 2)) * (d_rho M 2 2 1)
      + (- 2 * (M.d 2 (M.ginv 0 1))) * (rhoT_diag M 0)
      + (- 2 * (M.d 2 (M.ginv 1 1))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 2 (M.ginv 2 1))) * (rhoT_off M 0 2 (by decide))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 0 0) + (M.d 2 (M.g 1 0)) * (M.ginv 0 1)
      + (M.d 1 (M.g 2 0)) * (M.ginv 0 1) - (M.ginv 0 2) * (M.d 0 (M.g 2 2))
      - (M.d 0 (M.g 2 1)) * (M.ginv 0 1)
      + 2 * (M.ginv 0 2) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 1 0)
      + (- (M.ginv 0 2) * (M.d 2 (M.g 2 2)) - (M.ginv 0 0) * (M.d 0 (M.g 2 2))
      - (M.d 1 (M.g 2 2)) * (M.ginv 0 1) - 2 * (M.ginv 0 0) * (M.d 2 (M.g 0 2))
      - 2 * (M.d 2 (M.g 1 2)) * (M.ginv 0 1) + 2 * (M.ginv 0 0) * (M.d 2 (M.g 2 0))
      + 2 * (M.ginv 0 1) * (M.d 2 (M.g 2 1))) * (M.ginv_symm hg 2 1) + (- (M.ginv 0 1)^2
      + (M.ginv 0 0) * (M.ginv 1 1)) * (congrArg (M.d 2) (hg 1 0)) + ((M.ginv 0 0) * (M.ginv 1 2)
      - (M.ginv 0 2) * (M.ginv 0 1)) * (congrArg (M.d 2) (hg 2 0)) + ((M.ginv 1 2) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 1)) * (congrArg (M.d 2) (hg 2 1))
  · change 2 * M.d 2 (M.ginv 0 2) = -(chr2 M 0 2 0 * M.ginv 0 2 + chr2 M 2 2 0 * M.ginv 0 0 +
      (chr2 M 0 2 1 * M.ginv 1 2 + chr2 M 2 2 1 * M.ginv 0 1) +
      (chr2 M 0 2 2 * M.ginv 2 2 + chr2 M 2 2 2 * M.ginv 0 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 0 0)) * (d_rho M 2 0 2)
      + (2 * (M.ginv 0 1)) * (d_rho M 2 1 2) + (2 * (M.ginv 0 2)) * (d_rho M 2 2 2)
      + (- 2 * (M.d 2 (M.ginv 0 2))) * (rhoT_diag M 0)
      + (- 2 * (M.d 2 (M.ginv 1 2))) * (rhoT_off M 0 1 (by decide))
      + (- 2 * (M.d 2 (M.ginv 2 2))) * (rhoT_off M 0 2 (by decide)) + ((M.ginv 0 2) * (M.ginv 0 1)
      + (M.ginv 0 0) * (M.ginv 2 1) - (M.ginv 0 0) * (M.ginv 1 2)
      - (M.ginv 2 0) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 0 0) + (M.d 2 (M.g 1 0)) * (M.ginv 0 1)
      + (M.d 1 (M.g 2 0)) * (M.ginv 0 1) - (M.ginv 0 2) * (M.d 0 (M.g 2 2))
      - (M.d 0 (M.g 1 2)) * (M.ginv 0 1)
      + 2 * (M.ginv 0 2) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 0) * (M.d 0 (M.g 1 2)) + (M.ginv 0 0) * (M.d 2 (M.g 0 1))
      + (M.d 2 (M.g 1 1)) * (M.ginv 0 1) - (M.ginv 0 2) * (M.d 1 (M.g 2 2))
      - (M.ginv 0 0) * (M.d 1 (M.g 2 0))
      + 2 * (M.ginv 0 2) * (M.d 2 (M.g 2 1))) * (M.ginv_symm hg 2 1) + ((M.ginv 0 0) * (M.ginv 1 2)
      - (M.ginv 0 2) * (M.ginv 0 1)) * (congrArg (M.d 2) (hg 1 0)) + (- (M.ginv 0 2)^2
      + (M.ginv 0 0) * (M.ginv 2 2)) * (congrArg (M.d 2) (hg 2 0)) + ((M.ginv 2 2) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 2)) * (congrArg (M.d 2) (hg 2 1))
  · change 2 * M.d 2 (M.ginv 1 0) = -(chr2 M 1 2 0 * M.ginv 0 0 + chr2 M 0 2 0 * M.ginv 1 0 +
      (chr2 M 1 2 1 * M.ginv 1 0 + chr2 M 0 2 1 * M.ginv 1 1) +
      (chr2 M 1 2 2 * M.ginv 2 0 + chr2 M 0 2 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 2 0 0)
      + (2 * (M.ginv 1 1)) * (d_rho M 2 1 0) + (2 * (M.ginv 1 2)) * (d_rho M 2 2 0)
      + (- 2 * (M.d 2 (M.ginv 0 0))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 2 (M.ginv 1 0))) * (rhoT_diag M 1)
      + (- 2 * (M.d 2 (M.ginv 2 0))) * (rhoT_off M 1 2 (by decide))
      + ((M.ginv 0 2) * (M.d 0 (M.g 2 2)) + (M.ginv 0 2) * (M.d 2 (M.g 0 2))
      + (M.ginv 1 0) * (M.d 2 (M.g 1 0)) + (M.ginv 1 0) * (M.d 1 (M.g 2 0))
      + (M.ginv 1 2) * (M.d 1 (M.g 2 2)) + (M.ginv 1 2) * (M.d 2 (M.g 1 2))
      + (M.d 2 (M.g 1 0)) * (M.ginv 0 1) - (M.ginv 0 2) * (M.d 2 (M.g 2 0))
      - (M.d 2 (M.g 0 1)) * (M.ginv 0 1) - (M.ginv 1 0) * (M.d 0 (M.g 2 1))
      - (M.d 0 (M.g 2 2)) * (M.ginv 2 0) - (M.ginv 1 1) * (M.d 2 (M.g 1 1))
      - 3 * (M.ginv 1 2) * (M.d 2 (M.g 2 1)) - 2 * (M.d 2 (M.g 0 1)) * (M.ginv 1 0)
      - 2 * (M.d 2 (M.g 0 2)) * (M.ginv 2 0)
      + 2 * (M.ginv 2 0) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 1 0)
      + (- (M.d 0 (M.g 2 2)) * (M.ginv 0 1) - (M.ginv 1 1) * (M.d 1 (M.g 2 2))
      - (M.ginv 1 2) * (M.d 2 (M.g 2 2)) - 2 * (M.d 2 (M.g 0 2)) * (M.ginv 0 1)
      - 2 * (M.ginv 1 1) * (M.d 2 (M.g 1 2)) + 2 * (M.ginv 1 1) * (M.d 2 (M.g 2 1))
      + 2 * (M.ginv 0 1) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 2 0) + ((M.ginv 0 1)^2
      - (M.ginv 0 0) * (M.ginv 1 1)) * (congrArg (M.d 2) (hg 1 0)) + ((M.ginv 0 2) * (M.ginv 0 1)
      - (M.ginv 0 0) * (M.ginv 1 2)) * (congrArg (M.d 2) (hg 2 0)) + ((M.ginv 0 2) * (M.ginv 1 1)
      - (M.ginv 1 2) * (M.ginv 0 1)) * (congrArg (M.d 2) (hg 2 1))
  · change 2 * M.d 2 (M.ginv 1 1) = -(chr2 M 1 2 0 * M.ginv 0 1 + chr2 M 1 2 0 * M.ginv 1 0 +
      (chr2 M 1 2 1 * M.ginv 1 1 + chr2 M 1 2 1 * M.ginv 1 1) +
      (chr2 M 1 2 2 * M.ginv 2 1 + chr2 M 1 2 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 2 0 1)
      + (2 * (M.ginv 1 1)) * (d_rho M 2 1 1) + (2 * (M.ginv 1 2)) * (d_rho M 2 2 1)
      + (- 2 * (M.d 2 (M.ginv 0 1))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 2 (M.ginv 1 1))) * (rhoT_diag M 1)
      + (- 2 * (M.d 2 (M.ginv 2 1))) * (rhoT_off M 1 2 (by decide))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 1 0) + (M.d 2 (M.g 0 2)) * (M.ginv 1 2)
      + (M.ginv 1 1) * (M.d 1 (M.g 2 0)) + (M.ginv 1 2) * (M.d 2 (M.g 2 0))
      - (M.d 2 (M.g 0 1)) * (M.ginv 1 1) - (M.d 0 (M.g 2 1)) * (M.ginv 1 1)
      - (M.d 0 (M.g 2 2)) * (M.ginv 2 1) - 2 * (M.d 2 (M.g 0 2)) * (M.ginv 2 1)
      + 2 * (M.ginv 1 1) * (M.d 2 (M.g 1 0))
      + 2 * (M.ginv 2 1) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 1 0)
      + (- (M.d 0 (M.g 2 2)) * (M.ginv 0 1) - (M.ginv 1 1) * (M.d 1 (M.g 2 2))
      - (M.ginv 1 2) * (M.d 2 (M.g 2 2)) - 2 * (M.d 2 (M.g 0 2)) * (M.ginv 0 1)
      - 2 * (M.ginv 1 1) * (M.d 2 (M.g 1 2)) + 2 * (M.ginv 1 1) * (M.d 2 (M.g 2 1))
      + 2 * (M.ginv 0 1) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 2 1)
  · change 2 * M.d 2 (M.ginv 1 2) = -(chr2 M 1 2 0 * M.ginv 0 2 + chr2 M 2 2 0 * M.ginv 1 0 +
      (chr2 M 1 2 1 * M.ginv 1 2 + chr2 M 2 2 1 * M.ginv 1 1) +
      (chr2 M 1 2 2 * M.ginv 2 2 + chr2 M 2 2 2 * M.ginv 1 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 1 0)) * (d_rho M 2 0 2)
      + (2 * (M.ginv 1 1)) * (d_rho M 2 1 2) + (2 * (M.ginv 1 2)) * (d_rho M 2 2 2)
      + (- 2 * (M.d 2 (M.ginv 0 2))) * (rhoT_off M 1 0 (by decide))
      + (- 2 * (M.d 2 (M.ginv 1 2))) * (rhoT_diag M 1)
      + (- 2 * (M.d 2 (M.ginv 2 2))) * (rhoT_off M 1 2 (by decide))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 2 0) + (M.d 2 (M.g 0 1)) * (M.ginv 2 1)
      + (M.d 0 (M.g 2 1)) * (M.ginv 2 1) + (M.ginv 1 2) * (M.d 2 (M.g 1 0))
      + (M.ginv 1 2) * (M.d 1 (M.g 2 0)) + (M.ginv 2 2) * (M.d 2 (M.g 2 0))
      - (M.ginv 0 2) * (M.d 2 (M.g 0 0)) - (M.d 0 (M.g 2 1)) * (M.ginv 1 2)
      - (M.d 2 (M.g 0 2)) * (M.ginv 2 2) - (M.ginv 2 1) * (M.d 1 (M.g 2 0))
      - 2 * (M.d 2 (M.g 0 1)) * (M.ginv 1 2)) * (M.ginv_symm hg 1 0) + ((M.ginv 0 2) * (M.ginv 1 1)
      + (M.ginv 2 1) * (M.ginv 0 1) - (M.ginv 2 0) * (M.ginv 1 1)
      - (M.ginv 1 2) * (M.ginv 0 1)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 0 1) + (M.ginv 1 1) * (M.d 2 (M.g 1 0))
      + (M.ginv 1 1) * (M.d 1 (M.g 2 0)) - (M.d 0 (M.g 1 2)) * (M.ginv 1 1)
      - (M.d 0 (M.g 2 2)) * (M.ginv 1 2)
      + 2 * (M.ginv 1 2) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 2 0)
      + ((M.d 0 (M.g 1 2)) * (M.ginv 0 1) + (M.d 2 (M.g 0 1)) * (M.ginv 0 1)
      + (M.ginv 1 1) * (M.d 2 (M.g 1 1)) - (M.ginv 1 2) * (M.d 1 (M.g 2 2))
      - (M.d 1 (M.g 2 0)) * (M.ginv 0 1)
      + 2 * (M.ginv 1 2) * (M.d 2 (M.g 2 1))) * (M.ginv_symm hg 2 1) + ((M.ginv 1 2) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 1)) * (congrArg (M.d 2) (hg 1 0)) + ((M.ginv 2 2) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.ginv 1 2)) * (congrArg (M.d 2) (hg 2 0)) + (- (M.ginv 1 2)^2
      + (M.ginv 1 1) * (M.ginv 2 2)) * (congrArg (M.d 2) (hg 2 1))
  · change 2 * M.d 2 (M.ginv 2 0) = -(chr2 M 2 2 0 * M.ginv 0 0 + chr2 M 0 2 0 * M.ginv 2 0 +
      (chr2 M 2 2 1 * M.ginv 1 0 + chr2 M 0 2 1 * M.ginv 2 1) +
      (chr2 M 2 2 2 * M.ginv 2 0 + chr2 M 0 2 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 2 0 0)
      + (2 * (M.ginv 2 1)) * (d_rho M 2 1 0) + (2 * (M.ginv 2 2)) * (d_rho M 2 2 0)
      + (- 2 * (M.d 2 (M.ginv 0 0))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 2 (M.ginv 1 0))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 2 (M.ginv 2 0))) * (rhoT_diag M 2) + ((M.ginv 2 0) * (M.d 2 (M.g 1 0))
      + (M.ginv 2 0) * (M.d 1 (M.g 2 0)) + (M.ginv 2 2) * (M.d 1 (M.g 2 2))
      + (M.ginv 2 2) * (M.d 2 (M.g 1 2)) - (M.d 0 (M.g 2 1)) * (M.ginv 2 0)
      - (M.ginv 2 1) * (M.d 2 (M.g 1 1)) - 3 * (M.ginv 2 2) * (M.d 2 (M.g 2 1))
      - 2 * (M.d 2 (M.g 0 1)) * (M.ginv 2 0)) * (M.ginv_symm hg 1 0)
      + ((M.ginv 0 2) * (M.d 2 (M.g 2 0)) + (M.d 2 (M.g 1 0)) * (M.ginv 0 1)
      - (M.ginv 0 2) * (M.d 2 (M.g 0 2)) - (M.d 2 (M.g 0 1)) * (M.ginv 0 1)
      - (M.d 0 (M.g 2 2)) * (M.ginv 2 0) - (M.ginv 2 1) * (M.d 1 (M.g 2 2))
      - (M.ginv 2 2) * (M.d 2 (M.g 2 2)) - 2 * (M.d 2 (M.g 0 2)) * (M.ginv 2 0)
      - 2 * (M.ginv 2 1) * (M.d 2 (M.g 1 2)) + 2 * (M.ginv 2 0) * (M.d 2 (M.g 2 0))
      + 2 * (M.ginv 2 1) * (M.d 2 (M.g 2 1))) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 2) * (M.d 2 (M.g 2 1)) + (M.ginv 0 0) * (M.d 2 (M.g 0 1))
      - (M.ginv 0 2) * (M.d 2 (M.g 1 2)) - (M.ginv 0 0) * (M.d 2 (M.g 1 0))) * (M.ginv_symm hg 2 1)
      + ((M.ginv 0 2) * (M.ginv 0 1) - (M.ginv 0 0) * (M.ginv 1 2)) * (congrArg (M.d 2) (hg 1 0))
      + ((M.ginv 0 2)^2 - (M.ginv 0 0) * (M.ginv 2 2)) * (congrArg (M.d 2) (hg 2 0))
      + ((M.ginv 0 2) * (M.ginv 1 2) - (M.ginv 2 2) * (M.ginv 0 1)) * (congrArg (M.d 2) (hg 2 1))
  · change 2 * M.d 2 (M.ginv 2 1) = -(chr2 M 2 2 0 * M.ginv 0 1 + chr2 M 1 2 0 * M.ginv 2 0 +
      (chr2 M 2 2 1 * M.ginv 1 1 + chr2 M 1 2 1 * M.ginv 2 1) +
      (chr2 M 2 2 2 * M.ginv 2 1 + chr2 M 1 2 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 2 0 1)
      + (2 * (M.ginv 2 1)) * (d_rho M 2 1 1) + (2 * (M.ginv 2 2)) * (d_rho M 2 2 1)
      + (- 2 * (M.d 2 (M.ginv 0 1))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 2 (M.ginv 1 1))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 2 (M.ginv 2 1))) * (rhoT_diag M 2) + ((M.d 2 (M.g 0 0)) * (M.ginv 2 0)
      + (M.ginv 2 1) * (M.d 2 (M.g 1 0)) + (M.ginv 2 1) * (M.d 1 (M.g 2 0))
      - (M.d 0 (M.g 2 1)) * (M.ginv 2 1) - (M.d 0 (M.g 2 2)) * (M.ginv 2 2)
      + 2 * (M.ginv 2 2) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 1 0)
      + ((M.d 0 (M.g 2 2)) * (M.ginv 1 2) + (M.d 2 (M.g 0 2)) * (M.ginv 1 2)
      + (M.ginv 1 1) * (M.d 2 (M.g 1 0)) - (M.d 2 (M.g 0 1)) * (M.ginv 1 1)
      - (M.d 0 (M.g 2 2)) * (M.ginv 2 1) - (M.ginv 1 2) * (M.d 2 (M.g 2 0))
      - 2 * (M.d 2 (M.g 0 2)) * (M.ginv 2 1)
      + 2 * (M.ginv 2 1) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 2 0)
      + ((M.d 2 (M.g 0 1)) * (M.ginv 0 1) + (M.ginv 1 2) * (M.d 2 (M.g 2 1))
      - (M.ginv 0 2) * (M.d 0 (M.g 2 2)) - (M.ginv 1 2) * (M.d 2 (M.g 1 2))
      - (M.ginv 2 1) * (M.d 1 (M.g 2 2)) - (M.ginv 2 2) * (M.d 2 (M.g 2 2))
      - (M.d 2 (M.g 1 0)) * (M.ginv 0 1) - 2 * (M.ginv 0 2) * (M.d 2 (M.g 0 2))
      - 2 * (M.ginv 2 1) * (M.d 2 (M.g 1 2)) + 2 * (M.ginv 0 2) * (M.d 2 (M.g 2 0))
      + 2 * (M.ginv 2 1) * (M.d 2 (M.g 2 1))) * (M.ginv_symm hg 2 1) + ((M.ginv 0 2) * (M.ginv 1 1)
      - (M.ginv 1 2) * (M.ginv 0 1)) * (congrArg (M.d 2) (hg 1 0)) + ((M.ginv 0 2) * (M.ginv 1 2)
      - (M.ginv 2 2) * (M.ginv 0 1)) * (congrArg (M.d 2) (hg 2 0)) + ((M.ginv 1 2)^2
      - (M.ginv 1 1) * (M.ginv 2 2)) * (congrArg (M.d 2) (hg 2 1))
  · change 2 * M.d 2 (M.ginv 2 2) = -(chr2 M 2 2 0 * M.ginv 0 2 + chr2 M 2 2 0 * M.ginv 2 0 +
      (chr2 M 2 2 1 * M.ginv 1 2 + chr2 M 2 2 1 * M.ginv 2 1) +
      (chr2 M 2 2 2 * M.ginv 2 2 + chr2 M 2 2 2 * M.ginv 2 2))
    simp only [chr2, Fin.sum_univ_three]
    linear_combination (exp := 1) (2 * (M.ginv 2 0)) * (d_rho M 2 0 2)
      + (2 * (M.ginv 2 1)) * (d_rho M 2 1 2) + (2 * (M.ginv 2 2)) * (d_rho M 2 2 2)
      + (- 2 * (M.d 2 (M.ginv 0 2))) * (rhoT_off M 2 0 (by decide))
      + (- 2 * (M.d 2 (M.ginv 1 2))) * (rhoT_off M 2 1 (by decide))
      + (- 2 * (M.d 2 (M.ginv 2 2))) * (rhoT_diag M 2) + ((M.ginv 0 2) * (M.ginv 2 1)
      - (M.ginv 2 0) * (M.ginv 1 2)) * (congrArg (M.d 0) (hg 2 1))
      + ((M.d 2 (M.g 0 0)) * (M.ginv 2 0) + (M.d 2 (M.g 0 1)) * (M.ginv 2 1)
      + (M.ginv 1 2) * (M.d 2 (M.g 1 0)) + (M.ginv 1 2) * (M.d 1 (M.g 2 0))
      + (M.ginv 2 1) * (M.d 2 (M.g 1 0)) - (M.d 0 (M.g 1 2)) * (M.ginv 1 2)
      - (M.d 0 (M.g 2 2)) * (M.ginv 2 2) - (M.d 2 (M.g 0 2)) * (M.ginv 2 2)
      - 2 * (M.d 2 (M.g 0 1)) * (M.ginv 1 2)
      + 3 * (M.ginv 2 2) * (M.d 2 (M.g 2 0))) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 2) * (M.d 0 (M.g 1 2)) + (M.ginv 2 1) * (M.d 2 (M.g 1 1))
      - (M.ginv 0 2) * (M.d 2 (M.g 1 0)) - (M.ginv 0 2) * (M.d 1 (M.g 2 0))
      - (M.ginv 2 2) * (M.d 1 (M.g 2 2)) - (M.ginv 2 2) * (M.d 2 (M.g 1 2))
      + 2 * (M.ginv 0 2) * (M.d 2 (M.g 0 1))
      + 3 * (M.ginv 2 2) * (M.d 2 (M.g 2 1))) * (M.ginv_symm hg 2 1)

/-! ### The Ricci tensor of the rescaled metric -/

/-- `2 ∇_j ∇_k u` (the 2-scaled Hessian of `u`). -/
def hess2 (M : Metric3 R) (u : R) (j k : Fin 3) : R := cov2 M.d (chr2 M) (fun k => M.d k u) j k

/-- `2 Δu = g^{ab} (2 ∇_a ∇_b u)`. -/
def lap2 (M : Metric3 R) (u : R) : R := ∑ a, ∑ b, M.ginv a b * hess2 M u a b

/-- `|du|²_g = g^{ab} ∂_a u ∂_b u`. -/
def gradSq (M : Metric3 R) (u : R) : R := ∑ a, ∑ b, M.ginv a b * M.d a u * M.d b u

set_option maxHeartbeats 40000000 in
-- The generated `linear_combination` certificates are large.
/-- **Ricci tensor of `u g`** (4-scaled, `v = u⁻¹`):
`4Ric' = 4Ric - v (2∇²u) + 3v² du⊗du - (v (2Δu) - v² |du|²) g`. -/
theorem ric4_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (j k : Fin 3) :
    ric4 (M.conformal u v huv) j k = ric4 M j k - v * hess2 M u j k +
      3 * (v * v) * (M.d j u * M.d k u) - (v * lap2 M u - v * v * gradSq M u) * M.g j k := by
  fin_cases j <;> fin_cases k
  · change ric4 (M.conformal u v huv) 0 0 = ric4 M 0 0 - v * hess2 M u 0 0 +
      3 * (v * v) * (M.d 0 u * M.d 0 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 0 0
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (- 2 * v * (M.ginv 1 0) * (M.d 0 (M.d 0 u))
      - 2 * v * (M.d 0 u) * (M.d 0 (M.ginv 1 0)) - 2 * (M.ginv 1 0) * (M.d 0 v) * (M.d 0 u)
      + v * (M.ginv 1 0) * (chr2 M 2 0 0) * (M.d 2 u)
      + v * (M.ginv 2 0) * (chr2 M 1 0 0) * (M.d 2 u)
      + (M.g 0 1) * v^2 * (M.ginv 1 0)^2 * (M.d 0 u)^2
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 0 0)
      - v * (M.ginv 1 1) * (chr2 M 0 0 0) * (M.d 1 u)
      - v * (M.ginv 1 2) * (chr2 M 0 0 0) * (M.d 2 u)
      - (M.g 1 0) * v^2 * (M.ginv 1 0)^2 * (M.d 0 u)^2
      - 2 * v * (M.ginv 1 0) * (chr2 M 1 0 1) * (M.d 0 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 1 0 2) * (M.d 0 u)
      + 2 * v * (M.ginv 1 0) * (chr2 M 1 0 0) * (M.d 1 u)
      + (M.ginv 0 1) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 0) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 0) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (hg 1 0)
      + (- 2 * v * (M.d 0 (M.ginv 2 0)) * (M.d 0 u) - 2 * v * (M.ginv 2 0) * (M.d 0 (M.d 0 u))
      - 2 * (M.ginv 2 0) * (M.d 0 v) * (M.d 0 u) + v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 2 0 0)
      + v * (M.ginv 2 0) * (chr2 M 1 0 0) * (M.d 1 u)
      + (M.g 0 2) * v^2 * (M.ginv 2 0)^2 * (M.d 0 u)^2
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 0 0)
      - v * (M.ginv 2 1) * (chr2 M 0 0 0) * (M.d 1 u)
      - v * (M.ginv 2 2) * (chr2 M 0 0 0) * (M.d 2 u)
      - (M.g 2 0) * v^2 * (M.ginv 2 0)^2 * (M.d 0 u)^2
      - 2 * v * (M.ginv 1 0) * (chr2 M 2 0 1) * (M.d 0 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 2 0 2) * (M.d 0 u)
      + 2 * v * (M.ginv 2 0) * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 2 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 2 0) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.d 0 (M.d 1 u)) - 2 * v * (M.d 0 (M.g 0 0)) * (M.d 1 u)
      - 2 * v * (M.d 0 u) * (M.d 0 (M.g 1 0)) - 2 * (M.g 0 0) * (M.d 0 v) * (M.d 1 u)
      + 2 * v * (M.d 0 (M.g 0 1)) * (M.d 0 u) + 2 * v * (M.d 0 u) * (M.d 1 (M.g 0 0))
      + 2 * (M.g 0 0) * (M.d 0 u) * (M.d 1 v) + 4 * v * (M.g 0 0) * (M.d 1 (M.d 0 u))
      + v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 0 0) + v * (M.g 0 0) * (chr2 M 0 0 0) * (M.d 1 u)
      + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 1 1 1) + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 2 2 1)
      + v * (M.g 0 1) * (chr2 M 2 0 0) * (M.d 2 u) - v * (chr2 M 0 0 1) * (M.g 0 0) * (M.d 0 u)
      - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 0) - v * (M.g 0 0) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.g 0 0) * (chr2 M 2 1 0) * (M.d 2 u) - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 0 0)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 0 0) - (M.ginv 1 0) * v^2 * (M.g 0 0)^2 * (M.d 1 u)^2
      - (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2 - 2 * v * (M.g 0 0) * (chr2 M 1 0 1) * (M.d 1 u)
      - 2 * v * (M.g 0 0) * (chr2 M 2 0 1) * (M.d 2 u)
      - 2 * (M.ginv 0 1) * v^2 * (M.g 0 0)^2 * (M.d 1 u)^2
      + 2 * v * (chr2 M 1 0 0) * (M.d 1 u) * (M.g 0 1)
      + (M.g 0 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 2) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 1 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      - 2 * (M.g 0 2) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 2 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      - 2 * (M.g 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 2 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 2 * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 0 2)^2
      + 4 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 0 1)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 2 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 3 * (M.g 0 2) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 2 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v * (M.d 0 (M.g 2 0)) * (M.d 0 u) - 2 * v * (M.g 0 0) * (M.d 0 (M.d 2 u))
      - 2 * v * (M.d 0 (M.g 0 0)) * (M.d 2 u) - 2 * (M.g 0 0) * (M.d 0 v) * (M.d 2 u)
      + 2 * v * (M.d 0 (M.g 0 2)) * (M.d 0 u) + 2 * v * (M.d 0 u) * (M.d 2 (M.g 0 0))
      + 2 * (M.g 0 0) * (M.d 0 u) * (M.d 2 v) + 4 * v * (M.d 2 (M.d 0 u)) * (M.g 0 0)
      + v * (M.g 0 2) * (chr2 M 1 0 0) * (M.d 1 u) + v * (M.g 0 0) * (chr2 M 0 0 0) * (M.d 2 u)
      + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 1 1 2) + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 2 2 2)
      + v * (chr2 M 1 0 0) * (M.g 0 1) * (M.d 2 u) - v * (chr2 M 0 0 2) * (M.g 0 0) * (M.d 0 u)
      - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 0) - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 1 2 0)
      - v * (M.g 0 0) * (chr2 M 2 2 0) * (M.d 2 u) - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 1 0 0)
      - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 0 0) - (M.ginv 2 0) * v^2 * (M.g 0 0)^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2 - 2 * v * (M.g 0 0) * (chr2 M 1 0 2) * (M.d 1 u)
      - 2 * v * (M.g 0 0) * (chr2 M 2 0 2) * (M.d 2 u)
      - 2 * (M.ginv 0 2) * v^2 * (M.g 0 0)^2 * (M.d 2 u)^2
      + 2 * v * (M.g 0 2) * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 0 2) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 3 * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      - 2 * (M.g 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.g 2 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 0) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 2 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 0 2)^2
      + 4 * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 0 2)^2
      + (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 3 * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 3 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + 3 * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 0 (M.ginv 2 1)) * (M.d 0 u) - 2 * v * (M.ginv 2 1) * (M.d 0 (M.d 0 u))
      - 2 * (M.ginv 2 1) * (M.d 0 v) * (M.d 0 u) + v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 2 0 0)
      + v * (M.ginv 2 1) * (chr2 M 0 0 0) * (M.d 0 u)
      - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 0 0)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 1 0 0)
      - v * (M.ginv 2 2) * (chr2 M 1 0 0) * (M.d 2 u)
      - (M.g 2 1) * v^2 * (M.ginv 2 1)^2 * (M.d 0 u)^2
      - (M.g 1 2) * v^2 * (M.ginv 2 1)^2 * (M.d 0 u)^2
      - 2 * v * (chr2 M 2 0 1) * (M.ginv 1 1) * (M.d 0 u)
      - 2 * v * (M.ginv 2 1) * (chr2 M 2 0 2) * (M.d 0 u)
      + 2 * v * (M.ginv 2 1) * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      + (M.g 0 0) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 0) * (M.ginv 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 2 1)^2
      + 2 * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 4 * (M.g 0 2) * (M.ginv 2 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * v * (M.d 0 (M.g 2 1)) * (M.d 0 u) - 2 * v * (M.d 0 (M.g 0 1)) * (M.d 2 u)
      - 2 * v * (M.g 1 2) * (M.d 0 (M.d 0 u)) - 2 * v * (M.d 1 u) * (M.d 2 (M.g 0 0))
      - 2 * v * (M.g 0 1) * (M.d 0 (M.d 2 u)) - 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 v)
      - 2 * (M.g 1 2) * (M.d 0 v) * (M.d 0 u) - 2 * (M.d 0 v) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.d 0 (M.d 1 u)) + 2 * v * (M.d 0 (M.g 0 2)) * (M.d 1 u)
      + 2 * (M.g 0 2) * (M.d 0 v) * (M.d 1 u) + 4 * v * (M.d 2 (M.d 0 u)) * (M.g 0 1)
      + 4 * v * (M.d 0 u) * (M.d 2 (M.g 0 1)) + 4 * (M.d 0 u) * (M.g 0 1) * (M.d 2 v)
      + v * (chr2 M 0 0 2) * (M.g 0 0) * (M.d 1 u) + v * (M.g 1 1) * (chr2 M 1 0 0) * (M.d 2 u)
      + v * (M.g 1 2) * (chr2 M 0 0 0) * (M.d 0 u) + v * (chr2 M 0 0 0) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (chr2 M 0 0 0) * (M.d 1 u) - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.g 0 0) * (chr2 M 1 1 2) * (M.d 1 u) - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 1 2 1)
      - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 2 2 2) - v * (M.g 0 0) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.g 2 2) * (M.d 1 u) * (chr2 M 2 0 0) - (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 1) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.ginv 2 1) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      - (M.ginv 2 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      - (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.ginv 1 2) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      - (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      - 2 * v * (chr2 M 0 0 2) * (M.d 0 u) * (M.g 0 1)
      - 2 * v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 0 u)
      - 2 * v * (M.g 1 2) * (chr2 M 2 0 2) * (M.d 0 u)
      - 2 * v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (chr2 M 2 0 2) * (M.d 1 u)
      + 2 * v * (M.g 1 2) * (chr2 M 2 0 0) * (M.d 2 u)
      + 2 * v * (M.d 0 u) * (chr2 M 1 1 2) * (M.g 0 1)
      + 2 * v * (M.d 0 u) * (M.g 0 1) * (chr2 M 2 2 2)
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      + (M.g 0 0) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 2) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 3 * (M.ginv 0 2) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 0 2)^2
      - 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 6 * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) - v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)
      + 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) - v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u) + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)
      + 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) - v * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u)
      - 2 * v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u) + 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)
      + 2 * v * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 2 2 1)
      + (2 * v * (M.g 0 0) * (M.d 0 u)) * (congrArg (M.d 1) (M.ginv_symm hg 1 0))
      + (4 * v * (M.g 0 2) * (M.ginv 1 2) + 4 * v * (M.ginv 0 1) * (M.g 0 0)
      + 4 * v * (M.ginv 1 1) * (M.g 0 1)) * (hd 1 0 u)
      + (- 2 * v * (M.ginv 0 1) * (M.d 0 u)) * (congrArg (M.d 0) (hg 1 0))
      + (- 2 * v * (M.g 0 0) * (M.d 1 u)) * (congrArg (M.d 0) (M.ginv_symm hg 1 0))
      + (2 * v * (M.g 0 0) * (M.d 0 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 0))
      + (4 * v * (M.g 0 2) * (M.ginv 2 2) + 4 * v * (M.ginv 0 2) * (M.g 0 0)
      + 4 * v * (M.ginv 1 2) * (M.g 0 1)) * (hd 2 0 u) + (- 2 * v * (M.g 0 0) * (M.d 1 u)
      + 4 * v * (M.d 0 u) * (M.g 0 1)) * (congrArg (M.d 2) (M.ginv_symm hg 2 1))
      + (- 2 * v * (M.ginv 1 2) * (M.d 0 u)) * (congrArg (M.d 0) (hg 2 1))
      + (- 2 * v * (M.g 0 0) * (M.d 2 u)) * (congrArg (M.d 0) (M.ginv_symm hg 2 0))
      + (- 2 * v * (M.g 1 2) * (M.d 0 u) - 2 * v * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.d 1 u)) * (congrArg (M.d 0) (M.ginv_symm hg 2 1))
      + (- 2 * v * (M.ginv 0 2) * (M.d 0 u)) * (congrArg (M.d 0) (hg 2 0))
      + (- v * (M.ginv 0 1) * (M.d 1 u)
      - v * (M.ginv 0 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 0)
      + (- v * (M.ginv 0 1) * (chr2 M 1 0 0) * (M.d 1 u)
      - v * (M.ginv 0 2) * (chr2 M 1 0 0) * (M.d 2 u)) * (hg 1 0)
      + (- v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 2 0 0)
      - v * (M.ginv 0 2) * (chr2 M 2 0 0) * (M.d 2 u)) * (hg 2 0)
      + (- v * (M.g 0 0) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (v * (chr2 M 0 0 2) * (M.g 0 0) * (M.d 1 u)) * (M.ginv_symm hg 2 1)
      + (- v * (M.g 0 0) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (- v * (M.ginv 1 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 1 1)
      + (- v * (chr2 M 0 0 1) * (M.ginv 1 1) * (M.d 0 u)) * (hg 1 0)
      + (- v * (chr2 M 2 0 1) * (M.ginv 1 1) * (M.d 0 u)) * (hg 2 1)
      + (- v * (M.g 1 1) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 0 1 1)
      + (v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 0 0)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 0 u)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (- 2 * v * (chr2 M 0 0 2) * (M.ginv 1 2) * (M.d 0 u)) * (hg 1 0)
      + (- 2 * v * (M.g 1 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 0 1 2)
      + (2 * v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 0 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 2 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 2 2)
      + (- v * (chr2 M 0 0 2) * (M.ginv 2 2) * (M.d 0 u)) * (hg 2 0)
      + (- v * (chr2 M 1 0 2) * (M.ginv 2 2) * (M.d 0 u)) * (hg 2 1)
      + (- v * (M.g 2 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 0 2 2)
      + (v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 0 0)) * (M.ginv_symm hg 2 0)
      + (v * (chr2 M 2 0 1) * (M.g 2 2) * (M.d 0 u)) * (M.ginv_symm hg 2 1)
      + (- 4 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u) - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)
      - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u)) * (d_inv (M.d 0) u v huv)
      + (v * (M.ginv 0 1) * (M.d 0 u) - v * (M.ginv 1 1) * (M.d 1 u)
      - v * (M.ginv 1 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 0)
      + (v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 1 1 0)
      - v * (M.ginv 1 1) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.ginv 1 2) * (chr2 M 1 1 0) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 1 0)
      - v * (M.ginv 1 1) * (chr2 M 2 1 0) * (M.d 1 u)
      - v * (M.ginv 1 2) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u)
      - 2 * v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (- 2 * v * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1)
      - 2 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 1 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 1 1) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (2 * v * (M.ginv 1 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 0 1)
      + (2 * v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 2 1 0)) * (hg 2 1)
      + (2 * v * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 0 0) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (- v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 2)) * (M.ginv_symm hg 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.g 0 0) * (M.d 1 u)
      + 2 * v * (M.d 0 u) * (M.g 0 1)) * (two_mul_d_ginv_x M hg 1 1 1)
      + (v * (M.g 0 0) * (chr2 M 1 1 0) * (M.d 1 u)
      - 2 * v * (M.d 0 u) * (chr2 M 1 1 0) * (M.g 0 1)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 0) * (chr2 M 1 1 2) * (M.d 1 u)
      - 2 * v * (M.d 0 u) * (chr2 M 1 1 2) * (M.g 0 1)) * (M.ginv_symm hg 2 1)
      + (- 4 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)
      + 2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.g 0 0) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (v * (M.g 0 0) * (chr2 M 2 1 0) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.d 0 u) * (chr2 M 2 1 0)) * (M.ginv_symm hg 1 0)
      + (v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (- 2 * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) - 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) + 4 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)
      + 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1)) * (d_inv (M.d 1) u v huv)
      + (v * (M.ginv 0 2) * (M.d 0 u) - v * (M.ginv 1 2) * (M.d 1 u)
      - v * (M.ginv 2 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 0 0)
      + (v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 1 2 0)
      - v * (M.ginv 1 2) * (M.d 1 u) * (chr2 M 1 2 0)
      - v * (M.ginv 2 2) * (chr2 M 1 2 0) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 2 2 0)
      - v * (M.ginv 1 2) * (M.d 1 u) * (chr2 M 2 2 0)
      - v * (M.ginv 2 2) * (chr2 M 2 2 0) * (M.d 2 u)) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.g 0 0) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1)
      - 2 * v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (2 * v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (2 * v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 2 2 0)) * (hg 2 1)
      + (2 * v * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (2 * v * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (2 * v * (M.ginv 2 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 0 2)
      + (2 * v * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (- v * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.g 0 0) * (M.d 1 u)
      + 2 * v * (M.d 0 u) * (M.g 0 1)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (v * (M.g 0 0) * (M.d 1 u) * (chr2 M 2 2 0)
      - 2 * v * (M.d 0 u) * (chr2 M 2 2 0) * (M.g 0 1)) * (M.ginv_symm hg 1 0)
      + (v * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u)
      - 2 * v * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.g 0 0) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 2 2)
      + (v * (M.g 0 0) * (chr2 M 2 2 0) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.d 0 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 2 0)
      + (v * (M.g 0 0) * (chr2 M 2 2 1) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.d 0 u) * (chr2 M 2 2 1)) * (M.ginv_symm hg 2 1)
      + (- 4 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)
      + 2 * v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- 4 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)
      + 2 * v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) - 2 * (M.g 0 0) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) + 4 * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u)
      + 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1)) * (d_inv (M.d 2) u v huv) + (- v^2 * (M.d 0 u)^2
      + 2 * v * (M.d 0 (M.d 0 u)) - v * (chr2 M 0 0 0) * (M.d 0 u) - v * (chr2 M 1 0 0) * (M.d 1 u)
      - v * (chr2 M 2 0 0) * (M.d 2 u) + (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_diag M 0)
      + ((M.ginv 0 1) * v^2 * (M.d 0 u)^2 - 2 * v * (M.ginv 0 1) * (M.d 0 (M.d 0 u))
      + v * (M.ginv 0 1) * (chr2 M 0 0 0) * (M.d 0 u)
      + v * (M.ginv 0 1) * (chr2 M 1 0 0) * (M.d 1 u)
      + v * (M.ginv 0 1) * (chr2 M 2 0 0) * (M.d 2 u)
      - (M.ginv 0 1) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + ((M.ginv 0 2) * v^2 * (M.d 0 u)^2 - 2 * v * (M.ginv 0 2) * (M.d 0 (M.d 0 u))
      + v * (M.ginv 0 2) * (chr2 M 0 0 0) * (M.d 0 u)
      + v * (M.ginv 0 2) * (chr2 M 1 0 0) * (M.d 1 u)
      + v * (M.ginv 0 2) * (chr2 M 2 0 0) * (M.d 2 u)
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 2 * (M.g 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + (2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (4 * v * (M.d 0 (M.d 1 u)) - 2 * v * (chr2 M 0 0 1) * (M.d 0 u)
      - 2 * v * (chr2 M 1 0 1) * (M.d 1 u) - 2 * v * (chr2 M 2 0 1) * (M.d 2 u)
      - 2 * (M.d 0 u) * (M.d 1 u) * v^2 - 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (rhoT_off M 1 0 (by decide))
      + (- 4 * v * (M.ginv 1 1) * (M.d 0 (M.d 1 u))
      + 2 * v * (chr2 M 0 0 1) * (M.ginv 1 1) * (M.d 0 u)
      + 2 * v * (chr2 M 1 0 1) * (M.ginv 1 1) * (M.d 1 u)
      + 2 * v * (chr2 M 2 0 1) * (M.ginv 1 1) * (M.d 2 u)
      + 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 1)^2
      - 2 * (M.ginv 1 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 4 * v * (M.ginv 1 2) * (M.d 0 (M.d 1 u))
      + 2 * v * (chr2 M 0 0 1) * (M.ginv 1 2) * (M.d 0 u)
      + 2 * v * (chr2 M 1 0 1) * (M.ginv 1 2) * (M.d 1 u)
      + 2 * v * (chr2 M 2 0 1) * (M.ginv 1 2) * (M.d 2 u)
      + 2 * (M.g 0 2) * v^2 * (M.ginv 1 2)^2 * (M.d 1 u)^2
      + 2 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.ginv 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 4 * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 4 * v * (M.g 0 0) * (M.d 0 (M.d 1 u)) + 2 * v * (chr2 M 0 0 1) * (M.g 0 0) * (M.d 0 u)
      + 2 * v * (M.g 0 0) * (chr2 M 1 0 1) * (M.d 1 u)
      + 2 * v * (M.g 0 0) * (chr2 M 2 0 1) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * v^2 * (M.g 0 0)^2 * (M.d 1 u)^2
      + 2 * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v * (M.d 0 (M.d 0 u)) + 3 * v^2 * (M.d 0 u)^2 + v * (chr2 M 0 0 0) * (M.d 0 u)
      + v * (chr2 M 1 0 0) * (M.d 1 u) + v * (chr2 M 2 0 0) * (M.d 2 u)
      - (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 - (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2 - (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 1)
      + (- 3 * (M.g 0 1) * v^2 * (M.d 0 u)^2 + 2 * v * (M.g 0 1) * (M.d 0 (M.d 0 u))
      - v * (chr2 M 0 0 0) * (M.d 0 u) * (M.g 0 1) - v * (chr2 M 1 0 0) * (M.d 1 u) * (M.g 0 1)
      - v * (M.g 0 1) * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 3 * (M.ginv 1 2) * v^2 * (M.d 0 u)^2 + 2 * v * (M.ginv 1 2) * (M.d 0 (M.d 0 u))
      - v * (M.ginv 1 2) * (chr2 M 0 0 0) * (M.d 0 u)
      - v * (M.ginv 1 2) * (chr2 M 1 0 0) * (M.d 1 u)
      - v * (M.ginv 1 2) * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 0 0) * (M.ginv 1 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 0) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + (2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (4 * v * (M.d 0 (M.d 2 u)) - 2 * v * (chr2 M 0 0 2) * (M.d 0 u)
      - 2 * v * (chr2 M 1 0 2) * (M.d 1 u) - 2 * v * (chr2 M 2 0 2) * (M.d 2 u)
      - 2 * (M.d 0 u) * (M.d 2 u) * v^2 - 4 * (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + (- 4 * v * (M.ginv 2 1) * (M.d 0 (M.d 2 u))
      + 2 * v * (chr2 M 0 0 2) * (M.ginv 2 1) * (M.d 0 u)
      + 2 * v * (M.ginv 2 1) * (chr2 M 1 0 2) * (M.d 1 u)
      + 2 * v * (M.ginv 2 1) * (chr2 M 2 0 2) * (M.d 2 u)
      + 2 * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 2 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 4 * v * (M.ginv 2 2) * (M.d 0 (M.d 2 u))
      + 2 * v * (chr2 M 0 0 2) * (M.ginv 2 2) * (M.d 0 u)
      + 2 * v * (chr2 M 1 0 2) * (M.ginv 2 2) * (M.d 1 u)
      + 2 * v * (chr2 M 2 0 2) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 2)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 4 * v * (M.g 0 0) * (M.d 0 (M.d 2 u)) + 2 * v * (chr2 M 0 0 2) * (M.g 0 0) * (M.d 0 u)
      + 2 * v * (M.g 0 0) * (chr2 M 1 0 2) * (M.d 1 u)
      + 2 * v * (M.g 0 0) * (chr2 M 2 0 2) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * v^2 * (M.g 0 0)^2 * (M.d 2 u)^2
      + 2 * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 4 * v * (M.g 0 1) * (M.d 0 (M.d 2 u)) + 2 * v * (chr2 M 0 0 2) * (M.d 0 u) * (M.g 0 1)
      + 2 * v * (chr2 M 1 0 2) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + 2 * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- 2 * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 2 1 (by decide))
      + (- 4 * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (2 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (v^2 * (M.d 0 u)^2 - 2 * v * (M.d 0 (M.d 0 u)) + v * (chr2 M 0 0 0) * (M.d 0 u)
      + v * (chr2 M 1 0 0) * (M.d 1 u) + v * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2 - (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 4 * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_diag M 2)
      + (- (M.g 0 2) * v^2 * (M.d 0 u)^2 + 2 * v * (M.g 0 2) * (M.d 0 (M.d 0 u))
      - v * (M.g 0 2) * (chr2 M 0 0 0) * (M.d 0 u) - v * (M.g 0 2) * (chr2 M 1 0 0) * (M.d 1 u)
      - v * (M.g 0 2) * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 0 2) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- (M.g 1 2) * v^2 * (M.d 0 u)^2 + 2 * v * (M.g 1 2) * (M.d 0 (M.d 0 u))
      - v * (M.g 1 2) * (chr2 M 0 0 0) * (M.d 0 u) - v * (M.g 1 2) * (chr2 M 1 0 0) * (M.d 1 u)
      - v * (M.g 1 2) * (chr2 M 2 0 0) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      + (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
  · change ric4 (M.conformal u v huv) 0 1 = ric4 M 0 1 - v * hess2 M u 0 1 +
      3 * (v * v) * (M.d 0 u * M.d 1 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 0 1
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (2 * v * (M.d 2 (M.ginv 2 0)) * (M.d 0 u)
      + 2 * v * (M.d 2 (M.d 0 u)) * (M.ginv 2 0) + 2 * v * (M.ginv 0 0) * (M.d 0 (M.d 0 u))
      + 2 * v * (M.d 0 (M.ginv 0 0)) * (M.d 0 u) + 2 * (M.ginv 0 0) * (M.d 0 v) * (M.d 0 u)
      + 2 * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 v) + v * (M.ginv 0 0) * (chr2 M 1 0 1) * (M.d 0 u)
      + v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 0 u)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 2 0)
      + v * (chr2 M 0 0 1) * (M.ginv 1 0) * (M.d 0 u)
      + v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 2 2 1)
      + v * (M.ginv 0 1) * (chr2 M 0 0 0) * (M.d 1 u)
      + v * (chr2 M 0 0 2) * (M.ginv 2 0) * (M.d 0 u)
      + v * (chr2 M 0 0 2) * (M.ginv 2 1) * (M.d 1 u)
      + v * (chr2 M 0 0 2) * (M.ginv 2 2) * (M.d 2 u)
      + v * (M.ginv 2 0) * (chr2 M 1 0 1) * (M.d 2 u)
      + v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 2 2 2)
      + v * (M.ginv 0 2) * (chr2 M 0 0 0) * (M.d 2 u)
      + (M.g 0 0) * v^2 * (M.ginv 0 0)^2 * (M.d 0 u)^2
      - v * (M.ginv 0 0) * (chr2 M 2 0 0) * (M.d 2 u)
      - v * (M.ginv 2 0) * (chr2 M 2 0 2) * (M.d 2 u)
      - (M.g 0 0) * v^2 * (M.ginv 0 1)^2 * (M.d 1 u)^2
      - (M.g 0 0) * v^2 * (M.ginv 2 0)^2 * (M.d 2 u)^2
      - (M.g 0 0) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - (M.g 2 2) * v^2 * (M.ginv 2 0)^2 * (M.d 0 u)^2
      - 2 * v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 1 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 1 0 2) * (M.d 1 u)
      + (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.g 1 0) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.g 2 0) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 0) * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 0) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 2 0) * (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2 * (M.ginv 2 0)^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 0) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + 2 * (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2 * (M.ginv 0 1)^2
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.g 1 0) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      - (M.ginv 1 0) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 3 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.d 1 (M.ginv 2 0)) * (M.d 0 u) - 2 * v * (M.ginv 2 0) * (M.d 1 (M.d 0 u))
      - 2 * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 v) + v * (M.ginv 0 0) * (chr2 M 2 0 1) * (M.d 0 u)
      + v * (M.ginv 2 0) * (chr2 M 1 0 1) * (M.d 1 u)
      + (M.g 1 2) * v^2 * (M.ginv 2 0)^2 * (M.d 0 u)^2
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 1 0)
      - v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 2 0 0)
      - v * (chr2 M 0 0 1) * (M.ginv 2 1) * (M.d 1 u)
      - v * (chr2 M 0 0 1) * (M.ginv 2 2) * (M.d 2 u)
      - v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 2 1 1)
      - v * (M.ginv 2 0) * (chr2 M 2 0 2) * (M.d 1 u)
      - v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 2 1 2)
      + 2 * v * (M.ginv 2 0) * (chr2 M 2 0 1) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2 * (M.ginv 2 0)^2
      - (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      - 2 * (M.ginv 2 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * v * (M.g 0 1) * (M.d 1 (M.d 0 u)) + v * (chr2 M 0 0 1) * (M.g 0 0) * (M.d 1 u)
      + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 2 2 1) + (M.ginv 0 0) * v^2 * (M.g 0 0)^2 * (M.d 1 u)^2
      - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 1) - v * (M.g 0 0) * (chr2 M 2 1 1) * (M.d 2 u)
      - v * (M.d 0 u) * (chr2 M 0 1 0) * (M.g 0 1) - v * (chr2 M 1 1 0) * (M.d 1 u) * (M.g 0 1)
      - v * (chr2 M 2 1 0) * (M.g 0 1) * (M.d 2 u) - (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 0 0) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v * (M.d 1 (M.g 2 0)) * (M.d 0 u) - 2 * v * (M.g 0 0) * (M.d 1 (M.d 2 u))
      - 2 * v * (M.d 0 u) * (M.d 2 (M.g 0 1)) - 2 * v * (M.d 1 (M.g 0 0)) * (M.d 2 u)
      - 2 * (M.g 0 0) * (M.d 1 v) * (M.d 2 u) + 2 * v * (M.d 2 (M.d 0 u)) * (M.g 0 1)
      + 2 * v * (M.d 2 (M.d 1 u)) * (M.g 0 0) + 2 * v * (M.d 2 (M.g 1 0)) * (M.d 0 u)
      + 2 * v * (M.d 0 u) * (M.d 1 (M.g 0 2)) + 2 * v * (M.d 1 u) * (M.d 2 (M.g 0 0))
      + 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 v) + v * (M.g 0 2) * (chr2 M 1 0 1) * (M.d 1 u)
      + v * (chr2 M 0 0 1) * (M.g 0 0) * (M.d 2 u) + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 2 2 2)
      + v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 0 u) + v * (chr2 M 1 0 1) * (M.g 0 1) * (M.d 2 u)
      + v * (M.g 1 2) * (chr2 M 2 0 2) * (M.d 0 u) + (M.ginv 2 1) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2 - v * (M.g 0 2) * (chr2 M 2 0 2) * (M.d 1 u)
      - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 2) - v * (M.g 0 0) * (chr2 M 2 1 2) * (M.d 2 u)
      - v * (chr2 M 1 0 1) * (M.g 2 1) * (M.d 0 u) - v * (chr2 M 2 0 1) * (M.g 2 2) * (M.d 0 u)
      - v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u) - v * (M.d 0 u) * (chr2 M 0 2 0) * (M.g 0 1)
      - v * (M.d 1 u) * (chr2 M 1 2 0) * (M.g 0 1) - v * (chr2 M 2 2 0) * (M.g 0 1) * (M.d 2 u)
      - (M.ginv 2 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      - (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2 - (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * v * (chr2 M 1 0 2) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.g 0 2) * (chr2 M 2 0 1) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      + (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 2)^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 1 (M.ginv 2 1)) * (M.d 0 u) - 2 * v * (M.ginv 2 1) * (M.d 1 (M.d 0 u))
      - 2 * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 v) + v * (chr2 M 0 0 1) * (M.ginv 2 1) * (M.d 0 u)
      + v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 0 u)
      + (M.g 0 2) * v^2 * (M.ginv 2 1)^2 * (M.d 1 u)^2
      - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 1 0)
      - v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 2 0 0)
      - v * (M.ginv 0 2) * (chr2 M 1 0 1) * (M.d 0 u)
      - v * (chr2 M 1 0 1) * (M.ginv 2 2) * (M.d 2 u)
      - v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 2 1 1)
      - v * (M.ginv 2 1) * (chr2 M 2 0 2) * (M.d 1 u)
      - v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 2 1 2)
      + 2 * v * (chr2 M 2 0 1) * (M.ginv 2 1) * (M.d 2 u)
      + (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      + (M.ginv 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 2 1)^2
      - (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      - 2 * (M.ginv 2 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * v * (M.d 1 (M.g 2 1)) * (M.d 0 u) - 2 * v * (M.g 1 2) * (M.d 1 (M.d 0 u))
      - 2 * v * (M.d 1 (M.g 0 1)) * (M.d 2 u) - 2 * v * (M.g 0 1) * (M.d 1 (M.d 2 u))
      - 2 * (M.g 1 2) * (M.d 0 u) * (M.d 1 v) - 2 * (M.d 1 v) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.d 1 (M.d 1 u)) + 2 * v * (M.d 2 (M.d 0 u)) * (M.g 1 1)
      + 2 * v * (M.d 2 (M.d 1 u)) * (M.g 0 1) + 2 * v * (M.d 0 u) * (M.d 2 (M.g 1 1))
      + 2 * v * (M.d 1 (M.g 0 2)) * (M.d 1 u) + 2 * (M.g 0 2) * (M.d 1 v) * (M.d 1 u)
      + 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 v) + v * (M.g 0 2) * (chr2 M 2 1 2) * (M.d 1 u)
      + v * (chr2 M 0 0 1) * (M.g 1 2) * (M.d 0 u) + v * (chr2 M 0 0 1) * (M.g 0 1) * (M.d 2 u)
      + v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 1 u) + v * (M.g 1 1) * (chr2 M 1 0 1) * (M.d 2 u)
      + v * (M.g 1 1) * (M.d 0 u) * (chr2 M 2 2 2) - v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 1 u)
      - v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 1 u) - v * (M.g 1 1) * (chr2 M 2 0 2) * (M.d 2 u)
      - v * (chr2 M 2 0 1) * (M.g 2 2) * (M.d 1 u) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 1 2)
      - v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 1) - v * (chr2 M 2 1 2) * (M.g 0 1) * (M.d 2 u)
      - v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 1) - v * (M.g 0 1) * (chr2 M 2 2 1) * (M.d 2 u)
      - (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 - 2 * v * (M.d 0 u) * (chr2 M 0 1 2) * (M.g 0 1)
      - 2 * (M.ginv 0 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + 2 * v * (chr2 M 2 0 1) * (M.g 1 2) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 2)^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) + v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      - v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) - 3 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)
      - 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 1 0)
      + (v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) - v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) - v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) + v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)
      + v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) + v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) + v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) + v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 4 * v * (M.g 0 2) * (M.ginv 0 2) - 2 * v * (M.ginv 0 0) * (M.g 0 0)
      - 2 * v * (M.ginv 0 1) * (M.g 0 1) - 2 * v * (M.g 1 2) * (M.ginv 1 2)
      - 2 * v * (M.g 2 2) * (M.ginv 2 2)) * (hd 1 0 u)
      + (2 * v * (M.ginv 0 0) * (M.d 0 u)) * (congrArg (M.d 0) (hg 1 0))
      + (2 * v * (M.g 0 0) * (M.d 1 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 0))
      + (2 * v * (M.ginv 0 2) * (M.g 0 1) + 2 * v * (M.g 1 1) * (M.ginv 1 2)
      + 2 * v * (M.g 1 2) * (M.ginv 2 2)) * (hd 2 0 u)
      + (2 * v * (M.g 1 1) * (M.d 0 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 1))
      + (2 * v * (M.g 0 2) * (M.ginv 2 2) + 2 * v * (M.ginv 0 2) * (M.g 0 0)
      + 2 * v * (M.ginv 1 2) * (M.g 0 1)) * (hd 2 1 u)
      + (2 * v * (M.ginv 0 2) * (M.d 0 u)) * (congrArg (M.d 2) (hg 1 0))
      + (- 2 * v * (M.ginv 1 2) * (M.d 0 u)) * (congrArg (M.d 1) (hg 2 1))
      + (- 2 * v * (M.g 0 0) * (M.d 2 u)) * (congrArg (M.d 1) (M.ginv_symm hg 2 0))
      + (- 2 * v * (M.g 1 2) * (M.d 0 u) - 2 * v * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.d 1 u)) * (congrArg (M.d 1) (M.ginv_symm hg 2 1))
      + (- 2 * v * (M.ginv 0 2) * (M.d 0 u)) * (congrArg (M.d 1) (hg 2 0))
      + (v * (M.ginv 0 0) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 0 0)
      + (v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 1 u)) * (hg 1 0)
      + (v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 2 0 0)) * (hg 2 0)
      + (v * (M.g 0 0) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 0 0)
      + (- v * (chr2 M 0 0 1) * (M.g 0 0) * (M.d 1 u)) * (M.ginv_symm hg 1 0)
      + (- v * (chr2 M 0 0 2) * (M.g 0 0) * (M.d 1 u)) * (M.ginv_symm hg 2 0)
      + (- v * (M.ginv 0 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 1)
      + (- v * (M.ginv 0 2) * (chr2 M 2 0 0) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.g 1 1) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (- v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 0 u)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 0 2) + (v * (M.g 0 2) * (M.d 1 u)
      + v * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (v * (M.ginv 0 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 1 1)
      + (v * (chr2 M 0 0 1) * (M.ginv 0 1) * (M.d 0 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 0 u)) * (hg 2 1)
      + (v * (M.ginv 0 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (hg 1 0)
      + (- 2 * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)) * (d_inv (M.d 0) u v huv)
      + (v * (M.ginv 0 1) * (M.d 1 u) - v * (M.ginv 0 0) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 0 0)
      + (v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 1 0)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 1 u)
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 1 0)) * (hg 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)
      + 2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (- 2 * v * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1)
      + 2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 1 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.g 0 0) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 0 0)
      + (v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 1)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 2)) * (M.ginv_symm hg 2 0)
      + (2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 0 1)
      + (- v * (M.ginv 1 2) * (chr2 M 2 1 0) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 1 0)) * (hg 2 1)
      + (- v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 0 0) * (M.d 1 u) - 2 * v * (M.d 0 u) * (M.g 0 1)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (- v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 1 u)
      + 2 * v * (M.d 0 u) * (chr2 M 0 1 2) * (M.g 0 1)) * (M.ginv_symm hg 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      + 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)
      + 2 * v * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (- 2 * v * (M.g 0 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 0 2)
      + (2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 1 2)
      + (- v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)) * (hg 1 0) + (v * (M.g 0 2) * (M.d 1 u)
      - v * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 1 0) + v * (chr2 M 2 1 0) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (chr2 M 2 1 0) * (M.d 1 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) + v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) + v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 2 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 2 2)
      + (- v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 1 2)) * (hg 2 0)
      + (- v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 1 1 2)) * (hg 2 1)
      + (- v * (M.g 2 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 2 2)
      + (v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 0)) * (M.ginv_symm hg 2 0)
      + (v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 1)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (- 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) - 2 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (d_inv (M.d 1) u v huv)
      + (v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 0)
      + (v * (M.ginv 0 2) * (M.d 1 u) * (chr2 M 1 2 0)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (M.d 1 u) * (chr2 M 2 2 0)) * (hg 2 0)
      + (2 * v * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.ginv 2 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (- v * (M.ginv 2 2) * (chr2 M 2 2 0) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.g 1 1) * (M.ginv 2 2) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.g 1 2) * (M.ginv 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.ginv 2 2) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 0 2) * (M.ginv 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 2 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 2)
      + (v * (M.g 0 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (- v * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 1 1)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 2 1)) * (hg 1 0)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 2 2 1)) * (hg 2 1)
      + (2 * v * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 2 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 1 2)
      + (v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)) * (hg 1 0)
      + (v * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 1 1) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (- v * (M.g 1 1) * (M.d 0 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 0 2) * (M.d 1 u) + v * (M.g 1 2) * (M.d 0 u)
      - v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 2 2 2)
      + (v * (chr2 M 2 2 0) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 0)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 2 0)
      + (v * (M.g 0 1) * (chr2 M 2 2 1) * (M.d 2 u) - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 1)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 1)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      + 2 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      + 2 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u) + 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 1 u)
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)
      + 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u)) * (d_inv (M.d 2) u v huv)
      + ((M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_diag M 0)
      + (- (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 1 0)
      + (- (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 0)
      + (- v^2 * (M.d 0 u)^2 + 2 * v * (M.d 0 (M.d 0 u)) - v * (chr2 M 0 0 0) * (M.d 0 u)
      - v * (chr2 M 1 0 0) * (M.d 1 u) - v * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2 + (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + ((M.ginv 0 2) * v^2 * (M.d 0 u)^2 - 2 * v * (M.ginv 0 2) * (M.d 0 (M.d 0 u))
      + v * (M.ginv 0 2) * (chr2 M 0 0 0) * (M.d 0 u)
      + v * (M.ginv 0 2) * (chr2 M 1 0 0) * (M.d 1 u)
      + v * (M.ginv 0 2) * (chr2 M 2 0 0) * (M.d 2 u)
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 2 1)
      + ((M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 3 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (- 2 * v^2 * (M.d 1 u)^2 + 2 * v * (M.d 1 (M.d 1 u)) - v * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (chr2 M 1 1 1) * (M.d 1 u) - v * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2 + (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 + (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 0 (by decide))
      + (- 2 * v * (M.ginv 1 1) * (M.d 1 (M.d 1 u)) + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 1)
      + v * (M.ginv 1 1) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.ginv 1 1) * (chr2 M 2 1 1) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (hg 1 0)
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 (M.d 1 u)) + 2 * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 1)
      + v * (M.ginv 1 2) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 2 1 1) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.d 1 (M.d 1 u)) + 2 * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 1) + v * (M.g 0 0) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.g 0 0) * (chr2 M 2 1 1) * (M.d 2 u) - (M.ginv 0 0) * v^2 * (M.g 0 0)^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + ((M.d 0 u) * (M.d 1 u) * v^2 + (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 5 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_diag M 1)
      + (- (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 5 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * v^2 * (M.ginv 1 2)^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 5 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 2)^2
      + 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- (M.ginv 0 2) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 4 * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 3 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + (2 * (M.ginv 2 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 3 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (2 * v * (M.d 1 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (chr2 M 1 1 2) * (M.d 1 u) - v * (chr2 M 2 1 2) * (M.d 2 u)
      - 2 * (M.d 1 u) * (M.d 2 u) * v^2 + (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2 + (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + (- 2 * v * (M.ginv 2 1) * (M.d 1 (M.d 2 u)) + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.ginv 2 1) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 2 1) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.ginv 2 2) * (M.d 1 (M.d 2 u)) + v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.ginv 2 2) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 2 2) * (chr2 M 2 1 2) * (M.d 2 u)
      - (M.g 1 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 2)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.d 1 (M.d 2 u)) + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.g 0 0) * (chr2 M 1 1 2) * (M.d 1 u) + v * (M.g 0 0) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.g 0 1) * (M.d 1 (M.d 2 u)) + v * (M.d 0 u) * (chr2 M 0 1 2) * (M.g 0 1)
      + v * (chr2 M 1 1 2) * (M.d 1 u) * (M.g 0 1) + v * (chr2 M 2 1 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      2 1)
      + (2 * v * (M.d 0 (M.d 2 u)) - v * (chr2 M 0 0 2) * (M.d 0 u)
      - v * (chr2 M 1 0 2) * (M.d 1 u) - v * (chr2 M 2 0 2) * (M.d 2 u)
      - (M.g 0 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 3 * (M.g 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 5 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 3 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 1 (by decide))
      + (- 2 * v * (M.g 0 1) * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.d 0 u) * (M.g 0 1)
      + v * (chr2 M 1 0 2) * (M.d 1 u) * (M.g 0 1) + v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 3 * (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 3 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 5 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.ginv 2 2) * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.ginv 2 2) * (M.d 0 u)
      + v * (chr2 M 1 0 2) * (M.ginv 2 2) * (M.d 1 u)
      + v * (chr2 M 2 0 2) * (M.ginv 2 2) * (M.d 2 u)
      + (M.g 0 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 2)^2
      - 3 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 3 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 5 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (- 2 * v * (M.g 1 1) * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 0 u)
      + v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 1 u) + v * (M.g 1 1) * (chr2 M 2 0 2) * (M.d 2 u)
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 3 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 3 * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 5 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- 2 * v * (M.d 0 (M.d 1 u)) + v * (chr2 M 0 0 1) * (M.d 0 u)
      + v * (chr2 M 1 0 1) * (M.d 1 u) + v * (chr2 M 2 0 1) * (M.d 2 u)
      + 2 * (M.d 0 u) * (M.d 1 u) * v^2 + (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2 - (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 5 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 2)
      + (2 * v * (M.g 0 2) * (M.d 0 (M.d 1 u)) - v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 0 u)
      - v * (M.g 0 2) * (chr2 M 1 0 1) * (M.d 1 u) - v * (M.g 0 2) * (chr2 M 2 0 1) * (M.d 2 u)
      - 2 * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 5 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (2 * v * (M.g 1 2) * (M.d 0 (M.d 1 u)) - v * (chr2 M 0 0 1) * (M.g 1 2) * (M.d 0 u)
      - v * (chr2 M 1 0 1) * (M.g 1 2) * (M.d 1 u) - v * (chr2 M 2 0 1) * (M.g 1 2) * (M.d 2 u)
      - 2 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 5 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
  · change ric4 (M.conformal u v huv) 0 2 = ric4 M 0 2 - v * hess2 M u 0 2 +
      3 * (v * v) * (M.d 0 u * M.d 2 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 0 2
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (- 2 * v * (M.d 2 (M.d 0 u)) * (M.ginv 1 0)
      - 2 * v * (M.d 2 (M.ginv 1 0)) * (M.d 0 u) - 2 * (M.ginv 1 0) * (M.d 0 u) * (M.d 2 v)
      + v * (M.ginv 0 0) * (chr2 M 1 0 2) * (M.d 0 u)
      + v * (M.ginv 1 0) * (chr2 M 2 0 2) * (M.d 2 u)
      + (M.g 2 1) * v^2 * (M.ginv 1 0)^2 * (M.d 0 u)^2
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 2 0)
      - v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 2 u)
      - v * (M.ginv 1 0) * (chr2 M 1 0 1) * (M.d 2 u)
      - v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 1 2 1)
      - v * (chr2 M 0 0 2) * (M.ginv 1 1) * (M.d 1 u)
      - v * (chr2 M 0 0 2) * (M.ginv 1 2) * (M.d 2 u)
      - v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 1 2 2)
      + 2 * v * (M.ginv 1 0) * (chr2 M 1 0 2) * (M.d 1 u)
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.g 2 0) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 0) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 0)^2
      + (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2 * (M.ginv 1 0)^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 0) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.d 0 u) * (M.g 1 0) * (M.d 2 u) * v^2 * (M.ginv 1 0)^2
      - 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 0)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * v * (M.ginv 0 0) * (M.d 0 (M.d 0 u)) + 2 * v * (M.d 0 (M.ginv 0 0)) * (M.d 0 u)
      + 2 * v * (M.ginv 1 0) * (M.d 1 (M.d 0 u)) + 2 * v * (M.d 0 u) * (M.d 1 (M.ginv 1 0))
      + 2 * (M.ginv 0 0) * (M.d 0 v) * (M.d 0 u) + 2 * (M.ginv 1 0) * (M.d 0 u) * (M.d 1 v)
      + v * (M.ginv 0 0) * (chr2 M 2 0 2) * (M.d 0 u)
      + v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 0 u)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 1 0)
      + v * (chr2 M 0 0 1) * (M.ginv 1 0) * (M.d 0 u)
      + v * (chr2 M 0 0 1) * (M.ginv 1 1) * (M.d 1 u)
      + v * (chr2 M 0 0 1) * (M.ginv 1 2) * (M.d 2 u)
      + v * (M.ginv 1 0) * (chr2 M 2 0 2) * (M.d 1 u)
      + v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 1 1 1)
      + v * (M.ginv 0 1) * (chr2 M 0 0 0) * (M.d 1 u)
      + v * (chr2 M 0 0 2) * (M.ginv 2 0) * (M.d 0 u)
      + v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 1 1 2)
      + v * (M.ginv 0 2) * (chr2 M 0 0 0) * (M.d 2 u)
      + (M.g 0 0) * v^2 * (M.ginv 0 0)^2 * (M.d 0 u)^2
      - v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 1 u)
      - v * (M.ginv 1 0) * (chr2 M 1 0 1) * (M.d 1 u)
      - (M.g 0 0) * v^2 * (M.ginv 1 0)^2 * (M.d 1 u)^2
      - (M.g 0 0) * v^2 * (M.ginv 0 1)^2 * (M.d 1 u)^2
      - (M.g 0 0) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - (M.g 1 1) * v^2 * (M.ginv 1 0)^2 * (M.d 0 u)^2
      - 2 * v * (M.ginv 0 0) * (chr2 M 2 0 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 0) * (chr2 M 2 0 1) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.g 2 0) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 0) * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 0) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 2 0) * (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 0) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + 2 * (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2 * (M.ginv 1 0)^2
      + 2 * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2 * (M.ginv 0 1)^2
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 3 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.d 2 (M.d 1 u)) * (M.g 0 0) - 2 * v * (M.d 2 (M.g 1 0)) * (M.d 0 u)
      - 2 * v * (M.d 0 u) * (M.d 1 (M.g 0 2)) - 2 * v * (M.d 1 u) * (M.d 2 (M.g 0 0))
      - 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 v) + 2 * v * (M.g 0 2) * (M.d 1 (M.d 0 u))
      + 2 * v * (M.d 1 (M.g 2 0)) * (M.d 0 u) + 2 * v * (M.g 0 0) * (M.d 1 (M.d 2 u))
      + 2 * v * (M.d 0 u) * (M.d 2 (M.g 0 1)) + 2 * v * (M.d 1 (M.g 0 0)) * (M.d 2 u)
      + 2 * (M.g 0 0) * (M.d 1 v) * (M.d 2 u) + v * (M.g 0 2) * (chr2 M 2 0 2) * (M.d 1 u)
      + v * (chr2 M 0 0 2) * (M.g 0 0) * (M.d 1 u) + v * (M.g 0 0) * (chr2 M 1 1 1) * (M.d 2 u)
      + v * (chr2 M 1 0 1) * (M.g 2 1) * (M.d 0 u) + v * (chr2 M 2 0 1) * (M.g 2 2) * (M.d 0 u)
      + v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u) + (M.ginv 2 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2 - v * (M.g 0 2) * (chr2 M 1 0 1) * (M.d 1 u)
      - v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 1 0) - v * (M.g 0 2) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.g 0 2) * (chr2 M 2 1 0) * (M.d 2 u) - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 1 2 1) - v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 0 u)
      - v * (chr2 M 1 0 1) * (M.g 0 1) * (M.d 2 u) - v * (M.g 1 2) * (chr2 M 2 0 2) * (M.d 0 u)
      - (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 - (M.ginv 2 1) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - 2 * v * (M.g 0 2) * (chr2 M 2 0 1) * (M.d 2 u)
      + 2 * v * (chr2 M 1 0 2) * (M.d 1 u) * (M.g 0 1)
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      + (M.ginv 2 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 2)^2
      + 2 * (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + (M.g 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + (2 * v * (M.g 0 2) * (M.d 2 (M.d 0 u)) + v * (chr2 M 0 0 2) * (M.g 0 0) * (M.d 2 u)
      + v * (M.g 0 0) * (chr2 M 1 1 2) * (M.d 2 u) + (M.ginv 0 0) * v^2 * (M.g 0 0)^2 * (M.d 2 u)^2
      - v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 2 0) - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 1 2 0)
      - v * (M.g 0 2) * (chr2 M 2 2 0) * (M.d 2 u) - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 1 2 2) - (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (2 * v * (M.ginv 0 1) * (M.d 0 (M.d 0 u)) + 2 * v * (M.d 0 (M.ginv 0 1)) * (M.d 0 u)
      + 2 * v * (M.ginv 1 1) * (M.d 1 (M.d 0 u)) + 2 * v * (M.d 0 u) * (M.d 1 (M.ginv 1 1))
      + 2 * (M.ginv 0 1) * (M.d 0 v) * (M.d 0 u) + 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 v)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 0 0)
      + v * (M.ginv 0 1) * (chr2 M 1 0 1) * (M.d 0 u)
      + v * (M.ginv 0 1) * (chr2 M 2 0 2) * (M.d 0 u)
      + v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 1 1 0)
      + v * (chr2 M 0 0 2) * (M.ginv 2 1) * (M.d 0 u)
      + v * (M.ginv 0 2) * (chr2 M 1 0 0) * (M.d 2 u)
      + v * (chr2 M 1 0 1) * (M.ginv 1 2) * (M.d 2 u)
      + v * (M.ginv 1 1) * (chr2 M 2 0 2) * (M.d 1 u)
      + v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 1 1 1)
      + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 1 1 2)
      - (M.g 0 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 1) * (chr2 M 2 0 0) * (M.d 2 u)
      - 2 * v * (chr2 M 2 0 1) * (M.ginv 1 1) * (M.d 2 u)
      + (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 1)^2
      + (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (2 * v * (M.g 0 2) * (M.d 2 (M.d 1 u)) + v * (chr2 M 0 0 2) * (M.g 1 2) * (M.d 0 u)
      + v * (chr2 M 0 0 2) * (M.g 0 1) * (M.d 2 u) + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 2)
      + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 1 1 2) + v * (chr2 M 1 1 2) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 1 u) - v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.g 0 2) * (chr2 M 1 1 2) * (M.d 1 u) - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 1 2 1)
      - v * (M.g 0 2) * (chr2 M 2 2 1) * (M.d 2 u) - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 2)
      - (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 - 2 * v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 2)
      + 2 * (M.ginv 0 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 1 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      2 1)
      + (- v * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u) + v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      + v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) + v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) + v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      - v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) - 3 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) - v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) - v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) + v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) - 3 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) - v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      - v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) - v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 0 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (2 * v * (M.g 0 0) * (M.d 2 u)) * (congrArg (M.d 1) (M.ginv_symm hg 1 0))
      + (2 * v * (M.g 0 2) * (M.ginv 0 1) + 2 * v * (M.ginv 1 1) * (M.g 1 2)
      + 2 * v * (M.g 2 2) * (M.ginv 1 2)) * (hd 1 0 u) + (- 4 * v * (M.ginv 0 1) * (M.g 0 1)
      - 2 * v * (M.g 0 2) * (M.ginv 0 2) - 2 * v * (M.ginv 0 0) * (M.g 0 0)
      - 2 * v * (M.g 1 1) * (M.ginv 1 1) - 2 * v * (M.g 1 2) * (M.ginv 1 2)) * (hd 2 0 u)
      + (2 * v * (M.ginv 0 1) * (M.d 0 u)) * (congrArg (M.d 0) (hg 2 1))
      + (2 * v * (M.ginv 0 0) * (M.d 0 u)) * (congrArg (M.d 0) (hg 2 0))
      + (- 2 * v * (M.ginv 0 1) * (M.d 0 u)) * (congrArg (M.d 2) (hg 1 0))
      + (2 * v * (M.ginv 1 1) * (M.d 0 u)) * (congrArg (M.d 1) (hg 2 1))
      + (2 * v * (M.ginv 0 1) * (M.d 0 u)) * (congrArg (M.d 1) (hg 2 0))
      + (- 2 * v * (M.g 0 0) * (M.d 1 u)) * (congrArg (M.d 2) (M.ginv_symm hg 1 0))
      + (v * (M.ginv 0 0) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 0)
      + (v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 0) * (chr2 M 2 0 0) * (M.d 2 u)) * (hg 2 0)
      + (v * (M.g 0 0) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 0)
      + (- v * (chr2 M 0 0 1) * (M.g 0 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (- v * (chr2 M 0 0 2) * (M.g 0 0) * (M.d 2 u)) * (M.ginv_symm hg 2 0)
      + (v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 1)
      + (v * (M.ginv 0 1) * (chr2 M 2 0 0) * (M.d 2 u)) * (hg 2 1) + (v * (M.g 1 2) * (M.d 0 u)
      + v * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 1 u) - v * (chr2 M 0 0 2) * (M.g 1 2) * (M.d 0 u)
      - v * (chr2 M 0 0 2) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (- v * (M.ginv 0 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 0 2)
      + (v * (M.g 2 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (v * (M.ginv 0 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (v * (M.ginv 0 1) * (chr2 M 0 0 2) * (M.d 0 u)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 2 2)
      + (v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (hg 2 0)
      + (v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 0 u)) * (hg 2 1)
      + (- 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) + 2 * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (d_inv (M.d 0) u v huv)
      + (v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 0)
      + (v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 0)
      + (2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 1)
      + (v * (M.ginv 1 1) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 1 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 0 0) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (- v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 1 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (- v * (M.g 0 2) * (M.ginv 1 1) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 1 2) * (M.d 0 u) + v * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 1 1 1)
      + (v * (M.g 0 2) * (chr2 M 1 1 0) * (M.d 1 u) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 1 1 0)
      - v * (chr2 M 1 1 0) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 2) * (chr2 M 1 1 2) * (M.d 1 u) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 1 1 2)
      - v * (chr2 M 1 1 2) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 1 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 1 2)
      + (v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 2)) * (hg 1 0)
      + (v * (M.g 2 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (- v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 2 2)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)) * (hg 2 0)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 1 1 2)) * (hg 2 1)
      + (- 2 * (M.g 0 2) * (M.ginv 1 1) * (M.d 1 u) + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) + 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u)) * (d_inv (M.d 1) u v huv)
      + (v * (M.ginv 0 2) * (M.d 2 u) - v * (M.ginv 0 0) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 0 0)
      + (v * (M.ginv 0 2) * (chr2 M 1 2 0) * (M.d 2 u)
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 2 0)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (chr2 M 2 2 0) * (M.d 2 u)
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 2 0)) * (hg 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)
      + 2 * v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1)
      + 2 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 0 0)
      + (v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 1)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 2)) * (M.ginv_symm hg 2 0)
      + (2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (v * (M.ginv 1 2) * (chr2 M 2 2 0) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 2 0)) * (hg 2 1)
      + (v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * v * (M.d 0 u) * (M.g 0 1)) * (two_mul_d_ginv_x M hg 2 0 1)
      + (2 * v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 2)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 0 2)
      + (- v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.d 2 u) - 2 * v * (M.g 0 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (- v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.ginv 1 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 1 1)
      + (- v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 2 1)) * (hg 1 0)
      + (- v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 2 2 1)) * (hg 2 1)
      + (- 2 * v * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (- 2 * v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (- 2 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.g 1 1) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 1 1)
      + (v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 0)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 2)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 1 2)
      + (- v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 2 2)) * (hg 1 0)
      + (- v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.d 1 u)
      - v * (M.g 1 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 0) + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 0)
      - v * (chr2 M 2 2 0) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) + v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) + v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) + v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      - v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 2) * (M.ginv 1 1) * (M.d 1 u) + v * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (d_inv (M.d 2) u v huv)
      + ((M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 0)
      + (- (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + ((M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + (- (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- v^2 * (M.d 0 u)^2 + 2 * v * (M.d 0 (M.d 0 u)) - v * (chr2 M 0 0 0) * (M.d 0 u)
      - v * (chr2 M 1 0 0) * (M.d 1 u) - v * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2 + (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 3 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (2 * v * (M.d 1 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (chr2 M 1 1 2) * (M.d 1 u) - v * (chr2 M 2 1 2) * (M.d 2 u)
      - 2 * (M.d 1 u) * (M.d 2 u) * v^2 + (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2 - (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 0 (by decide))
      + (- 2 * v * (M.ginv 1 1) * (M.d 1 (M.d 2 u)) + v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.ginv 1 1) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 1 1) * (chr2 M 2 1 2) * (M.d 2 u)
      - (M.g 1 2) * v^2 * (M.ginv 1 1)^2 * (M.d 1 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 1)^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 (M.d 2 u)) + v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.ginv 1 2) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.g 1 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.d 1 (M.d 2 u)) + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.g 0 0) * (chr2 M 1 1 2) * (M.d 1 u) + v * (M.g 0 0) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.d 0 u)
      + v * (chr2 M 1 0 2) * (M.d 1 u) + v * (chr2 M 2 0 2) * (M.d 2 u)
      + (M.d 0 u) * (M.d 2 u) * v^2 + (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 - (M.g 0 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 1)
      + (2 * v * (M.g 0 1) * (M.d 0 (M.d 2 u)) - v * (chr2 M 0 0 2) * (M.d 0 u) * (M.g 0 1)
      - v * (chr2 M 1 0 2) * (M.d 1 u) * (M.g 0 1) - v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u)
      - (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (2 * v * (M.ginv 1 2) * (M.d 0 (M.d 2 u)) - v * (chr2 M 0 0 2) * (M.ginv 1 2) * (M.d 0 u)
      - v * (chr2 M 1 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - v * (chr2 M 2 0 2) * (M.ginv 1 2) * (M.d 2 u) - (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 1 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 2)^2
      + 2 * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (2 * v * (M.d 0 (M.d 1 u)) - v * (chr2 M 0 0 1) * (M.d 0 u)
      - v * (chr2 M 1 0 1) * (M.d 1 u) - v * (chr2 M 2 0 1) * (M.d 2 u)
      - (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2 - (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + 3 * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + (- 2 * v * (M.g 0 2) * (M.d 0 (M.d 1 u)) + v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 0 u)
      + v * (M.g 0 2) * (chr2 M 1 0 1) * (M.d 1 u) + v * (M.g 0 2) * (chr2 M 2 0 1) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 3 * (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.d 1 u) * (chr2 M 1 2 2) - v * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2 + (M.ginv 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2 + (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 2 1) + 2 * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 2 2)
      + v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.ginv 2 1) * (chr2 M 2 2 2) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 2 2) + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)
      + v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.ginv 2 2) * (chr2 M 2 2 2) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 0) + 2 * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 2) + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.g 0 0) * (chr2 M 2 2 2) * (M.d 2 u) - (M.ginv 0 0) * v^2 * (M.g 0 0)^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 1) + 2 * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 2) + v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 2)
      + v * (M.g 0 1) * (chr2 M 2 2 2) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- (M.ginv 0 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 2 u)^2) * (rhoT_off M 2 1 (by decide))
      + ((M.ginv 0 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2) * (hg 2 1)
      + ((M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2) * (M.ginv_symm hg 2 1)
      + (2 * (M.d 0 u) * (M.d 2 u) * v^2 + (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 2)
      + (- 2 * (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg 2 0)
      + (- (M.ginv 0 1) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      - 2 * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 2)^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg 2 1)
  · change ric4 (M.conformal u v huv) 1 0 = ric4 M 1 0 - v * hess2 M u 1 0 +
      3 * (v * v) * (M.d 1 u * M.d 0 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 1 0
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (- (M.ginv 0 0) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * v^2 * (M.d 1 u)^2 - (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 4 * v * (M.ginv 1 0) * (M.d 0 (M.d 1 u)) - 4 * v * (M.d 1 u) * (M.d 0 (M.ginv 1 0))
      - 4 * (M.ginv 1 0) * (M.d 0 v) * (M.d 1 u) - 2 * v * (M.d 2 (M.ginv 2 1)) * (M.d 1 u)
      - 2 * v * (M.d 0 (M.ginv 2 0)) * (M.d 2 u) - 2 * v * (M.ginv 2 0) * (M.d 0 (M.d 2 u))
      - 2 * v * (M.d 1 (M.ginv 1 1)) * (M.d 1 u) - 2 * v * (M.d 1 (M.ginv 1 2)) * (M.d 2 u)
      - 2 * v * (M.d 2 (M.ginv 2 2)) * (M.d 2 u) - 2 * (M.ginv 2 0) * (M.d 0 v) * (M.d 2 u)
      - 2 * (M.ginv 1 1) * (M.d 1 v) * (M.d 1 u) - 2 * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 v)
      - 2 * (M.ginv 1 2) * (M.d 1 v) * (M.d 2 u) - 2 * (M.ginv 2 2) * (M.d 2 v) * (M.d 2 u)
      + 2 * v * (M.d 2 (M.d 0 u)) * (M.ginv 2 0) + 2 * v * (M.ginv 0 0) * (M.d 0 (M.d 0 u))
      + 2 * v * (M.ginv 1 0) * (M.d 1 (M.d 0 u)) + 2 * v * (M.ginv 0 1) * (M.d 0 (M.d 1 u))
      + 2 * v * (M.ginv 0 2) * (M.d 0 (M.d 2 u)) + v * (M.ginv 1 0) * (chr2 M 1 1 0) * (M.d 1 u)
      + v * (M.ginv 2 0) * (chr2 M 1 1 0) * (M.d 2 u)
      + (M.g 1 1) * v^2 * (M.ginv 1 0)^2 * (M.d 0 u)^2
      + (M.g 1 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      + (M.g 2 2) * v^2 * (M.ginv 2 1)^2 * (M.d 1 u)^2
      - v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 0 u)
      - v * (chr2 M 0 0 1) * (M.ginv 0 1) * (M.d 0 u)
      - v * (M.ginv 1 0) * (chr2 M 2 0 1) * (M.d 2 u)
      - v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 0 1 0)
      - v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 1 1 1)
      - v * (M.ginv 0 1) * (chr2 M 1 0 1) * (M.d 1 u)
      - v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 2 u)
      - v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 2 2 0)
      - v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)
      - v * (M.ginv 2 0) * (chr2 M 2 0 2) * (M.d 2 u)
      - v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 1 1 2)
      - v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 0 2 0)
      - v * (M.ginv 2 0) * (M.d 1 u) * (chr2 M 1 2 0)
      - v * (M.ginv 2 0) * (chr2 M 2 2 0) * (M.d 2 u)
      - v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (chr2 M 2 0 2) * (M.d 2 u)
      - v * (M.ginv 0 2) * (chr2 M 1 1 0) * (M.d 2 u)
      - v * (M.ginv 0 2) * (chr2 M 2 2 0) * (M.d 2 u)
      - v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (M.ginv 1 1) * (chr2 M 0 1 0) * (M.d 1 u)
      - v * (M.ginv 1 1) * (chr2 M 2 1 1) * (M.d 2 u)
      - v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 2 2 1)
      - v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.ginv 2 1) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 1 2 1)
      - v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 2 2 2)
      - v * (M.ginv 2 1) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 1 2) * (chr2 M 0 1 0) * (M.d 2 u)
      - v * (M.ginv 1 2) * (chr2 M 1 1 1) * (M.d 2 u)
      - v * (M.ginv 1 2) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 1 2) * (chr2 M 2 1 2) * (M.d 2 u)
      - v * (M.ginv 1 2) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.ginv 2 2) * (chr2 M 1 1 2) * (M.d 2 u)
      - v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 1 2 2) - (M.ginv 1 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2 - (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2 - (M.g 0 0) * v^2 * (M.ginv 2 0)^2 * (M.d 2 u)^2
      - (M.g 1 1) * v^2 * (M.ginv 1 1)^2 * (M.d 1 u)^2 - (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 2 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2 - (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 3 * v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 1 u)
      - 2 * v * (M.ginv 0 0) * (chr2 M 2 0 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 0) * (chr2 M 1 0 1) * (M.d 1 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 1 0 2) * (M.d 1 u)
      - 2 * v * (M.ginv 1 1) * (chr2 M 1 1 1) * (M.d 1 u)
      - 2 * v * (M.ginv 2 2) * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.ginv 1 1) * (M.g 1 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.ginv 2 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.ginv 1 2) * (M.g 1 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.ginv 2 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      + (M.g 2 1) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 0) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - (M.ginv 1 0) * (M.ginv 2 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      - (M.ginv 1 0) * (M.ginv 2 2) * (M.g 1 0) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      - (M.ginv 2 0) * (M.ginv 1 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.g 1 0) * v^2 * (M.d 2 u)^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.g 2 1) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2 * (M.ginv 2 0)^2
      - 2 * (M.ginv 1 0) * (M.ginv 1 1) * (M.g 1 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 0) * (M.ginv 2 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 1) * (M.ginv 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.d 0 u) * (M.g 1 0) * (M.d 1 u) * v^2 * (M.ginv 1 0)^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 1 2) * (M.g 1 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.g 1 0) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 1) * (M.g 1 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.ginv 0 1) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 1) * (M.g 1 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 3 * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      - 3 * (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 1 2) * (M.g 1 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.d 0 (M.ginv 2 0)) * (M.d 1 u) - 2 * v * (M.ginv 2 0) * (M.d 0 (M.d 1 u))
      - 2 * (M.ginv 2 0) * (M.d 0 v) * (M.d 1 u) + v * (M.ginv 1 0) * (chr2 M 2 1 0) * (M.d 1 u)
      + v * (M.ginv 2 0) * (chr2 M 1 1 0) * (M.d 1 u)
      + (M.g 1 2) * v^2 * (M.ginv 2 0)^2 * (M.d 0 u)^2
      - v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 2 0 0)
      - v * (M.ginv 1 0) * (chr2 M 2 0 1) * (M.d 1 u)
      - v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 2 1 1)
      - v * (M.ginv 2 0) * (chr2 M 2 0 2) * (M.d 1 u)
      - v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 2 1 2)
      - v * (M.ginv 2 1) * (chr2 M 0 1 0) * (M.d 1 u)
      - v * (M.ginv 2 2) * (chr2 M 0 1 0) * (M.d 2 u)
      + 2 * v * (M.ginv 2 0) * (chr2 M 2 1 0) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2 * (M.ginv 2 0)^2
      - (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      - 2 * (M.ginv 2 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 4 * v * (M.d 1 u) * (M.d 0 (M.g 1 0)) - 4 * v * (M.g 0 1) * (M.d 0 (M.d 1 u))
      - 4 * (M.d 0 v) * (M.d 1 u) * (M.g 0 1) + 2 * v * (M.g 0 0) * (M.d 1 (M.d 1 u))
      + 2 * v * (M.g 1 1) * (M.d 0 (M.d 0 u)) + 2 * v * (M.d 0 (M.g 1 1)) * (M.d 0 u)
      + 2 * v * (M.d 1 (M.g 0 0)) * (M.d 1 u) + 2 * v * (M.g 0 1) * (M.d 1 (M.d 0 u))
      + 2 * (M.g 0 0) * (M.d 1 v) * (M.d 1 u) + 2 * (M.g 1 1) * (M.d 0 v) * (M.d 0 u)
      + v * (M.g 0 2) * (chr2 M 2 1 0) * (M.d 1 u) + v * (M.g 0 0) * (chr2 M 0 1 0) * (M.d 1 u)
      + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 2 2 1) + v * (M.g 1 1) * (chr2 M 1 0 1) * (M.d 0 u)
      + v * (chr2 M 2 0 1) * (M.g 1 2) * (M.d 0 u) + v * (chr2 M 1 1 0) * (M.d 1 u) * (M.g 0 1)
      + (M.ginv 0 0) * v^2 * (M.g 0 0)^2 * (M.d 1 u)^2 - v * (M.g 0 2) * (chr2 M 2 0 1) * (M.d 1 u)
      - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 1) - v * (M.g 0 0) * (chr2 M 2 1 1) * (M.d 2 u)
      - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 1 0) - v * (chr2 M 2 0 1) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 1 0) - v * (M.d 0 u) * (chr2 M 0 1 0) * (M.g 0 1)
      - (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2 - 2 * v * (chr2 M 1 0 1) * (M.d 1 u) * (M.g 0 1)
      + (M.g 0 2) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 0 0) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v * (M.g 0 2) * (M.d 0 (M.d 1 u)) - 2 * v * (M.d 0 (M.g 2 0)) * (M.d 1 u)
      - 2 * v * (M.g 0 1) * (M.d 0 (M.d 2 u)) - 2 * v * (M.d 2 u) * (M.d 0 (M.g 1 0))
      - 2 * (M.g 0 2) * (M.d 0 v) * (M.d 1 u) - 2 * (M.d 0 v) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.d 2 (M.d 0 u)) * (M.g 0 1) + 2 * v * (M.d 2 (M.d 1 u)) * (M.g 0 0)
      + 2 * v * (M.g 1 2) * (M.d 0 (M.d 0 u)) + 2 * v * (M.d 0 (M.g 1 2)) * (M.d 0 u)
      + 2 * v * (M.d 1 u) * (M.d 2 (M.g 0 0)) + 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 v)
      + 2 * (M.g 1 2) * (M.d 0 v) * (M.d 0 u) + v * (M.g 0 2) * (chr2 M 1 1 0) * (M.d 1 u)
      + v * (M.g 0 0) * (chr2 M 0 1 0) * (M.d 2 u) + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 2 2 2)
      + v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 0 u) + v * (M.g 1 2) * (chr2 M 2 0 2) * (M.d 0 u)
      + v * (chr2 M 1 1 0) * (M.g 0 1) * (M.d 2 u) + (M.ginv 2 1) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2 - v * (M.g 0 2) * (chr2 M 2 0 2) * (M.d 1 u)
      - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 2) - v * (M.g 0 0) * (chr2 M 2 1 2) * (M.d 2 u)
      - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 1 1 0) - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 0)
      - v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u) - v * (M.d 0 u) * (chr2 M 0 2 0) * (M.g 0 1)
      - v * (M.d 1 u) * (chr2 M 1 2 0) * (M.g 0 1) - v * (chr2 M 2 2 0) * (M.g 0 1) * (M.d 2 u)
      - (M.ginv 2 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      - (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2 - (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * v * (chr2 M 1 0 2) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.g 0 2) * (chr2 M 2 1 0) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      + (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 2)^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 0 (M.ginv 2 1)) * (M.d 1 u) - 2 * v * (M.ginv 2 1) * (M.d 0 (M.d 1 u))
      - 2 * (M.ginv 2 1) * (M.d 0 v) * (M.d 1 u) + v * (M.ginv 1 1) * (chr2 M 2 1 0) * (M.d 1 u)
      + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 1 0)
      + (M.g 0 2) * v^2 * (M.ginv 2 1)^2 * (M.d 1 u)^2
      - v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 2 0 0)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 1 1 0)
      - v * (chr2 M 2 0 1) * (M.ginv 1 1) * (M.d 1 u)
      - v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 2 1 1)
      - v * (M.ginv 2 1) * (chr2 M 2 0 2) * (M.d 1 u)
      - v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 2 1 2)
      - v * (M.ginv 2 2) * (chr2 M 1 1 0) * (M.d 2 u)
      + 2 * v * (M.ginv 2 1) * (chr2 M 2 1 0) * (M.d 2 u)
      + (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      + (M.ginv 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 2 1)^2
      - (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      - 2 * (M.ginv 2 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * v * (M.d 0 (M.g 2 1)) * (M.d 1 u) - 2 * v * (M.d 2 (M.g 1 0)) * (M.d 1 u)
      - 2 * v * (M.g 1 1) * (M.d 0 (M.d 2 u)) - 2 * v * (M.d 0 (M.g 1 1)) * (M.d 2 u)
      - 2 * (M.g 1 1) * (M.d 0 v) * (M.d 2 u) + 2 * v * (M.d 2 (M.d 0 u)) * (M.g 1 1)
      + 2 * v * (M.d 2 (M.d 1 u)) * (M.g 0 1) + 2 * v * (M.d 0 (M.g 1 2)) * (M.d 1 u)
      + 2 * v * (M.d 0 u) * (M.d 2 (M.g 1 1)) + 2 * v * (M.d 1 u) * (M.d 2 (M.g 0 1))
      + 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 v) + v * (M.g 0 2) * (chr2 M 2 1 2) * (M.d 1 u)
      + v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 1 u) + v * (M.g 1 1) * (M.d 0 u) * (chr2 M 2 2 2)
      + v * (M.g 1 1) * (chr2 M 1 1 0) * (M.d 2 u) + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 1 0)
      + v * (chr2 M 0 1 0) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (chr2 M 0 1 0) * (M.d 1 u)
      - v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 1 u) - v * (M.g 1 1) * (chr2 M 2 0 2) * (M.d 2 u)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 1 2) - v * (M.g 2 2) * (chr2 M 2 1 0) * (M.d 1 u)
      - v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 1) - v * (chr2 M 2 1 2) * (M.g 0 1) * (M.d 2 u)
      - v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 1) - v * (M.g 0 1) * (chr2 M 2 2 1) * (M.d 2 u)
      - (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 - 2 * v * (M.d 0 u) * (chr2 M 0 1 2) * (M.g 0 1)
      - 2 * (M.ginv 0 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + 2 * v * (M.g 1 2) * (chr2 M 2 1 0) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 2)^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- v * (M.d 0 u) + v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      + v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u) + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)
      + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) - v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 1 0) + (- v * (M.d 1 u)
      + v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) + v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)
      + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0) + (- v * (M.d 2 u)
      + v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)
      + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 2 u) - v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) + v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)
      + v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) + v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) + v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) + v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (2 * v * (M.g 0 0) * (M.d 1 u)) * (congrArg (M.d 1) (M.ginv_symm hg 1 0)) + (2 * v
      + 2 * v * (M.ginv 0 1) * (M.g 0 1) + 2 * v * (M.g 1 1) * (M.ginv 1 1)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2)) * (hd 1 0 u) + (- 4 * v * (M.ginv 0 1) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.d 2 u)) * (congrArg (M.d 0) (hg 1 0))
      + (- 4 * v * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.g 1 1) * (M.d 0 u)) * (congrArg (M.d 0) (M.ginv_symm hg 1 0))
      + (2 * v * (M.g 0 0) * (M.d 1 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 0))
      + (2 * v * (M.ginv 0 2) * (M.g 0 1) + 2 * v * (M.g 1 1) * (M.ginv 1 2)
      + 2 * v * (M.g 1 2) * (M.ginv 2 2)) * (hd 2 0 u)
      + (2 * v * (M.g 1 1) * (M.d 0 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 1))
      + (2 * v * (M.g 0 2) * (M.ginv 2 2) + 2 * v * (M.ginv 0 2) * (M.g 0 0)
      + 2 * v * (M.ginv 1 2) * (M.g 0 1)) * (hd 2 1 u)
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 u)) * (congrArg (M.d 0) (hg 2 1))
      + (- 2 * v * (M.g 0 2) * (M.d 1 u) - 2 * v * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.d 0 u)) * (congrArg (M.d 0) (M.ginv_symm hg 2 0))
      + (- 2 * v * (M.g 1 1) * (M.d 2 u)) * (congrArg (M.d 0) (M.ginv_symm hg 2 1))
      + (- 2 * v * (M.ginv 0 2) * (M.d 1 u)) * (congrArg (M.d 0) (hg 2 0))
      + (- 2 * v * (M.ginv 1 1) * (M.d 1 u)
      - 2 * v * (M.ginv 1 2) * (M.d 2 u)) * (congrArg (M.d 1) (hg 1 0))
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 2 2) * (M.d 2 u)) * (congrArg (M.d 2) (hg 1 0))
      + (- v * (M.ginv 0 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 0 1)
      + (- v * (M.ginv 0 2) * (chr2 M 2 0 0) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 2 0 0)) * (hg 2 1) + (v * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.d 1 u) * (M.g 0 1)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (- v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 0 u)
      + 2 * v * (chr2 M 0 0 2) * (M.d 1 u) * (M.g 0 1)) * (M.ginv_symm hg 2 1)
      + (- v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 0 2) + (v * (M.g 1 2) * (M.d 0 u)
      - v * (M.g 0 2) * (M.d 1 u) - v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (v * (M.ginv 0 1) * (M.d 0 u) - v * (M.ginv 1 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 1 1)
      + (v * (chr2 M 0 0 1) * (M.ginv 0 1) * (M.d 0 u)
      - v * (chr2 M 0 0 1) * (M.ginv 1 1) * (M.d 1 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 0 u)
      - v * (chr2 M 2 0 1) * (M.ginv 1 1) * (M.d 1 u)) * (hg 2 1)
      + (- v * (M.g 1 1) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 1 1)
      + (v * (M.g 1 1) * (chr2 M 1 0 0) * (M.d 1 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 1 u)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 2) * (M.d 0 u)
      - 2 * v * (M.ginv 1 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)
      - 2 * v * (chr2 M 0 0 2) * (M.ginv 1 2) * (M.d 1 u)) * (hg 1 0)
      + (- 2 * v * (M.g 1 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 1 2)
      + (2 * v * (M.g 1 2) * (M.d 1 u) * (chr2 M 2 0 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 2 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 2 2)
      + (- v * (chr2 M 0 0 2) * (M.ginv 2 2) * (M.d 1 u)) * (hg 2 0)
      + (- v * (chr2 M 1 0 2) * (M.ginv 2 2) * (M.d 1 u)) * (hg 2 1)
      + (- v * (M.g 2 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 2 2)
      + (v * (M.g 2 2) * (M.d 1 u) * (chr2 M 2 0 0)) * (M.ginv_symm hg 2 0)
      + (v * (chr2 M 2 0 1) * (M.g 2 2) * (M.d 1 u)) * (M.ginv_symm hg 2 1)
      + (- 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) - 4 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) - 2 * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u)
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)) * (d_inv (M.d 0) u v huv)
      + (v * (M.ginv 0 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 0 0)
      + (v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 1 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 1 u)) * (hg 2 0)
      + (2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 1 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 1)
      + (- v * (M.ginv 1 2) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 0 0) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (- v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 1 u)) * (M.ginv_symm hg 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 1 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 1 1)
      + (v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 1)) * (hg 1 0)
      + (v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 2 1 1)) * (hg 2 1)
      + (v * (M.g 1 1) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 1 1)
      + (- v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 1 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 1 2)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 1 2)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)) * (hg 1 0) + (v * (M.g 0 2) * (M.d 1 u)
      + v * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (v * (chr2 M 2 1 0) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (chr2 M 2 1 0) * (M.d 1 u)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 1 0)) * (M.ginv_symm hg 1 0)
      + (v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (- 2 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (d_inv (M.d 1) u v huv)
      + (v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 0)
      + (v * (M.ginv 0 2) * (M.d 1 u) * (chr2 M 1 2 0)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (M.d 1 u) * (chr2 M 2 2 0)) * (hg 2 0)
      + (2 * v * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.ginv 2 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (- v * (M.ginv 2 2) * (chr2 M 2 2 0) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.g 1 1) * (M.ginv 2 2) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.g 1 2) * (M.ginv 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.ginv 2 2) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 0 2) * (M.ginv 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 2 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 2)
      + (v * (M.g 0 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (- v * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 1 1)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 2 1)) * (hg 1 0)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 2 2 1)) * (hg 2 1)
      + (2 * v * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 2 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 1 2)
      + (v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)) * (hg 1 0)
      + (v * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 1 1) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (- v * (M.g 1 1) * (M.d 0 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 0 2) * (M.d 1 u) + v * (M.g 1 2) * (M.d 0 u)
      - v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 2 2 2)
      + (v * (chr2 M 2 2 0) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 0)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 2 0)
      + (v * (M.g 0 1) * (chr2 M 2 2 1) * (M.d 2 u) - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 1)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 1)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      + 2 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      + 2 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u) + 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 1 u)
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)
      + 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u)) * (d_inv (M.d 2) u v huv)
      + ((M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_diag M 0)
      + (- (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 1 0)
      + (- (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 0)
      + (- v^2 * (M.d 0 u)^2 + 2 * v * (M.d 0 (M.d 0 u)) - v * (chr2 M 0 0 0) * (M.d 0 u)
      - v * (chr2 M 1 0 0) * (M.d 1 u) - v * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2 + (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + ((M.ginv 0 2) * v^2 * (M.d 0 u)^2 - 2 * v * (M.ginv 0 2) * (M.d 0 (M.d 0 u))
      + v * (M.ginv 0 2) * (chr2 M 0 0 0) * (M.d 0 u)
      + v * (M.ginv 0 2) * (chr2 M 1 0 0) * (M.d 1 u)
      + v * (M.ginv 0 2) * (chr2 M 2 0 0) * (M.d 2 u)
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 2 1)
      + ((M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 3 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (- 2 * v^2 * (M.d 1 u)^2 + 2 * v * (M.d 1 (M.d 1 u)) - v * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (chr2 M 1 1 1) * (M.d 1 u) - v * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2 + (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 + (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 0 (by decide))
      + (- 2 * v * (M.ginv 1 1) * (M.d 1 (M.d 1 u)) + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 1)
      + v * (M.ginv 1 1) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.ginv 1 1) * (chr2 M 2 1 1) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (hg 1 0)
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 (M.d 1 u)) + 2 * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 1)
      + v * (M.ginv 1 2) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 2 1 1) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.d 1 (M.d 1 u)) + 2 * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 1) + v * (M.g 0 0) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.g 0 0) * (chr2 M 2 1 1) * (M.d 2 u) - (M.ginv 0 0) * v^2 * (M.g 0 0)^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + ((M.d 0 u) * (M.d 1 u) * v^2 + (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 5 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_diag M 1)
      + (- (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 5 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * v^2 * (M.ginv 1 2)^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - 5 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 2)^2
      + 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- (M.ginv 0 2) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 4 * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 3 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + (2 * (M.ginv 2 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 3 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (2 * v * (M.d 1 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (chr2 M 1 1 2) * (M.d 1 u) - v * (chr2 M 2 1 2) * (M.d 2 u)
      - 2 * (M.d 1 u) * (M.d 2 u) * v^2 + (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2 + (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + (- 2 * v * (M.ginv 2 1) * (M.d 1 (M.d 2 u)) + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.ginv 2 1) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 2 1) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.ginv 2 2) * (M.d 1 (M.d 2 u)) + v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.ginv 2 2) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 2 2) * (chr2 M 2 1 2) * (M.d 2 u)
      - (M.g 1 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 2)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.d 1 (M.d 2 u)) + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.g 0 0) * (chr2 M 1 1 2) * (M.d 1 u) + v * (M.g 0 0) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.g 0 1) * (M.d 1 (M.d 2 u)) + v * (M.d 0 u) * (chr2 M 0 1 2) * (M.g 0 1)
      + v * (chr2 M 1 1 2) * (M.d 1 u) * (M.g 0 1) + v * (chr2 M 2 1 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      2 1)
      + (2 * v * (M.d 0 (M.d 2 u)) - v * (chr2 M 0 0 2) * (M.d 0 u)
      - v * (chr2 M 1 0 2) * (M.d 1 u) - v * (chr2 M 2 0 2) * (M.d 2 u)
      - (M.g 0 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 3 * (M.g 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 5 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 3 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 1 (by decide))
      + (- 2 * v * (M.g 0 1) * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.d 0 u) * (M.g 0 1)
      + v * (chr2 M 1 0 2) * (M.d 1 u) * (M.g 0 1) + v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 3 * (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 3 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 5 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.ginv 2 2) * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.ginv 2 2) * (M.d 0 u)
      + v * (chr2 M 1 0 2) * (M.ginv 2 2) * (M.d 1 u)
      + v * (chr2 M 2 0 2) * (M.ginv 2 2) * (M.d 2 u)
      + (M.g 0 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 2)^2
      - 3 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 3 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 5 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (- 2 * v * (M.g 1 1) * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 0 u)
      + v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 1 u) + v * (M.g 1 1) * (chr2 M 2 0 2) * (M.d 2 u)
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 3 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 3 * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 5 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- 2 * v * (M.d 0 (M.d 1 u)) + v * (chr2 M 0 0 1) * (M.d 0 u)
      + v * (chr2 M 1 0 1) * (M.d 1 u) + v * (chr2 M 2 0 1) * (M.d 2 u)
      + 2 * (M.d 0 u) * (M.d 1 u) * v^2 + (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2 - (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 5 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 2)
      + (2 * v * (M.g 0 2) * (M.d 0 (M.d 1 u)) - v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 0 u)
      - v * (M.g 0 2) * (chr2 M 1 0 1) * (M.d 1 u) - v * (M.g 0 2) * (chr2 M 2 0 1) * (M.d 2 u)
      - 2 * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 5 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (2 * v * (M.g 1 2) * (M.d 0 (M.d 1 u)) - v * (chr2 M 0 0 1) * (M.g 1 2) * (M.d 0 u)
      - v * (chr2 M 1 0 1) * (M.g 1 2) * (M.d 1 u) - v * (chr2 M 2 0 1) * (M.g 1 2) * (M.d 2 u)
      - 2 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 5 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
  · change ric4 (M.conformal u v huv) 1 1 = ric4 M 1 1 - v * hess2 M u 1 1 +
      3 * (v * v) * (M.d 1 u * M.d 1 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 1 1
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (- 2 * v * (M.d 1 (M.ginv 2 0)) * (M.d 2 u)
      - 2 * v * (M.ginv 2 0) * (M.d 1 (M.d 2 u)) - 2 * (M.ginv 2 0) * (M.d 1 v) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.d 1 (M.d 1 u)) + 2 * v * (M.ginv 0 2) * (M.d 1 (M.d 2 u))
      + 2 * v * (M.d 1 (M.ginv 0 1)) * (M.d 1 u) + 2 * v * (M.d 1 (M.ginv 0 2)) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * (M.d 1 v) * (M.d 1 u) + 2 * (M.ginv 0 2) * (M.d 1 v) * (M.d 2 u)
      + 4 * v * (M.d 2 (M.ginv 2 0)) * (M.d 1 u) + 4 * v * (M.d 2 (M.d 1 u)) * (M.ginv 2 0)
      + 4 * v * (M.ginv 0 0) * (M.d 0 (M.d 1 u)) + 4 * v * (M.d 0 (M.ginv 0 0)) * (M.d 1 u)
      + 4 * (M.ginv 0 0) * (M.d 0 v) * (M.d 1 u) + 4 * (M.ginv 2 0) * (M.d 1 u) * (M.d 2 v)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 1 1)
      + v * (M.ginv 2 0) * (chr2 M 1 1 1) * (M.d 2 u)
      + v * (M.ginv 1 1) * (chr2 M 0 1 1) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 0 1 1) * (M.d 2 u)
      + (M.g 0 1) * v^2 * (M.ginv 0 1)^2 * (M.d 1 u)^2
      - v * (M.ginv 1 0) * (chr2 M 2 1 1) * (M.d 2 u)
      - (M.g 1 0) * v^2 * (M.ginv 0 1)^2 * (M.d 1 u)^2
      - (M.g 1 0) * v^2 * (M.ginv 2 0)^2 * (M.d 2 u)^2
      - (M.g 1 0) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - (M.g 0 1) * v^2 * (M.ginv 2 0)^2 * (M.d 2 u)^2
      - (M.g 0 1) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 0) * (chr2 M 1 1 0) * (M.d 1 u)
      - 2 * v * (M.ginv 0 0) * (chr2 M 2 1 0) * (M.d 2 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 1 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 1 u)
      + 2 * v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 2 2 0)
      + 2 * v * (chr2 M 0 0 1) * (M.ginv 1 0) * (M.d 1 u)
      + 2 * v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 2 2 1)
      + 2 * v * (M.ginv 0 1) * (chr2 M 0 1 0) * (M.d 1 u)
      + 2 * v * (chr2 M 0 0 2) * (M.ginv 2 0) * (M.d 1 u)
      + 2 * v * (M.ginv 2 0) * (M.d 1 u) * (chr2 M 2 2 2)
      + 2 * v * (M.ginv 0 2) * (chr2 M 0 1 0) * (M.d 2 u)
      + 2 * v * (M.ginv 2 1) * (chr2 M 0 1 2) * (M.d 1 u)
      + 2 * v * (M.ginv 2 2) * (chr2 M 0 1 2) * (M.d 2 u)
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 0) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 2 0)^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 1 0) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 2) * (M.g 1 0) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 0)^2
      + 2 * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + 2 * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      + 2 * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + 2 * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2 * (M.ginv 2 0)^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 0) * (M.d 0 u) * (M.g 1 0) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      + 2 * (M.ginv 0 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 1 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.g 1 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 0) * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (hg 1 0)
      + (- 2 * v * (M.d 1 (M.ginv 2 0)) * (M.d 1 u) - 2 * v * (M.ginv 2 0) * (M.d 1 (M.d 1 u))
      - 2 * (M.ginv 2 0) * (M.d 1 v) * (M.d 1 u) + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 1 1)
      + v * (M.ginv 2 0) * (chr2 M 1 1 1) * (M.d 1 u)
      - v * (M.ginv 1 0) * (chr2 M 2 1 1) * (M.d 1 u)
      - v * (M.ginv 2 1) * (chr2 M 0 1 1) * (M.d 1 u)
      - v * (M.ginv 2 2) * (chr2 M 0 1 1) * (M.d 2 u)
      - (M.g 0 2) * v^2 * (M.ginv 2 0)^2 * (M.d 1 u)^2
      - (M.g 2 0) * v^2 * (M.ginv 2 0)^2 * (M.d 1 u)^2
      - 2 * v * (M.ginv 0 0) * (chr2 M 2 1 0) * (M.d 1 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 2 1 2) * (M.d 1 u)
      + 2 * v * (M.ginv 2 0) * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 0) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      + 2 * (M.ginv 2 0) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 2 0)^2
      + 2 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 4 * (M.ginv 2 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * v * (M.g 1 1) * (M.d 1 (M.d 0 u)) + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 1 1)
      - v * (M.g 0 2) * (chr2 M 2 1 1) * (M.d 1 u) - v * (chr2 M 0 0 1) * (M.g 1 1) * (M.d 0 u)
      - v * (M.g 0 0) * (chr2 M 0 1 1) * (M.d 1 u) - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 1 0)
      - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 2 2 1) - v * (M.g 1 1) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.g 1 1) * (chr2 M 2 1 0) * (M.d 2 u) - v * (chr2 M 2 1 1) * (M.g 0 1) * (M.d 2 u)
      - (M.ginv 0 1) * v^2 * (M.g 1 1)^2 * (M.d 0 u)^2 - (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * v * (chr2 M 0 0 1) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.d 1 u) * (M.g 0 1) * (chr2 M 2 2 1)
      + (M.ginv 2 0) * (M.g 1 1) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 2 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.g 2 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v * (M.g 0 2) * (M.d 1 (M.d 1 u)) - 2 * v * (M.d 1 (M.g 1 0)) * (M.d 2 u)
      - 2 * v * (M.d 1 (M.g 2 0)) * (M.d 1 u) - 2 * v * (M.d 0 u) * (M.d 2 (M.g 1 1))
      - 2 * v * (M.g 0 1) * (M.d 1 (M.d 2 u)) - 2 * (M.g 0 2) * (M.d 1 v) * (M.d 1 u)
      - 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 v) - 2 * (M.d 1 v) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.d 1 (M.d 0 u)) + 2 * v * (M.d 0 u) * (M.d 1 (M.g 1 2))
      + 2 * (M.g 1 2) * (M.d 0 u) * (M.d 1 v) + 4 * v * (M.d 2 (M.d 1 u)) * (M.g 0 1)
      + 4 * v * (M.d 2 (M.g 1 0)) * (M.d 1 u) + 4 * (M.d 1 u) * (M.g 0 1) * (M.d 2 v)
      + v * (M.g 0 2) * (chr2 M 1 1 1) * (M.d 1 u) + v * (M.g 0 0) * (chr2 M 0 1 1) * (M.d 2 u)
      + v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 1 2) + v * (chr2 M 1 1 1) * (M.g 0 1) * (M.d 2 u)
      - v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 0 u) - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 2 0)
      - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 2 2 2) - v * (M.g 1 1) * (M.d 1 u) * (chr2 M 1 2 0)
      - v * (M.g 1 1) * (chr2 M 2 2 0) * (M.d 2 u) - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 1 1 1)
      - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 1) - (M.ginv 2 0) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2 - (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * v * (M.g 0 2) * (chr2 M 2 1 2) * (M.d 1 u)
      - 2 * v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 1 u)
      - 2 * v * (chr2 M 1 1 2) * (M.d 1 u) * (M.g 0 1)
      - 2 * v * (chr2 M 2 1 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (chr2 M 2 1 1) * (M.d 2 u)
      + 2 * v * (chr2 M 0 0 2) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 1 2)
      + 2 * v * (M.d 1 u) * (M.g 0 1) * (chr2 M 2 2 2)
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      - (M.g 1 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 1 1) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 1 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 2 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 1 (M.ginv 2 1)) * (M.d 1 u) - 2 * v * (M.ginv 2 1) * (M.d 1 (M.d 1 u))
      - 2 * (M.ginv 2 1) * (M.d 1 v) * (M.d 1 u) + v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 1 1)
      + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 1 1)
      + (M.g 1 2) * v^2 * (M.ginv 2 1)^2 * (M.d 1 u)^2
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 1 1 1)
      - v * (M.ginv 1 1) * (chr2 M 2 1 1) * (M.d 1 u)
      - v * (M.ginv 2 2) * (chr2 M 1 1 1) * (M.d 2 u)
      - (M.g 2 1) * v^2 * (M.ginv 2 1)^2 * (M.d 1 u)^2
      - 2 * v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 1 u)
      - 2 * v * (M.ginv 2 1) * (chr2 M 2 1 2) * (M.d 1 u)
      + 2 * v * (M.ginv 2 1) * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.g 1 1) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 3 * (M.ginv 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 2 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * v * (M.d 1 (M.g 2 1)) * (M.d 1 u) - 2 * v * (M.g 1 1) * (M.d 1 (M.d 2 u))
      - 2 * v * (M.d 1 (M.g 1 1)) * (M.d 2 u) - 2 * (M.g 1 1) * (M.d 1 v) * (M.d 2 u)
      + 2 * v * (M.d 1 (M.g 1 2)) * (M.d 1 u) + 2 * v * (M.d 1 u) * (M.d 2 (M.g 1 1))
      + 2 * (M.g 1 1) * (M.d 1 u) * (M.d 2 v) + 4 * v * (M.d 2 (M.d 1 u)) * (M.g 1 1)
      + v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 1 u) + v * (M.g 1 1) * (chr2 M 1 1 1) * (M.d 2 u)
      + v * (M.g 1 1) * (M.d 1 u) * (chr2 M 2 2 2) + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 1 1)
      + v * (chr2 M 0 1 1) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (chr2 M 0 1 1) * (M.d 1 u)
      - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 2 1) - v * (M.g 1 1) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.g 1 1) * (M.d 1 u) * (chr2 M 1 2 1) - v * (M.g 1 1) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.g 2 2) * (chr2 M 2 1 1) * (M.d 1 u) - (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 1) * v^2 * (M.g 1 1)^2 * (M.d 2 u)^2
      - 2 * v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 1 2)
      - 2 * v * (M.g 1 1) * (chr2 M 2 1 2) * (M.d 2 u)
      - 2 * (M.ginv 1 2) * v^2 * (M.g 1 1)^2 * (M.d 2 u)^2
      + 2 * v * (M.g 1 2) * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 3 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 1 u)^2
      - 3 * (M.ginv 0 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      - 3 * (M.ginv 0 2) * (M.g 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + 2 * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      + 4 * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 1 2)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 3 * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 3 * (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 3 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 6 * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- 3 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) - 2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      + 2 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) + v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) - 2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (- 3 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u) - 2 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)
      + 2 * v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 2) * (M.g 1 1) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) - v * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u) + 2 * v * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) - v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u) + 2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (4 * v * (M.ginv 0 0) * (M.d 1 u)) * (congrArg (M.d 0) (hg 1 0))
      + (- 2 * v * (M.g 1 1) * (M.d 0 u)
      + 4 * v * (M.d 1 u) * (M.g 0 1)) * (congrArg (M.d 2) (M.ginv_symm hg 2 0))
      + (2 * v * (M.g 1 1) * (M.d 1 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 1))
      + (4 * v * (M.ginv 0 2) * (M.g 0 1) + 4 * v * (M.g 1 1) * (M.ginv 1 2)
      + 4 * v * (M.g 1 2) * (M.ginv 2 2)) * (hd 2 1 u)
      + (2 * v * (M.ginv 0 1) * (M.d 1 u)) * (congrArg (M.d 1) (hg 1 0))
      + (4 * v * (M.ginv 0 2) * (M.d 1 u)) * (congrArg (M.d 2) (hg 1 0))
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 u)) * (congrArg (M.d 1) (hg 2 1))
      + (- 2 * v * (M.g 0 2) * (M.d 1 u) - 2 * v * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.d 0 u)) * (congrArg (M.d 1) (M.ginv_symm hg 2 0))
      + (- 2 * v * (M.g 1 1) * (M.d 2 u)) * (congrArg (M.d 1) (M.ginv_symm hg 2 1))
      + (- 2 * v * (M.ginv 0 2) * (M.d 1 u)) * (congrArg (M.d 1) (hg 2 0))
      + (- v * (M.g 1 1) * (M.d 0 u)
      + 2 * v * (M.d 1 u) * (M.g 0 1)) * (two_mul_d_ginv_x M hg 0 0 0)
      + (v * (chr2 M 0 0 1) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (chr2 M 0 0 1) * (M.d 1 u) * (M.g 0 1)) * (M.ginv_symm hg 1 0)
      + (v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (chr2 M 0 0 2) * (M.d 1 u) * (M.g 0 1)) * (M.ginv_symm hg 2 0)
      + (2 * v * (M.ginv 0 0) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 0 1)
      + (2 * v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 2 0 0)) * (hg 2 1)
      + (v * (M.g 1 1) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (- v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 1 u)) * (M.ginv_symm hg 2 1)
      + (- v * (M.g 1 1) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (v * (M.ginv 0 1) * (M.d 1 u) - v * (M.ginv 0 0) * (M.d 0 u)
      - v * (M.ginv 0 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 1 1)
      + (v * (chr2 M 0 0 1) * (M.ginv 0 1) * (M.d 1 u)
      - v * (M.ginv 0 0) * (chr2 M 0 0 1) * (M.d 0 u)
      - v * (chr2 M 0 0 1) * (M.ginv 0 2) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 1 u)
      - v * (M.ginv 0 0) * (chr2 M 2 0 1) * (M.d 0 u)
      - v * (M.ginv 0 2) * (chr2 M 2 0 1) * (M.d 2 u)) * (hg 2 1)
      + (2 * v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (2 * v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (hg 1 0)
      + (- 2 * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) - 2 * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) + 4 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1)
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)) * (d_inv (M.d 0) u v huv)
      + (- v * (M.ginv 0 0) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 0 0)
      + (- v * (M.ginv 0 0) * (chr2 M 1 1 0) * (M.d 1 u)) * (hg 1 0)
      + (- v * (M.ginv 0 0) * (chr2 M 2 1 0) * (M.d 1 u)) * (hg 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (- 2 * v * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 1 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.g 0 0) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 1 0 0)
      + (v * (M.g 0 0) * (chr2 M 0 1 1) * (M.d 1 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 1 u)) * (M.ginv_symm hg 2 0)
      + (2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.g 1 1) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 1 2)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (- 2 * v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (- 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (- 2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (- 2 * v * (M.g 0 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 1 0 2)
      + (2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 0 1) * (M.d 0 u)
      - v * (M.ginv 1 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 1 1)
      + (- v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (M.ginv 1 2) * (chr2 M 0 1 1) * (M.d 2 u)) * (hg 1 0)
      + (- v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 1 1)
      - v * (M.ginv 1 2) * (chr2 M 2 1 1) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.g 1 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (v * (M.g 1 1) * (chr2 M 2 1 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 2 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 2 2)
      + (- v * (M.ginv 2 2) * (chr2 M 0 1 2) * (M.d 1 u)) * (hg 2 0)
      + (- v * (M.ginv 2 2) * (chr2 M 1 1 2) * (M.d 1 u)) * (hg 2 1)
      + (- v * (M.g 2 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 1 2 2)
      + (v * (M.g 2 2) * (chr2 M 2 1 0) * (M.d 1 u)) * (M.ginv_symm hg 2 0)
      + (v * (M.g 2 2) * (chr2 M 2 1 1) * (M.d 1 u)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (- 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u)) * (d_inv (M.d 1) u v huv)
      + (2 * v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (2 * v * (M.ginv 0 2) * (M.d 1 u) * (chr2 M 2 2 0)) * (hg 2 1)
      + (2 * v * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 2) * (M.g 1 1) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (2 * v * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.g 1 1) * (M.d 0 u)
      + 2 * v * (M.d 1 u) * (M.g 0 1)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (v * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 1 2) * (M.d 1 u) - v * (M.ginv 0 2) * (M.d 0 u)
      - v * (M.ginv 2 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 1 1)
      + (v * (M.ginv 1 2) * (M.d 1 u) * (chr2 M 0 2 1)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.ginv 2 2) * (chr2 M 0 2 1) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 1 2) * (M.d 1 u) * (chr2 M 2 2 1)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 2 2 1)
      - v * (M.ginv 2 2) * (chr2 M 2 2 1) * (M.d 2 u)) * (hg 2 1)
      + (- 2 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1)
      - 2 * v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (- 2 * v * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.g 1 1) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * v * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (- 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.g 1 2) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (2 * v * (M.ginv 2 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 1 2)
      + (2 * v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 0 2 2)) * (hg 1 0)
      + (2 * v * (M.g 0 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (2 * v * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 1 1) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (- v * (M.g 1 1) * (M.d 1 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 1 1) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.g 1 1) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 2 2)
      + (v * (M.g 1 1) * (chr2 M 2 2 0) * (M.d 2 u)
      - 2 * v * (M.g 1 2) * (M.d 1 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 2 0)
      + (v * (M.g 1 1) * (chr2 M 2 2 1) * (M.d 2 u)
      - 2 * v * (M.g 1 2) * (M.d 1 u) * (chr2 M 2 2 1)) * (M.ginv_symm hg 2 1)
      + (- 4 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)
      + 2 * v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- 4 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)
      + 2 * v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) - 2 * (M.g 1 1) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) + 4 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1)
      + 4 * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u)) * (d_inv (M.d 2) u v huv) + (v^2 * (M.d 1 u)^2
      - 2 * v * (M.d 1 (M.d 1 u)) + v * (M.d 0 u) * (chr2 M 0 1 1) + v * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (chr2 M 2 1 1) * (M.d 2 u) + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2 - (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_diag M 0)
      + (- (M.ginv 0 1) * v^2 * (M.d 1 u)^2 + 2 * v * (M.ginv 0 1) * (M.d 1 (M.d 1 u))
      - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (M.ginv 0 1) * (chr2 M 1 1 1) * (M.d 1 u)
      - v * (M.ginv 0 1) * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- (M.ginv 0 2) * v^2 * (M.d 1 u)^2 + 2 * v * (M.ginv 0 2) * (M.d 1 (M.d 1 u))
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (M.ginv 0 2) * (chr2 M 1 1 1) * (M.d 1 u)
      - v * (M.ginv 0 2) * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.ginv 0 2) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (4 * v * (M.d 0 (M.d 1 u)) - 4 * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * v * (chr2 M 0 0 1) * (M.d 0 u) - 2 * v * (chr2 M 1 0 1) * (M.d 1 u)
      - 2 * v * (chr2 M 2 0 1) * (M.d 2 u) + (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + (- 4 * v * (M.ginv 0 2) * (M.d 0 (M.d 1 u))
      + 2 * v * (chr2 M 0 0 1) * (M.ginv 0 2) * (M.d 0 u)
      + 2 * v * (M.ginv 0 2) * (chr2 M 1 0 1) * (M.d 1 u)
      + 2 * v * (M.ginv 0 2) * (chr2 M 2 0 1) * (M.d 2 u)
      + 2 * (M.g 1 2) * v^2 * (M.ginv 0 2)^2 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 4 * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + ((M.g 0 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 4 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (- (M.ginv 0 0) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 1 0 (by decide))
      + ((M.ginv 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 1 0)
      + ((M.ginv 0 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 0)
      + ((M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (v^2 * (M.d 1 u)^2 + 2 * v * (M.d 1 (M.d 1 u)) - v * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (chr2 M 1 1 1) * (M.d 1 u) - v * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2 + (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_diag M 1)
      + (- (M.g 0 1) * v^2 * (M.d 1 u)^2 - 2 * v * (M.g 0 1) * (M.d 1 (M.d 1 u))
      + v * (M.d 0 u) * (chr2 M 0 1 1) * (M.g 0 1) + v * (chr2 M 1 1 1) * (M.d 1 u) * (M.g 0 1)
      + v * (chr2 M 2 1 1) * (M.g 0 1) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 1 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + (- (M.ginv 1 2) * v^2 * (M.d 1 u)^2 - 2 * v * (M.ginv 1 2) * (M.d 1 (M.d 1 u))
      + v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 1)
      + v * (M.ginv 1 2) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 2 1 1) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (- (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + ((M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 4 * (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 3 * (M.g 0 2) * (M.ginv 0 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + (2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 3 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 3 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 3 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (2 * (M.ginv 0 2) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 3 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (4 * v * (M.d 1 (M.d 2 u)) - 4 * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * v * (M.d 0 u) * (chr2 M 0 1 2) - 2 * v * (chr2 M 1 1 2) * (M.d 1 u)
      - 2 * v * (chr2 M 2 1 2) * (M.d 2 u) + (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 8 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 2 1 (by decide))
      + (- 4 * v * (M.g 0 1) * (M.d 1 (M.d 2 u)) + 2 * v * (M.d 0 u) * (chr2 M 0 1 2) * (M.g 0 1)
      + 2 * v * (chr2 M 1 1 2) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (chr2 M 2 1 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + 4 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 8 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 4 * v * (M.ginv 2 2) * (M.d 1 (M.d 2 u))
      + 2 * v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 1 2)
      + 2 * v * (M.ginv 2 2) * (chr2 M 1 1 2) * (M.d 1 u)
      + 2 * v * (M.ginv 2 2) * (chr2 M 2 1 2) * (M.d 2 u)
      + 4 * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 2)^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 8 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 4 * v * (M.g 1 1) * (M.d 1 (M.d 2 u)) + 2 * v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 1 2)
      + 2 * v * (M.g 1 1) * (chr2 M 1 1 2) * (M.d 1 u)
      + 2 * v * (M.g 1 1) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * v^2 * (M.g 1 1)^2 * (M.d 2 u)^2
      + 4 * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      + 2 * (M.ginv 0 2) * (M.g 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 1 1)^2
      - 8 * (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 2) * (M.g 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (v^2 * (M.d 1 u)^2 - 2 * v * (M.d 1 (M.d 1 u)) + v * (M.d 0 u) * (chr2 M 0 1 1)
      + v * (chr2 M 1 1 1) * (M.d 1 u) + v * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 - (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_diag M 2)
      + (- (M.g 0 2) * v^2 * (M.d 1 u)^2 + 2 * v * (M.g 0 2) * (M.d 1 (M.d 1 u))
      - v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 1 1) - v * (M.g 0 2) * (chr2 M 1 1 1) * (M.d 1 u)
      - v * (M.g 0 2) * (chr2 M 2 1 1) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- (M.g 1 2) * v^2 * (M.d 1 u)^2 + 2 * v * (M.g 1 2) * (M.d 1 (M.d 1 u))
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 1 1) - v * (M.g 1 2) * (chr2 M 1 1 1) * (M.d 1 u)
      - v * (M.g 1 2) * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
  · change ric4 (M.conformal u v huv) 1 2 = ric4 M 1 2 - v * hess2 M u 1 2 +
      3 * (v * v) * (M.d 1 u * M.d 2 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 1 2
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (- 4 * v * (M.d 2 (M.d 1 u)) * (M.ginv 1 0)
      - 4 * v * (M.d 2 (M.ginv 1 0)) * (M.d 1 u) - 4 * (M.ginv 1 0) * (M.d 1 u) * (M.d 2 v)
      + 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 0 2) + 2 * v * (M.d 2 (M.d 1 u)) * (M.ginv 0 1)
      + 2 * v * (M.ginv 0 0) * (M.d 0 (M.d 2 u)) + 2 * v * (M.d 0 (M.ginv 0 0)) * (M.d 2 u)
      + 2 * v * (M.ginv 1 0) * (M.d 1 (M.d 2 u)) + 2 * v * (M.d 1 u) * (M.d 2 (M.ginv 0 1))
      + 2 * v * (M.d 2 (M.ginv 0 2)) * (M.d 2 u) + 2 * v * (M.d 2 u) * (M.d 1 (M.ginv 1 0))
      + 2 * (M.ginv 0 0) * (M.d 0 v) * (M.d 2 u) + 2 * (M.ginv 1 0) * (M.d 1 v) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 v) + 2 * (M.ginv 0 2) * (M.d 2 v) * (M.d 2 u)
      + v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 2 u)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 1 2)
      + v * (chr2 M 0 0 1) * (M.ginv 1 0) * (M.d 2 u)
      + v * (M.ginv 1 0) * (chr2 M 2 1 2) * (M.d 2 u)
      + v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 0 2 0)
      + v * (chr2 M 0 0 2) * (M.ginv 2 0) * (M.d 2 u)
      + v * (M.ginv 2 0) * (chr2 M 1 1 2) * (M.d 2 u)
      + v * (M.ginv 0 2) * (chr2 M 0 2 0) * (M.d 2 u)
      + v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 0 2 1)
      + v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 0 2 2)
      + v * (M.ginv 1 2) * (chr2 M 0 2 1) * (M.d 2 u)
      + v * (M.ginv 2 2) * (chr2 M 0 2 2) * (M.d 2 u)
      + (M.g 0 2) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - v * (M.ginv 1 1) * (chr2 M 0 1 2) * (M.d 1 u)
      - v * (M.ginv 1 2) * (chr2 M 0 1 2) * (M.d 2 u)
      - (M.g 2 0) * v^2 * (M.ginv 0 1)^2 * (M.d 1 u)^2
      - (M.g 2 0) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 1 2 0)
      - 2 * v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 1 2 1)
      - 2 * v * (M.ginv 2 0) * (M.d 1 u) * (chr2 M 1 2 2)
      + 2 * v * (M.ginv 1 0) * (chr2 M 1 1 2) * (M.d 1 u)
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 0)^2
      + (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 0 1)^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 2 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 0)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 2 0) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 0)^2
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.d 0 u) * (M.g 1 0) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 3 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * v * (M.ginv 0 0) * (M.d 0 (M.d 1 u)) + 2 * v * (M.d 0 (M.ginv 0 0)) * (M.d 1 u)
      + 2 * v * (M.ginv 1 0) * (M.d 1 (M.d 1 u)) + 2 * v * (M.d 1 u) * (M.d 1 (M.ginv 1 0))
      + 2 * (M.ginv 0 0) * (M.d 0 v) * (M.d 1 u) + 2 * (M.ginv 1 0) * (M.d 1 v) * (M.d 1 u)
      + v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 1 u)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 1 2)
      + v * (chr2 M 0 0 1) * (M.ginv 1 0) * (M.d 1 u)
      + v * (M.ginv 1 0) * (chr2 M 2 1 2) * (M.d 1 u)
      + v * (M.ginv 0 1) * (chr2 M 0 1 0) * (M.d 1 u)
      + v * (chr2 M 0 0 2) * (M.ginv 2 0) * (M.d 1 u)
      + v * (M.ginv 2 0) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 0 2) * (chr2 M 0 1 0) * (M.d 2 u)
      + v * (M.ginv 1 1) * (chr2 M 0 1 1) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 0 1 1) * (M.d 2 u)
      - (M.g 0 1) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 0) * (chr2 M 2 1 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 0) * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 0)^2
      + (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 0) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 1 0) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 4 * v * (M.d 2 (M.d 1 u)) * (M.g 0 1) - 4 * v * (M.d 2 (M.g 1 0)) * (M.d 1 u)
      - 4 * (M.d 1 u) * (M.g 0 1) * (M.d 2 v) - 2 * v * (M.d 0 u) * (M.d 1 (M.g 1 2))
      - 2 * (M.g 1 2) * (M.d 0 u) * (M.d 1 v) + 2 * v * (M.g 0 2) * (M.d 1 (M.d 1 u))
      + 2 * v * (M.d 2 (M.d 0 u)) * (M.g 1 1) + 2 * v * (M.d 1 (M.g 1 0)) * (M.d 2 u)
      + 2 * v * (M.d 1 (M.g 2 0)) * (M.d 1 u) + 2 * v * (M.d 0 u) * (M.d 2 (M.g 1 1))
      + 2 * v * (M.g 0 1) * (M.d 1 (M.d 2 u)) + 2 * (M.g 0 2) * (M.d 1 v) * (M.d 1 u)
      + 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 v) + 2 * (M.d 1 v) * (M.g 0 1) * (M.d 2 u)
      + v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 1 u) + v * (M.g 0 2) * (chr2 M 2 1 2) * (M.d 1 u)
      + v * (chr2 M 0 0 1) * (M.g 0 1) * (M.d 2 u) + v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 1 u)
      + v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 1) + v * (M.g 2 1) * (M.d 0 u) * (chr2 M 1 1 1)
      + v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 1) + v * (chr2 M 2 1 2) * (M.g 0 1) * (M.d 2 u)
      + (M.ginv 2 0) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      + (M.ginv 2 0) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2 - v * (chr2 M 0 0 1) * (M.g 1 2) * (M.d 0 u)
      - v * (M.g 0 0) * (chr2 M 0 1 1) * (M.d 2 u) - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 1)
      - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 1 2) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 1 0)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 1 1 1) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 1 2)
      - v * (M.g 1 2) * (chr2 M 1 1 0) * (M.d 1 u) - v * (M.g 1 2) * (chr2 M 2 1 0) * (M.d 2 u)
      - (M.ginv 0 2) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2 - (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * v * (M.g 0 2) * (chr2 M 2 1 1) * (M.d 2 u)
      - 2 * v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 1)
      + 2 * v * (chr2 M 1 1 2) * (M.d 1 u) * (M.g 0 1)
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      - (M.g 0 2) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 1 0) * (M.g 1 1) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 2 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 2 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 3 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 2 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 2 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (2 * v * (M.d 2 (M.d 0 u)) * (M.g 1 2) + v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 1 u)
      + v * (M.g 0 2) * (chr2 M 1 1 2) * (M.d 1 u) + v * (chr2 M 0 0 2) * (M.g 0 1) * (M.d 2 u)
      + v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 2) + v * (chr2 M 1 1 2) * (M.g 0 1) * (M.d 2 u)
      + (M.ginv 0 1) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2 - v * (chr2 M 0 0 2) * (M.g 1 2) * (M.d 0 u)
      - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 2) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 1 1 2)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 2 0) - v * (M.g 1 2) * (M.d 1 u) * (chr2 M 1 2 0)
      - v * (M.g 1 2) * (chr2 M 2 2 0) * (M.d 2 u) - (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 2)
      + 2 * (M.ginv 0 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.g 2 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2
      - (M.g 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 2 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 3 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 3 * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 1 1) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (2 * v * (M.ginv 0 1) * (M.d 0 (M.d 1 u)) + 2 * v * (M.d 0 (M.ginv 0 1)) * (M.d 1 u)
      + 2 * v * (M.ginv 1 1) * (M.d 1 (M.d 1 u)) + 2 * v * (M.d 1 (M.ginv 1 1)) * (M.d 1 u)
      + 2 * (M.ginv 0 1) * (M.d 0 v) * (M.d 1 u) + 2 * (M.ginv 1 1) * (M.d 1 v) * (M.d 1 u)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 1 0)
      + v * (chr2 M 0 0 1) * (M.ginv 1 1) * (M.d 1 u)
      + v * (M.ginv 0 1) * (chr2 M 0 0 0) * (M.d 1 u)
      + v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 1 1 1)
      + v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 1 2)
      + v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 1 u)
      + v * (chr2 M 0 0 2) * (M.ginv 2 1) * (M.d 1 u)
      + v * (M.ginv 0 2) * (chr2 M 1 1 0) * (M.d 2 u)
      + v * (M.ginv 1 1) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.ginv 1 1) * (chr2 M 2 1 2) * (M.d 1 u)
      + v * (M.ginv 2 1) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 1 1 1) * (M.d 2 u)
      + (M.g 1 1) * v^2 * (M.ginv 1 1)^2 * (M.d 1 u)^2
      - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 0)
      - v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 1)
      - (M.g 1 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 1) * (chr2 M 2 1 1) * (M.d 2 u)
      - 2 * (M.g 1 1) * v^2 * (M.ginv 0 1)^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 1) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + 4 * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2 * (M.ginv 0 1)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 3 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (2 * v * (M.d 2 (M.d 1 u)) * (M.g 1 2) + v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 2 u)
      + v * (M.g 1 1) * (chr2 M 1 1 2) * (M.d 2 u) + (M.ginv 1 1) * v^2 * (M.g 1 1)^2 * (M.d 2 u)^2
      - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 2 2) - v * (M.g 1 1) * (M.d 1 u) * (chr2 M 1 2 2)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 2 1) - v * (M.g 1 2) * (M.d 1 u) * (chr2 M 1 2 1)
      - v * (M.g 1 2) * (chr2 M 2 2 1) * (M.d 2 u) - (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) - v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) - v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) + v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) - 3 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      - v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) - v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) + v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) - 3 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) - v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u)
      - 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) + v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)
      - v * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) - 3 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * v * (M.g 1 2) * (M.d 0 u) + 2 * v * (M.g 0 2) * (M.d 1 u)
      + 2 * v * (M.g 0 1) * (M.d 2 u)) * (congrArg (M.d 1) (M.ginv_symm hg 1 0))
      + (2 * v * (M.ginv 0 0) * (M.d 2 u)) * (congrArg (M.d 0) (hg 1 0))
      + (- 4 * v * (M.ginv 0 1) * (M.g 0 1) - 2 * v * (M.g 0 2) * (M.ginv 0 2)
      - 2 * v * (M.ginv 0 0) * (M.g 0 0) - 2 * v * (M.g 1 1) * (M.ginv 1 1)
      - 2 * v * (M.g 1 2) * (M.ginv 1 2)) * (hd 2 1 u)
      + (2 * v * (M.ginv 0 1) * (M.d 1 u)) * (congrArg (M.d 0) (hg 2 1))
      + (2 * v * (M.ginv 0 0) * (M.d 1 u)) * (congrArg (M.d 0) (hg 2 0))
      + (2 * v * (M.ginv 0 1) * (M.d 2 u)) * (congrArg (M.d 1) (hg 1 0))
      + (- 2 * v * (M.ginv 0 1) * (M.d 1 u)
      + 2 * v * (M.ginv 0 2) * (M.d 2 u)) * (congrArg (M.d 2) (hg 1 0))
      + (2 * v * (M.ginv 1 1) * (M.d 1 u)) * (congrArg (M.d 1) (hg 2 1))
      + (2 * v * (M.ginv 0 1) * (M.d 1 u)) * (congrArg (M.d 1) (hg 2 0))
      + (- 4 * v * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.g 1 1) * (M.d 0 u)) * (congrArg (M.d 2) (M.ginv_symm hg 1 0))
      + (v * (M.g 0 2) * (M.d 1 u) + v * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 1 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 0 0 0)
      + (v * (chr2 M 0 0 1) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 1 u)
      - v * (chr2 M 0 0 1) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (chr2 M 0 0 2) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 1 u)
      - v * (chr2 M 0 0 2) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 2 0)
      + (v * (M.ginv 0 0) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 1)
      + (v * (M.ginv 0 0) * (chr2 M 2 0 0) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.g 1 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (- v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 0) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 0 2)
      + (v * (M.g 2 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 1 1)
      + (v * (chr2 M 0 0 1) * (M.ginv 0 1) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.ginv 0 0) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (- v * (M.ginv 0 0) * (chr2 M 0 0 2) * (M.d 0 u)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 2 2)
      + (v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (hg 2 0)
      + (v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 1 u)) * (hg 2 1)
      + (- 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u)
      + 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u) + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (d_inv (M.d 0) u v huv)
      + (v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 1)
      + (v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 0 2) * (M.d 1 u) + v * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 1 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 1 2) - v * (M.g 0 2) * (chr2 M 0 1 2) * (M.d 1 u)
      - v * (chr2 M 0 1 2) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u)
      - v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 1 1)
      + (v * (M.ginv 1 1) * (chr2 M 0 1 1) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 1 1) * (chr2 M 2 1 1) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.g 1 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 1 1)
      + (- v * (M.g 1 1) * (chr2 M 1 1 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (- v * (M.g 1 1) * (chr2 M 1 1 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 1 2)
      + (- v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 2)) * (hg 1 0)
      + (v * (M.g 2 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (- v * (M.g 2 2) * (chr2 M 2 1 0) * (M.d 1 u)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 2 2)
      + (v * (M.ginv 1 2) * (chr2 M 0 1 2) * (M.d 1 u)) * (hg 2 0)
      + (v * (M.ginv 1 2) * (chr2 M 1 1 2) * (M.d 1 u)) * (hg 2 1)
      + (- 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)
      + 2 * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)) * (d_inv (M.d 1) u v huv)
      + (- v * (M.ginv 0 0) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 0)
      + (- v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 1 2 0)) * (hg 1 0)
      + (- v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 2 2 0)) * (hg 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 0 0)
      + (v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 1)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 2)) * (M.ginv_symm hg 2 0)
      + (2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 0 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (v * (M.ginv 0 2) * (chr2 M 2 2 0) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 2 2 0)) * (hg 2 1)
      + (v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * v * (M.d 1 u) * (M.g 0 1)) * (two_mul_d_ginv_x M hg 2 0 1)
      + (2 * v * (M.d 1 u) * (M.g 0 1) * (chr2 M 0 2 2)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 2)
      + (- v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.d 1 u)
      - v * (M.g 1 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) + v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u) + v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) + v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      - v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) + v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 1 2) * (M.d 2 u) - v * (M.ginv 1 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 1 1)
      + (v * (M.ginv 1 2) * (chr2 M 0 2 1) * (M.d 2 u)
      - v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 0 2 1)) * (hg 1 0)
      + (v * (M.ginv 1 2) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 2 2 1)) * (hg 2 1)
      + (- 2 * v * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (- 2 * v * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u)
      + 2 * v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (- 2 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.g 1 1) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 1 1)
      + (v * (M.g 1 1) * (M.d 1 u) * (chr2 M 1 2 0)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 1 1) * (M.d 1 u) * (chr2 M 1 2 2)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.ginv 0 2) * (M.d 0 u)
      - 2 * v * (M.ginv 1 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 1 2)
      + (- v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 2 2)
      - 2 * v * (M.ginv 1 2) * (M.d 1 u) * (chr2 M 0 2 2)) * (hg 1 0)
      + (- v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 1 1) * (M.d 2 u) - 2 * v * (M.g 1 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (- v * (M.g 1 1) * (chr2 M 2 2 0) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.d 1 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)
      + 2 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (- 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) - 4 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u)
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u)
      + 2 * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)) * (d_inv (M.d 2) u v huv)
      + (- 2 * v * (M.d 1 (M.d 2 u)) + v * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (chr2 M 1 1 2) * (M.d 1 u) + v * (chr2 M 2 1 2) * (M.d 2 u)
      + (M.d 1 u) * (M.d 2 u) * v^2 - (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2 - (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_diag M 0)
      + (2 * v * (M.ginv 0 1) * (M.d 1 (M.d 2 u)) - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 0 1) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 0 1) * (chr2 M 2 1 2) * (M.d 2 u) - (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * v * (M.ginv 0 2) * (M.d 1 (M.d 2 u)) - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 0 2) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (chr2 M 2 1 2) * (M.d 2 u) - (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * v * (M.d 0 (M.d 2 u)) - v * (chr2 M 0 0 2) * (M.d 0 u)
      - v * (chr2 M 1 0 2) * (M.d 1 u) - v * (chr2 M 2 0 2) * (M.d 2 u)
      - 2 * (M.d 0 u) * (M.d 2 u) * v^2 - (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + (- 2 * v * (M.ginv 0 2) * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)
      + v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 1 u)
      + v * (M.ginv 0 2) * (chr2 M 2 0 2) * (M.d 2 u)
      + (M.g 2 2) * v^2 * (M.ginv 0 2)^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (2 * v * (M.d 0 (M.d 1 u)) - v * (chr2 M 0 0 1) * (M.d 0 u)
      - v * (chr2 M 1 0 1) * (M.d 1 u) - v * (chr2 M 2 0 1) * (M.d 2 u)
      - 2 * (M.d 0 u) * (M.d 1 u) * v^2 - (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (- 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 0 (by decide))
      + (2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + ((M.d 1 u) * (M.d 2 u) * v^2 - (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 1)
      + (- (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * v^2 * (M.d 1 u)^2 + 2 * v * (M.d 1 (M.d 1 u)) - v * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (chr2 M 1 1 1) * (M.d 1 u) - v * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2 + (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + (- 2 * v * (M.g 0 2) * (M.d 1 (M.d 1 u)) + 2 * (M.g 0 2) * v^2 * (M.d 1 u)^2
      + v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 1 1) + v * (M.g 0 2) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.g 0 2) * (chr2 M 2 1 1) * (M.d 2 u)
      - 2 * (M.ginv 0 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + (2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- 2 * v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.d 1 u) * (chr2 M 1 2 2) - v * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2 + (M.ginv 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2 - (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 6 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 2 1 (by decide))
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 1) + 2 * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 2) + v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 2)
      + v * (M.g 0 1) * (chr2 M 2 2 2) * (M.d 2 u)
      - 2 * (M.ginv 0 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 6 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 2 2) + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)
      + v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.ginv 2 2) * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.g 2 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 6 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.g 1 1) + 2 * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 2 2) + v * (M.g 1 1) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.g 1 1) * (chr2 M 2 2 2) * (M.d 2 u) - (M.ginv 1 1) * v^2 * (M.g 1 1)^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 6 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + ((M.d 1 u) * (M.d 2 u) * v^2 + (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_diag M 2)
      + (- (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- (M.ginv 1 1) * v^2 * (M.g 1 2)^2 * (M.d 1 u)^2 - (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 2) * v^2 * (M.g 1 2)^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2) * (M.ginv_symm hg 2 1)
  · change ric4 (M.conformal u v huv) 2 0 = ric4 M 2 0 - v * hess2 M u 2 0 +
      3 * (v * v) * (M.d 2 u * M.d 0 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 2 0
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (- 2 * v * (M.ginv 1 0) * (M.d 0 (M.d 2 u))
      - 2 * v * (M.d 2 u) * (M.d 0 (M.ginv 1 0)) - 2 * (M.ginv 1 0) * (M.d 0 v) * (M.d 2 u)
      + v * (M.ginv 1 0) * (chr2 M 2 2 0) * (M.d 2 u)
      + v * (M.ginv 2 0) * (chr2 M 1 2 0) * (M.d 2 u)
      + (M.g 2 1) * v^2 * (M.ginv 1 0)^2 * (M.d 0 u)^2
      - v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 2 u)
      - v * (M.ginv 1 0) * (chr2 M 1 0 1) * (M.d 2 u)
      - v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 1 2 1)
      - v * (M.ginv 2 0) * (chr2 M 1 0 2) * (M.d 2 u)
      - v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 1 2 2)
      - v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 0 2 0)
      - v * (M.ginv 1 2) * (chr2 M 0 2 0) * (M.d 2 u)
      + 2 * v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 1 2 0)
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 0) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.ginv 1 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.ginv 1 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 0)^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 0) * (M.ginv 2 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      - (M.d 0 u) * (M.g 1 0) * (M.d 2 u) * v^2 * (M.ginv 1 0)^2
      - (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2 * (M.ginv 1 0)^2
      - 2 * (M.ginv 1 0) * (M.ginv 1 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.ginv 2 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + (M.ginv 2 0) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 3 * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- (M.ginv 0 0) * v^2 * (M.d 0 u)^2 - (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - 4 * v * (M.d 0 (M.ginv 2 0)) * (M.d 2 u)
      - 4 * v * (M.ginv 2 0) * (M.d 0 (M.d 2 u)) - 4 * (M.ginv 2 0) * (M.d 0 v) * (M.d 2 u)
      - 2 * v * (M.d 2 (M.ginv 2 1)) * (M.d 1 u) - 2 * v * (M.ginv 1 0) * (M.d 0 (M.d 1 u))
      - 2 * v * (M.d 1 (M.ginv 1 1)) * (M.d 1 u) - 2 * v * (M.d 1 (M.ginv 1 2)) * (M.d 2 u)
      - 2 * v * (M.d 1 u) * (M.d 0 (M.ginv 1 0)) - 2 * v * (M.d 2 (M.ginv 2 2)) * (M.d 2 u)
      - 2 * (M.ginv 1 0) * (M.d 0 v) * (M.d 1 u) - 2 * (M.ginv 1 1) * (M.d 1 v) * (M.d 1 u)
      - 2 * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 v) - 2 * (M.ginv 1 2) * (M.d 1 v) * (M.d 2 u)
      - 2 * (M.ginv 2 2) * (M.d 2 v) * (M.d 2 u) + 2 * v * (M.d 2 (M.d 0 u)) * (M.ginv 2 0)
      + 2 * v * (M.ginv 0 0) * (M.d 0 (M.d 0 u)) + 2 * v * (M.ginv 1 0) * (M.d 1 (M.d 0 u))
      + 2 * v * (M.ginv 0 1) * (M.d 0 (M.d 1 u)) + 2 * v * (M.ginv 0 2) * (M.d 0 (M.d 2 u))
      + v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 2 2 0)
      + v * (M.ginv 2 0) * (chr2 M 2 2 0) * (M.d 2 u)
      + (M.g 1 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      + (M.g 2 2) * v^2 * (M.ginv 2 0)^2 * (M.d 0 u)^2
      + (M.g 2 2) * v^2 * (M.ginv 2 1)^2 * (M.d 1 u)^2
      - v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 0 u)
      - v * (chr2 M 0 0 1) * (M.ginv 0 1) * (M.d 0 u)
      - v * (M.ginv 1 0) * (chr2 M 1 0 1) * (M.d 1 u)
      - v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 0 1 0)
      - v * (M.ginv 1 0) * (M.d 0 u) * (chr2 M 2 2 1)
      - v * (M.ginv 1 0) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.ginv 1 0) * (chr2 M 2 1 0) * (M.d 2 u)
      - v * (M.ginv 0 1) * (chr2 M 1 0 1) * (M.d 1 u)
      - v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 2 u)
      - v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 2 2 0)
      - v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)
      - v * (M.ginv 2 0) * (chr2 M 1 0 2) * (M.d 1 u)
      - v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 0 2 0)
      - v * (M.ginv 2 0) * (M.d 0 u) * (chr2 M 2 2 2)
      - v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (chr2 M 2 0 2) * (M.d 2 u)
      - v * (M.ginv 0 2) * (chr2 M 1 1 0) * (M.d 2 u)
      - v * (M.ginv 0 2) * (chr2 M 2 2 0) * (M.d 2 u)
      - v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (M.ginv 1 1) * (chr2 M 2 1 1) * (M.d 2 u)
      - v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 2 2 1)
      - v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.ginv 2 1) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 0 2 0)
      - v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 1 2 1)
      - v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 2 2 2)
      - v * (M.ginv 2 1) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 1 2) * (chr2 M 1 1 1) * (M.d 2 u)
      - v * (M.ginv 1 2) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 1 2) * (chr2 M 2 1 2) * (M.d 2 u)
      - v * (M.ginv 1 2) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.ginv 2 2) * (chr2 M 1 1 2) * (M.d 2 u)
      - v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 1 2 2)
      - v * (M.ginv 2 2) * (chr2 M 0 2 0) * (M.d 2 u) - (M.ginv 1 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2 - (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2 - (M.g 0 0) * v^2 * (M.ginv 1 0)^2 * (M.d 1 u)^2
      - (M.g 1 1) * v^2 * (M.ginv 1 1)^2 * (M.d 1 u)^2 - (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 2 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2 - (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 3 * v * (M.ginv 0 0) * (chr2 M 2 0 0) * (M.d 2 u)
      - 2 * v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 1 u)
      - 2 * v * (M.ginv 1 0) * (chr2 M 2 0 1) * (M.d 2 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 2 0 2) * (M.d 2 u)
      - 2 * v * (M.ginv 1 1) * (chr2 M 1 1 1) * (M.d 1 u)
      - 2 * v * (M.ginv 2 2) * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.ginv 2 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.ginv 2 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      + (M.g 2 1) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 0) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - (M.ginv 1 0) * (M.ginv 2 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 2 0) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      - (M.ginv 2 0) * (M.ginv 1 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.g 2 1) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 0) * (M.ginv 2 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 1) * (M.ginv 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2 * (M.ginv 2 0)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      - (M.ginv 1 0) * (M.ginv 2 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 1 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.ginv 0 1) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 3 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 2) * (M.d 0 (M.d 1 u)) - 2 * v * (M.d 0 (M.g 2 0)) * (M.d 1 u)
      - 2 * v * (M.g 0 1) * (M.d 0 (M.d 2 u)) - 2 * v * (M.d 2 u) * (M.d 0 (M.g 1 0))
      - 2 * (M.g 0 2) * (M.d 0 v) * (M.d 1 u) - 2 * (M.d 0 v) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.d 1 (M.d 0 u)) + 2 * v * (M.d 0 (M.g 2 1)) * (M.d 0 u)
      + 2 * v * (M.g 0 0) * (M.d 1 (M.d 2 u)) + 2 * v * (M.g 2 1) * (M.d 0 (M.d 0 u))
      + 2 * v * (M.d 1 (M.g 0 0)) * (M.d 2 u) + 2 * (M.g 0 0) * (M.d 1 v) * (M.d 2 u)
      + 2 * (M.g 2 1) * (M.d 0 v) * (M.d 0 u) + v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 0)
      + v * (M.g 0 0) * (chr2 M 1 1 1) * (M.d 2 u) + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 0)
      + v * (chr2 M 1 0 1) * (M.g 2 1) * (M.d 0 u) + v * (chr2 M 2 0 1) * (M.g 2 2) * (M.d 0 u)
      + v * (chr2 M 2 2 0) * (M.g 0 1) * (M.d 2 u) + (M.ginv 2 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2 - v * (M.g 0 2) * (chr2 M 1 0 1) * (M.d 1 u)
      - v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 1 0) - v * (M.g 0 2) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.g 0 2) * (chr2 M 2 1 0) * (M.d 2 u) - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 1 2 1) - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 0)
      - v * (chr2 M 1 0 1) * (M.g 0 1) * (M.d 2 u) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 0)
      - (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 - (M.ginv 2 1) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - 2 * v * (M.g 0 2) * (chr2 M 2 0 1) * (M.d 2 u)
      + 2 * v * (M.d 1 u) * (chr2 M 1 2 0) * (M.g 0 1)
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      + (M.ginv 2 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 1 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 2)^2
      + 2 * (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 1)^2
      + (M.g 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 4 * v * (M.g 0 2) * (M.d 0 (M.d 2 u)) - 4 * v * (M.d 0 (M.g 2 0)) * (M.d 2 u)
      - 4 * (M.g 0 2) * (M.d 0 v) * (M.d 2 u) + 2 * v * (M.g 0 2) * (M.d 2 (M.d 0 u))
      + 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 0) + 2 * v * (M.g 2 2) * (M.d 0 (M.d 0 u))
      + 2 * v * (M.d 0 (M.g 2 2)) * (M.d 0 u) + 2 * v * (M.d 2 (M.g 0 0)) * (M.d 2 u)
      + 2 * (M.g 0 0) * (M.d 2 v) * (M.d 2 u) + 2 * (M.g 2 2) * (M.d 0 v) * (M.d 0 u)
      + v * (M.g 0 2) * (chr2 M 2 2 0) * (M.d 2 u) + v * (M.g 0 0) * (chr2 M 1 1 2) * (M.d 2 u)
      + v * (M.g 0 0) * (chr2 M 0 2 0) * (M.d 2 u) + v * (M.g 2 1) * (chr2 M 1 0 2) * (M.d 0 u)
      + v * (M.g 2 2) * (chr2 M 2 0 2) * (M.d 0 u) + v * (chr2 M 1 2 0) * (M.g 0 1) * (M.d 2 u)
      + (M.ginv 0 0) * v^2 * (M.g 0 0)^2 * (M.d 2 u)^2 - v * (M.g 0 2) * (chr2 M 1 0 2) * (M.d 1 u)
      - v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 2 0) - v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 1 2 2) - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 1 2 0)
      - v * (chr2 M 1 0 2) * (M.g 0 1) * (M.d 2 u) - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 2 0)
      - (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2 - 2 * v * (M.g 0 2) * (chr2 M 2 0 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 4 * v * (M.d 0 (M.ginv 2 1)) * (M.d 2 u) - 4 * v * (M.ginv 2 1) * (M.d 0 (M.d 2 u))
      - 4 * (M.ginv 2 1) * (M.d 0 v) * (M.d 2 u) + 2 * v * (M.d 2 (M.d 0 u)) * (M.ginv 2 1)
      + 2 * v * (M.d 2 (M.ginv 2 1)) * (M.d 0 u) + 2 * v * (M.ginv 0 1) * (M.d 0 (M.d 0 u))
      + 2 * v * (M.ginv 1 1) * (M.d 1 (M.d 0 u)) + 2 * v * (M.ginv 1 2) * (M.d 0 (M.d 2 u))
      + 2 * v * (M.d 0 (M.ginv 1 2)) * (M.d 2 u) + 2 * v * (M.d 0 u) * (M.d 1 (M.ginv 1 1))
      + 2 * v * (M.d 0 u) * (M.d 0 (M.ginv 1 0)) + 2 * (M.ginv 0 1) * (M.d 0 v) * (M.d 0 u)
      + 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 v) + 2 * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 v)
      + 2 * (M.ginv 1 2) * (M.d 0 v) * (M.d 2 u) + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 0 0)
      + v * (M.ginv 0 1) * (chr2 M 1 0 1) * (M.d 0 u)
      + v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 1 1 0)
      + v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 2 0)
      + v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 0 u)
      + v * (M.ginv 0 2) * (chr2 M 1 0 0) * (M.d 2 u)
      + v * (chr2 M 1 0 1) * (M.ginv 1 2) * (M.d 2 u)
      + v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 1 1 1)
      + v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 2 2 0)
      + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 1 1 2)
      + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 2 0)
      + v * (chr2 M 1 0 2) * (M.ginv 2 2) * (M.d 2 u)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 1 2 0)
      - v * (M.ginv 2 2) * (chr2 M 1 2 0) * (M.d 2 u)
      - (M.g 0 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 1) * (chr2 M 2 0 0) * (M.d 2 u)
      - 2 * v * (chr2 M 2 0 1) * (M.ginv 1 1) * (M.d 2 u)
      - 2 * v * (M.ginv 2 1) * (chr2 M 2 0 2) * (M.d 2 u)
      + 2 * v * (M.ginv 2 1) * (chr2 M 2 2 0) * (M.d 2 u)
      + (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 1)^2
      + (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (- 4 * v * (M.d 0 (M.g 2 1)) * (M.d 2 u) - 4 * v * (M.g 1 2) * (M.d 0 (M.d 2 u))
      - 4 * (M.g 1 2) * (M.d 0 v) * (M.d 2 u) - 2 * v * (M.d 2 (M.g 2 0)) * (M.d 1 u)
      - 2 * (M.g 0 2) * (M.d 1 u) * (M.d 2 v) + 2 * v * (M.d 2 (M.d 0 u)) * (M.g 1 2)
      + 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 1) + 2 * v * (M.d 2 (M.g 2 1)) * (M.d 0 u)
      + 2 * v * (M.g 2 2) * (M.d 0 (M.d 1 u)) + 2 * v * (M.d 0 (M.g 2 2)) * (M.d 1 u)
      + 2 * v * (M.d 2 (M.g 0 1)) * (M.d 2 u) + 2 * (M.g 1 2) * (M.d 0 u) * (M.d 2 v)
      + 2 * (M.g 2 2) * (M.d 0 v) * (M.d 1 u) + 2 * (M.g 0 1) * (M.d 2 v) * (M.d 2 u)
      + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 2) + v * (M.g 1 1) * (chr2 M 1 2 0) * (M.d 2 u)
      + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 1 1 2) + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 2 0)
      + v * (M.g 2 2) * (chr2 M 2 0 2) * (M.d 1 u) + v * (chr2 M 1 1 2) * (M.g 0 1) * (M.d 2 u)
      + v * (chr2 M 0 2 0) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.g 0 2) * (chr2 M 1 1 2) * (M.d 1 u) - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 0 2 0)
      - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 1 2 1) - v * (M.g 0 2) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 2 u) - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 2)
      - v * (M.g 2 2) * (M.d 1 u) * (chr2 M 2 2 0) - (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * v * (M.g 1 2) * (chr2 M 2 0 2) * (M.d 2 u)
      - 2 * v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 2)
      + 2 * v * (M.g 1 2) * (chr2 M 2 2 0) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 1 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      2 1)
      + (- v * (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u) + v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      + v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) + v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 1 0) + (- v * (M.d 0 u)
      + v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) + v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u)
      - v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 0) + (- v * (M.d 1 u)
      + v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u)
      + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) - v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      - v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) + 2 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0) + (- v * (M.d 2 u)
      + v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u) + v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)
      + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u) + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) + v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) - 3 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) - v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u)
      - v * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) - v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 0 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (2 * v * (M.g 0 0) * (M.d 2 u)) * (congrArg (M.d 1) (M.ginv_symm hg 1 0))
      + (2 * v * (M.g 0 2) * (M.ginv 0 1) + 2 * v * (M.ginv 1 1) * (M.g 1 2)
      + 2 * v * (M.g 2 2) * (M.ginv 1 2)) * (hd 1 0 u)
      + (- 2 * v * (M.ginv 0 1) * (M.d 2 u)) * (congrArg (M.d 0) (hg 1 0))
      + (- 2 * v * (M.g 0 2) * (M.d 1 u) - 2 * v * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.d 0 u)) * (congrArg (M.d 0) (M.ginv_symm hg 1 0))
      + (2 * v * (M.g 0 0) * (M.d 2 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 0)) + (2 * v
      + 2 * v * (M.g 0 2) * (M.ginv 0 2) + 2 * v * (M.g 1 2) * (M.ginv 1 2)
      + 2 * v * (M.g 2 2) * (M.ginv 2 2)) * (hd 2 0 u) + (- 2 * v * (M.g 0 2) * (M.d 1 u)
      + 2 * v * (M.g 1 2) * (M.d 0 u)
      + 2 * v * (M.g 0 1) * (M.d 2 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 1))
      + (- 2 * v * (M.ginv 1 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.d 0 u)) * (congrArg (M.d 0) (hg 2 1))
      + (- 4 * v * (M.g 0 2) * (M.d 2 u)
      + 2 * v * (M.g 2 2) * (M.d 0 u)) * (congrArg (M.d 0) (M.ginv_symm hg 2 0))
      + (- 4 * v * (M.g 1 2) * (M.d 2 u)
      + 2 * v * (M.g 2 2) * (M.d 1 u)) * (congrArg (M.d 0) (M.ginv_symm hg 2 1))
      + (- 4 * v * (M.ginv 0 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 1 u)) * (congrArg (M.d 0) (hg 2 0))
      + (2 * v * (M.ginv 1 1) * (M.d 0 u)) * (congrArg (M.d 1) (hg 2 1))
      + (- 2 * v * (M.ginv 1 1) * (M.d 1 u)
      - 2 * v * (M.ginv 1 2) * (M.d 2 u)) * (congrArg (M.d 1) (hg 2 0))
      + (2 * v * (M.ginv 1 2) * (M.d 0 u)) * (congrArg (M.d 2) (hg 2 1))
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 2 2) * (M.d 2 u)) * (congrArg (M.d 2) (hg 2 0))
      + (- v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 1)
      + (- v * (M.ginv 0 1) * (chr2 M 2 0 0) * (M.d 2 u)) * (hg 2 1) + (v * (M.g 1 2) * (M.d 0 u)
      - v * (M.g 0 2) * (M.d 1 u) - v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 1 u) + v * (chr2 M 0 0 2) * (M.g 0 1) * (M.d 2 u)
      - v * (chr2 M 0 0 2) * (M.g 1 2) * (M.d 0 u)) * (M.ginv_symm hg 2 1)
      + (- v * (M.ginv 0 1) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 2) + (v * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (- v * (M.ginv 1 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 1 1)
      + (- v * (chr2 M 0 0 1) * (M.ginv 1 1) * (M.d 2 u)) * (hg 1 0)
      + (- v * (chr2 M 2 0 1) * (M.ginv 1 1) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.g 1 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 1 1)
      + (v * (M.g 1 1) * (chr2 M 1 0 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 1 1) * (chr2 M 1 0 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 1) * (M.d 0 u)
      - 2 * v * (M.ginv 1 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (v * (M.ginv 0 1) * (chr2 M 0 0 2) * (M.d 0 u)
      - 2 * v * (chr2 M 0 0 2) * (M.ginv 1 2) * (M.d 2 u)) * (hg 1 0)
      + (- 2 * v * (M.g 1 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 1 2)
      + (2 * v * (M.g 1 2) * (chr2 M 2 0 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.ginv 0 2) * (M.d 0 u) - v * (M.ginv 2 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 2 2)
      + (v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)
      - v * (chr2 M 0 0 2) * (M.ginv 2 2) * (M.d 2 u)) * (hg 2 0)
      + (v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 0 u)
      - v * (chr2 M 1 0 2) * (M.ginv 2 2) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.g 2 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 2 2)
      + (v * (M.g 2 2) * (chr2 M 2 0 0) * (M.d 2 u)) * (M.ginv_symm hg 2 0)
      + (v * (chr2 M 2 0 1) * (M.g 2 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (- 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u) - 4 * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) - 2 * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u) - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (d_inv (M.d 0) u v huv)
      + (v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 0)
      + (v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 0)
      + (2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 1)
      + (v * (M.ginv 1 1) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 1 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 0 0) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (- v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 1 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (- v * (M.g 0 2) * (M.ginv 1 1) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 1 2) * (M.d 0 u) + v * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 1 1 1)
      + (v * (M.g 0 2) * (chr2 M 1 1 0) * (M.d 1 u) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 1 1 0)
      - v * (chr2 M 1 1 0) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 2) * (chr2 M 1 1 2) * (M.d 1 u) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 1 1 2)
      - v * (chr2 M 1 1 2) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 1 1) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 1 2)
      + (v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 2)) * (hg 1 0)
      + (v * (M.g 2 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (- v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 0)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 1 2 2)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)) * (hg 2 0)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 1 1 2)) * (hg 2 1)
      + (- 2 * (M.g 0 2) * (M.ginv 1 1) * (M.d 1 u) + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) + 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u)) * (d_inv (M.d 1) u v huv)
      + (v * (M.ginv 0 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 0 0)
      + (v * (M.ginv 0 2) * (chr2 M 1 2 0) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (chr2 M 2 2 0) * (M.d 2 u)) * (hg 2 0)
      + (2 * v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.ginv 1 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (v * (M.ginv 1 2) * (chr2 M 2 2 0) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.ginv 1 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 2)
      + (- v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 0) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (- v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (- v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 1 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 1 2)
      + (v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 2 2)) * (hg 1 0)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 1 2) * (M.d 0 u) + v * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 0) - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 0)
      - v * (chr2 M 2 2 0) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u) - v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) - v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) - v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u)
      - v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 2) * (M.ginv 1 1) * (M.d 1 u) - v * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u)
      - v * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 2 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 2 2)
      + (v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)) * (hg 2 0)
      + (v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 1 2 2)) * (hg 2 1)
      + (v * (M.g 2 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 2 2)
      + (- v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 2 0)
      + (- v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 2 1)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (- 2 * v * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) + 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u)
      + 2 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (d_inv (M.d 2) u v huv)
      + ((M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 0)
      + (- (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + ((M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + (- (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- v^2 * (M.d 0 u)^2 + 2 * v * (M.d 0 (M.d 0 u)) - v * (chr2 M 0 0 0) * (M.d 0 u)
      - v * (chr2 M 1 0 0) * (M.d 1 u) - v * (chr2 M 2 0 0) * (M.d 2 u)
      + (M.g 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2 + (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 3 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (2 * v * (M.d 1 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (chr2 M 1 1 2) * (M.d 1 u) - v * (chr2 M 2 1 2) * (M.d 2 u)
      - 2 * (M.d 1 u) * (M.d 2 u) * v^2 + (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2 - (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 0 (by decide))
      + (- 2 * v * (M.ginv 1 1) * (M.d 1 (M.d 2 u)) + v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.ginv 1 1) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 1 1) * (chr2 M 2 1 2) * (M.d 2 u)
      - (M.g 1 2) * v^2 * (M.ginv 1 1)^2 * (M.d 1 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 1)^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.ginv 1 2) * (M.d 1 (M.d 2 u)) + v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.ginv 1 2) * (chr2 M 1 1 2) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.g 1 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + (M.ginv 0 0) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 0) * (M.d 1 (M.d 2 u)) + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (M.g 0 0) * (chr2 M 1 1 2) * (M.d 1 u) + v * (M.g 0 0) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 0)^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.d 0 u)
      + v * (chr2 M 1 0 2) * (M.d 1 u) + v * (chr2 M 2 0 2) * (M.d 2 u)
      + (M.d 0 u) * (M.d 2 u) * v^2 + (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 - (M.g 0 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 1)
      + (2 * v * (M.g 0 1) * (M.d 0 (M.d 2 u)) - v * (chr2 M 0 0 2) * (M.d 0 u) * (M.g 0 1)
      - v * (chr2 M 1 0 2) * (M.d 1 u) * (M.g 0 1) - v * (chr2 M 2 0 2) * (M.g 0 1) * (M.d 2 u)
      - (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (2 * v * (M.ginv 1 2) * (M.d 0 (M.d 2 u)) - v * (chr2 M 0 0 2) * (M.ginv 1 2) * (M.d 0 u)
      - v * (chr2 M 1 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - v * (chr2 M 2 0 2) * (M.ginv 1 2) * (M.d 2 u) - (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 1 1) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 2 * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 2)^2
      + 2 * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (2 * v * (M.d 0 (M.d 1 u)) - v * (chr2 M 0 0 1) * (M.d 0 u)
      - v * (chr2 M 1 0 1) * (M.d 1 u) - v * (chr2 M 2 0 1) * (M.d 2 u)
      - (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2 - (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + 3 * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + (- 2 * v * (M.g 0 2) * (M.d 0 (M.d 1 u)) + v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 0 u)
      + v * (M.g 0 2) * (chr2 M 1 0 1) * (M.d 1 u) + v * (M.g 0 2) * (chr2 M 2 0 1) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 3 * (M.g 0 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.d 1 u) * (chr2 M 1 2 2) - v * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2 + (M.ginv 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2 + (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 2 1) + 2 * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      + v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 2 2)
      + v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.ginv 2 1) * (chr2 M 2 2 2) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 2 2) + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)
      + v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.ginv 2 2) * (chr2 M 2 2 2) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 0) + 2 * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + v * (M.g 0 0) * (M.d 0 u) * (chr2 M 0 2 2) + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.g 0 0) * (chr2 M 2 2 2) * (M.d 2 u) - (M.ginv 0 0) * v^2 * (M.g 0 0)^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      - (M.g 0 0) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 1) + 2 * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 2) + v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 2)
      + v * (M.g 0 1) * (chr2 M 2 2 2) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- (M.ginv 0 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 2 u)^2) * (rhoT_off M 2 1 (by decide))
      + ((M.ginv 0 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2) * (M.ginv_symm hg 2 0)
      + ((M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2) * (hg 2 1)
      + ((M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2) * (M.ginv_symm hg 2 1)
      + (2 * (M.d 0 u) * (M.d 2 u) * v^2 + (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 2)
      + (- 2 * (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg 2 0)
      + (- (M.ginv 0 1) * v^2 * (M.g 1 2)^2 * (M.d 0 u)^2
      - 2 * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 2)^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg 2 1)
  · change ric4 (M.conformal u v huv) 2 1 = ric4 M 2 1 - v * hess2 M u 2 1 +
      3 * (v * v) * (M.d 2 u * M.d 1 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 2 1
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (2 * v * (M.d 2 (M.ginv 2 0)) * (M.d 2 u)
      + 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 2 0) + 2 * v * (M.ginv 0 0) * (M.d 0 (M.d 2 u))
      + 2 * v * (M.d 0 (M.ginv 0 0)) * (M.d 2 u) + 2 * (M.ginv 0 0) * (M.d 0 v) * (M.d 2 u)
      + 2 * (M.ginv 2 0) * (M.d 2 v) * (M.d 2 u) + v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 2 u)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 2 1)
      + v * (chr2 M 0 0 1) * (M.ginv 1 0) * (M.d 2 u)
      + v * (M.ginv 1 0) * (chr2 M 2 2 1) * (M.d 2 u)
      + v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 0 2 0)
      + v * (chr2 M 0 0 2) * (M.ginv 2 0) * (M.d 2 u)
      + v * (M.ginv 2 0) * (chr2 M 1 2 1) * (M.d 2 u)
      + v * (M.ginv 0 2) * (chr2 M 0 2 0) * (M.d 2 u)
      + v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 0 2 2)
      + v * (M.ginv 2 2) * (chr2 M 0 2 2) * (M.d 2 u)
      + (M.g 0 2) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - (M.g 2 0) * v^2 * (M.ginv 0 1)^2 * (M.d 1 u)^2
      - (M.g 2 0) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 1 2 0)
      - 2 * v * (M.ginv 2 0) * (M.d 1 u) * (chr2 M 1 2 2)
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 2 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 0)^2
      + (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 0 1)^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 2 0) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.d 0 u) * (M.g 1 0) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 4 * v * (M.d 1 (M.ginv 2 0)) * (M.d 2 u) - 4 * v * (M.ginv 2 0) * (M.d 1 (M.d 2 u))
      - 4 * (M.ginv 2 0) * (M.d 1 v) * (M.d 2 u) + 2 * v * (M.d 2 (M.ginv 2 0)) * (M.d 1 u)
      + 2 * v * (M.d 2 (M.d 1 u)) * (M.ginv 2 0) + 2 * v * (M.ginv 0 0) * (M.d 0 (M.d 1 u))
      + 2 * v * (M.d 0 (M.ginv 0 0)) * (M.d 1 u) + 2 * v * (M.ginv 0 1) * (M.d 1 (M.d 1 u))
      + 2 * v * (M.ginv 0 2) * (M.d 1 (M.d 2 u)) + 2 * v * (M.d 1 (M.ginv 0 1)) * (M.d 1 u)
      + 2 * v * (M.d 1 (M.ginv 0 2)) * (M.d 2 u) + 2 * (M.ginv 0 0) * (M.d 0 v) * (M.d 1 u)
      + 2 * (M.ginv 0 1) * (M.d 1 v) * (M.d 1 u) + 2 * (M.ginv 2 0) * (M.d 1 u) * (M.d 2 v)
      + 2 * (M.ginv 0 2) * (M.d 1 v) * (M.d 2 u) + v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 1 u)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 2 1)
      + v * (chr2 M 0 0 1) * (M.ginv 1 0) * (M.d 1 u)
      + v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 2 2 1)
      + v * (M.ginv 0 1) * (chr2 M 0 1 0) * (M.d 1 u)
      + v * (chr2 M 0 0 2) * (M.ginv 2 0) * (M.d 1 u)
      + v * (M.ginv 2 0) * (M.d 1 u) * (chr2 M 1 2 1)
      + v * (M.ginv 0 2) * (chr2 M 0 1 0) * (M.d 2 u)
      + v * (M.ginv 1 1) * (chr2 M 0 1 1) * (M.d 1 u)
      + v * (M.ginv 2 1) * (chr2 M 0 1 2) * (M.d 1 u)
      + v * (M.ginv 1 2) * (chr2 M 0 1 1) * (M.d 2 u)
      + v * (M.ginv 2 2) * (chr2 M 0 1 2) * (M.d 2 u)
      - v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 0 2 1)
      - v * (M.ginv 2 2) * (chr2 M 0 2 1) * (M.d 2 u)
      - (M.g 0 1) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 0) * (chr2 M 2 1 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 0) * (chr2 M 2 1 1) * (M.d 2 u)
      - 2 * v * (M.ginv 2 0) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * v * (M.ginv 2 0) * (chr2 M 2 2 1) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 2 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 1 0) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 0)^2
      + (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 0) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 2 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 2 0)^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 1 u) * (M.g 2 0) * v^2
      + (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 0) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.ginv 2 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 1 0) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 3 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * v * (M.g 2 1) * (M.d 1 (M.d 0 u)) + v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 1 u)
      + v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 1) + v * (chr2 M 0 0 1) * (M.g 0 1) * (M.d 2 u)
      + v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 1) + v * (M.g 0 1) * (chr2 M 2 2 1) * (M.d 2 u)
      + (M.ginv 2 0) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * v^2 * (M.g 2 1)^2 * (M.d 0 u)^2
      + (M.ginv 2 0) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2 - v * (chr2 M 0 0 1) * (M.g 2 1) * (M.d 0 u)
      - v * (M.g 0 0) * (chr2 M 0 1 1) * (M.d 2 u) - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 0 1 0)
      - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 2 2 1) - v * (M.g 2 1) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.g 2 1) * (chr2 M 2 1 0) * (M.d 2 u) - (M.ginv 0 2) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      - (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 - 2 * v * (M.g 0 2) * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 2 1)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.g 2 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 2 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.g 2 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 2 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 2 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 3 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 1 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 4 * v * (M.g 0 2) * (M.d 1 (M.d 2 u)) - 4 * v * (M.d 1 (M.g 2 0)) * (M.d 2 u)
      - 4 * (M.g 0 2) * (M.d 1 v) * (M.d 2 u) - 2 * v * (M.d 2 (M.g 2 1)) * (M.d 0 u)
      - 2 * (M.g 2 1) * (M.d 0 u) * (M.d 2 v) + 2 * v * (M.g 0 2) * (M.d 2 (M.d 1 u))
      + 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 1) + 2 * v * (M.d 2 (M.g 1 0)) * (M.d 2 u)
      + 2 * v * (M.d 2 (M.g 2 0)) * (M.d 1 u) + 2 * v * (M.g 2 2) * (M.d 1 (M.d 0 u))
      + 2 * v * (M.d 0 u) * (M.d 1 (M.g 2 2)) + 2 * (M.g 0 2) * (M.d 1 u) * (M.d 2 v)
      + 2 * (M.g 2 2) * (M.d 0 u) * (M.d 1 v) + 2 * (M.g 0 1) * (M.d 2 v) * (M.d 2 u)
      + v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 1 u) + v * (M.g 0 2) * (M.d 1 u) * (chr2 M 1 2 1)
      + v * (chr2 M 0 0 2) * (M.g 0 1) * (M.d 2 u) + v * (M.g 0 0) * (chr2 M 0 2 1) * (M.d 2 u)
      + v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 2) + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 2)
      + v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 1 2) + v * (M.g 0 1) * (chr2 M 1 2 1) * (M.d 2 u)
      - v * (chr2 M 0 0 2) * (M.g 2 1) * (M.d 0 u) - v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 2 u)
      - v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 2) - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 0 2 0)
      - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 1 2 1) - v * (M.g 2 1) * (M.d 0 u) * (chr2 M 2 2 2)
      - v * (M.g 2 1) * (M.d 1 u) * (chr2 M 1 2 0) - v * (M.g 2 1) * (chr2 M 2 2 0) * (M.d 2 u)
      - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 2 1) - (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * v * (M.g 0 2) * (chr2 M 2 1 2) * (M.d 2 u)
      - 2 * v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 2)
      + 2 * v * (M.g 0 2) * (chr2 M 2 2 1) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 2 0) * (M.g 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 2 1)^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 2 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 2 1)^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 2 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 2 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 3 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 1) * (M.g 1 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.g 2 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 2 1) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- (M.ginv 0 0) * v^2 * (M.d 0 u)^2 - (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - 4 * v * (M.d 1 (M.ginv 2 1)) * (M.d 2 u)
      - 4 * v * (M.ginv 2 1) * (M.d 1 (M.d 2 u)) - 4 * (M.ginv 2 1) * (M.d 1 v) * (M.d 2 u)
      - 2 * v * (M.d 2 (M.ginv 2 0)) * (M.d 0 u) - 2 * v * (M.d 0 (M.ginv 0 0)) * (M.d 0 u)
      - 2 * v * (M.d 0 (M.ginv 0 2)) * (M.d 2 u) - 2 * v * (M.d 0 u) * (M.d 1 (M.ginv 0 1))
      - 2 * v * (M.d 2 (M.ginv 2 2)) * (M.d 2 u) - 2 * (M.ginv 0 0) * (M.d 0 v) * (M.d 0 u)
      - 2 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 v) - 2 * (M.ginv 0 2) * (M.d 0 v) * (M.d 2 u)
      - 2 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 v) - 2 * (M.ginv 2 2) * (M.d 2 v) * (M.d 2 u)
      + 2 * v * (M.d 2 (M.d 1 u)) * (M.ginv 2 1) + 2 * v * (M.ginv 0 1) * (M.d 0 (M.d 1 u))
      + 2 * v * (M.ginv 1 1) * (M.d 1 (M.d 1 u)) + 2 * v * (M.ginv 1 2) * (M.d 1 (M.d 2 u))
      + v * (M.ginv 2 1) * (chr2 M 2 2 1) * (M.d 2 u)
      + (M.g 2 2) * v^2 * (M.ginv 2 1)^2 * (M.d 1 u)^2
      - v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 2 0)
      - v * (M.ginv 0 0) * (chr2 M 1 0 0) * (M.d 1 u)
      - v * (M.ginv 0 0) * (chr2 M 2 0 0) * (M.d 2 u)
      - v * (chr2 M 0 0 1) * (M.ginv 1 2) * (M.d 2 u)
      - v * (M.ginv 0 1) * (chr2 M 1 0 1) * (M.d 1 u)
      - v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 2 u)
      - v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 2 2 0)
      - v * (chr2 M 0 0 2) * (M.ginv 2 2) * (M.d 2 u)
      - v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (chr2 M 2 0 2) * (M.d 2 u)
      - v * (M.ginv 0 2) * (chr2 M 0 0 0) * (M.d 2 u)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 2 0)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 1 2 1)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 2 2 2)
      - v * (M.ginv 0 2) * (M.d 1 u) * (chr2 M 1 2 0)
      - v * (M.ginv 1 1) * (chr2 M 1 1 1) * (M.d 1 u)
      - v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 1 2 1)
      - v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 2 2 2)
      - v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 1 2) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 1 2) * (chr2 M 2 1 2) * (M.d 2 u)
      - v * (M.ginv 1 2) * (chr2 M 2 2 1) * (M.d 2 u)
      - v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 1 2 2)
      - v * (M.ginv 2 2) * (chr2 M 1 2 1) * (M.d 2 u)
      - (M.g 0 0) * v^2 * (M.ginv 0 0)^2 * (M.d 0 u)^2 - (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 2 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2 - (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 3 * v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 2 u)
      - 3 * v * (M.ginv 1 1) * (chr2 M 2 1 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 0 u)
      - 2 * v * (chr2 M 0 0 1) * (M.ginv 0 1) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 0)
      - 2 * v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 2) * (chr2 M 2 2 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 1 1)
      - 2 * v * (M.ginv 2 1) * (chr2 M 2 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 2 2) * (chr2 M 2 2 2) * (M.d 2 u)
      - 2 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * v^2 * (M.ginv 0 1)^2 * (M.d 0 u)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 2 1) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.g 1 1) * (M.ginv 2 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 2 1) * (M.ginv 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 2 1)^2
      + (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 3 * (M.ginv 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (- 4 * v * (M.d 1 (M.g 2 1)) * (M.d 2 u) - 4 * v * (M.g 1 2) * (M.d 1 (M.d 2 u))
      - 4 * (M.g 1 2) * (M.d 1 v) * (M.d 2 u) + 2 * v * (M.d 2 (M.d 2 u)) * (M.g 1 1)
      + 2 * v * (M.d 2 (M.d 1 u)) * (M.g 1 2) + 2 * v * (M.g 2 2) * (M.d 1 (M.d 1 u))
      + 2 * v * (M.d 1 (M.g 2 2)) * (M.d 1 u) + 2 * v * (M.d 2 (M.g 1 1)) * (M.d 2 u)
      + 2 * (M.g 1 1) * (M.d 2 v) * (M.d 2 u) + 2 * (M.g 2 2) * (M.d 1 v) * (M.d 1 u)
      + v * (M.g 0 2) * (chr2 M 0 1 2) * (M.d 1 u) + v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 2 u)
      + v * (M.g 1 1) * (chr2 M 1 2 1) * (M.d 2 u) + v * (M.g 1 2) * (chr2 M 2 2 1) * (M.d 2 u)
      + v * (M.g 2 2) * (chr2 M 2 1 2) * (M.d 1 u) + v * (M.g 0 1) * (chr2 M 0 2 1) * (M.d 2 u)
      + (M.ginv 1 1) * v^2 * (M.g 1 1)^2 * (M.d 2 u)^2 - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 0 2 1)
      - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 2 2) - v * (M.g 1 1) * (M.d 1 u) * (chr2 M 1 2 2)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 1 2) - v * (M.g 1 2) * (M.d 1 u) * (chr2 M 1 2 1)
      - v * (M.g 2 2) * (M.d 1 u) * (chr2 M 2 2 1) - v * (chr2 M 0 1 2) * (M.g 0 1) * (M.d 2 u)
      - (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2 - 2 * v * (M.g 1 2) * (chr2 M 2 1 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) - v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) - v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) + v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) - 3 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      - v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) - v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) + v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) - 3 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0) + (- v * (M.d 0 u)
      + v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u)
      + v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) - v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)
      + 2 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1)) * (chr2_symm M hg 0 2 1) + (- v * (M.d 1 u)
      + v * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) + v * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u)
      + v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u) + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u)
      - v * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1) + (- v * (M.d 2 u)
      + v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u) + v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)
      + v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u) + v * (M.g 2 2) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (2 * v * (M.ginv 0 0) * (M.d 2 u)) * (congrArg (M.d 0) (hg 1 0))
      + (- 2 * v * (M.g 1 2) * (M.d 0 u) + 2 * v * (M.g 0 2) * (M.d 1 u)
      + 2 * v * (M.g 0 1) * (M.d 2 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 0))
      + (2 * v * (M.g 1 1) * (M.d 2 u)) * (congrArg (M.d 2) (M.ginv_symm hg 2 1)) + (2 * v
      + 2 * v * (M.g 0 2) * (M.ginv 0 2) + 2 * v * (M.g 1 2) * (M.ginv 1 2)
      + 2 * v * (M.g 2 2) * (M.ginv 2 2)) * (hd 2 1 u) + (- 2 * v * (M.ginv 0 0) * (M.d 0 u)
      - 2 * v * (M.ginv 0 2) * (M.d 2 u)) * (congrArg (M.d 0) (hg 2 1))
      + (2 * v * (M.ginv 0 0) * (M.d 1 u)) * (congrArg (M.d 0) (hg 2 0))
      + (2 * v * (M.ginv 0 2) * (M.d 2 u)) * (congrArg (M.d 2) (hg 1 0))
      + (- 4 * v * (M.ginv 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.d 0 u)) * (congrArg (M.d 1) (hg 2 1))
      + (- 4 * v * (M.g 0 2) * (M.d 2 u)
      + 2 * v * (M.g 2 2) * (M.d 0 u)) * (congrArg (M.d 1) (M.ginv_symm hg 2 0))
      + (- 4 * v * (M.g 1 2) * (M.d 2 u)
      + 2 * v * (M.g 2 2) * (M.d 1 u)) * (congrArg (M.d 1) (M.ginv_symm hg 2 1))
      + (- 2 * v * (M.ginv 0 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.d 1 u)) * (congrArg (M.d 1) (hg 2 0))
      + (- 2 * v * (M.ginv 0 2) * (M.d 0 u)
      - 2 * v * (M.ginv 2 2) * (M.d 2 u)) * (congrArg (M.d 2) (hg 2 1))
      + (2 * v * (M.ginv 0 2) * (M.d 1 u)) * (congrArg (M.d 2) (hg 2 0))
      + (v * (M.g 0 2) * (M.d 1 u) + v * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 1 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 0 0 0)
      + (v * (chr2 M 0 0 1) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 1 u)
      - v * (chr2 M 0 0 1) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (chr2 M 0 0 2) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 1 u)
      - v * (chr2 M 0 0 2) * (M.g 0 1) * (M.d 2 u)) * (M.ginv_symm hg 2 0)
      + (v * (M.ginv 0 0) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 1)
      + (v * (M.ginv 0 0) * (chr2 M 2 0 0) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.g 1 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (- v * (chr2 M 0 0 2) * (M.g 1 1) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 0) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 0 2)
      + (v * (M.g 2 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 1 1)
      + (v * (chr2 M 0 0 1) * (M.ginv 0 1) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 1) * (chr2 M 2 0 1) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.ginv 0 0) * (M.d 0 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (- v * (M.ginv 0 0) * (chr2 M 0 0 2) * (M.d 0 u)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 2 2)
      + (v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (hg 2 0)
      + (v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 1 u)) * (hg 2 1)
      + (- 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u)
      + 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u) + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (d_inv (M.d 0) u v huv)
      + (- v * (M.ginv 0 0) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 0)
      + (- v * (M.ginv 0 0) * (chr2 M 1 1 0) * (M.d 2 u)) * (hg 1 0)
      + (- v * (M.ginv 0 0) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (- 2 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.g 0 0) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 0 0)
      + (v * (M.g 0 0) * (chr2 M 0 1 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 0) * (chr2 M 0 1 2) * (M.d 2 u)) * (M.ginv_symm hg 2 0)
      + (2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 1)
      + (- v * (M.ginv 0 1) * (chr2 M 2 1 0) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (- v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.g 0 2) * (M.d 1 u) - v * (M.g 1 2) * (M.d 0 u)
      - v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 1 2) + v * (chr2 M 0 1 2) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (chr2 M 0 1 2) * (M.d 1 u)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) + v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) + v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)
      - 2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- 2 * v * (M.g 0 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 0 2)
      + (2 * v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.ginv 0 1) * (M.d 0 u)
      - 2 * v * (M.ginv 1 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 1 2)
      + (- v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 2)
      - 2 * v * (M.ginv 1 2) * (chr2 M 0 1 2) * (M.d 2 u)) * (hg 1 0) + (v * (M.g 2 2) * (M.d 1 u)
      - 2 * v * (M.g 1 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (- v * (M.g 2 2) * (chr2 M 2 1 0) * (M.d 1 u)
      + 2 * v * (M.g 1 2) * (chr2 M 2 1 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)
      + 2 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)
      + 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 2) * (M.d 1 u) - v * (M.ginv 2 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 2 2)
      + (v * (M.ginv 1 2) * (chr2 M 0 1 2) * (M.d 1 u)
      - v * (M.ginv 2 2) * (chr2 M 0 1 2) * (M.d 2 u)) * (hg 2 0)
      + (v * (M.ginv 1 2) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 2 2) * (chr2 M 1 1 2) * (M.d 2 u)) * (hg 2 1)
      + (- v * (M.g 2 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 2 2)
      + (v * (M.g 2 2) * (chr2 M 2 1 0) * (M.d 2 u)) * (M.ginv_symm hg 2 0)
      + (v * (M.g 2 2) * (chr2 M 2 1 1) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u) - 4 * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u) - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      - 2 * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 2 u)
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)) * (d_inv (M.d 1) u v huv)
      + (v * (M.ginv 0 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (v * (M.ginv 0 2) * (chr2 M 2 2 0) * (M.d 2 u)) * (hg 2 1)
      + (v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.g 0 2) * (M.ginv 0 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 0 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 0 2)
      + (v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 0 2) * (M.d 1 u) + v * (M.g 0 1) * (M.d 2 u)
      - v * (M.g 1 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u)
      - v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) - v * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u)
      - v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) - v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)
      - v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 1 2) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 1 1)
      + (v * (M.ginv 1 2) * (chr2 M 0 2 1) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 1 2) * (chr2 M 2 2 1) * (M.d 2 u)) * (hg 2 1)
      + (2 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (2 * v * (M.g 1 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.ginv 0 2) * (M.d 0 u)) * (two_mul_d_g_x M hg 2 1 2)
      + (- v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 2 2)) * (hg 1 0)
      + (- v * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (- v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.g 1 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (- v * (M.g 1 1) * (chr2 M 2 2 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (- v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (v * (M.ginv 2 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 2 2)
      + (v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 0 2 2)) * (hg 2 0)
      + (v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 1 2 2)) * (hg 2 1)
      + (v * (M.g 2 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 2 2)
      + (- v * (M.g 2 2) * (M.d 1 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 2 0)
      + (- v * (M.g 2 2) * (M.d 1 u) * (chr2 M 2 2 1)) * (M.ginv_symm hg 2 1)
      + (- 2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (- 2 * v * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 1 u)
      + 2 * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) + 2 * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u)
      + 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u)) * (d_inv (M.d 2) u v huv)
      + (- 2 * v * (M.d 1 (M.d 2 u)) + v * (M.d 0 u) * (chr2 M 0 1 2)
      + v * (chr2 M 1 1 2) * (M.d 1 u) + v * (chr2 M 2 1 2) * (M.d 2 u)
      + (M.d 1 u) * (M.d 2 u) * v^2 - (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2 - (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_diag M 0)
      + (2 * v * (M.ginv 0 1) * (M.d 1 (M.d 2 u)) - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 0 1) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 0 1) * (chr2 M 2 1 2) * (M.d 2 u) - (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * v * (M.ginv 0 2) * (M.d 1 (M.d 2 u)) - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 0 2) * (chr2 M 1 1 2) * (M.d 1 u)
      - v * (M.ginv 0 2) * (chr2 M 2 1 2) * (M.d 2 u) - (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * v * (M.d 0 (M.d 2 u)) - v * (chr2 M 0 0 2) * (M.d 0 u)
      - v * (chr2 M 1 0 2) * (M.d 1 u) - v * (chr2 M 2 0 2) * (M.d 2 u)
      - 2 * (M.d 0 u) * (M.d 2 u) * v^2 - (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + (- 2 * v * (M.ginv 0 2) * (M.d 0 (M.d 2 u)) + v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 0 u)
      + v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 1 u)
      + v * (M.ginv 0 2) * (chr2 M 2 0 2) * (M.d 2 u)
      + (M.g 2 2) * v^2 * (M.ginv 0 2)^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 0) * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (2 * v * (M.d 0 (M.d 1 u)) - v * (chr2 M 0 0 1) * (M.d 0 u)
      - v * (chr2 M 1 0 1) * (M.d 1 u) - v * (chr2 M 2 0 1) * (M.d 2 u)
      - 2 * (M.d 0 u) * (M.d 1 u) * v^2 - (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (- 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 0 (by decide))
      + (2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + ((M.d 1 u) * (M.d 2 u) * v^2 - (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 1)
      + (- (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 1 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * v^2 * (M.d 1 u)^2 + 2 * v * (M.d 1 (M.d 1 u)) - v * (M.d 0 u) * (chr2 M 0 1 1)
      - v * (chr2 M 1 1 1) * (M.d 1 u) - v * (chr2 M 2 1 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2 + (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + (- 2 * v * (M.g 0 2) * (M.d 1 (M.d 1 u)) + 2 * (M.g 0 2) * v^2 * (M.d 1 u)^2
      + v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 1 1) + v * (M.g 0 2) * (chr2 M 1 1 1) * (M.d 1 u)
      + v * (M.g 0 2) * (chr2 M 2 1 1) * (M.d 2 u)
      - 2 * (M.ginv 0 2) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + (2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + (2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- 2 * v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.d 1 u) * (chr2 M 1 2 2) - v * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2 + (M.ginv 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2 - (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 6 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 2 1 (by decide))
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 1) + 2 * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 2) + v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 2)
      + v * (M.g 0 1) * (chr2 M 2 2 2) * (M.d 2 u)
      - 2 * (M.ginv 0 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 6 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 2 2) + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + v * (M.ginv 2 2) * (M.d 0 u) * (chr2 M 0 2 2)
      + v * (M.ginv 2 2) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.ginv 2 2) * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.g 2 2) * v^2 * (M.ginv 2 2)^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 6 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (- 2 * v * (M.d 2 (M.d 2 u)) * (M.g 1 1) + 2 * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + v * (M.g 1 1) * (M.d 0 u) * (chr2 M 0 2 2) + v * (M.g 1 1) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.g 1 1) * (chr2 M 2 2 2) * (M.d 2 u) - (M.ginv 1 1) * v^2 * (M.g 1 1)^2 * (M.d 2 u)^2
      + (M.g 1 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 6 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + ((M.d 1 u) * (M.d 2 u) * v^2 + (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_diag M 2)
      + (- (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 1 u)^2
      - (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- (M.ginv 1 1) * v^2 * (M.g 1 2)^2 * (M.d 1 u)^2 - (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 2 2) * v^2 * (M.g 1 2)^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 1 2)^2) * (M.ginv_symm hg 2 1)
  · change ric4 (M.conformal u v huv) 2 2 = ric4 M 2 2 - v * hess2 M u 2 2 +
      3 * (v * v) * (M.d 2 u * M.d 2 u) - (v * lap2 M u - v * v * gradSq M u) * M.g 2 2
    simp only [ric4, chr2_conformal, Metric3.conformal_d, tconf, hess2, lap2, gradSq, cov2,
      Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination (exp := 1) (- 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 1 0)
      - 2 * v * (M.d 2 (M.ginv 1 0)) * (M.d 2 u) - 2 * (M.ginv 1 0) * (M.d 2 v) * (M.d 2 u)
      + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 2 2)
      + v * (M.ginv 1 0) * (chr2 M 2 2 2) * (M.d 2 u)
      - v * (M.ginv 2 0) * (chr2 M 1 2 2) * (M.d 2 u)
      - v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 0 2 2)
      - v * (M.ginv 1 2) * (chr2 M 0 2 2) * (M.d 2 u)
      - (M.g 1 0) * v^2 * (M.ginv 1 0)^2 * (M.d 2 u)^2
      - (M.g 0 1) * v^2 * (M.ginv 1 0)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 0) * (chr2 M 1 2 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 0) * (chr2 M 1 2 1) * (M.d 2 u)
      + 2 * v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 1 2 2)
      + (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 1) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 0) * (M.ginv 1 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 2 0) * (M.g 2 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 0)^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 0)^2
      + 2 * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2 * (M.ginv 1 0)^2
      + (M.ginv 0 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 2 0) * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.ginv 2 1) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 0) * (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 4 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- 2 * v * (M.d 2 (M.d 1 u)) * (M.ginv 1 0) - 2 * v * (M.d 2 (M.ginv 1 0)) * (M.d 1 u)
      - 2 * (M.ginv 1 0) * (M.d 1 u) * (M.d 2 v) + 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 0 2)
      + 2 * v * (M.d 2 (M.d 1 u)) * (M.ginv 0 1) + 2 * v * (M.d 1 u) * (M.d 2 (M.ginv 0 1))
      + 2 * v * (M.d 2 (M.ginv 0 2)) * (M.d 2 u) + 2 * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 v)
      + 2 * (M.ginv 0 2) * (M.d 2 v) * (M.d 2 u) + 4 * v * (M.ginv 0 0) * (M.d 0 (M.d 2 u))
      + 4 * v * (M.d 0 (M.ginv 0 0)) * (M.d 2 u) + 4 * v * (M.ginv 1 0) * (M.d 1 (M.d 2 u))
      + 4 * v * (M.d 2 u) * (M.d 1 (M.ginv 1 0)) + 4 * (M.ginv 0 0) * (M.d 0 v) * (M.d 2 u)
      + 4 * (M.ginv 1 0) * (M.d 1 v) * (M.d 2 u) + v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 2 2 2)
      + v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 2 2 2)
      + v * (M.ginv 2 1) * (M.d 1 u) * (chr2 M 0 2 2)
      + v * (M.ginv 2 2) * (chr2 M 0 2 2) * (M.d 2 u)
      + (M.g 0 2) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - v * (M.ginv 2 0) * (M.d 1 u) * (chr2 M 1 2 2)
      - (M.g 0 2) * v^2 * (M.ginv 1 0)^2 * (M.d 1 u)^2
      - (M.g 0 2) * v^2 * (M.ginv 0 1)^2 * (M.d 1 u)^2
      - (M.g 2 0) * v^2 * (M.ginv 1 0)^2 * (M.d 1 u)^2
      - (M.g 2 0) * v^2 * (M.ginv 0 1)^2 * (M.d 1 u)^2
      - (M.g 2 0) * v^2 * (M.ginv 0 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 0) * (M.d 1 u) * (chr2 M 1 2 0)
      - 2 * v * (M.ginv 0 0) * (chr2 M 2 2 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 0) * (M.d 1 u) * (chr2 M 1 2 1)
      - 2 * v * (M.ginv 1 0) * (chr2 M 2 2 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 0) * (chr2 M 0 0 0) * (M.d 2 u)
      + 2 * v * (M.ginv 0 0) * (chr2 M 1 1 0) * (M.d 2 u)
      + 2 * v * (chr2 M 0 0 1) * (M.ginv 1 0) * (M.d 2 u)
      + 2 * v * (M.ginv 1 0) * (chr2 M 1 1 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 0 2 0)
      + 2 * v * (chr2 M 0 0 2) * (M.ginv 2 0) * (M.d 2 u)
      + 2 * v * (M.ginv 2 0) * (chr2 M 1 1 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 2) * (chr2 M 0 2 0) * (M.d 2 u)
      + 2 * v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 0 2 1)
      + 2 * v * (M.ginv 1 2) * (chr2 M 0 2 1) * (M.d 2 u)
      + (M.ginv 2 0) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.ginv 2 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 1 0)^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 2 0) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 2) * (M.g 2 0) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 2 0) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 0)^2
      + 2 * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 1 0)^2
      + 2 * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + 2 * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.ginv 0 2)^2
      + 2 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 1 0)^2
      + 2 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 0 1)^2
      + (M.ginv 2 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 1 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 0) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      - 2 * (M.ginv 2 0) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 0) * (M.d 0 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * (M.g 2 0) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 0) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 0) * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (hg 2 0)
      + (- 2 * v * (M.g 0 2) * (M.d 2 (M.d 1 u)) - 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 1)
      - 2 * v * (M.d 2 (M.g 1 0)) * (M.d 2 u) - 2 * v * (M.d 2 (M.g 2 0)) * (M.d 1 u)
      - 2 * v * (M.d 0 u) * (M.d 1 (M.g 2 2)) - 2 * (M.g 0 2) * (M.d 1 u) * (M.d 2 v)
      - 2 * (M.g 2 2) * (M.d 0 u) * (M.d 1 v) - 2 * (M.g 0 1) * (M.d 2 v) * (M.d 2 u)
      + 2 * v * (M.d 2 (M.d 0 u)) * (M.g 2 1) + 2 * v * (M.d 2 (M.g 2 1)) * (M.d 0 u)
      + 2 * (M.g 2 1) * (M.d 0 u) * (M.d 2 v) + 4 * v * (M.g 0 2) * (M.d 1 (M.d 2 u))
      + 4 * v * (M.d 1 (M.g 2 0)) * (M.d 2 u) + 4 * (M.g 0 2) * (M.d 1 v) * (M.d 2 u)
      + v * (M.g 0 2) * (M.d 1 u) * (chr2 M 2 2 2) + v * (M.g 0 0) * (M.d 1 u) * (chr2 M 0 2 2)
      + v * (M.g 2 2) * (M.d 0 u) * (chr2 M 2 2 1) + v * (M.g 0 1) * (chr2 M 2 2 2) * (M.d 2 u)
      - v * (chr2 M 0 0 1) * (M.g 2 2) * (M.d 0 u) - v * (M.g 1 1) * (M.d 0 u) * (chr2 M 1 2 2)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 2 2 2) - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 0 1 0)
      - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 1 1 1) - v * (M.g 2 2) * (chr2 M 1 1 0) * (M.d 1 u)
      - v * (M.g 2 2) * (chr2 M 2 1 0) * (M.d 2 u) - (M.ginv 1 0) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.ginv 1 0) * v^2 * (M.g 2 1)^2 * (M.d 0 u)^2
      - (M.ginv 1 0) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      - (M.ginv 0 1) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * v^2 * (M.g 2 1)^2 * (M.d 0 u)^2
      - (M.ginv 0 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2 - (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * v * (M.g 0 2) * (M.d 1 u) * (chr2 M 1 2 1)
      - 2 * v * (M.g 0 2) * (chr2 M 2 2 1) * (M.d 2 u)
      - 2 * v * (M.g 0 0) * (chr2 M 0 2 1) * (M.d 2 u)
      - 2 * v * (M.g 0 1) * (chr2 M 1 2 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (chr2 M 1 1 1) * (M.d 2 u)
      + 2 * v * (M.g 2 1) * (M.d 0 u) * (chr2 M 1 2 1)
      + 2 * v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 2)
      + (M.ginv 1 0) * (M.g 1 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 2 0) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 2 2)^2
      - (M.g 0 2) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 2 0) * (M.g 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 2 1)^2
      + 2 * (M.g 0 2) * (M.g 2 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 2)^2
      + 2 * (M.g 2 1) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 2 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.g 1 1) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 2 1) * (M.g 1 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.g 2 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.ginv 2 1) * (M.g 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 0) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2
      - 2 * (M.g 2 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 1 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 1 0) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 2 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 2 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 2 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 2 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 0) * (M.g 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 1) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 2 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 2 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.g 2 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (2 * v * (M.d 2 (M.d 0 u)) * (M.g 2 2) + v * (M.g 2 1) * (M.d 0 u) * (chr2 M 1 2 2)
      - v * (M.g 0 2) * (M.d 1 u) * (chr2 M 1 2 2) - v * (chr2 M 0 0 2) * (M.g 2 2) * (M.d 0 u)
      - v * (M.g 0 0) * (chr2 M 0 2 2) * (M.d 2 u) - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 1 1 2)
      - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 0 2 0) - v * (M.g 2 2) * (M.d 1 u) * (chr2 M 1 2 0)
      - v * (M.g 2 2) * (chr2 M 2 2 0) * (M.d 2 u) - v * (M.g 0 1) * (chr2 M 1 2 2) * (M.d 2 u)
      - (M.ginv 0 2) * v^2 * (M.g 2 2)^2 * (M.d 0 u)^2 - (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (chr2 M 1 1 2) * (M.d 2 u)
      + (M.g 0 2) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 2 u)^2
      - (M.g 2 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 2 2)^2
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 2 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 2)^2
      - 2 * (M.g 2 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 2 1)^2
      + (M.g 0 2) * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.g 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.g 2 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 1 1) * (M.g 1 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - (M.g 1 1) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 1) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.g 2 1) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (- 2 * v * (M.d 0 u) * (M.d 2 (M.ginv 0 1)) + 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 1 2)
      + 2 * v * (M.d 2 (M.ginv 1 0)) * (M.d 0 u) + 2 * v * (M.d 2 (M.ginv 1 2)) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * (M.d 2 v) * (M.d 2 u) + 4 * v * (M.ginv 0 1) * (M.d 0 (M.d 2 u))
      + 4 * v * (M.d 0 (M.ginv 0 1)) * (M.d 2 u) + 4 * v * (M.ginv 1 1) * (M.d 1 (M.d 2 u))
      + 4 * v * (M.d 1 (M.ginv 1 1)) * (M.d 2 u) + 4 * (M.ginv 0 1) * (M.d 0 v) * (M.d 2 u)
      + 4 * (M.ginv 1 1) * (M.d 1 v) * (M.d 2 u) + v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 2 2 2)
      + v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 1 2 2)
      + v * (M.ginv 1 1) * (M.d 1 u) * (chr2 M 2 2 2)
      + v * (M.ginv 2 2) * (chr2 M 1 2 2) * (M.d 2 u)
      + (M.g 1 2) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      - v * (M.ginv 2 1) * (M.d 0 u) * (chr2 M 0 2 2)
      - (M.g 2 1) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      - 2 * v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 2 0)
      - 2 * v * (M.ginv 0 1) * (chr2 M 2 2 0) * (M.d 2 u)
      - 2 * v * (M.ginv 1 1) * (M.d 0 u) * (chr2 M 0 2 1)
      - 2 * v * (M.ginv 1 1) * (chr2 M 2 2 1) * (M.d 2 u)
      - 2 * (M.g 2 1) * v^2 * (M.ginv 0 1)^2 * (M.d 0 u)^2
      - 2 * (M.g 1 2) * v^2 * (M.ginv 0 1)^2 * (M.d 0 u)^2
      + 2 * v * (M.ginv 0 0) * (M.d 0 u) * (chr2 M 1 2 0)
      + 2 * v * (chr2 M 0 0 1) * (M.ginv 1 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (chr2 M 0 0 0) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 1 2 1)
      + 2 * v * (M.ginv 0 1) * (chr2 M 1 1 0) * (M.d 2 u)
      + 2 * v * (chr2 M 0 0 2) * (M.ginv 2 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 2) * (chr2 M 1 2 0) * (M.d 2 u)
      + 2 * v * (M.ginv 1 1) * (chr2 M 1 1 1) * (M.d 2 u)
      + 2 * v * (M.ginv 2 1) * (chr2 M 1 1 2) * (M.d 2 u)
      + 2 * v * (M.ginv 1 2) * (chr2 M 1 2 1) * (M.d 2 u)
      + (M.ginv 0 0) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 1) * (M.ginv 1 1) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 1)^2
      + 2 * (M.g 2 1) * (M.ginv 1 1) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      + 4 * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.ginv 0 1)^2
      + 4 * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2 * (M.ginv 0 1)^2
      + (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 2 1) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 1) * (M.ginv 1 1) * (M.ginv 2 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 3 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.g 2 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 8 * (M.g 0 2) * (M.ginv 0 1) * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (2 * v * (M.d 2 (M.d 1 u)) * (M.g 2 2) + v * (M.g 0 2) * (M.d 1 u) * (chr2 M 0 2 2)
      - v * (chr2 M 0 0 2) * (M.g 2 2) * (M.d 1 u) - v * (M.g 1 1) * (chr2 M 1 2 2) * (M.d 2 u)
      - v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 2 2) - v * (M.g 2 2) * (M.d 0 u) * (chr2 M 0 2 1)
      - v * (M.g 2 2) * (chr2 M 1 1 2) * (M.d 1 u) - v * (M.g 2 2) * (M.d 1 u) * (chr2 M 1 2 1)
      - v * (M.g 2 2) * (chr2 M 2 2 1) * (M.d 2 u) - v * (M.g 0 1) * (chr2 M 0 2 2) * (M.d 2 u)
      - (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 - (M.ginv 1 2) * v^2 * (M.g 2 2)^2 * (M.d 1 u)^2
      + 2 * v * (chr2 M 0 0 2) * (M.g 1 2) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (chr2 M 1 1 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 0 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 2) * (M.d 0 u) * (M.d 1 u) * v^2 * (M.g 2 2)^2
      - (M.g 1 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 2)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.g 0 2)^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.g 0 2) * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + (M.ginv 0 1) * (M.g 1 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + (M.ginv 0 2) * (M.g 1 2) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- v * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) - v * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u) + 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.g 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- 3 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u) - 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u)) * (chr2_symm M hg 0 2 0)
      + (- 3 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 1 u) - 2 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)
      - 2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) + v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u) - 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)
      - 2 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- 3 * v * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u) - 2 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u)
      - 2 * v * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 0 2) * (M.ginv 1 1) * (M.d 1 u)) * (chr2_symm M hg 0 2 1)
      + (- 3 * v * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) - 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)
      - 2 * v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) + v * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u) - 2 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 2 u)
      - 2 * v * (M.g 2 2) * (M.ginv 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * v * (M.g 2 2) * (M.d 0 u)
      + 4 * v * (M.g 0 2) * (M.d 2 u)) * (congrArg (M.d 1) (M.ginv_symm hg 1 0))
      + (4 * v * (M.ginv 0 1) * (M.d 2 u)) * (congrArg (M.d 0) (hg 2 1))
      + (4 * v * (M.ginv 0 0) * (M.d 2 u)) * (congrArg (M.d 0) (hg 2 0))
      + (- 2 * v * (M.ginv 0 1) * (M.d 2 u)) * (congrArg (M.d 2) (hg 1 0))
      + (4 * v * (M.ginv 1 1) * (M.d 2 u)) * (congrArg (M.d 1) (hg 2 1))
      + (4 * v * (M.ginv 0 1) * (M.d 2 u)) * (congrArg (M.d 1) (hg 2 0))
      + (- 2 * v * (M.g 0 2) * (M.d 1 u) - 2 * v * (M.g 0 1) * (M.d 2 u)
      + 2 * v * (M.g 1 2) * (M.d 0 u)) * (congrArg (M.d 2) (M.ginv_symm hg 1 0))
      + (2 * v * (M.ginv 1 2) * (M.d 2 u)) * (congrArg (M.d 2) (hg 2 1))
      + (2 * v * (M.ginv 0 2) * (M.d 2 u)) * (congrArg (M.d 2) (hg 2 0))
      + (- v * (M.g 2 2) * (M.d 0 u)
      + 2 * v * (M.g 0 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 0)
      + (v * (chr2 M 0 0 1) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (chr2 M 0 0 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (chr2 M 0 0 2) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (chr2 M 0 0 2) * (M.d 2 u)) * (M.ginv_symm hg 2 0)
      + (- v * (M.g 2 2) * (M.d 1 u)
      + 2 * v * (M.g 1 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 1)
      + (v * (chr2 M 0 0 2) * (M.g 2 2) * (M.d 1 u)
      - 2 * v * (chr2 M 0 0 2) * (M.g 1 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 0) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 0 2)
      + (v * (M.g 2 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 0 0 2)
      + (2 * v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 0 1 2)
      + (2 * v * (M.ginv 0 1) * (chr2 M 0 0 2) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.ginv 0 2) * (M.d 2 u) - v * (M.ginv 0 0) * (M.d 0 u)
      - v * (M.ginv 0 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 0 2 2)
      + (v * (chr2 M 0 0 2) * (M.ginv 0 2) * (M.d 2 u)
      - v * (M.ginv 0 0) * (chr2 M 0 0 2) * (M.d 0 u)
      - v * (M.ginv 0 1) * (chr2 M 0 0 2) * (M.d 1 u)) * (hg 2 0)
      + (v * (M.ginv 0 2) * (chr2 M 1 0 2) * (M.d 2 u)
      - v * (M.ginv 0 0) * (chr2 M 1 0 2) * (M.d 0 u)
      - v * (M.ginv 0 1) * (chr2 M 1 0 2) * (M.d 1 u)) * (hg 2 1)
      + (- 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) + 4 * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u)
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)) * (d_inv (M.d 0) u v huv)
      + (- v * (M.g 2 2) * (M.d 0 u)
      + 2 * v * (M.g 0 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 0 1)
      + (v * (M.g 2 2) * (M.d 0 u) * (chr2 M 0 1 2)
      - 2 * v * (M.g 0 2) * (chr2 M 0 1 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (v * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (v * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u)
      - 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 0 2)
      + (2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 1 0)
      + (2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.ginv 0 1) * (M.g 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (- v * (M.g 2 2) * (M.d 1 u)
      + 2 * v * (M.g 1 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 1 1)
      + (v * (M.g 2 2) * (chr2 M 1 1 0) * (M.d 1 u)
      - 2 * v * (M.g 1 2) * (chr2 M 1 1 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 2 2) * (chr2 M 1 1 2) * (M.d 1 u)
      - 2 * v * (M.g 1 2) * (chr2 M 1 1 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (- 4 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)
      + 2 * v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 1 1 0)
      + (2 * v * (M.ginv 1 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 1 1 2)
      + (2 * v * (M.ginv 1 1) * (chr2 M 0 1 2) * (M.d 2 u)) * (hg 1 0)
      + (v * (M.g 2 2) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 1 1 2)
      + (- v * (M.g 2 2) * (chr2 M 2 1 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (- v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u)) * (chr2_symm M hg 1 1 0)
      + (- v * (M.ginv 0 1) * (M.g 2 2) * (M.d 2 u)) * (chr2_symm M hg 2 1 0)
      + (v * (M.ginv 1 2) * (M.d 2 u) - v * (M.ginv 0 1) * (M.d 0 u)
      - v * (M.ginv 1 1) * (M.d 1 u)) * (two_mul_d_g_x M hg 1 2 2)
      + (v * (M.ginv 1 2) * (chr2 M 0 1 2) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 1 2)
      - v * (M.ginv 1 1) * (chr2 M 0 1 2) * (M.d 1 u)) * (hg 2 0)
      + (v * (M.ginv 1 2) * (chr2 M 1 1 2) * (M.d 2 u)
      - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 1 1 2)
      - v * (M.ginv 1 1) * (chr2 M 1 1 2) * (M.d 1 u)) * (hg 2 1)
      + (- 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) - 2 * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u)
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 2 u) + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u)
      + 4 * (M.ginv 1 1) * (M.g 1 2) * (M.d 2 u)) * (d_inv (M.d 1) u v huv)
      + (- v * (M.ginv 0 0) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 0 0)
      + (- v * (M.ginv 0 0) * (chr2 M 1 2 0) * (M.d 2 u)) * (hg 1 0)
      + (- v * (M.ginv 0 0) * (chr2 M 2 2 0) * (M.d 2 u)) * (hg 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (- 2 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 0) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- v * (M.g 0 0) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 2 0 0)
      + (v * (M.g 0 0) * (chr2 M 0 2 1) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 0 0) * (chr2 M 0 2 2) * (M.d 2 u)) * (M.ginv_symm hg 2 0)
      + (2 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (- 2 * v * (M.ginv 0 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 0 1)
      + (- 2 * v * (M.ginv 0 1) * (chr2 M 2 2 0) * (M.d 2 u)) * (hg 2 1)
      + (- 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (- 2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (- 2 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 0)
      + (- 2 * v * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (- 2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (- 2 * v * (M.g 0 2) * (M.ginv 0 1) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- 2 * v * (M.g 0 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 2 0 1)
      + (2 * v * (M.g 0 1) * (chr2 M 0 2 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 0)
      + (2 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (2 * v * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 2 2) * (M.d 0 u)) * (two_mul_d_ginv_x M hg 2 0 2)
      + (v * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 0)
      + (v * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u)) * (chr2_symm M hg 0 2 1)
      + (v * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.ginv 1 1) * (M.d 2 u)) * (two_mul_d_g_x M hg 2 1 1)
      + (- v * (M.ginv 1 1) * (chr2 M 0 2 1) * (M.d 2 u)) * (hg 1 0)
      + (- v * (M.ginv 1 1) * (chr2 M 2 2 1) * (M.d 2 u)) * (hg 2 1)
      + (- 2 * v * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u)) * (chr2_symm M hg 0 2 1)
      + (- 2 * v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (- 2 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 2 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.g 1 1) * (M.d 2 u)) * (two_mul_d_ginv_x M hg 2 1 1)
      + (v * (M.g 1 1) * (chr2 M 1 2 0) * (M.d 2 u)) * (M.ginv_symm hg 1 0)
      + (v * (M.g 1 1) * (chr2 M 1 2 2) * (M.d 2 u)) * (M.ginv_symm hg 2 1)
      + (2 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 0)
      + (2 * v * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)) * (chr2_symm M hg 1 2 1)
      + (- v * (M.g 2 2) * (M.d 1 u)) * (two_mul_d_ginv_x M hg 2 1 2)
      + (v * (M.g 2 2) * (M.d 1 u) * (chr2 M 2 2 0)) * (M.ginv_symm hg 1 0)
      + (v * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 0)
      + (v * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 0)
      + (v * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)) * (chr2_symm M hg 1 2 1)
      + (v * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u)) * (chr2_symm M hg 2 2 1)
      + (- v * (M.ginv 0 2) * (M.d 0 u)
      - v * (M.ginv 1 2) * (M.d 1 u)) * (two_mul_d_g_x M hg 2 2 2)
      + (- v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.ginv 1 2) * (M.d 1 u) * (chr2 M 0 2 2)) * (hg 2 0)
      + (- v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 1 2 2)
      - v * (M.ginv 1 2) * (M.d 1 u) * (chr2 M 1 2 2)) * (hg 2 1)
      + (- 4 * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u)
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 2 u)
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u)) * (d_inv (M.d 2) u v huv) + (v^2 * (M.d 2 u)^2
      - 2 * v * (M.d 2 (M.d 2 u)) + v * (M.d 0 u) * (chr2 M 0 2 2) + v * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (chr2 M 2 2 2) * (M.d 2 u) + (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2 - (M.ginv 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_diag M 0)
      + (- (M.ginv 0 1) * v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 0 1)
      - v * (M.ginv 0 1) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.ginv 0 1) * (M.d 1 u) * (chr2 M 1 2 2)
      - v * (M.ginv 0 1) * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.ginv 0 1) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 1) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + (- (M.ginv 0 2) * v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 0 2)
      - v * (M.ginv 0 2) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.ginv 0 2) * (M.d 1 u) * (chr2 M 1 2 2)
      - v * (M.ginv 0 2) * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.ginv 0 2) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + (M.ginv 0 2) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + ((M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 0 1 (by decide))
      + (- (M.ginv 0 2) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 2) * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (4 * v * (M.d 0 (M.d 2 u)) - 4 * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * v * (chr2 M 0 0 2) * (M.d 0 u) - 2 * v * (chr2 M 1 0 2) * (M.d 1 u)
      - 2 * v * (chr2 M 2 0 2) * (M.d 2 u) + (M.g 0 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 4 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_off M 0 2 (by decide))
      + (- 3 * (M.ginv 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (rhoT_off M 1 0 (by decide))
      + (2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      + 3 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 1 0)
      + (2 * (M.ginv 0 1) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 3 * (M.ginv 0 0) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 0)
      + (2 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 1) * v^2 * (M.d 2 u)^2
      + 3 * (M.ginv 0 0) * (M.g 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 2 * v * (M.d 2 (M.d 2 u)) + 3 * v^2 * (M.d 2 u)^2 + v * (M.d 0 u) * (chr2 M 0 2 2)
      + v * (M.d 1 u) * (chr2 M 1 2 2) + v * (chr2 M 2 2 2) * (M.d 2 u)
      - (M.ginv 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2 - (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      - (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2 - (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_diag M 1)
      + (- 3 * (M.g 0 1) * v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) * (M.g 0 1)
      - v * (M.d 0 u) * (M.g 0 1) * (chr2 M 0 2 2) - v * (M.d 1 u) * (M.g 0 1) * (chr2 M 1 2 2)
      - v * (M.g 0 1) * (chr2 M 2 2 2) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * v^2 * (M.g 0 1)^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 1) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 1 u)^2
      + (M.g 2 2) * (M.ginv 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^2) * (M.ginv_symm hg
      1 0)
      + (- 3 * (M.ginv 1 2) * v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) * (M.ginv 1 2)
      - v * (M.ginv 1 2) * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.ginv 1 2) * (M.d 1 u) * (chr2 M 1 2 2)
      - v * (M.ginv 1 2) * (chr2 M 2 2 2) * (M.d 2 u)
      - 2 * (M.g 1 2) * v^2 * (M.ginv 1 2)^2 * (M.d 2 u)^2
      + (M.ginv 0 0) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 0 u)^2
      + (M.g 1 1) * (M.ginv 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + (M.ginv 1 1) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + (M.g 2 2) * (M.ginv 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.ginv 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^2 * (M.ginv 1 2)^2
      - 4 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * (hg 2 1)
      + (4 * v * (M.d 1 (M.d 2 u)) - 4 * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * v * (M.d 0 u) * (chr2 M 0 1 2) - 2 * v * (chr2 M 1 1 2) * (M.d 1 u)
      - 2 * v * (chr2 M 2 1 2) * (M.d 2 u) - 2 * (M.g 0 2) * (M.ginv 0 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 3 * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      + 4 * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 8 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 1 2 (by decide))
      + (- 4 * v * (M.g 0 2) * (M.d 1 (M.d 2 u)) + 2 * v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 1 2)
      + 2 * v * (M.g 0 2) * (chr2 M 1 1 2) * (M.d 1 u)
      + 2 * v * (M.g 0 2) * (chr2 M 2 1 2) * (M.d 2 u)
      + 2 * (M.ginv 0 1) * v^2 * (M.g 0 2)^2 * (M.d 1 u)^2
      + 4 * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 3 * (M.g 0 2) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 1 2) * v^2 * (M.d 0 u)^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 1 2) * v^2 * (M.d 1 u)^2
      - 8 * (M.g 0 2) * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.g 0 2) * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2
      - 4 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * (M.d 2 u) * v^2
      + 2 * (M.g 0 2) * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 2 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      1 0)
      + (- (M.g 0 2) * (M.ginv 0 0) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 0 (by decide))
      + ((M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.ginv 2 1) * (M.g 2 2) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.ginv 2 1) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.ginv 2 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 1 0)
      + ((M.g 0 2) * (M.ginv 0 0) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 0)
      + ((M.g 0 2) * (M.ginv 0 0) * (M.g 0 0) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.g 2 2) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 0 0) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + ((M.g 0 2) * (M.ginv 0 0) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- 3 * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (rhoT_off M 2 1 (by decide))
      + (3 * (M.ginv 1 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + (3 * (M.ginv 1 1) * (M.g 1 2) * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 2 2) * (M.ginv 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (hg 2 1)
      + (3 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)
      + (- v^2 * (M.d 2 u)^2 + 2 * v * (M.d 2 (M.d 2 u)) - v * (M.d 0 u) * (chr2 M 0 2 2)
      - v * (M.d 1 u) * (chr2 M 1 2 2) - v * (chr2 M 2 2 2) * (M.d 2 u)
      + (M.ginv 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2 + (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (rhoT_diag M 2)
      + ((M.g 0 2) * v^2 * (M.d 2 u)^2 - 2 * v * (M.g 0 2) * (M.d 2 (M.d 2 u))
      + v * (M.g 0 2) * (M.d 0 u) * (chr2 M 0 2 2) + v * (M.g 0 2) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.g 0 2) * (chr2 M 2 2 2) * (M.d 2 u)
      - (M.g 0 2) * (M.ginv 0 0) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.g 0 2) * (M.ginv 1 1) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.g 1 1) * (M.ginv 1 1) * v^2 * (M.d 2 u)^2
      + 2 * (M.g 0 2) * (M.g 1 2) * (M.ginv 1 2) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 0 2) * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 0 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      + 4 * (M.g 0 2) * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 0)
      + ((M.g 1 2) * v^2 * (M.d 2 u)^2 - 2 * v * (M.d 2 (M.d 2 u)) * (M.g 1 2)
      + v * (M.g 1 2) * (M.d 0 u) * (chr2 M 0 2 2) + v * (M.g 1 2) * (M.d 1 u) * (chr2 M 1 2 2)
      + v * (M.g 1 2) * (chr2 M 2 2 2) * (M.d 2 u)
      + 2 * (M.ginv 1 2) * v^2 * (M.g 1 2)^2 * (M.d 2 u)^2
      - (M.ginv 0 0) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 0 u)^2
      - (M.ginv 1 1) * (M.g 1 2) * (M.g 2 2) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.g 0 1) * v^2 * (M.d 2 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.g 1 2) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 2 u) * v^2 * (M.g 1 2)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.g 1 2) * (M.g 2 2) * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * (M.ginv_symm hg
      2 1)

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
