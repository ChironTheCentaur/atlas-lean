/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CottonConformalRicci3D
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The 3D curvature decomposition (Weyl tensor vanishes in dimension 3), AH83 rung N4

For the Levi-Civita connection of a symmetric `Metric3` over commuting derivations,
`4 R^l_{kij} ω_l = ω_i S_jk - ω_j S_ik - g_ik S_jp Ω^p + g_jk S_ip Ω^p` with `S = sch16`
(16× Schouten) and `Ω = g⁻¹ ω`: the Riemann tensor is the Kulkarni–Nomizu product of the
Schouten tensor with `g`. Route: lowered Riemann `rlow` has the algebraic curvature symmetries
(antisymmetry from the Ricci identity on `g` and `∇g = 0`, first Bianchi from torsion-freeness),
which reduce it to 6 components; then `g⁻¹ = c · adj g` with `c · det g = 1` turns each
component of the identity into a polynomial identity modulo `c det g - 1` (generated certificates).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- `2∇_i C_jkl` for a 3-tensor `C`. -/
def covT3 (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (C : Fin 3 → Fin 3 → Fin 3 → R) (i j k l : Fin 3) : R :=
  2 * d i (C j k l) - ∑ p, (Γ p i j * C p k l + Γ p i k * C j p l + Γ p i l * C j k p)

/-- **Ricci identity for 2-tensors**: `4(∇_i∇_j - ∇_j∇_i) B_kl = -(4R^p_{kij} B_pl
  + 4R^p_{lij} B_kp)`. -/
theorem ricci_identity2 (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (hd : ∀ i j x, d i (d j x) = d j (d i x)) (hΓ : ∀ p i j, Γ p i j = Γ p j i)
    (B : Fin 3 → Fin 3 → R) (i j k l : Fin 3) :
    covT3 d Γ (covT2 d Γ B) i j k l - covT3 d Γ (covT2 d Γ B) j i k l =
      -∑ p, (riem4 d Γ p k i j * B p l + riem4 d Γ p l i j * B k p) := by
  simp only [covT3, covT2, riem4, map_sub, map_add, derivation_two, Derivation.leibniz,
    smul_eq_mul, Fin.sum_univ_three, hd j i, hΓ 0 j i, hΓ 1 j i, hΓ 2 j i]
  ring

/-- `∇g = 0`, as a 2-tensor identity. -/
theorem covT2_g_fun (M : Metric3 R) (hg : M.GSymm) :
    covT2 M.d (chr2 M) (fun j k => M.g j k) = fun _ _ _ => 0 := by
  funext i j k
  simp only [covT2]
  rw [two_mul_d_g M hg, sub_self]

/-- Antisymmetry of the lowered Riemann tensor in its first pair (metric connection). -/
theorem rlow_antisym12 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (m k i j : Fin 3) :
    rlow M m k i j = -rlow M k m i j := by
  have h := ricci_identity2 M.d (chr2 M) hd (chr2_symm M hg) (fun j k => M.g j k) i j k m
  rw [covT2_g_fun M hg] at h
  simp only [covT3, map_zero, mul_zero, add_zero, Finset.sum_const_zero, sub_self] at h
  have e1 : ∑ p, riem4 M.d (chr2 M) p k i j * M.g p m = rlow M m k i j :=
    Finset.sum_congr rfl fun p _ => by rw [hg p m]; ring
  have e2 : ∑ p, riem4 M.d (chr2 M) p m i j * M.g k p = rlow M k m i j :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [Finset.sum_add_distrib, e1, e2] at h
  linear_combination h

/-- Antisymmetry of the lowered Riemann tensor in its second pair. -/
theorem rlow_antisym34 (M : Metric3 R) (m k i j : Fin 3) : rlow M m k i j = -rlow M m k j i := by
  simp only [rlow, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [riem4, Finset.sum_sub_distrib]; ring

theorem rlow_diag12 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (m i j : Fin 3) :
    rlow M m m i j = 0 := by
  have h := rlow_antisym12 M hd hg m m i j
  exact cancel_nat 2 (by norm_num) (by push_cast; linear_combination h)

theorem rlow_diag34 (M : Metric3 R) (m k i : Fin 3) : rlow M m k i i = 0 := by
  have h := rlow_antisym34 M m k i i
  exact cancel_nat 2 (by norm_num) (by push_cast; linear_combination h)

/-- **First Bianchi identity** (torsion-free connection). -/
theorem riem4_bianchi (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (hΓ : ∀ p i j, Γ p i j = Γ p j i) (l k i j : Fin 3) :
    riem4 d Γ l k i j + riem4 d Γ l i j k + riem4 d Γ l j k i = 0 := by
  simp only [riem4, Fin.sum_univ_three, hΓ l k j, hΓ l k i, hΓ l j i, hΓ 0 k j, hΓ 0 k i,
    hΓ 0 j i, hΓ 1 k j, hΓ 1 k i, hΓ 1 j i, hΓ 2 k j, hΓ 2 k i, hΓ 2 j i]
  ring

/-- Raising back: `4 R^l_{kij} = g^{lm} (4 R_{mkij})`. -/
theorem riem4_eq_ginv_rlow (M : Metric3 R) (l k i j : Fin 3) :
    riem4 M.d (chr2 M) l k i j = ∑ m, M.ginv l m * rlow M m k i j := by
  have hρ : ∀ n, ∑ m, M.ginv l m * M.g m n = if l = n then 1 else 0 := fun n => by
    have := congrFun (congrFun M.ginv_mul l) n
    rw [Matrix.mul_apply] at this; rw [this, Matrix.one_apply]
  simp only [rlow, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hρ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Pair symmetry instance (from Bianchi and the antisymmetries). -/
theorem rlow_pair_02_01 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) :
    rlow M 0 2 0 1 = rlow M 0 1 0 2 := by
  apply cancel_nat 2 (by norm_num)
  push_cast
  linear_combination (exp := 1) (2) * (rlow_bianchi M hg 0 0 1 2)
    + (- 2) * (rlow_antisym34 M 0 1 0 2) + (- 1) * (rlow_antisym12 M hd hg 0 0 1 2)

/-- Pair symmetry instance (from Bianchi and the antisymmetries). -/
theorem rlow_pair_12_01 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) :
    rlow M 1 2 0 1 = rlow M 0 1 1 2 := by
  apply cancel_nat 2 (by norm_num)
  push_cast
  linear_combination (exp := 1) (2) * (rlow_bianchi M hg 1 0 1 2)
    + (- 2) * (rlow_antisym12 M hd hg 0 1 1 2) + (- 2) * (rlow_antisym34 M 1 1 0 2)
    + (1) * (rlow_antisym12 M hd hg 1 1 0 2)

/-- Pair symmetry instance (from Bianchi and the antisymmetries). -/
theorem rlow_pair_12_02 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) :
    rlow M 1 2 0 2 = rlow M 0 2 1 2 := by
  apply cancel_nat 2 (by norm_num)
  push_cast
  linear_combination (exp := 1) (2) * (rlow_bianchi M hg 2 0 1 2)
    + (- 2) * (rlow_antisym12 M hd hg 0 2 1 2) + (- 2) * (rlow_antisym12 M hd hg 1 2 2 0)
    + (2) * (rlow_antisym34 M 1 2 0 2) + (- 1) * (rlow_antisym12 M hd hg 2 2 0 1)

/-- `g⁻¹ = c · adj g` with `c · det g = 1`. -/
theorem ginv_adj (M : Metric3 R) :
    ∃ c : R, c * M.g.det = 1 ∧ ∀ a b, M.ginv a b = c * M.g.adjugate a b := by
  have h1 : M.g.adjugate = M.g.det • M.ginv := by
    have := congrArg (M.ginv * ·) (Matrix.mul_adjugate M.g)
    simp only [← Matrix.mul_assoc, M.ginv_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at this
    exact this
  have hdet : M.ginv.det * M.g.det = 1 := by rw [← Matrix.det_mul, M.ginv_mul, Matrix.det_one]
  refine ⟨M.ginv.det, hdet, fun a b => ?_⟩
  rw [h1, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hdet, one_mul]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
-- The generated `linear_combination` certificates are large.
/-- **3D curvature decomposition** (the Weyl tensor vanishes in dimension 3):
`4 R^l_{kij} ω_l = ω_i S_jk - ω_j S_ik - g_ik S_jp Ω^p
  + g_jk S_ip Ω^p`, `S = sch16`, `Ω = g⁻¹ω`. -/
theorem weyl3 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (ω : Fin 3 → R) (k i j : Fin 3) :
    4 * ∑ l, riem4 M.d (chr2 M) l k i j * ω l =
      ω i * sch16 M j k - ω j * sch16 M i k - M.g i k * ∑ p, sch16 M j p * ∑ b, M.ginv p b * ω b +
        M.g j k * ∑ p, sch16 M i p * ∑ b, M.ginv p b * ω b := by
  obtain ⟨c, hc, hA⟩ := ginv_adj M
  have h00 : M.ginv 0 0 = c * (M.g 1 1*M.g 2 2 - M.g 1 2*M.g 2 1) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  have h01 : M.ginv 0 1 = c * (-M.g 0 1*M.g 2 2 + M.g 0 2*M.g 2 1) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  have h02 : M.ginv 0 2 = c * (M.g 0 1*M.g 1 2 - M.g 0 2*M.g 1 1) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  have h10 : M.ginv 1 0 = c * (-M.g 1 0*M.g 2 2 + M.g 1 2*M.g 2 0) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  have h11 : M.ginv 1 1 = c * (M.g 0 0*M.g 2 2 - M.g 0 2*M.g 2 0) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  have h12 : M.ginv 1 2 = c * (-M.g 0 0*M.g 1 2 + M.g 0 2*M.g 1 0) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  have h20 : M.ginv 2 0 = c * (M.g 1 0*M.g 2 1 - M.g 1 1*M.g 2 0) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  have h21 : M.ginv 2 1 = c * (-M.g 0 0*M.g 2 1 + M.g 0 1*M.g 2 0) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  have h22 : M.ginv 2 2 = c * (M.g 0 0*M.g 1 1 - M.g 0 1*M.g 1 0) := by
    rw [hA, Matrix.adjugate_fin_three]; simp
  rw [Matrix.det_fin_three] at hc
  simp only [hg 1 0, hg 2 0, hg 2 1] at hc
  fin_cases k <;> fin_cases i <;> fin_cases j
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 0 0 * ω l =
      ω 0 * sch16 M 0 0 - ω 0 * sch16 M 0 0 - M.g 0 0 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 0 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 0 1 * ω l =
      ω 0 * sch16 M 1 0 - ω 1 * sch16 M 0 0 - M.g 0 0 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 0 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 0 1)^2
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1)^2
      + 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 0 1)^2
      - 4 * (ω 0) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 2)
      - 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1)
      - 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2)
      - 4 * (ω 1) * (rlow M 0 1 0 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      - 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 2)
      - 2 * (ω 0) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^3 * (M.g 1 2)^2
      + 4 * (ω 0) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1)
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2)
      + 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^4
      + 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2)
      + 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1)
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2)
      - 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (M.g 0 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 0)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^3
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 0 2)^2
      + 2 * (ω 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 1 2)^3
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 8 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 4 * (ω 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 8 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 8 * (ω 1) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 0 2 * ω l =
      ω 0 * sch16 M 2 0 - ω 2 * sch16 M 0 0 - M.g 0 0 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 0 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 2)^2
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 2)^2
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 2)^2
      - 4 * (ω 0) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 2 2)
      - 4 * (ω 0) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2)
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^4
      - 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2)
      - 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2)
      - 4 * (ω 2) * (rlow M 0 1 0 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      - 2 * (ω 0) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 2 * (ω 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^3 * (M.g 1 2)^2
      + 4 * (ω 0) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 2)
      + 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 2 2)
      + 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2)
      + 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2)
      - 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 0) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 0)^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^3
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 0 2)^2
      + 2 * (ω 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 8 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 4 * (ω 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 0 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 8 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 8 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 1 0 * ω l =
      ω 1 * sch16 M 0 0 - ω 0 * sch16 M 1 0 - M.g 1 0 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 0 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 0 1)^2
      + 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 0 1)^2
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1)^2
      - 4 * (ω 0) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1)
      - 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2)
      - 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^4
      - 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2)
      - 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1)
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2)
      - 2 * (ω 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^3 * (M.g 1 2)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 4 * (ω 0) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 2)
      + 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1)
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2)
      + 4 * (ω 1) * (rlow M 0 1 0 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 2)
      - 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 1 2)^3
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 0 2)^2
      - 2 * (ω 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 2 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (M.g 0 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 0)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^3
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^3
      - 8 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2
      + 8 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 1 1 * ω l =
      ω 1 * sch16 M 1 0 - ω 1 * sch16 M 1 0 - M.g 1 0 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 0 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 1 2 * ω l =
      ω 1 * sch16 M 2 0 - ω 2 * sch16 M 1 0 - M.g 1 0 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 0 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g
      2 2)
      - 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1)
      - 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 2)
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^4
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1)
      - 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^4
      - 2 * (ω 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 0) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 2)
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 2 2)
      + 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1)
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 2)
      - 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 1 2)^3
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 2 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 0 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 0 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 2 0 * ω l =
      ω 2 * sch16 M 0 0 - ω 0 * sch16 M 2 0 - M.g 2 0 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 0 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 2)^2
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 2)^2
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 2)^2
      - 4 * (ω 0) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 2)
      - 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 2 2)
      - 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2)
      - 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2)
      - 2 * (ω 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^3 * (M.g 1 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 4 * (ω 0) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 2 2)
      + 4 * (ω 0) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2)
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^4
      + 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2)
      + 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2)
      + 4 * (ω 2) * (rlow M 0 1 0 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      - 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^3
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      + 2 * (ω 0) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 0)^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^3
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 8 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 0 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2
      + 8 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 2 1 * ω l =
      ω 2 * sch16 M 1 0 - ω 1 * sch16 M 2 0 - M.g 2 0 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 0 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g
      1 2)
      - 4 * (ω 0) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 2)
      - 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 2 2)
      - 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1)
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 2)
      - 2 * (ω 2) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 2 2)
      + 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1)
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 2)
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^4
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1)
      + 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^4
      - 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 0 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 2 * (ω 1) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^3
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      + 2 * (ω 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 1 2)^3
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 0 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 0 2 2 * ω l =
      ω 2 * sch16 M 2 0 - ω 2 * sch16 M 2 0 - M.g 2 0 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 0 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 0 0 * ω l =
      ω 0 * sch16 M 0 1 - ω 0 * sch16 M 0 1 - M.g 0 1 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 1 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 0 1 * ω l =
      ω 0 * sch16 M 1 1 - ω 1 * sch16 M 0 1 - M.g 0 1 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 1 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 1 2 1 2) * (M.g 0 1)^2
      - 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1)^2
      + 4 * (ω 1) * c * (rlow M 0 2 1 2) * (M.g 0 1)^2
      - 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2)
      - 4 * (ω 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      - 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1)
      - 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1)
      - 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^4
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2)
      - 2 * (ω 0) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^3
      + 2 * (ω 1) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 4 * (ω 0) * c * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2)
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1)
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 2)
      + 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1)
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1)
      - 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 1 2)^3
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 1 1)^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 1 1)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^3
      + 2 * (ω 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 2 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 0 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^3
      - 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 1 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) *
      c^2
      + 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 0 2 * ω l =
      ω 0 * sch16 M 2 1 - ω 2 * sch16 M 0 1 - M.g 0 1 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 1 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g
      2 2)
      - 4 * (ω 0) * c * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2)
      - 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 2)
      - 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2)
      - 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2)
      - 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^4
      - 2 * (ω 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 2 * (ω 2) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 4 * (ω 0) * c * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2)
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * c^2 * (M.g 1 2)^4
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 2 2)
      + 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2)
      + 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2)
      - 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 1 2)^3
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 2 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 0 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 1 0 * ω l =
      ω 1 * sch16 M 0 1 - ω 0 * sch16 M 1 1 - M.g 1 1 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 1 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 1) * c * (rlow M 0 2 1 2) * (M.g 0 1)^2
      + 4 * (ω 0) * c * (rlow M 1 2 1 2) * (M.g 0 1)^2
      + 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1)^2
      - 4 * (ω 0) * c * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2)
      - 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1)
      - 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 2)
      - 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1)
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1)
      - 2 * (ω 1) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^3
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2)
      + 4 * (ω 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1)
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1)
      + 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^4
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2)
      - 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 1 1)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^3
      - 2 * (ω 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (M.g 0 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 1 1)^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 1 2)^3
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 1 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      + 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) *
      c^2
      - 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 1 1 * ω l =
      ω 1 * sch16 M 1 1 - ω 1 * sch16 M 1 1 - M.g 1 1 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 1 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 1 2 * ω l =
      ω 1 * sch16 M 2 1 - ω 2 * sch16 M 1 1 - M.g 1 1 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 1 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 1 2)^2
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 1 2)^2
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 1 2)^2
      - 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2)
      - 4 * (ω 0) * c * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2)
      - 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2)
      - 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1)
      - 2 * (ω 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 2 * (ω 2) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^3
      + 4 * (ω 0) * c * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2)
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2)
      + 4 * (ω 1) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1)
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * c^2 * (M.g 1 2)^4
      + 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2)
      + 4 * (ω 2) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      - 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 1 1)^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^3
      - 2 * (ω 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 1 1)^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) *
      c^2
      - 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 2 0 * ω l =
      ω 2 * sch16 M 0 1 - ω 0 * sch16 M 2 1 - M.g 2 1 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 1 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2
      1 2)
      - 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * c^2 * (M.g 1 2)^4
      - 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 2 2)
      - 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2)
      - 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2)
      - 2 * (ω 2) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 2 2)
      + 4 * (ω 0) * c * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2)
      + 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 2)
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2)
      + 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2)
      + 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^4
      - 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 0 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 1 2)^3
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 0 1) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 2 1 * ω l =
      ω 2 * sch16 M 1 1 - ω 1 * sch16 M 2 1 - M.g 2 1 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 1 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 1 2)^2
      - 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 1 2)^2
      + 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 1 2)^2
      - 4 * (ω 0) * c * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2)
      - 4 * (ω 1) * c * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2)
      - 4 * (ω 1) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1)
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * c^2 * (M.g 1 2)^4
      - 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2)
      - 4 * (ω 2) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^3
      + 2 * (ω 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 4 * (ω 0) * c * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2)
      + 4 * (ω 0) * c * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2)
      + 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2)
      + 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1)
      - 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 1 1)^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 1 1)^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^3
      + 2 * (ω 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 1 1)^2
      + 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) *
      c^2
      + 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 1 2 2 * ω l =
      ω 2 * sch16 M 2 1 - ω 2 * sch16 M 2 1 - M.g 2 1 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 1 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 0 0 * ω l =
      ω 0 * sch16 M 0 2 - ω 0 * sch16 M 0 2 - M.g 0 2 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 2 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 0 1 * ω l =
      ω 0 * sch16 M 1 2 - ω 1 * sch16 M 0 2 - M.g 0 2 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 2 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g
      1 2)
      - 4 * (ω 0) * c * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2)
      - 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 2)
      - 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1)
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 2)
      - 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2)
      - 2 * (ω 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 2 * (ω 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 4 * (ω 0) * c * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2)
      + 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1)
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * c^2 * (M.g 1 2)^4
      + 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 2)
      + 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2)
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^4
      + 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1)
      - 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^3
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      + 2 * (ω 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 0 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 0 2 * ω l =
      ω 0 * sch16 M 2 2 - ω 2 * sch16 M 0 2 - M.g 0 2 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 2 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 1 2 1 2) * (M.g 0 2)^2
      - 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 2)^2
      + 4 * (ω 1) * c * (rlow M 0 2 1 2) * (M.g 0 2)^2
      - 4 * (ω 0) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2)
      - 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 2 2)
      - 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 2 2)
      - 2 * (ω 0) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^3
      + 2 * (ω 2) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 4 * (ω 0) * c * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2)
      + 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2)
      + 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 2 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^4
      - 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 1 2)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^3
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 1 1)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^3
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      + 2 * (ω 2) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      + 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 0 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      + 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 1 0 * ω l =
      ω 1 * sch16 M 0 2 - ω 0 * sch16 M 1 2 - M.g 1 2 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 2 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2
      1 2)
      - 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1)
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * c^2 * (M.g 1 2)^4
      - 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 2)
      - 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2)
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^4
      - 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1)
      - 2 * (ω 1) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 2 * (ω 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 4 * (ω 0) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 2)
      + 4 * (ω 0) * c * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2)
      + 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 1 2)
      + 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1)
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 1 2)
      + 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 0 2)
      - 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 2 1 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 0 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 1 1 * ω l =
      ω 1 * sch16 M 1 2 - ω 1 * sch16 M 1 2 - M.g 1 2 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 2 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 1 2 * ω l =
      ω 1 * sch16 M 2 2 - ω 2 * sch16 M 1 2 - M.g 1 2 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 2 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 1 2)^2
      + 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 1 2)^2
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 1 2)^2
      - 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2)
      - 4 * (ω 0) * c * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2)
      - 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2)
      - 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * c^2 * (M.g 1 2)^4
      - 2 * (ω 1) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^3
      + 2 * (ω 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 4 * (ω 0) * c * (M.g 0 1) * (rlow M 1 2 1 2) * (M.g 2 2)
      + 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2)
      + 4 * (ω 1) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      + 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 2 2)
      - 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 1 2)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      - 2 * (ω 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^3
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 1 1)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 1) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      - 2 * (ω 2) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      + 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 2 0 * ω l =
      ω 2 * sch16 M 0 2 - ω 0 * sch16 M 2 2 - M.g 2 2 * ∑ p, sch16 M 0 p * ∑ b, M.ginv p b * ω b +
        M.g 0 2 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 1) * c * (rlow M 0 2 1 2) * (M.g 0 2)^2
      + 4 * (ω 0) * c * (rlow M 1 2 1 2) * (M.g 0 2)^2
      + 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 2)^2
      - 4 * (ω 0) * c * (M.g 0 0) * (rlow M 1 2 1 2) * (M.g 2 2)
      - 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 0) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      - 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 2 2)
      - 4 * (ω 2) * c * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 2 2)
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^4
      - 2 * (ω 2) * (rlow M 0 2 0 2) * c^2 * (M.g 0 2)^3 * (M.g 1 1)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^3
      + 4 * (ω 0) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2)
      + 4 * (ω 1) * c * (M.g 0 0) * (rlow M 0 2 1 2) * (M.g 2 2)
      + 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 2 2)
      - 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 0 2)^2
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^3
      - 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 1 1)^2 * (M.g 2 2)^2
      - 2 * (ω 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 2) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 1 2)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 0) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 0) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 4 * (ω 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 8 * (ω 0) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      - 4 * (ω 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 0 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 0) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 0) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 0 2) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 8 * (ω 0) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 8 * (ω 0) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 0) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 0) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 2 1 * ω l =
      ω 2 * sch16 M 1 2 - ω 1 * sch16 M 2 2 - M.g 2 2 * ∑ p, sch16 M 1 p * ∑ b, M.ginv p b * ω b +
        M.g 1 2 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    linear_combination (exp := 1) (- 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 1 2)^2
      - 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 1 2)^2
      + 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 1 2)^2
      - 4 * (ω 0) * c * (M.g 0 1) * (rlow M 1 2 1 2) * (M.g 2 2)
      - 4 * (ω 1) * c * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2)
      - 4 * (ω 1) * c * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2)
      - 4 * (ω 1) * (rlow M 0 2 1 2) * c^2 * (M.g 0 1)^3 * (M.g 2 2)^2
      - 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 2 2)
      - 2 * (ω 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^3
      + 2 * (ω 1) * (rlow M 0 1 0 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^3
      + 4 * (ω 0) * c * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2)
      + 4 * (ω 0) * c * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2)
      + 4 * (ω 1) * c * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2)
      + 4 * (ω 2) * c * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2)
      + 4 * (ω 2) * c * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2)
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * c^2 * (M.g 1 2)^4
      - 8 * (ω 2) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 8 * (ω 2) * (rlow M 0 2 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 1 2)^3
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^3
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 2 2)^3
      - 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * c^2 * (M.g 1 1)^2 * (M.g 2 2)^2
      - 2 * (ω 1) * (M.g 1 1) * (rlow M 1 2 1 2) * c^2 * (M.g 0 0)^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 2 2) * c^2 * (M.g 1 2)^3
      - 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^3
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 1) * c^2 * (M.g 1 2)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 1 2 1 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 0 1 0 1) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 1 1) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 2 * (ω 1) * (rlow M 0 2 0 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2 * (M.g 1 1)^2
      + 2 * (ω 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 2) * c^2 * (M.g 0 1)^2 * (M.g 2 2)^2
      + 4 * (ω 1) * (rlow M 0 1 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^3
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * c^2 * (M.g 1 2)^3
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 1 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (rlow M 0 1 0 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (rlow M 0 2 1 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^3
      + 8 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 1) * c^2 * (M.g 0 2)^2 * (M.g 1 2)^2
      - 8 * (ω 1) * (rlow M 0 1 1 2) * (M.g 0 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      - 4 * (ω 1) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      - 4 * (ω 2) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (M.g 0 0) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 2 * (ω 2) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      - 2 * (ω 2) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      + 2 * (ω 1) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 1) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 2 * (ω 1) * (M.g 0 0) * (M.g 1 1) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 1 0 1) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      + 2 * (ω 2) * (M.g 0 0) * (rlow M 0 2 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 1 1)^2
      + 2 * (ω 2) * (M.g 1 1) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) * c^2 * (M.g 0 0)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 0 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 2 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * c^2 * (M.g 2 2)^2
      + 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (rlow M 1 2 1 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (rlow M 0 1 0 1) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * c^2 * (M.g 1 2)^2
      + 4 * (ω 2) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * c^2 * (M.g 0 2)^2
      + 8 * (ω 1) * (rlow M 0 1 0 2) * (M.g 0 1) * (M.g 0 2) * (M.g 2 2) * c^2 * (M.g 1 2)^2
      + 8 * (ω 1) * (rlow M 0 2 1 2) * (M.g 0 2) * (M.g 1 2) * (M.g 2 2) * c^2 * (M.g 0 1)^2
      - 4 * (ω 1) * (M.g 0 0) * (M.g 0 1) * (M.g 0 2) * (M.g 1 2) * (rlow M 1 2 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 1) * (M.g 0 1) * (rlow M 0 2 0 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      - 4 * (ω 2) * (M.g 0 0) * (M.g 0 1) * (rlow M 0 2 1 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2
      + 4 * (ω 2) * (M.g 0 0) * (rlow M 0 1 1 2) * (M.g 0 2) * (M.g 1 1) * (M.g 1 2) * (M.g 2 2) *
      c^2) * hc
  · change 4 * ∑ l, riem4 M.d (chr2 M) l 2 2 2 * ω l =
      ω 2 * sch16 M 2 2 - ω 2 * sch16 M 2 2 - M.g 2 2 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b +
        M.g 2 2 * ∑ p, sch16 M 2 p * ∑ b, M.ginv p b * ω b
    simp only [sch16, scal4, ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hg 1 0, hg 2 0, hg 2 1, rlow_antisym12 M hd hg
      1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1, fun m k => rlow_antisym34 M m k
      1 0, fun m k => rlow_antisym34 M m k 2 0, fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M
      hd hg, rlow_diag34 M, rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd
      hg, neg_neg, neg_zero, mul_neg, neg_mul]
    ring

set_option linter.unusedSimpArgs false in
/-- The Ricci tensor is symmetric. -/
theorem ric4_symm (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (j k : Fin 3) :
    ric4 M j k = ric4 M k j := by
  have h01 : ric4 M 0 1 = ric4 M 1 0 := by
    simp only [ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      rlow_antisym12 M hd hg 1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1,
      fun m k => rlow_antisym34 M m k 1 0, fun m k => rlow_antisym34 M m k 2 0,
      fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M hd hg, rlow_diag34 M,
      rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd hg]
    ring
  have h02 : ric4 M 0 2 = ric4 M 2 0 := by
    simp only [ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      rlow_antisym12 M hd hg 1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1,
      fun m k => rlow_antisym34 M m k 1 0, fun m k => rlow_antisym34 M m k 2 0,
      fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M hd hg, rlow_diag34 M,
      rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd hg]
    ring
  have h12 : ric4 M 1 2 = ric4 M 2 1 := by
    simp only [ric4_eq_sum_riem4 M hg, riem4_eq_ginv_rlow M, Fin.sum_univ_three,
      M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      rlow_antisym12 M hd hg 1 0, rlow_antisym12 M hd hg 2 0, rlow_antisym12 M hd hg 2 1,
      fun m k => rlow_antisym34 M m k 1 0, fun m k => rlow_antisym34 M m k 2 0,
      fun m k => rlow_antisym34 M m k 2 1, rlow_diag12 M hd hg, rlow_diag34 M,
      rlow_pair_02_01 M hd hg, rlow_pair_12_01 M hd hg, rlow_pair_12_02 M hd hg]
    ring
  fin_cases j <;> fin_cases k
  · rfl
  · exact h01
  · exact h02
  · exact h01.symm
  · rfl
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · rfl

/-- The (16-scaled) Schouten tensor is symmetric. -/
theorem sch16_symm (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (j k : Fin 3) :
    sch16 M j k = sch16 M k j := by
  simp only [sch16, ric4_symm M hd hg j k, hg j k]

/-! ### Scalar curvature and Schouten tensor of the rescaled metric -/

/-- `g^{ab} g_ab = 3`. -/
theorem trace_ginv_g (M : Metric3 R) (hg : M.GSymm) : ∑ a, ∑ b, M.ginv a b * M.g a b = 3 := by
  simp only [Fin.sum_univ_three]
  linear_combination rhoT_diag M 0 + rhoT_diag M 1 + rhoT_diag M 2 + M.ginv 0 1 * hg 0 1
    + M.ginv 0 2 * hg 0 2 + M.ginv 1 0 * hg 1 0 + M.ginv 1 2 * hg 1 2 + M.ginv 2 0 * hg 2 0
    + M.ginv 2 1 * hg 2 1

/-- **Scalar curvature of `u g`** (4-scaled): `v (scal4 - 4 v (2Δu) + 6 v² |du|²)`. -/
theorem scal4_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) :
    scal4 (M.conformal u v huv) = v * (scal4 M - 4 * v * lap2 M u + 6 * (v * v) * gradSq M u) := by
  have htr := trace_ginv_g M hg
  have hlap : lap2 M u = ∑ a, ∑ b, M.ginv a b * hess2 M u a b := rfl
  have hgrad : gradSq M u = ∑ a, ∑ b, M.ginv a b * M.d a u * M.d b u := rfl
  simp only [Fin.sum_univ_three] at htr hlap hgrad
  simp only [scal4, Metric3.conformal_ginv, ric4_conformal M hd hg u v huv, Fin.sum_univ_three]
  linear_combination (v * v) * hlap - 3 * (v * v * v) * hgrad -
    (v * (v * lap2 M u - v * v * gradSq M u)) * htr

/-- The change of the (16-scaled) Schouten tensor under `g ↦ u g`:
`-4 v (2∇²u) + 12 v² du⊗du - 2 v² |du|² g`. -/
def schA (M : Metric3 R) (u v : R) (j k : Fin 3) : R :=
  -4 * v * hess2 M u j k + 12 * (v * v) * (M.d j u * M.d k u) - 2 * (v * v) * gradSq M u * M.g j k

/-- **Schouten tensor of `u g`**: `S' = S + schA`. -/
theorem sch16_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (j k : Fin 3) :
    sch16 (M.conformal u v huv) j k = sch16 M j k + schA M u v j k := by
  simp only [sch16, schA, Metric3.conformal_g, ric4_conformal M hd hg u v huv,
    scal4_conformal M hd hg u v huv]
  linear_combination (-(scal4 M - 4 * v * lap2 M u + 6 * (v * v) * gradSq M u) * M.g j k) * huv

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
