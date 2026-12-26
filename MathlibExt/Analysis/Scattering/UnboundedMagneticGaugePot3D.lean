/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeKernel3D

/-!
# MS8a-G1a: the finite gauge potential `ψ_S`

For a finite set `S ⊆ ℤ` of scales and `H : Fin 3 → ℝ³ → ℂ` in `L¹`,
`ψ_S = Σ_{k∈S} Σ_l 2^{-k} · dil (2^k) ℓ_l ∗ H_l` (`habPsiC`). It is smooth
(`contDiff_habPsiC`), its gradient is the G0 operator, `∂_j ψ_S = Σ_l T_S^{(j l)} H_l` with
the mean-zero kernels `lpK j l` (`pd_habPsiC`), and it is real when `H` is
(`conj_habPsiC`, from `conj_lpEll`: the kernel `ℓ_l` is real since its symbol is odd and
imaginary).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Real ComplexConjugate
open scoped ENNReal LineDeriv SchwartzMap FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## 1. The kernels are real -/

theorem lpPhi_neg (ξ : R3) : lpPhi (-ξ) = lpPhi ξ := by
  simp only [lpPhi, smul_neg, lpBumpC.neg]

theorem lpSymF_conj_neg (l : Fin 3) (ξ : R3) : conj (lpSymF l (-ξ)) = lpSymF l ξ := by
  rw [lpSymF, lpSymF, map_mul, map_inv₀, Complex.conj_ofReal, lpPhi_neg, norm_neg]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, PiLp.neg_apply]
  rw [show (2 * (π : ℂ) * -Complex.I) = -(2 * π * Complex.I) by ring, inv_neg]
  push_cast
  ring

theorem conj_lpEll (l : Fin 3) (x : R3) : conj (lpEll l x) = lpEll l x := by
  have hs : ∀ v, lpSym l v = lpSymF l v := fun v => rfl
  rw [lpEll, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj,
    ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, map_mul, hs]
  rw [lpSymF_conj_neg, ← Complex.exp_conj, inner_neg_left]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem conj_dil {κ : R3 → ℂ} (hκ : ∀ x, conj (κ x) = κ x) (N : ℝ) (z : R3) :
    conj (dil N κ z) = dil N κ z := by
  simp only [dil, Complex.real_smul, map_mul, Complex.conj_ofReal, hκ]

theorem conj_convK {K f : R3 → ℂ} (hK : ∀ z, conj (K z) = K z) (hf : ∀ z, conj (f z) = f z)
    (a : R3) : conj (convK K f a) = convK K f a := by
  rw [convK, ← integral_conj]
  simp only [map_mul, hK, hf]

/-! ## 2. The gauge potential -/

/-- `ψ_S = Σ_{k∈S} Σ_l 2^{-k} · dil (2^k) ℓ_l ∗ H_l`. -/
def habPsiC (S : Finset ℤ) (H : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  ∑ k ∈ S, ∑ l, ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x

theorem contDiff_habPsiC (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) :
    ContDiff ℝ ∞ (habPsiC S H) := by
  unfold habPsiC
  exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
    contDiff_const.mul (contDiff_convK_dil (zpow_pos (by norm_num : (0 : ℝ) < 2) k) (hH l) _)

/-- **The gradient of `ψ_S` is the G0 operator**: `∂_j ψ_S = Σ_l T_S^{(j l)} H_l`. -/
theorem pd_habPsiC (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (j : Fin 3) (x : R3) :
    pd j (habPsiC S H) x = ∑ l, rzT (lpK j l) S (H l) x := by
  have hN : ∀ k : ℤ, (0 : ℝ) < 2 ^ k := fun k => zpow_pos (by norm_num) k
  have hd : ∀ (k : ℤ) (l : Fin 3), HasFDerivAt
      (fun x => ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x)
      (((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) • fderiv ℝ (convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l)) x) x :=
    fun k l => ((differentiable_convK_dil _ (hN k) (hH l)) x).hasFDerivAt.const_mul _
  have h : HasFDerivAt (habPsiC S H) (∑ k ∈ S, ∑ l, ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) •
      fderiv ℝ (convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l)) x) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => hd k l
  unfold pd
  rw [h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  unfold rzT
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_convK_dil_apply _ (hN k) (hH l)]
  have h2 : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by exact_mod_cast (hN k).ne'
  rw [lpK, eb]
  push_cast
  field_simp

/-- **`ψ_S` is real for real `H`.** -/
theorem conj_habPsiC (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l z, conj (H l z) = H l z)
    (x : R3) : conj (habPsiC S H x) = habPsiC S H x := by
  unfold habPsiC
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_convK (conj_dil (conj_lpEll l) _) (hH l)]

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
