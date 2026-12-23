/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersUnrestrictedLipschitz3D
public import MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

/-!
# Caro–Rogers: from the continuous `ℝ³` estimate to the `2L`-lattice contract (AH78, transfer)

AH76 (PR #983) proves unrestricted large-Lipschitz 3D Calderón uniqueness
`caro_rogers_unrestricted_lipschitz_calderon_3D_H1` from the lattice adjoint a priori estimate
`HasCaroRogersAdjointAPrioriEst`, stated on `l2Zd 3` with the `τ`-shifted lattice of the rotated
`2L`-torus and the Haberman–Tataru weight `htWeight3D`. The Caro–Rogers chain proves the
continuous-`ℝ³` estimate `CaroRogersR3Target` (`CaroRogersProp24R3Contract`).

This module:

1. names the transfer statement `CaroRogersLatticeTransfer`
   (`CaroRogersR3Target → ∀ L c_min C_max K, ∃ C_CR S_CR, HasCaroRogersAdjointAPrioriEst …`);
2. **wires** it into AH76: `caro_rogers_lipschitz_calderon_3D_of_R3` is the unrestricted
   large-Lipschitz uniqueness theorem with `HasCaroRogersAdjointAPrioriEst` replaced by
   `CaroRogersR3Target` and `CaroRogersLatticeTransfer`. **CONDITIONAL**: both are hypotheses here.
   `CaroRogersR3Target` is proved by the `ℝ³` chain; `CaroRogersLatticeTransfer` is proved by
   the sampling argument of this line of work (not yet in this module);
3. proves the instantiation facts the transfer needs, checking that the two contracts talk about
   the same objects:
   * `isCRZeta_crLatZeta`, `crZetaSym_crLatZeta`: the adjoint lattice symbol `conj λ_{n,τ}` is the
     `ℝ³` symbol `p_{ζ'}` of a Caro–Rogers vector `ζ'` of size `β = cgoBetaND ξ s`;
   * `crLatPot`, `abs_crLatPot_le`: AH76's potential field `b3GradLog γ` is an admissible `ℝ³`
     field with `A = K / (2 c_min)`;
   * `htWeight3D_sq_le_crXWeight`, `crXWeight_le_htWeight3D_sq`: at every lattice point the `ℝ³`
     weight `X_{ζ'}` and the lattice weight `ω_n² = ‖λ_{n,τ}‖` agree within `√(1 + (2L/π)²)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersLatticeTransfer3D

open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CaroRogersUnrestrictedLipschitz3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. The transfer statement and the conditional wiring into AH76 -/

/-- **Lattice transfer (AH78, second half).** The continuous-`ℝ³` Caro–Rogers estimate implies
AH76's lattice adjoint a priori contract, with constants depending only on `L, c_min, C_max, K`. -/
def CaroRogersLatticeTransfer : Prop :=
  CaroRogersR3Target → ∀ (L c_min C_max K : ℝ) (hL : 0 < L) (hc_min : 0 < c_min) (hK : 0 ≤ K),
    ∃ C_CR S_CR : ℝ, HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK C_CR S_CR

/-- The lattice contract for every class, from the `ℝ³` estimate and the transfer. -/
theorem hasCaroRogersAdjointAPrioriEst_of_R3 (hR3 : CaroRogersR3Target)
    (hT : CaroRogersLatticeTransfer) {L c_min C_max K : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hK : 0 ≤ K) :
    ∃ C_CR S_CR : ℝ, HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK C_CR S_CR :=
  hT hR3 L c_min C_max K hL hc_min hK

/-- **Unrestricted large-Lipschitz 3D Calderón uniqueness from the `ℝ³` Caro–Rogers estimate
(CONDITIONAL wiring).** AH76's `caro_rogers_unrestricted_lipschitz_calderon_3D_H1` with its
lattice hypothesis `HasCaroRogersAdjointAPrioriEst` discharged by `CaroRogersR3Target` (the `ℝ³`
chain) through `CaroRogersLatticeTransfer` (this line of work). Both remain hypotheses here. -/
theorem caro_rogers_lipschitz_calderon_3D_of_R3 (hR3 : CaroRogersR3Target)
    (hT : CaroRogersLatticeTransfer) {R L c_min C_max K : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
        (isAnisoElliptic_isoMat3 hbnd₁))
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
        (isAnisoElliptic_isoMat3 hbnd₂))) :
    γ₁ = γ₂ := by
  obtain ⟨C_CR, S_CR, hCR⟩ :=
    hasCaroRogersAdjointAPrioriEst_of_R3 hR3 hT hL hc_min hK (C_max := C_max)
  exact caro_rogers_unrestricted_lipschitz_calderon_3D_H1 hL hR hRL hc_min hK hCR hγ₁_cont hγ₂_cont
    hsupp₁ hsupp₂ hbnd₁ hbnd₂ hlip₁ hlip₂ hdtn

/-! ## 2. The Caro–Rogers vector of the adjoint lattice symbol -/

/-- The `ℝ³` CGO vector `ζ' = -Im ζ - i Re ζ` (coordinates in the standard basis), where
`ζ = rotCgoVec3D ξ s θ σ` is AH60's lattice CGO vector. Its symbol `|k|² + 2i ζ'·k` is the
complex conjugate of the lattice symbol `|k|² + 2 ζ·k` (`crZetaSym_crLatZeta`). -/
def crLatZeta (ξ : R3) (s θ σ : ℝ) : Fin 3 → ℂ := fun j =>
  ((-(rotCgoVec3D ξ s θ σ).im j : ℝ) : ℂ) + Complex.I * ((-(rotCgoVec3D ξ s θ σ).re j : ℝ) : ℂ)

private lemma inner_eq_sum (v w : R3) : ⟪v, w⟫ = ∑ j, v j * w j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

private lemma norm_sq_eq_sum (v : R3) : ‖v‖ ^ 2 = ∑ j, v j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `ζ'` is a Caro–Rogers vector of size `β = cgoBetaND ξ s`. -/
theorem isCRZeta_crLatZeta (ξ : R3) {s : ℝ} (hs : 0 < s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsCRZeta (crLatZeta ξ s θ σ) (cgoBetaND ξ s) := by
  set b := rotFrame3D ξ θ
  have h1 : ⟪ξ, b 1⟫ = 0 := rotFrame3D_inner_xi_one ξ θ
  have h2 : ⟪ξ, b 2⟫ = 0 := rotFrame3D_inner_xi_two ξ θ
  have h12 : ⟪b 1, b 2⟫ = 0 := b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have hn1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have hn2 : ‖b 2‖ = 1 := b.orthonormal.1 2
  have hβ_sq : cgoBetaND ξ s ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
    unfold cgoBetaND; rw [Real.sq_sqrt (by positivity)]
  have hre_sq : ‖(rotCgoVec3D ξ s θ σ).re‖ ^ 2 = cgoBetaND ξ s ^ 2 := by
    change ‖(-(1 / 2 : ℝ)) • ξ + (σ * s) • b 1‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn1, mul_one,
      real_inner_smul_left, real_inner_smul_right, h1, mul_pow, sq_abs, sq_abs, hβ_sq]
    linear_combination s ^ 2 * hσ
  have him_sq : ‖(rotCgoVec3D ξ s θ σ).im‖ ^ 2 = cgoBetaND ξ s ^ 2 := by
    change ‖(σ * cgoBetaND ξ s) • b 2‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hn2, mul_one, sq_abs, mul_pow]
    linear_combination cgoBetaND ξ s ^ 2 * hσ
  have horth : ⟪(rotCgoVec3D ξ s θ σ).re, (rotCgoVec3D ξ s θ σ).im⟫ = 0 := by
    change ⟪(-(1 / 2 : ℝ)) • ξ + (σ * s) • b 1, (σ * cgoBetaND ξ s) • b 2⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, h2,
      real_inner_smul_left, real_inner_smul_right, h12]
    ring
  have hre_j : ∀ j, (crLatZeta ξ s θ σ j).re = -(rotCgoVec3D ξ s θ σ).im j := fun j => by
    simp [crLatZeta]
  have him_j : ∀ j, (crLatZeta ξ s θ σ j).im = -(rotCgoVec3D ξ s θ σ).re j := fun j => by
    simp [crLatZeta]
  refine ⟨cgoBetaND_pos ξ hs, ?_, ?_, ?_⟩
  · simp_rw [hre_j, neg_sq, ← norm_sq_eq_sum]; exact him_sq
  · simp_rw [him_j, neg_sq, ← norm_sq_eq_sum]; exact hre_sq
  · simp_rw [hre_j, him_j, neg_mul_neg]
    rw [← inner_eq_sum, real_inner_comm, horth]

/-- **Symbol match.** At Mathlib frequency `ξ'` (angular frequency `k = 2πξ'`), the `ℝ³` symbol of
`ζ'` is the complex conjugate of AH60's lattice symbol `htSymbol3D` at `k`. -/
theorem crZetaSym_crLatZeta (ξ : R3) (s θ σ : ℝ) (ξ' : R3) :
    crZetaSym (crLatZeta ξ s θ σ) ξ' = conj (htSymbol3D ξ s θ σ ((2 * π) • ξ')) := by
  set k : R3 := (2 * π) • ξ'
  set ζ := rotCgoVec3D ξ s θ σ
  have hk : ∀ j, ((2 * π) * ξ' j : ℝ) = k j := fun j => by simp [k]
  have hpair : htSymbol3D ξ s θ σ k =
      ((‖k‖ ^ 2 : ℝ) : ℂ) + 2 * ((⟪ζ.re, k⟫ : ℝ) : ℂ) + 2 * Complex.I * ((⟪ζ.im, k⟫ : ℝ) : ℂ) := by
    unfold htSymbol3D
    have hre : ⟪ζ.re, k⟫ = -(1 / 2) * ⟪ξ, k⟫ + σ * s * ⟪rotFrame3D ξ θ 1, k⟫ := by
      change ⟪(-(1 / 2 : ℝ)) • ξ + (σ * s) • rotFrame3D ξ θ 1, k⟫ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have him : ⟪ζ.im, k⟫ = σ * cgoBetaND ξ s * ⟪rotFrame3D ξ θ 2, k⟫ := by
      change ⟪(σ * cgoBetaND ξ s) • rotFrame3D ξ θ 2, k⟫ = _
      rw [real_inner_smul_left]
    rw [hre, him]; push_cast; ring
  rw [hpair, inner_eq_sum ζ.re k, inner_eq_sum ζ.im k]
  have hnk : ‖(2 * π) • ξ'‖ = ‖k‖ := rfl
  unfold crZetaSym crLatZeta
  rw [hnk]
  simp_rw [hk]
  apply Complex.ext <;>
    simp [Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, ζ] <;> ring

/-! ## 3. The potential field -/

/-- AH76's first-order potential field `a_j = ∂_j γ / (2γ)` (standard coordinates). -/
def crLatPot (γ : R3 → ℝ) : R3 → Fin 3 → ℝ := fun x j => b3GradLog γ j x

theorem continuous_crLatPot {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x) :
    Continuous (crLatPot γ) :=
  continuous_pi fun j => continuous_b3GradLog hγ hγ_pos j

/-- The field is bounded by `A = K / (2 c_min)`. -/
theorem abs_crLatPot_le {γ : R3 → ℝ} {c_min C_max K : ℝ} (hc_min : 0 < c_min) (hK : 0 ≤ K)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) (x : R3) (j : Fin 3) :
    |crLatPot γ x j| ≤ K / (2 * c_min) := by
  have hγ_pos : 0 < γ x := lt_of_lt_of_le hc_min (hbnd x).1
  unfold crLatPot b3GradLog
  rw [abs_div, abs_of_pos (mul_pos two_pos hγ_pos)]
  exact div_le_div₀ hK (hgrad x j) (by positivity) (by linarith [(hbnd x).1])

/-! ## 4. Weight comparison at lattice points -/

/-- `X_{ζ'}` at the lattice frequency `κ_{n,τ}` (Mathlib frequency `κ / 2π`) equals
`(‖λ_{n,τ}‖² + β²)^{1/2}`. -/
theorem crXWeight_lattice (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    crXWeight (crLatZeta ξ s θ σ) (cgoBetaND ξ s)
        ((2 * π)⁻¹ • tauFreqVec3D (rotFrame3D ξ θ) L τ n) =
      Real.sqrt (‖htEig3D ξ s θ σ L τ n‖ ^ 2 + cgoBetaND ξ s ^ 2) := by
  unfold crXWeight
  rw [crZetaSym_crLatZeta, smul_smul, mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0),
    one_smul, Complex.normSq_eq_norm_sq, RCLike.norm_conj]
  rfl

/-- Lower comparison: `ω_n² ≤ X_{ζ'}(κ_n / 2π)`. -/
theorem htWeight3D_sq_le_crXWeight (ξ : R3) (s L θ σ : ℝ) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    htWeight3D ξ s θ σ L τ n ^ 2 ≤
      crXWeight (crLatZeta ξ s θ σ) (cgoBetaND ξ s)
        ((2 * π)⁻¹ • tauFreqVec3D (rotFrame3D ξ θ) L τ n) := by
  rw [crXWeight_lattice, htWeight3D, Real.sq_sqrt (norm_nonneg _)]
  calc ‖htEig3D ξ s θ σ L τ n‖ = Real.sqrt (‖htEig3D ξ s θ σ L τ n‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (cgoBetaND ξ s)])

/-- Upper comparison: `X_{ζ'}(κ_n / 2π) ≤ √(1 + (2L/π)²) · ω_n²`, from the uniform spectral gap
`‖λ_{n,τ}‖ ≥ (π / 2L) β` on `tauBox3D L`. The constant depends on `L` only. -/
theorem crXWeight_le_htWeight3D_sq (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (θ : ℝ) {σ : ℝ}
    (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (n : Fin 3 → ℤ) :
    crXWeight (crLatZeta ξ s θ σ) (cgoBetaND ξ s)
        ((2 * π)⁻¹ • tauFreqVec3D (rotFrame3D ξ θ) L τ n) ≤
      Real.sqrt (1 + (2 * L / π) ^ 2) * htWeight3D ξ s θ σ L τ n ^ 2 := by
  rw [crXWeight_lattice, htWeight3D, Real.sq_sqrt (norm_nonneg _)]
  set e := ‖htEig3D ξ s θ σ L τ n‖
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hgap : (π / (2 * L)) * β ≤ e := norm_htEig3D_ge ξ hs hL θ hσ hτ n
  have hβe : β ≤ (2 * L / π) * e := by
    have h := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * L / π)
    have heq : 2 * L / π * (π / (2 * L) * β) = β := by field_simp
    linarith
  have he : 0 ≤ e := norm_nonneg _
  rw [show Real.sqrt (1 + (2 * L / π) ^ 2) * e = Real.sqrt ((1 + (2 * L / π) ^ 2) * e ^ 2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he]]
  refine Real.sqrt_le_sqrt ?_
  have hsq : β ^ 2 ≤ ((2 * L / π) * e) ^ 2 := pow_le_pow_left₀ hβ.le hβe 2
  nlinarith

/-! ## 5. Moderate weights (input to the Plancherel–Pólya sampling steps) -/

/-- The `ℝ³` symbol in angular frequency, `p_ζ(k) = |k|² + 2i ζ·k` (`crZetaSym ζ ξ = p_ζ(2πξ)`). -/
def crSymK (ζ : Fin 3 → ℂ) (k : R3) : ℂ :=
  ((‖k‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ∑ j, ζ j * ((k j : ℝ) : ℂ)

theorem crZetaSym_eq_crSymK (ζ : Fin 3 → ℂ) (ξ : R3) :
    crZetaSym ζ ξ = crSymK ζ ((2 * π) • ξ) := by
  unfold crZetaSym crSymK; simp

/-- `|ζ·h| ≤ 2 s ‖h‖`. -/
theorem norm_zeta_dot_le {ζ : Fin 3 → ℂ} {s : ℝ} (hζ : IsCRZeta ζ s) (h : R3) :
    ‖∑ j, ζ j * ((h j : ℝ) : ℂ)‖ ≤ 2 * s * ‖h‖ := by
  obtain ⟨hs, hre, him, -⟩ := hζ
  have hsplit : ∑ j, ζ j * ((h j : ℝ) : ℂ) =
      ((∑ j, (ζ j).re * h j : ℝ) : ℂ) + Complex.I * ((∑ j, (ζ j).im * h j : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (ζ j)]
    ring
  have hcs : ∀ v : Fin 3 → ℝ, ∑ j, v j ^ 2 = s ^ 2 → |∑ j, v j * h j| ≤ s * ‖h‖ := by
    intro v hv
    have h1 := abs_real_inner_le_norm (WithLp.toLp 2 v : R3) h
    have hn : ‖(WithLp.toLp 2 v : R3)‖ = s := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [show (∑ j, (WithLp.toLp 2 v : R3) j ^ 2) = ∑ j, v j ^ 2 from rfl, hv,
        Real.sqrt_sq hs.le]
    rw [hn] at h1
    have hi : ⟪(WithLp.toLp 2 v : R3), h⟫ = ∑ j, v j * h j := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ => ?_; simp [mul_comm]
    rwa [hi] at h1
  rw [hsplit]
  calc ‖((∑ j, (ζ j).re * h j : ℝ) : ℂ) + Complex.I * ((∑ j, (ζ j).im * h j : ℝ) : ℂ)‖
      ≤ ‖((∑ j, (ζ j).re * h j : ℝ) : ℂ)‖ + ‖Complex.I * ((∑ j, (ζ j).im * h j : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |∑ j, (ζ j).re * h j| + |∑ j, (ζ j).im * h j| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ s * ‖h‖ + s * ‖h‖ :=
        add_le_add (hcs (fun j => (ζ j).re) hre) (hcs (fun j => (ζ j).im) him)
    _ = 2 * s * ‖h‖ := by ring

/-- Difference of symbols: `|p(k + h) - p(k)| ≤ 2|k||h| + |h|² + 4s|h|`. -/
theorem norm_crSymK_add_sub_le {ζ : Fin 3 → ℂ} {s : ℝ} (hζ : IsCRZeta ζ s) (k h : R3) :
    ‖crSymK ζ (k + h) - crSymK ζ k‖ ≤ 2 * ‖k‖ * ‖h‖ + ‖h‖ ^ 2 + 4 * s * ‖h‖ := by
  have hdiff : crSymK ζ (k + h) - crSymK ζ k =
      (((2 * ⟪k, h⟫ + ‖h‖ ^ 2 : ℝ)) : ℂ) + 2 * Complex.I * ∑ j, ζ j * ((h j : ℝ) : ℂ) := by
    unfold crSymK
    rw [norm_add_sq_real]
    simp only [PiLp.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    push_cast; ring
  rw [hdiff]
  calc _ ≤ ‖(((2 * ⟪k, h⟫ + ‖h‖ ^ 2 : ℝ)) : ℂ)‖ +
        ‖2 * Complex.I * ∑ j, ζ j * ((h j : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (2 * ‖k‖ * ‖h‖ + ‖h‖ ^ 2) + 2 * (2 * s * ‖h‖) := by
        gcongr
        · rw [Complex.norm_real, Real.norm_eq_abs]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖h‖)]
          have := abs_real_inner_le_norm k h
          nlinarith
        · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_left (norm_zeta_dot_le hζ h) zero_le_two
    _ = _ := by ring

/-- `‖k‖ ≤ (4 + 1/s) * max ‖p(k)‖ s`-type bound: `‖k‖ ≤ 4 * s + ‖p(k)‖ / s`. -/
theorem norm_le_of_crSymK {ζ : Fin 3 → ℂ} {s : ℝ} (hζ : IsCRZeta ζ s) (k : R3) :
    ‖k‖ ≤ 4 * s + ‖crSymK ζ k‖ / s := by
  have hs := hζ.1
  -- Re p = ‖k‖² - 2 Im ζ·k
  have hre : (crSymK ζ k).re = ‖k‖ ^ 2 - 2 * ∑ j, (ζ j).im * k j := by
    unfold crSymK
    rw [Complex.add_re, Complex.ofReal_re]
    simp [Complex.mul_re, Complex.mul_im, Finset.mul_sum]
    ring
  have him_le : |∑ j, (ζ j).im * k j| ≤ s * ‖k‖ := by
    have h1 := abs_real_inner_le_norm (WithLp.toLp 2 (fun j => (ζ j).im) : R3) k
    have hn : ‖(WithLp.toLp 2 (fun j => (ζ j).im) : R3)‖ = s := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [show (∑ j, (WithLp.toLp 2 (fun j => (ζ j).im) : R3) j ^ 2) = ∑ j, (ζ j).im ^ 2 from rfl,
        hζ.2.2.1, Real.sqrt_sq hs.le]
    have hi : ⟪(WithLp.toLp 2 (fun j => (ζ j).im) : R3), k⟫ = ∑ j, (ζ j).im * k j := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ => ?_; simp [mul_comm]
    rw [hn, hi] at h1; exact h1
  have hp : ‖k‖ ^ 2 - 2 * s * ‖k‖ ≤ ‖crSymK ζ k‖ := by
    have := Complex.re_le_norm (crSymK ζ k)
    rw [hre] at this
    have := (abs_le.mp him_le).2
    nlinarith
  rcases le_or_gt ‖k‖ (4 * s) with hk | hk
  · have : 0 ≤ ‖crSymK ζ k‖ / s := div_nonneg (norm_nonneg _) hs.le
    linarith
  · -- ‖k‖² - 2s‖k‖ ≥ s ‖k‖ when ‖k‖ ≥ 3 s
    have h1 : s * ‖k‖ ≤ ‖crSymK ζ k‖ := by nlinarith
    have h2 : ‖k‖ ≤ ‖crSymK ζ k‖ / s := by rw [le_div_iff₀ hs]; linarith
    linarith


/-- The `ℝ³` weight in angular frequency, `(|p_ζ(k)|² + s²)^{1/2}`. -/
def crWK (ζ : Fin 3 → ℂ) (s : ℝ) (k : R3) : ℝ := Real.sqrt (‖crSymK ζ k‖ ^ 2 + s ^ 2)

theorem crXWeight_eq_crWK (ζ : Fin 3 → ℂ) (s : ℝ) (ξ : R3) :
    crXWeight ζ s ξ = crWK ζ s ((2 * π) • ξ) := by
  unfold crXWeight crWK; rw [crZetaSym_eq_crSymK, Complex.normSq_eq_norm_sq]

theorem norm_crSymK_le_crWK (ζ : Fin 3 → ℂ) (s : ℝ) (k : R3) : ‖crSymK ζ k‖ ≤ crWK ζ s k := by
  unfold crWK
  calc ‖crSymK ζ k‖ = Real.sqrt (‖crSymK ζ k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

theorem le_crWK (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 ≤ s) (k : R3) : s ≤ crWK ζ s k := by
  unfold crWK
  calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖crSymK ζ k‖])

theorem crWK_le (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 ≤ s) (k : R3) : crWK ζ s k ≤ ‖crSymK ζ k‖ + s := by
  unfold crWK
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg (crSymK ζ k)]

/-- **Moderate weight.** `X(k + h) ≤ (12 + 2/s₀) (1 + ‖h‖)² X(k)` for a Caro–Rogers vector of size
`s ≥ s₀ > 0`. -/
theorem crWK_add_le {ζ : Fin 3 → ℂ} {s s₀ : ℝ} (hζ : IsCRZeta ζ s) (hs₀ : 0 < s₀) (hs₀s : s₀ ≤ s)
    (k h : R3) :
    crWK ζ s (k + h) ≤ (12 + 2 / s₀) * (1 + ‖h‖) ^ 2 * crWK ζ s k := by
  have hs : 0 < s := hζ.1
  set X := crWK ζ s k
  set P := ‖crSymK ζ k‖
  have hPX : P ≤ X := norm_crSymK_le_crWK ζ s k
  have hsX : s ≤ X := le_crWK ζ hs.le k
  have hX : 0 < X := lt_of_lt_of_le hs hsX
  have hk : ‖k‖ ≤ 4 * s + P / s := norm_le_of_crSymK hζ k
  have hd := norm_crSymK_add_sub_le hζ k h
  have hP' : ‖crSymK ζ (k + h)‖ ≤ P + (2 * ‖k‖ * ‖h‖ + ‖h‖ ^ 2 + 4 * s * ‖h‖) := by
    have := norm_sub_norm_le (crSymK ζ (k + h)) (crSymK ζ k)
    linarith
  have hnh : 0 ≤ ‖h‖ := norm_nonneg h
  have hPs : P / s ≤ X / s := div_le_div_of_nonneg_right hPX hs.le
  have hXs : X / s ≤ X / s₀ := div_le_div_of_nonneg_left hX.le hs₀ hs₀s
  have h1s : 1 ≤ X / s := by rw [le_div_iff₀ hs]; linarith
  have hk' : ‖k‖ ≤ 4 * X + X / s₀ := by linarith
  have hh2 : ‖h‖ ^ 2 ≤ X / s₀ * ‖h‖ ^ 2 := by
    have : 1 ≤ X / s₀ := h1s.trans hXs
    nlinarith [sq_nonneg ‖h‖]
  have hmain : crWK ζ s (k + h) ≤
      X + (2 * (4 * X + X / s₀) * ‖h‖ + X / s₀ * ‖h‖ ^ 2 + 4 * X * ‖h‖) + X := by
    refine (crWK_le ζ hs.le (k + h)).trans ?_
    have : 2 * ‖k‖ * ‖h‖ ≤ 2 * (4 * X + X / s₀) * ‖h‖ := by nlinarith
    have : 4 * s * ‖h‖ ≤ 4 * X * ‖h‖ := by nlinarith
    linarith
  refine hmain.trans ?_
  set t := 1 / s₀ with ht
  have ht0 : 0 < t := by positivity
  have e1 : X / s₀ = t * X := by rw [ht]; ring
  have e2 : 2 / s₀ = 2 * t := by rw [ht]; ring
  rw [e1] at hmain
  rw [e1, e2]
  have a1 := mul_nonneg hX.le hnh
  have a2 := mul_nonneg a1 hnh
  have a3 := mul_nonneg ht0.le hX.le
  have a4 := mul_nonneg ht0.le a1
  have a5 := mul_nonneg ht0.le a2
  have hdiff : (12 + 2 * t) * (1 + ‖h‖) ^ 2 * X -
      (X + (2 * (4 * X + t * X) * ‖h‖ + t * X * ‖h‖ ^ 2 + 4 * X * ‖h‖) + X) =
      (10 + 2 * t) * X + (12 + 2 * t) * (X * ‖h‖) + (12 + t) * (X * ‖h‖ * ‖h‖) := by ring
  have hnn : 0 ≤ (10 + 2 * t) * X + (12 + 2 * t) * (X * ‖h‖) + (12 + t) * (X * ‖h‖ * ‖h‖) := by
    positivity
  linarith

/-- Moderate inverse weight: `X(k)⁻¹ ≤ (12 + 2/s₀)(1 + ‖h‖)² X(k + h)⁻¹`. -/
theorem crWK_inv_le {ζ : Fin 3 → ℂ} {s s₀ : ℝ} (hζ : IsCRZeta ζ s) (hs₀ : 0 < s₀) (hs₀s : s₀ ≤ s)
    (k h : R3) :
    (crWK ζ s k)⁻¹ ≤ (12 + 2 / s₀) * (1 + ‖h‖) ^ 2 * (crWK ζ s (k + h))⁻¹ := by
  have hs : 0 < s := hζ.1
  have hpos : ∀ k, 0 < crWK ζ s k := fun k => lt_of_lt_of_le hs (le_crWK ζ hs.le k)
  have h1 := crWK_add_le hζ hs₀ hs₀s k h
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (hpos k) (hpos _)]
  linarith

end MathlibExt.Analysis.Scattering.CaroRogersLatticeTransfer3D
