/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgSlab3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSectorPair3D

/-!
# MS4 K1: the averaged agradestimate, pair by pair

K1a (kill test): in a modulation pair `(μ, ν)` with `μ ≤ ν`, the potential may be replaced by its
slab projection `P^{e₁}_{≤ν}`, multiplier `psi1 (ν⁻¹ ⟨e₁, ξ⟩)` (Haberman 2018, l.973-975): the
product of the two modulation pieces has Fourier support in `|⟨e₁, ξ⟩| ≤ (μ + ν)/(2π) ≤ ν`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem psi1_eq_one {y : ℝ} (h : |y| ≤ 1) : psi1 y = 1 := by
  rw [psi1, bump1R.one_of_mem_closedBall (by simpa [bump1R, Real.norm_eq_abs] using h),
    Complex.ofReal_one]

theorem continuous_psi1 : Continuous psi1 := contDiff_psi1.continuous

theorem two_pi_abs_inner_e1_le {τ μ : ℝ} (F : HabFrame) {η : R3}
    (h : habMod τ F (freq η) ≤ μ) : 2 * Real.pi * |inner ℝ F.e1 η| ≤ μ := by
  have h1 : |inner ℝ F.e1 (freq η)| ≤ habMod τ F (freq η) := le_max_left _ _
  rw [freq, inner_smul_right, abs_mul, abs_of_pos (by positivity)] at h1
  exact h1.trans h

/-- **K1a (kill test)**: the slab projection `P^{e₁}_{≤ν}` can be inserted in a `(μ, ν)` pair. -/
theorem integral_pair_slab_eq {τ μ ν : ℝ} (hν : 0 < ν) (hμν : μ ≤ ν) (F : HabFrame)
    {H a b : R3 → ℂ} (hH : Integrable H) (ha : Integrable a) {K : ℝ} (haK : ∀ ξ, ‖a ξ‖ ≤ K)
    (ha2 : MemLp a 2) (hb : Integrable b) (hb2 : MemLp b 2)
    (haS : ∀ η, a η ≠ 0 → habMod τ F (freq η) ≤ μ)
    (hbT : ∀ ζ, b ζ ≠ 0 → habMod τ F (freq ζ) ≤ ν) :
    ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ b x) =
      ∫ x, 𝓕⁻ (fun ξ => psi1 (ν⁻¹ * inner ℝ F.e1 ξ) * H ξ) x * 𝓕⁻ a x * conj (𝓕⁻ b x) := by
  set Hp : R3 → ℂ := fun ξ => psi1 (ν⁻¹ * inner ℝ F.e1 ξ) * H ξ with hHp_def
  set Hq : R3 → ℂ := fun ξ => (1 - psi1 (ν⁻¹ * inner ℝ F.e1 ξ)) * H ξ with hHq_def
  have hcont : Continuous fun ξ : R3 => psi1 (ν⁻¹ * inner ℝ F.e1 ξ) :=
    continuous_psi1.comp (continuous_const.mul (continuous_const.inner continuous_id))
  have hIp : Integrable Hp :=
    hH.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_psi1_le _)
  have hIq : Integrable Hq :=
    hH.bdd_mul (c := 2) (continuous_const.sub hcont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (norm_sub_le _ _).trans (by
        rw [norm_one]; linarith [norm_psi1_le (ν⁻¹ * inner ℝ F.e1 ‹R3›)]))
  have hsplit : H = Hp + Hq := by funext ξ; simp only [Pi.add_apply, hHp_def, hHq_def]; ring
  have hF : 𝓕⁻ H = 𝓕⁻ Hp + 𝓕⁻ Hq := by rw [hsplit]; exact fourierInv_add_of_integrable hIp hIq
  have hf2 := memLp_fourierInv_two ha ha2
  have hg2 := memLp_fourierInv_two hb hb2
  have hzero : ∫ x, 𝓕⁻ Hq x * 𝓕⁻ a x * conj (𝓕⁻ b x) = 0 := by
    refine integral_fourierInv_triple_eq_zero hIq ha haK hb hb2 fun η ζ hη hζ => ?_
    have h1 := two_pi_abs_inner_e1_le F (haS η hη)
    have h2 := two_pi_abs_inner_e1_le F (hbT ζ hζ)
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hd : |inner ℝ F.e1 (ζ - η)| ≤ ν := by
      rw [inner_sub_right]
      have h3 : 2 * Real.pi * |inner ℝ F.e1 ζ - inner ℝ F.e1 η| ≤ 2 * ν := by
        have := abs_sub (inner ℝ F.e1 ζ) (inner ℝ F.e1 η)
        nlinarith [Real.pi_pos]
      by_contra hc
      push Not at hc
      nlinarith
    have hy : |ν⁻¹ * inner ℝ F.e1 (ζ - η)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hν), inv_mul_le_iff₀ hν, mul_one]; exact hd
    simp only [hHq_def, psi1_eq_one hy, sub_self, zero_mul]
  rw [hF]
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_triple hIp hf2 hg2) (by
    simpa [mul_assoc] using integrable_triple hIq hf2 hg2), hzero, add_zero]

/-! ### K1b: pair weights that keep `ν` (`(λ/ν)` in place of MS2's `λ`) -/

/-- Case 1 (`λ² > μτ`) with the weight `(λ/ν)^{1-2a}`. -/
theorem case1_pair_le_avg {a C τ lam ν : ℝ} (ha2 : a ≤ 1 / 2) (hC : 0 ≤ C)
    (hτ : 0 < τ) (hlam : 0 < lam) (hν0 : 0 < ν) (k : ℕ)
    (hcase : ν * (1 / 2) ^ k * τ < lam ^ 2) :
    τ * (C * (ν * (1 / 2) ^ k / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ) ≤
      (2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ)) * ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k *
        (lam / ν) ^ (1 - 2 * a) := by
  set μ := ν * (1 / 2) ^ k with hμ_def
  have hμ : 0 < μ := by positivity
  have hA : (C * (μ / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) = C ^ (1 / 6 : ℝ) * (μ / τ) ^ a := by
    rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hB : (2 / (τ * ν)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  rw [hA, hB]
  have hW : τ * (μ / τ) ^ a * (τ * ν) ^ (-(1 / 2) : ℝ) ≤
      ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k * (lam / ν) ^ (1 - 2 * a) := by
    have hLμ : Real.log μ = Real.log ν - k * Real.log 2 := by
      rw [hμ_def, Real.log_mul hν0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
      ring
    have hcase' : Real.log μ + Real.log τ < 2 * Real.log lam := by
      have := Real.log_lt_log (by positivity) hcase
      rw [Real.log_mul hμ.ne' hτ.ne', Real.log_pow] at this
      push_cast at this; linarith
    have e1 : τ * (μ / τ) ^ a * (τ * ν) ^ (-(1 / 2) : ℝ) =
        Real.exp (Real.log τ + a * (Real.log μ - Real.log τ) -
          (1 / 2) * (Real.log τ + Real.log ν)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
        Real.log_div hμ.ne' hτ.ne', Real.log_mul hτ.ne' hν0.ne',
        show τ = Real.exp (Real.log τ) from (Real.exp_log hτ).symm]
      rw [Real.log_exp, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have e2 : ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k * (lam / ν) ^ (1 - 2 * a) =
        Real.exp (-(k * (2 * a - 1 / 2) * Real.log 2) +
          (1 - 2 * a) * (Real.log lam - Real.log ν)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (div_pos hlam hν0), ← Real.exp_add, one_div, Real.log_inv,
        Real.log_div hlam.ne' hν0.ne']
      congr 1; ring
    rw [e1, e2]
    refine Real.exp_le_exp.2 ?_
    rw [hLμ] at hcase' ⊢
    have h12 : 0 ≤ 1 / 2 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hcase'.le h12]
  have hc0 : 0 ≤ 2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ) := by positivity
  calc τ * (C ^ (1 / 6 : ℝ) * (μ / τ) ^ a) * (2 ^ (1 / 2 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ))
      = (2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ)) *
          (τ * (μ / τ) ^ a * (τ * ν) ^ (-(1 / 2) : ℝ)) := by ring
    _ ≤ _ := by rw [mul_assoc _ (_ ^ k)]; exact mul_le_mul_of_nonneg_left hW hc0

/-- Case 2 (`λ² ≤ μτ`) with the weight `(λ/ν)^{1/3}`. -/
theorem case2_pair_le_avg {C τ lam ν : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hlam : 0 < lam)
    (hν0 : 0 < ν) (k : ℕ) :
    τ * (C * lam ^ (1 / 3 : ℝ) * (ν * (1 / 2) ^ k) ^ (2 / 3 : ℝ)) *
        ((2 / (τ * (ν * (1 / 2) ^ k))) ^ (1 / 2 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ)) ≤
      (2 * C) * ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k * (lam / ν) ^ (1 / 3 : ℝ) := by
  set μ := ν * (1 / 2) ^ k with hμ_def
  have hμ : 0 < μ := by positivity
  have hB1 : (2 / (τ * μ)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * (τ * μ) ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.2 (mul_pos hτ hμ).le),
      Real.inv_rpow (mul_pos hτ hμ).le, ← Real.rpow_neg (mul_pos hτ hμ).le]
  have hB2 : (2 / (τ * ν)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.2 (mul_pos hτ hν0).le),
      Real.inv_rpow (mul_pos hτ hν0).le, ← Real.rpow_neg (mul_pos hτ hν0).le]
  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hB : (2 / (τ * μ)) ^ (1 / 2 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ) =
      2 * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)) := by
    rw [hB1, hB2]
    linear_combination ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)) * h2
  rw [hB]
  have hW : lam ^ (1 / 3 : ℝ) *
      (τ * μ ^ (2 / 3 : ℝ) * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ))) ≤
      ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k * (lam / ν) ^ (1 / 3 : ℝ) := by
    have hLμ : Real.log μ = Real.log ν - k * Real.log 2 := by
      rw [hμ_def, Real.log_mul hν0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
      ring
    have e1 : lam ^ (1 / 3 : ℝ) *
        (τ * μ ^ (2 / 3 : ℝ) * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ))) =
        Real.exp ((1 / 3) * Real.log lam + (Real.log τ + (2 / 3) * Real.log μ -
          (1 / 2) * (Real.log τ + Real.log μ) - (1 / 2) * (Real.log τ + Real.log ν))) := by
      rw [Real.rpow_def_of_pos hlam, Real.rpow_def_of_pos hμ, Real.rpow_def_of_pos (by positivity),
        Real.rpow_def_of_pos (by positivity), Real.log_mul hτ.ne' hμ.ne',
        Real.log_mul hτ.ne' hν0.ne', show τ = Real.exp (Real.log τ) from (Real.exp_log hτ).symm]
      rw [Real.log_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have e2 : ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k * (lam / ν) ^ (1 / 3 : ℝ) =
        Real.exp (-(k * (1 / 6) * Real.log 2) + (1 / 3) * (Real.log lam - Real.log ν)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (div_pos hlam hν0), ← Real.exp_add, one_div, Real.log_inv,
        Real.log_div hlam.ne' hν0.ne']
      congr 1; ring
    rw [e1, e2]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    rw [hLμ]; ring
  calc τ * (C * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) *
        (2 * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)))
      = (2 * C) * (lam ^ (1 / 3 : ℝ) *
          (τ * μ ^ (2 / 3 : ℝ) * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)))) := by
        ring
    _ ≤ (2 * C) * (((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k * (lam / ν) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
