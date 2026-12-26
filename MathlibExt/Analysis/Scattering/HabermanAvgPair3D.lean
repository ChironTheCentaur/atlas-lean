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

/-! ### K1b: the pair lemmas with the `(λ/ν)` weights (MS2's `habPair_*_le`, re-run) -/

/-- **One pair of pieces** (`u`-piece `f` at the lower level `μ = ν 2^{-k}`, `v`-piece `g` at
level `ν ≥ 1`), from the piece facts: `L⁶` gain and `L²` weight for `f`, `L²` weight for `g`.
Case 1 (`λ² > μτ`) by Hölder, case 2 (`λ² ≤ μτ`) by `HabSectorPair`. -/
theorem habPair_lower_le_avg {a K6 Cs τ lam μ ν : ℝ} {k : ℕ} (ha2 : a ≤ 1 / 2)
    (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hlam : 0 < lam) (hν1 : 1 ≤ ν)
    (hμ : μ = ν * (1 / 2) ^ k) (h8 : 8 * μ ≤ τ) (hs : HabSectorPair Cs) (F : HabFrame)
    {H : R3 → ℂ} (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    {S T : Set R3} (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hSb : S ⊆ {ξ | habMod τ F (freq ξ) ≤ μ}) (hTl : T ⊆ habLow τ F) (u v : 𝓢(R3, ℂ))
    (h6 : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal (K6 * (μ / τ) ^ a) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2S : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2T : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)‖ₑ ≤
      ENNReal.ofReal (pairConst K6 Cs * pairRatio a ^ k *
          ((lam / ν) ^ (1 - 2 * a) + (lam / ν) ^ (1 / 3 : ℝ))) * eLpNorm (𝓕⁻ H) 3 volume *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) := by
  set f := 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))
  set g := 𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))
  set XS := habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))
  set XT := habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))
  set NA := eLpNorm (𝓕⁻ H) 3 volume
  have hν0 : 0 < ν := by linarith
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  set W := pairConst K6 Cs * pairRatio a ^ k * ((lam / ν) ^ (1 - 2 * a) + (lam / ν) ^ (1 / 3 : ℝ))
  have hr0 : 0 ≤ pairRatio a := by unfold pairRatio; positivity
  have hW1 : 2 ^ (1 / 2 : ℝ) * K6 * ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k * (lam / ν) ^ (1 - 2 * a) ≤
      W := by
    have h1 := pow_le_pairRatio_pow (a := a) (min_le_left _ _) k
    simp only [W, pairConst]
    have : 0 ≤ 2 * Cs * pairRatio a ^ k * ((lam / ν) ^ (1 - 2 * a) + (lam / ν) ^ (1 / 3 : ℝ)) := by
      positivity
    have h2 : 0 ≤ 2 ^ (1 / 2 : ℝ) * K6 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, mul_nonneg (mul_nonneg h2 (by positivity :
      (0 : ℝ) ≤ pairRatio a ^ k)) (by positivity : (0 : ℝ) ≤ (lam / ν) ^ (1 / 3 : ℝ)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2)
        (by positivity : (0 : ℝ) ≤ (lam / ν) ^ (1 - 2 * a))]
  have hW2 : 2 * Cs * ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k * (lam / ν) ^ (1 / 3 : ℝ) ≤ W := by
    have h1 := pow_le_pairRatio_pow (a := a) (min_le_right _ _) k
    simp only [W, pairConst]
    have h2 : 0 ≤ 2 * Cs := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, mul_nonneg (mul_nonneg h2 (by positivity :
      (0 : ℝ) ≤ pairRatio a ^ k)) (by positivity : (0 : ℝ) ≤ (lam / ν) ^ (1 - 2 * a)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2)
        (by positivity : (0 : ℝ) ≤ (lam / ν) ^ (1 / 3 : ℝ)),
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) * K6)
        (by positivity : (0 : ℝ) ≤ pairRatio a ^ k))
        (by positivity : (0 : ℝ) ≤ (lam / ν) ^ (1 - 2 * a) + (lam / ν) ^ (1 / 3 : ℝ))]
  rcases lt_or_ge (μ * τ) (lam ^ 2) with hc | hc
  · -- case 1: Hölder `L³ × L⁶ × L²`
    have hAm : AEStronglyMeasurable (𝓕⁻ H) volume :=
      (continuous_fourierInv_of_integrable hH).aestronglyMeasurable
    have hfm : AEStronglyMeasurable f volume :=
      (continuous_fourierInv_of_integrable
        ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator hSm)).aestronglyMeasurable
    have hgm : AEStronglyMeasurable (fun x => conj (g x)) volume :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (continuous_fourierInv_of_integrable
          ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hTm)).aestronglyMeasurable
    have hH3 : ‖∫ x, 𝓕⁻ H x * f x * conj (g x)‖ₑ ≤
        NA * eLpNorm f 6 volume * eLpNorm g 2 volume := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      simp_rw [eNorm_mul]
      exact (lintegral_mul3_le hAm hfm hgm).trans_eq (by rw [eLpNorm_conj])
    have hp := case1_pair_le_avg ha2 (by positivity : (0 : ℝ) ≤ K6 ^ 6) hτ hlam hν0 k
      (by rw [← hμ]; exact hc)
    rw [sixth_root_mul hK6 (by positivity), ← hμ,
      show (K6 ^ 6) ^ (1 / 6 : ℝ) = K6 from by
        rw [show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.pow_rpow_inv_natCast hK6 (by norm_num)]] at hp
    have hq : 0 ≤ K6 * (μ / τ) ^ a := by positivity
    calc ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * f x * conj (g x)‖ₑ
        ≤ ENNReal.ofReal τ * (NA * (ENNReal.ofReal (K6 * (μ / τ) ^ a) * XS ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) * XT ^ (1 / 2 : ℝ))) :=
          mul_le_mul' le_rfl (hH3.trans (mul_le_mul' (mul_le_mul' le_rfl h6) h2T))
      _ = ENNReal.ofReal (τ * (K6 * (μ / τ) ^ a) * (2 / (τ * ν)) ^ (1 / 2 : ℝ)) * NA *
            XS ^ (1 / 2 : ℝ) * XT ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_mul (mul_nonneg hτ.le hq), ENNReal.ofReal_mul hτ.le]
          ring
      _ ≤ _ := by
          gcongr
          exact (by linarith [hp, hW1] : τ * (K6 * (μ / τ) ^ a) * (2 / (τ * ν)) ^ (1 / 2 : ℝ) ≤ W)
  · -- case 2: the sector bound
    have hp0 := hs τ lam μ F H S T u v hτ hlam hμ0 h8 hSm hTm hSb hTl hH hHs hc
    have hp := case2_pair_le_avg hCs hτ hlam hν0 k
    rw [← hμ] at hp
    calc ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * f x * conj (g x)‖ₑ
        ≤ ENNReal.ofReal τ * (ENNReal.ofReal (Cs * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) * NA *
            (ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) * XS ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) * XT ^ (1 / 2 : ℝ))) :=
          mul_le_mul' le_rfl (hp0.trans (mul_le_mul' (mul_le_mul' le_rfl h2S) h2T))
      _ = ENNReal.ofReal (τ * (Cs * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) *
            ((2 / (τ * μ)) ^ (1 / 2 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ))) * NA *
            XS ^ (1 / 2 : ℝ) * XT ^ (1 / 2 : ℝ) := by
          have hc1 : 0 ≤ Cs * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ) := by positivity
          have hP : 0 ≤ (2 / (τ * μ)) ^ (1 / 2 : ℝ) := by positivity
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_mul (mul_nonneg hτ.le hc1), ENNReal.ofReal_mul hτ.le,
            ENNReal.ofReal_mul hP]
          ring
      _ ≤ _ := by
          gcongr
          linarith [hp, hW2]

/-- **The swapped pair** (`u`-piece `f` at the higher level `ν`, `v`-piece `g` at `μ = ν 2^{-k}`):
by conjugation, `|∫ A f conj g| = |∫ conj A · g · conj f|`, and `conj A = 𝓕⁻(conj H(-·))` has the
same frequency support and `L³` norm. -/
theorem habPair_upper_le_avg {a K6 Cs τ lam μ ν : ℝ} {k : ℕ} (ha2 : a ≤ 1 / 2)
    (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hlam : 0 < lam) (hν1 : 1 ≤ ν)
    (hμ : μ = ν * (1 / 2) ^ k) (h8 : 8 * μ ≤ τ) (hs : HabSectorPair Cs) (F : HabFrame)
    {H : R3 → ℂ} (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    {S T : Set R3} (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hTb : T ⊆ {ξ | habMod τ F (freq ξ) ≤ μ}) (hSl : S ⊆ habLow τ F) (u v : 𝓢(R3, ℂ))
    (h6 : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal (K6 * (μ / τ) ^ a) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2T : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2S : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)‖ₑ ≤
      ENNReal.ofReal (pairConst K6 Cs * pairRatio a ^ k *
          ((lam / ν) ^ (1 - 2 * a) + (lam / ν) ^ (1 / 3 : ℝ))) * eLpNorm (𝓕⁻ H) 3 volume *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) := by
  set H' : R3 → ℂ := fun ξ => conj (H (-ξ))
  have hH' : Integrable H' := Complex.conjLIE.toContinuousLinearMap.integrable_comp hH.comp_neg
  have hH's : ∀ ξ, 2 * lam < ‖ξ‖ → H' ξ = 0 := fun ξ h => by
    simp only [H', hHs (-ξ) (by rwa [norm_neg]), map_zero]
  have hA' : 𝓕⁻ H' = fun x => conj (𝓕⁻ H x) := funext fun x => fourierInv_conj H x
  have key := habPair_lower_le_avg ha2 hK6 hCs hτ hlam hν1 hμ h8 hs F hH' hH's hTm hSm hTb hSl v u
    h6 h2T h2S
  have hint : ∫ x, 𝓕⁻ H' x * 𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x) =
      conj (∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)) := by
    rw [← integral_conj]
    congr 1; funext x
    rw [hA']; simp only [map_mul, Complex.conj_conj]; ring
  have hc : ∀ z : ℂ, ‖conj z‖ₑ = ‖z‖ₑ := fun z => by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  rw [hint, hc, hA', HabermanAveragedBourgain3D.eLpNorm_conj] at key
  calc _ ≤ _ := key
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
