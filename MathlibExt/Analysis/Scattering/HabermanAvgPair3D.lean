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

/-! ### K1c: the sum over modulation pairs, with the slab projection of the higher level -/

/-- `P^{e₁}_{≤ν}` on the Fourier side. -/
def slabH (F : HabFrame) (ν : ℝ) (H : R3 → ℂ) : R3 → ℂ :=
  fun ξ => psi1 (ν⁻¹ * inner ℝ F.e1 ξ) * H ξ

theorem integrable_slabH (F : HabFrame) (ν : ℝ) {H : R3 → ℂ} (hH : Integrable H) :
    Integrable (slabH F ν H) :=
  hH.bdd_mul (c := 1) ((continuous_psi1.comp (continuous_const.mul
    (continuous_const.inner continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => norm_psi1_le _)

theorem slabH_supp (F : HabFrame) (ν : ℝ) {H : R3 → ℂ} {lam : ℝ}
    (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) : ∀ ξ, 2 * lam < ‖ξ‖ → slabH F ν H ξ = 0 :=
  fun ξ h => by simp [slabH, hHs ξ h]

/-- The per-level weight `pairConst · ((λ/ν)^{1-2a} + (λ/ν)^{1/3})`. -/
def slabW (a K6 Cs lam ν : ℝ) : ℝ :=
  pairConst K6 Cs * ((lam / ν) ^ (1 - 2 * a) + (lam / ν) ^ (1 / 3 : ℝ))

theorem le_rpow_sum_cube (s : Finset ℕ) (x : ℕ → ℝ≥0∞) {j : ℕ} (hj : j ∈ s) :
    x j ≤ (∑ i ∈ s, x i ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
  have h : x j = (x j ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [← ENNReal.rpow_mul]; norm_num
  rw [h]
  exact ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun i => x i ^ (3 : ℝ))
    (fun _ _ => zero_le) hj) (by norm_num)

/-- **K1c**: Lemma U1(i) for one piece, every frame, with the potential of each pair replaced by
its slab projection at the higher level: `τ |⟨A L u, L v⟩| ≤ 2 (1-r)⁻¹ Z^{1/3} X^½ X^½`,
`Z = Σ_{j ≤ J₀} (w_j ‖P^{e₁}_{≤ν_j} A‖₃)³`, `ν_j = habLev τ j`. -/
theorem habU1i_slab {a C Cs τ lam : ℝ} (hg : HabShellGain a C) (ha14 : 1 / 4 < a)
    (ha2 : a ≤ 1 / 2) (hC : 0 ≤ C) (hs : HabSectorPair Cs) (hCs : 0 ≤ Cs) (hτ8 : 8 ≤ τ)
    (hlam : 0 < lam) (F : HabFrame) {H : R3 → ℂ} (hH : Integrable H)
    (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) {J0 : ℕ} (hJ1 : 1 ≤ habLev τ J0)
    (hJ2 : habLev τ J0 ≤ 2) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
        (∑ j ∈ Finset.range (J0 + 1), (ENNReal.ofReal (slabW a (pieceK6 a C) Cs lam
          (habLev τ j)) * eLpNorm (𝓕⁻ (slabH F (habLev τ j) H)) 3 volume) ^ (3 : ℝ)) ^
            (1 / 3 : ℝ) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hτ : 0 < τ := by linarith
  have ha0 : 0 < a := by linarith
  set n := J0 + 1
  set S : ℕ → Set R3 := habPieceSet τ F J0
  set Pu : ℕ → R3 → ℂ := fun i => 𝓕⁻ ((S i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))
  set Pv : ℕ → R3 → ℂ := fun i => 𝓕⁻ ((S i).indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))
  set Xu : ℕ → ℝ≥0∞ := fun i => habXHat τ F (1 / 2) ((S i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))
  set Xv : ℕ → ℝ≥0∞ := fun i => habXHat τ F (1 / 2) ((S i).indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))
  set A := 𝓕⁻ H
  set K6 := pieceK6 a C
  have hK6 : 0 ≤ K6 := by
    have hC6 : 0 ≤ C ^ (1 / 6 : ℝ) := Real.rpow_nonneg hC _
    have hr1 : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha0
    exact add_nonneg hC6 (add_nonneg (mul_nonneg hC6 (inv_nonneg.2 (by linarith)))
      (by positivity))
  set r := pairRatio a
  have hr0 : 0 ≤ r := by unfold r pairRatio; positivity
  have hr1 : r < 1 := pairRatio_lt_one ha14
  set N : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (slabW a K6 Cs lam (habLev τ j)) *
    eLpNorm (𝓕⁻ (slabH F (habLev τ j) H)) 3 volume
  set Z := (∑ j ∈ Finset.range n, N j ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
  have hlev1 : ∀ i, i ≤ J0 → 1 ≤ habLev τ i := fun i hi => hJ1.trans (habLev_antitone hτ hi)
  have hSm : ∀ i, MeasurableSet (S i) := measurableSet_habPieceSet τ F J0
  have hLu : habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) = ∑ i ∈ Finset.range n, Pu i :=
    habLowPart_eq_pieces τ F u J0
  have hLv : habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) = ∑ i ∈ Finset.range n, Pv i :=
    habLowPart_eq_pieces τ F v J0
  have hU2 : ∀ (w : 𝓢(R3, ℂ)) i, MemLp (𝓕⁻ ((S i).indicator ⇑(𝓕 w : 𝓢(R3, ℂ)))) 2 :=
    fun w i => memLp_fourierInv_two ((𝓕 w : 𝓢(R3, ℂ)).integrable.indicator (hSm i))
      (((𝓕 w : 𝓢(R3, ℂ)).memLp 2).indicator (hSm i).nullMeasurableSet)
  have hI : ∀ i i', Integrable (fun x => A x * Pu i x * conj (Pv i' x)) := fun i i' =>
    integrable_triple hH (hU2 u i) (hU2 v i')
  have hint : ∫ x, A x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
      conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x) =
      ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, ∫ x, A x * Pu i x * conj (Pv i' x) := by
    have hpt : (fun x => A x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)) =
        fun x => ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, A x * Pu i x * conj (Pv i' x) := by
      funext x
      rw [hLu, hLv, Finset.sum_apply, Finset.sum_apply, map_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hpt, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hI i i']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => hI i i']
  -- the slab projection at the higher level
  have hslab : ∀ i ∈ Finset.range n, ∀ i' ∈ Finset.range n,
      ∫ x, A x * Pu i x * conj (Pv i' x) =
        ∫ x, 𝓕⁻ (slabH F (habLev τ (min i i')) H) x * Pu i x * conj (Pv i' x) := by
    intro i hi i' hi'
    have hiJ : i ≤ J0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi'J : i' ≤ J0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
    set ν := habLev τ (min i i')
    have hν : 0 < ν := habLev_pos hτ _
    refine integral_pair_slab_eq (τ := τ) hν le_rfl F hH
      ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator (hSm i))
      (K := SchwartzMap.seminorm ℝ 0 0 (𝓕 u : 𝓢(R3, ℂ)))
      (fun ξ => (norm_indicator_le_norm_self _ ξ).trans (SchwartzMap.norm_le_seminorm ℝ _ ξ))
      (((𝓕 u : 𝓢(R3, ℂ)).memLp 2).indicator (hSm i).nullMeasurableSet)
      ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator (hSm i'))
      (((𝓕 v : 𝓢(R3, ℂ)).memLp 2).indicator (hSm i').nullMeasurableSet) ?_ ?_
    · intro η hη
      exact (habPieceSet_subset_band τ F hiJ (Set.mem_of_indicator_ne_zero hη)).trans
        (habLev_antitone hτ (min_le_left i i'))
    · intro ζ hζ
      exact (habPieceSet_subset_band τ F hi'J (Set.mem_of_indicator_ne_zero hζ)).trans
        (habLev_antitone hτ (min_le_right i i'))
  -- one pair
  have hpair : ∀ i ∈ Finset.range n, ∀ i' ∈ Finset.range n,
      ENNReal.ofReal τ * ‖∫ x, A x * Pu i x * conj (Pv i' x)‖ₑ ≤
        Z * ((if i' ≤ i then ENNReal.ofReal r ^ (i - i')
          else ENNReal.ofReal r ^ (i' - i)) * Xu i ^ (1 / 2 : ℝ) * Xv i' ^ (1 / 2 : ℝ)) := by
    intro i hi i' hi'
    have hiJ : i ≤ J0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi'J : i' ≤ J0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
    rw [hslab i hi i' hi']
    have hZ : ∀ j ∈ Finset.range n, N j ≤ Z := fun j hj => le_rpow_sum_cube _ N hj
    have hW : ∀ ν, 0 < ν → 0 ≤ slabW a K6 Cs lam ν := fun ν hν => by
      unfold slabW pairConst
      exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) hK6) (by linarith)) (by positivity)
    split_ifs with hii
    · obtain ⟨k, rfl⟩ : ∃ k, i = i' + k := ⟨i - i', by omega⟩
      have hm : min (i' + k) i' = i' := by omega
      rw [hm]
      have h := habPair_lower_le_avg ha2 hK6 hCs hτ hlam (hlev1 i' hi'J) (habLev_add τ i' k)
        (eight_habLev_le hτ _) hs F (integrable_slabH F (habLev τ i') hH)
        (slabH_supp F (habLev τ i') hHs) (hSm _) (hSm i') (habPieceSet_subset_band τ F hiJ)
        (habPieceSet_subset_low hτ F J0 i') u v
        (habPiece_six_le hg ha0 ha2 hC hτ F u hiJ hJ1 hJ2) (habPiece_two_le hτ F u hiJ hJ2)
        (habPiece_two_le hτ F v hi'J hJ2)
      refine h.trans ?_
      rw [Nat.add_sub_cancel_left, show pairConst K6 Cs * r ^ k *
          ((lam / habLev τ i') ^ (1 - 2 * a) + (lam / habLev τ i') ^ (1 / 3 : ℝ)) =
          slabW a K6 Cs lam (habLev τ i') * r ^ k by simp only [slabW]; ring,
        ENNReal.ofReal_mul (hW _ (habLev_pos hτ _)), ENNReal.ofReal_pow hr0]
      calc _ = N i' * (ENNReal.ofReal r ^ k * Xu (i' + k) ^ (1 / 2 : ℝ) *
            Xv i' ^ (1 / 2 : ℝ)) := by simp only [N, Xu, Xv]; ring
        _ ≤ _ := mul_le_mul' (hZ i' hi') le_rfl
    · obtain ⟨k, rfl⟩ : ∃ k, i' = i + k := ⟨i' - i, by omega⟩
      have hm : min i (i + k) = i := by omega
      rw [hm]
      have h := habPair_upper_le_avg ha2 hK6 hCs hτ hlam (hlev1 i hiJ) (habLev_add τ i k)
        (eight_habLev_le hτ _) hs F (integrable_slabH F (habLev τ i) hH)
        (slabH_supp F (habLev τ i) hHs) (hSm i) (hSm _) (habPieceSet_subset_band τ F hi'J)
        (habPieceSet_subset_low hτ F J0 i) u v
        (habPiece_six_le hg ha0 ha2 hC hτ F v hi'J hJ1 hJ2) (habPiece_two_le hτ F v hi'J hJ2)
        (habPiece_two_le hτ F u hiJ hJ2)
      refine h.trans ?_
      rw [Nat.add_sub_cancel_left, show pairConst K6 Cs * r ^ k *
          ((lam / habLev τ i) ^ (1 - 2 * a) + (lam / habLev τ i) ^ (1 / 3 : ℝ)) =
          slabW a K6 Cs lam (habLev τ i) * r ^ k by simp only [slabW]; ring,
        ENNReal.ofReal_mul (hW _ (habLev_pos hτ _)), ENNReal.ofReal_pow hr0]
      calc _ = N i * (ENNReal.ofReal r ^ k * Xu i ^ (1 / 2 : ℝ) *
            Xv (i + k) ^ (1 / 2 : ℝ)) := by simp only [N, Xu, Xv]; ring
        _ ≤ _ := mul_le_mul' (hZ i hi) le_rfl
  -- Schur
  have hsch := finite_schur (r := ENNReal.ofReal r) (fun i => Xu i ^ (1 / 2 : ℝ))
    (fun i => Xv i ^ (1 / 2 : ℝ)) n
  have hsq : ∀ (X : ℕ → ℝ≥0∞) i, (X i ^ (1 / 2 : ℝ)) ^ 2 = X i := fun X i => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simp only [hsq] at hsch
  have hgeom : (1 - ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_inv_of_pos (by linarith)]
  have hXu := sum_habPieceX_le hτ F u J0
  have hXv := sum_habPieceX_le hτ F v J0
  rw [hint]
  calc ENNReal.ofReal τ * ‖∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n,
        ∫ x, A x * Pu i x * conj (Pv i' x)‖ₑ
      ≤ ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n,
          ENNReal.ofReal τ * ‖∫ x, A x * Pu i x * conj (Pv i' x)‖ₑ := by
        refine (mul_le_mul' le_rfl ((eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => eNorm_sum_le _ _))).trans (le_of_eq ?_)
        simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, Z *
          ((if i' ≤ i then ENNReal.ofReal r ^ (i - i') else ENNReal.ofReal r ^ (i' - i)) *
            Xu i ^ (1 / 2 : ℝ) * Xv i' ^ (1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' => hpair i hi i' hi'
    _ = Z * ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n,
          (if i' ≤ i then ENNReal.ofReal r ^ (i - i') else ENNReal.ofReal r ^ (i' - i)) *
            Xu i ^ (1 / 2 : ℝ) * Xv i' ^ (1 / 2 : ℝ) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ ≤ Z * (2 * ENNReal.ofReal (1 - r)⁻¹ *
          habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul' le_rfl (hsch.trans ?_)
        rw [hgeom]
        gcongr
    _ = _ := by ring

/-! ### K1d: the sphere average of the pair sum -/

/-- The pair-sum weight of K1c as a function of the direction `ω = e₁` on the sphere. -/
def zSum (a K6 Cs τ lam : ℝ) (J0 : ℕ) (A : R3 → ℂ) (ω : Metric.sphere (0 : R3) 1) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (J0 + 1), (ENNReal.ofReal (slabW a K6 Cs lam (habLev τ j)) *
    eLpNorm (avgOp (slabM (habLev τ j) lam) ω A) 3 volume) ^ (3 : ℝ)

/-- The direction `e₁` of a frame, as a point of the sphere. -/
def frameDir (F : HabFrame) : Metric.sphere (0 : R3) 1 :=
  ⟨F.e1, by simp [F.norm_e1]⟩

/-- Bridge: for the dyadic piece `H = pieceH A k`, `λ = 2^{k+1}`, the slab projection of K1c is
the averaging operator of K0 at `ω = e₁`. -/
theorem fourierInv_slabH_pieceH (F : HabFrame) (ν : ℝ) (A : R3 → ℂ) (k : ℕ) :
    𝓕⁻ (slabH F ν (pieceH A k)) = avgOp (slabM ν (2 ^ (k + 1))) (frameDir F) A := by
  unfold avgOp
  congr 1
  funext ξ
  simp only [slabH, pieceH, slabM, frameDir]
  ring

theorem integrable_pieceH (A : R3 → ℂ) (hA : Integrable A) (k : ℕ) : Integrable (pieceH A k) :=
  integrable_piece (by positivity : (0 : ℝ) < 2 ^ (k + 1)) dBump hA

theorem pieceH_supp (A : R3 → ℂ) (k : ℕ) :
    ∀ ξ, 2 * (2 : ℝ) ^ (k + 1) < ‖ξ‖ → pieceH A k ξ = 0 := fun ξ hξ => by
  have hN : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  simp only [pieceH]
  rw [dBumpF_eq_zero, zero_mul]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, le_inv_mul_iff₀ hN]
  linarith

/-- K1c and the bridge: the frame's pair-sum weight is `zSum` at `e₁`. -/
theorem habU1i_piece_zSum {a C Cs τ : ℝ} (hg : HabShellGain a C) (ha14 : 1 / 4 < a)
    (ha2 : a ≤ 1 / 2) (hC : 0 ≤ C) (hs : HabSectorPair Cs) (hCs : 0 ≤ Cs) (hτ8 : 8 ≤ τ)
    (F : HabFrame) {A : R3 → ℂ} (hA : Integrable A) (k : ℕ) {J0 : ℕ}
    (hJ1 : 1 ≤ habLev τ J0) (hJ2 : habLev τ J0 ≤ 2) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ (pieceH A k) x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
        zSum a (pieceK6 a C) Cs τ (2 ^ (k + 1)) J0 A (frameDir F) ^ (1 / 3 : ℝ) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have h := habU1i_slab hg ha14 ha2 hC hs hCs hτ8 (by positivity) F
    (integrable_pieceH A hA k) (pieceH_supp A k) hJ1 hJ2 u v
  simpa only [fourierInv_slabH_pieceH, zSum] using h

theorem eLpNorm_three_eq {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 3 volume = (∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]; norm_num

theorem eLpNorm_three_rpow {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 3 volume ^ (3 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
  rw [eLpNorm_three_eq hf, ← ENNReal.rpow_mul]; norm_num

theorem aestronglyMeasurable_avgOp_slabM {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {f : R3 → ℂ} (hf : Integrable f) (ω : Metric.sphere (0 : R3) 1) :
    AEStronglyMeasurable (avgOp (slabM ν lam) ω f) volume :=
  (((avgMult_slabM hν hlam).stronglyMeasurable_avgOp hf).comp_measurable
    measurable_prodMk_left).aestronglyMeasurable

theorem lintegral_avgOp_slabM_sph {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {f : R3 → ℂ}
    (hfm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ ω, eLpNorm (avgOp (slabM ν lam) ω f) 3 volume ^ (3 : ℝ) ∂sph ≤
      24 * ENNReal.ofReal (96 * ν / lam) * ENNReal.ofReal (kapB * annB + 1) *
        ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
  have hsm := (avgMult_slabM hν hlam).stronglyMeasurable_avgOp hf
  simp_rw [eLpNorm_three_rpow (aestronglyMeasurable_avgOp_slabM hν hlam hf _)]
  rw [← lintegral_prod _ (hsm.measurable.eNorm.pow_const _).aemeasurable]
  exact avg_lineProj_three_le hν hlam hfm hf hf2

theorem measurable_eLpNorm_avgOp_slabM {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {f : R3 → ℂ} (hf : Integrable f) :
    Measurable fun ω : Metric.sphere (0 : R3) 1 => eLpNorm (avgOp (slabM ν lam) ω f) 3 volume := by
  have hsm := (avgMult_slabM hν hlam).stronglyMeasurable_avgOp hf
  simp_rw [eLpNorm_three_eq (aestronglyMeasurable_avgOp_slabM hν hlam hf _)]
  exact ((hsm.measurable.eNorm.pow_const _).lintegral_prod_right').pow_const _

theorem cube_add_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : (p + q) ^ 3 ≤ 4 * (p ^ 3 + q ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg hp hq) (sq_nonneg (p - q))]

/-- The weight bound: `w³ · ν/λ ≤ 4 pc³ (max 1 λ^{2-6a} + 1)` for `ν ≥ 1`, `a ≤ 1/3`. -/
theorem slabW_cube_le {a K6 Cs lam ν : ℝ} (ha3 : a ≤ 1 / 3) (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs)
    (hlam : 0 < lam) (hν : 1 ≤ ν) :
    slabW a K6 Cs lam ν ^ 3 * (ν / lam) ≤
      4 * pairConst K6 Cs ^ 3 * (max 1 lam ^ (2 - 6 * a) + 1) := by
  have hν0 : 0 < ν := by linarith
  set x := lam / ν with hx
  have hx0 : 0 < x := div_pos hlam hν0
  have hpc : 0 ≤ pairConst K6 Cs := by
    unfold pairConst; exact add_nonneg (mul_nonneg (by positivity) hK6) (by linarith)
  have hp := Real.rpow_nonneg hx0.le (1 - 2 * a)
  have hq := Real.rpow_nonneg hx0.le (1 / 3 : ℝ)
  have hinv : ν / lam = x⁻¹ := by rw [hx, inv_div]
  have hp3 : (x ^ (1 - 2 * a)) ^ 3 * x⁻¹ = x ^ (2 - 6 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
    norm_num; ring_nf
  have hq3 : (x ^ (1 / 3 : ℝ)) ^ 3 * x⁻¹ = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num; exact mul_inv_cancel₀ hx0.ne'
  have hxm : x ^ (2 - 6 * a) ≤ max 1 lam ^ (2 - 6 * a) := by
    refine Real.rpow_le_rpow hx0.le ?_ (by linarith)
    calc x ≤ lam := div_le_self hlam.le hν
      _ ≤ max 1 lam := le_max_right _ _
  unfold slabW
  rw [hinv, mul_pow]
  calc pairConst K6 Cs ^ 3 * (x ^ (1 - 2 * a) + x ^ (1 / 3 : ℝ)) ^ 3 * x⁻¹
      ≤ pairConst K6 Cs ^ 3 * (4 * ((x ^ (1 - 2 * a)) ^ 3 + (x ^ (1 / 3 : ℝ)) ^ 3)) * x⁻¹ := by
        gcongr; exact cube_add_le hp hq
    _ = 4 * pairConst K6 Cs ^ 3 * ((x ^ (1 - 2 * a)) ^ 3 * x⁻¹ + (x ^ (1 / 3 : ℝ)) ^ 3 * x⁻¹) := by
        ring
    _ ≤ _ := by rw [hp3, hq3]; gcongr

/-- The averaged constant. -/
def zConst (a K6 Cs lam : ℝ) : ℝ :=
  24 * 96 * (kapB * annB + 1) * (4 * pairConst K6 Cs ^ 3 * (max 1 lam ^ (2 - 6 * a) + 1))

/-- **K1d**: the sphere average of the pair-sum weight,
`∫_{S²} zSum dσ ≤ (J₀+1) · zConst · ‖A‖₃³`, with `zConst ≲ max(1,λ)^{2-6a}`. -/
theorem lintegral_zSum_le {a K6 Cs τ lam : ℝ} (ha3 : a ≤ 1 / 3) (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs)
    (hτ : 0 < τ) (hlam : 0 < lam) {J0 : ℕ} (hJ1 : 1 ≤ habLev τ J0) {A : R3 → ℂ}
    (hAm : Measurable A) (hA : Integrable A) (hA2 : MemLp A 2) :
    ∫⁻ ω, zSum a K6 Cs τ lam J0 A ω ∂sph ≤
      (J0 + 1 : ℕ) * ENNReal.ofReal (zConst a K6 Cs lam) * ∫⁻ x, ‖A x‖ₑ ^ (3 : ℝ) := by
  set I := ∫⁻ x, ‖A x‖ₑ ^ (3 : ℝ)
  have hterm : ∀ j ∈ Finset.range (J0 + 1),
      ∫⁻ ω, (ENNReal.ofReal (slabW a K6 Cs lam (habLev τ j)) *
        eLpNorm (avgOp (slabM (habLev τ j) lam) ω A) 3 volume) ^ (3 : ℝ) ∂sph ≤
      ENNReal.ofReal (zConst a K6 Cs lam) * I := by
    intro j hj
    have hjJ : j ≤ J0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    set ν := habLev τ j
    have hν1 : 1 ≤ ν := hJ1.trans (habLev_antitone hτ hjJ)
    have hν0 : 0 < ν := by linarith
    set w := slabW a K6 Cs lam ν
    have hw : 0 ≤ w := by
      unfold w slabW pairConst
      exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) hK6) (by linarith)) (by positivity)
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    rw [lintegral_const_mul' _ _ (by simp)]
    calc ENNReal.ofReal w ^ (3 : ℝ) *
          ∫⁻ ω, eLpNorm (avgOp (slabM ν lam) ω A) 3 volume ^ (3 : ℝ) ∂sph
        ≤ ENNReal.ofReal w ^ (3 : ℝ) * (24 * ENNReal.ofReal (96 * ν / lam) *
            ENNReal.ofReal (kapB * annB + 1) * I) :=
          mul_le_mul' le_rfl (lintegral_avgOp_slabM_sph hν0 hlam hAm hA hA2)
      _ = ENNReal.ofReal (w ^ (3 : ℝ) * (24 * (96 * ν / lam) * (kapB * annB + 1))) * I := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hw _), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg hw (by norm_num),
            ENNReal.ofReal_ofNat]
          ring
      _ ≤ ENNReal.ofReal (zConst a K6 Cs lam) * I := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hk : 0 ≤ kapB * annB + 1 := by linarith [mul_nonneg kapB_nonneg annB_nonneg]
          have h3 := slabW_cube_le ha3 hK6 hCs hlam hν1
          rw [show w ^ (3 : ℝ) = w ^ 3 by exact_mod_cast Real.rpow_natCast w 3]
          calc w ^ 3 * (24 * (96 * ν / lam) * (kapB * annB + 1))
              = (w ^ 3 * (ν / lam)) * (24 * 96 * (kapB * annB + 1)) := by ring
            _ ≤ (4 * pairConst K6 Cs ^ 3 * (max 1 lam ^ (2 - 6 * a) + 1)) *
                (24 * 96 * (kapB * annB + 1)) := mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = _ := by unfold zConst; ring
  unfold zSum
  rw [lintegral_finsetSum']
  · calc ∑ j ∈ Finset.range (J0 + 1), _ ≤
          ∑ j ∈ Finset.range (J0 + 1), ENNReal.ofReal (zConst a K6 Cs lam) * I :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  · intro j _
    exact ((measurable_eLpNorm_avgOp_slabM (habLev_pos hτ j) hlam hA).const_mul _).pow_const _
      |>.aemeasurable

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
