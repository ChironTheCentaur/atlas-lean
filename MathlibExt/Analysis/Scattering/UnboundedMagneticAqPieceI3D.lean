/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

/-!
# Unbounded magnetic stability: piece `I` of Haberman's Lemma aq, on every frame

Haberman, arXiv 1512.01580, Lemma aq, piece `I` (`magnetic-paper.tex` l.743-752): the pairs
`(λ_k, μ_j)` with `μ_j ≥ A(λ_k, τ) = λ^{2-2ε} τ^{-1+2ε}`, amplitude `b_{≤N}`. After the Fourier-side
integration by parts each term is `∫ q_λ b_{≤N} conj(Q_μ v)` with `‖q_λ‖₃ ≲ λ^{1-t} M`; the `L²`
shell bound `‖Q_μ v‖₂ ≤ (2/(τμ))^{1/2} X^{1/2}` and the dyadic sums give the rate `τ^{-ε}`,
`0 < ε < t`. The bottom shell never enters `I` once `μ_J < A(1, τ)` (hypothesis `hJ`).
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate ContDiff

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D (slobNorm)
open Real Filter Topology LineDeriv

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Norms of the cuts -/

theorem eLpNorm_le_top_ball (p : ℝ≥0∞) {ρ : ℝ} {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hs : Function.support f ⊆ Metric.closedBall 0 ρ) (hρ : ρ ≤ 1) :
    eLpNorm f p volume ≤ volume (Metric.closedBall (0 : R3) 1) ^ (1 / p.toReal) *
      eLpNorm f ⊤ volume := by
  rw [← eLpNorm_restrict_eq_of_support_subset hf hs]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := ⊤) le_top hf.restrict).trans ?_
  rw [mul_comm]
  refine mul_le_mul' ?_ (eLpNorm_mono_measure _ Measure.restrict_le_self)
  rw [Measure.restrict_apply_univ, show (1 / (⊤ : ℝ≥0∞).toReal) = 0 by simp, sub_zero]
  exact ENNReal.rpow_le_rpow (measure_mono (Metric.closedBall_subset_closedBall hρ))
    (by positivity)

/-- The constant `‖𝓕⁻ lpBump‖₁` of the low cut. -/
def kLow : ℝ≥0∞ := ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ

theorem kLow_ne_top : kLow ≠ ⊤ := lintegral_fourierInv_lpBump_lt_top.ne

theorem enorm_lpLow_le {N : ℝ} (hN : 0 < N) {b : R3 → ℂ} (hb : Integrable b) (x : R3) :
    ‖lpLow N b x‖ₑ ≤ kLow * eLpNorm b ⊤ volume := by
  rw [lpLow_eq_conv hN hb, kLow, ← lintegral_lpKer hN]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_mul_const'' _ (integrable_lpKer hN).aemeasurable.eNorm]
  refine lintegral_mono_ae ?_
  have h := ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving.ae
    (ae_le_eLpNormEssSup (f := b) (μ := volume))
  filter_upwards [h] with z hz
  rw [eNorm_mul, eLpNorm_exponent_top]
  exact mul_le_mul' le_rfl hz
  exact hb.aestronglyMeasurable

/-- `‖b_{≤N}‖₆ ≤ C ‖b‖∞` for `b` supported in a ball of radius `≤ 1` (interpolation `L³`-`L∞`). -/
theorem eLpNorm_lpLow_six_le {N ρ : ℝ} (hN : 0 < N) (hρ : ρ ≤ 1) {b : R3 → ℂ} (hb : Integrable b)
    (hs : Function.support b ⊆ Metric.closedBall 0 ρ) :
    eLpNorm (lpLow N b) 6 volume ≤
      (kLow * (volume (Metric.closedBall (0 : R3) 1) ^ (1 / 3 : ℝ) * kLow)) ^ (1 / 2 : ℝ) *
        eLpNorm b ⊤ volume := by
  set E := eLpNorm b ⊤ volume
  set V := volume (Metric.closedBall (0 : R3) 1) ^ (1 / 3 : ℝ)
  have hm := (memLp_top_lpLow hN hb).aestronglyMeasurable
  have hi := eLpNorm_le_interp (p := 3) (r := 6) (by norm_num) (by norm_num) hm
    (enorm_lpLow_le hN hb)
  rw [show ENNReal.ofReal 6 = 6 by norm_num, show ENNReal.ofReal 3 = 3 by norm_num,
    show (3 : ℝ) / 6 = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hi
  have h3 : eLpNorm (lpLow N b) 3 volume ≤ kLow * (V * E) := by
    refine (eLpNorm_lpLow_le hN hb).trans (mul_le_mul' le_rfl ?_)
    have := eLpNorm_le_top_ball 3 hb.aestronglyMeasurable hs hρ
    rwa [show (1 / (3 : ℝ≥0∞).toReal) = 1 / 3 by norm_num] at this
  refine hi.trans ?_
  calc eLpNorm (lpLow N b) 3 volume ^ (1 / 2 : ℝ) * (kLow * E) ^ (1 / 2 : ℝ)
      ≤ (kLow * (V * E)) ^ (1 / 2 : ℝ) * (kLow * E) ^ (1 / 2 : ℝ) := by gcongr
    _ = ((kLow * (V * kLow)) * E ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; congr 1; ring
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

/-! ### The frequency ladder as one family of cuts -/

/-- The multiplier of the `k`-th rung: `lpBump` at `k = 0`, `dBump` above. -/
def qm (k : ℕ) : 𝓢(R3, ℂ) := if k = 0 then lpBump else dBump

theorem qLad_eq_mcut (k : ℕ) (f : R3 → ℂ) : qLad k f = mcut (qm k) ((2 : ℝ) ^ k) f := by
  unfold qLad qm
  split_ifs with h
  · subst h; simp [mcut, lpLow, lpBump_apply]
  · rfl

/-- `W(𝓕⁻ d)^{2/3}`, the constant of the dyadic piece. -/
def wD (t : ℝ) : ℝ≥0∞ := kerW t (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ)

/-- The constant of the derivative of a cut. -/
def kD (t : ℝ) (m : 𝓢(R3, ℂ)) (i : Fin 3) : ℝ≥0∞ :=
  kerW t (𝓕⁻ (⇑(mDer (habE i) m) : R3 → ℂ)) ^ (2 / 3 : ℝ)

/-- The derivative constant of the ladder. -/
def cD (t : ℝ) : ℝ≥0∞ := ∑ i, (kD t lpBump i + kD t dBump i)

theorem kerW_schwartz_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (m : 𝓢(R3, ℂ)) :
    kerW t (𝓕⁻ (m : R3 → ℂ)) ^ (2 / 3 : ℝ) ≠ ⊤ := by
  have : kerW t (𝓕⁻ (m : R3 → ℂ)) < ⊤ := by
    rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) ht1 _
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne

theorem wD_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : wD t ≠ ⊤ :=
  kerW_schwartz_ne_top ht0 ht1 dBump

theorem cD_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : cD t ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun i _ => ENNReal.add_ne_top.2
    ⟨kerW_schwartz_ne_top ht0 ht1 _, kerW_schwartz_ne_top ht0 ht1 _⟩

theorem ofReal_pow_le {t : ℝ} (ht1 : t ≤ 1) (k : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (by linarith))

/-- `‖q_λ‖₃ ≤ C λ^{1-t} slobNorm` (the `g₀` part of a rung). -/
theorem eLpNorm_qLad_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (k : ℕ) {g : R3 → ℂ}
    (hg : Integrable g) :
    eLpNorm (qLad k g) 3 volume ≤
      (kLow + wD t) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * slobNorm t g := by
  unfold qLad
  split_ifs with h
  · subst h
    simp only [pow_zero, Real.one_rpow, ENNReal.ofReal_one, mul_one]
    refine (eLpNorm_lpLow_le one_pos hg).trans ?_
    exact mul_le_mul' le_self_add le_self_add
  · refine (eLpNorm_lpPiece_le (by linarith) ht1 (by positivity) hg).trans ?_
    rw [← wD]
    calc wD t * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) * slobD t g ^ (1 / 3 : ℝ)
        ≤ (kLow + wD t) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * slobNorm t g := by
          exact mul_le_mul' (mul_le_mul' le_add_self (ofReal_pow_le ht1 k))
            (slobD_rpow_le_slobNorm t g)

/-- `‖∂ᵢ q_λ‖₃ ≤ C λ^{1-t} slobNorm` (Bernstein on a rung). -/
theorem eLpNorm_qLadD_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (k : ℕ) {g : R3 → ℂ}
    (hg : Integrable g) (i : Fin 3) :
    eLpNorm (mcutD (qm k) ((2 : ℝ) ^ k) g i) 3 volume ≤
      cD t * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * slobNorm t g := by
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  refine (eLpNorm_mcutD_le (by linarith) ht1 hl (qm k) hg i).trans ?_
  have hK : kD t (qm k) i ≤ cD t := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => kD t lpBump i + kD t dBump i)
      (fun _ _ => bot_le) (Finset.mem_univ i))
    unfold qm; split_ifs
    · exact le_self_add
    · exact le_add_self
  have hpow : ENNReal.ofReal ((2 : ℝ) ^ k) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) =
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) := by
    rw [← ENNReal.ofReal_mul hl.le, sub_eq_add_neg, Real.rpow_add hl, Real.rpow_one]
  calc ENNReal.ofReal ((2 : ℝ) ^ k) * (kD t (qm k) i * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) *
        slobD t g ^ (1 / 3 : ℝ))
      = kD t (qm k) i * (ENNReal.ofReal ((2 : ℝ) ^ k) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t))) *
        slobD t g ^ (1 / 3 : ℝ) := by ring
    _ ≤ cD t * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * slobNorm t g := by
        rw [hpow]; gcongr; exact slobD_rpow_le_slobNorm t g

/-! ### The dyadic sums (real numbers) -/
theorem geom_filter_le {q L : ℝ} (hq : 1 < q) (hL : 0 ≤ L) (s : Finset ℕ) :
    ∑ j ∈ s.filter (fun j => q ^ j ≤ L), q ^ j ≤ L * (q / (q - 1)) := by
  set T := s.filter (fun j => q ^ j ≤ L)
  have hq1 : 0 < q - 1 := by linarith
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]; positivity
  set m := T.max' h
  have hsub : T ⊆ Finset.range (m + 1) := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (T.le_max' j hj))
  have hm : q ^ m ≤ L := (Finset.mem_filter.1 (T.max'_mem h)).2
  calc ∑ j ∈ T, q ^ j ≤ ∑ j ∈ Finset.range (m + 1), q ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
    _ = (q ^ (m + 1) - 1) / (q - 1) := geom_sum_eq (by linarith) _
    _ ≤ q ^ (m + 1) / (q - 1) := by gcongr; linarith
    _ = q ^ m * (q / (q - 1)) := by rw [pow_succ]; ring
    _ ≤ L * (q / (q - 1)) := by gcongr

theorem sqrt_two_div_le : √2 / (√2 - 1) ≤ 4 := by
  have h1 : (4 : ℝ) / 3 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : 0 < √2 - 1 := by linarith
  rw [div_le_iff₀ h2]; linarith

/-- The `j`-sum of piece `I`: `Σ_{μ_j ≥ A} (2/(τ μ_j))^{1/2} ≤ 16 √(τ/(8A)) / τ`. -/
theorem sum_shell_le {τ A : ℝ} (hτ : 0 < τ) (hA : 0 < A) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (if A ≤ τ / (8 * 2 ^ j) then
      (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) else 0) ≤ 16 * √(τ / (8 * A)) / τ := by
  set L := √(τ / (8 * A))
  have hval : ∀ j : ℕ, (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) = (4 / τ) * √2 ^ j := by
    intro j
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    rw [show (4 / τ * √2 ^ j) * (4 / τ * √2 ^ j) = 16 / τ ^ 2 * (√2 ^ 2) ^ j by ring,
      Real.sq_sqrt (by norm_num)]
    field_simp
    norm_num
  have hcond : ∀ j : ℕ, A ≤ τ / (8 * 2 ^ j) → √2 ^ j ≤ L := by
    intro j hj
    rw [show √2 ^ j = √(2 ^ j) from ((Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity)).2 (by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)])).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hj
    nlinarith
  calc ∑ j ∈ Finset.range (J + 1), (if A ≤ τ / (8 * 2 ^ j) then
        (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) else 0)
      ≤ ∑ j ∈ Finset.range (J + 1), (4 / τ) * (if √2 ^ j ≤ L then √2 ^ j else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h1 h2
        · rw [hval]
        · exact absurd (hcond j h1) h2
        · positivity
        · simp
    _ = (4 / τ) * ∑ j ∈ (Finset.range (J + 1)).filter (fun j => √2 ^ j ≤ L), √2 ^ j := by
        rw [← Finset.mul_sum, Finset.sum_filter]
    _ ≤ (4 / τ) * (L * 4) := by
        gcongr
        refine (geom_filter_le (by
          have : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          exact this) (Real.sqrt_nonneg _) _).trans ?_
        gcongr
        exact sqrt_two_div_le
    _ = 16 * L / τ := by ring

/-- `16 √(τ/(8A))/τ ≤ 16 λ^{ε-1} τ^{-ε}` for `A = λ^{2-2ε} τ^{-1+2ε}`. -/
theorem shell_bound_le {τ lam ε : ℝ} (hτ : 0 < τ) (hl : 0 < lam) :
    16 * √(τ / (8 * (lam ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε)))) / τ ≤
      16 * (lam ^ (ε - 1) * τ ^ (-ε)) := by
  rw [mul_div_assoc]
  gcongr
  have hA : 0 < lam ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) := by positivity
  rw [div_le_iff₀ hτ, Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
  have e1 : (lam ^ (ε - 1)) ^ 2 * lam ^ (2 - 2 * ε) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl,
      show (ε - 1) * ((2 : ℕ) : ℝ) + (2 - 2 * ε) = 0 by push_cast; ring, Real.rpow_zero]
  have e2 : (τ ^ (-ε)) ^ 2 * τ ^ 2 * τ ^ (-1 + 2 * ε) = τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_natCast τ 2,
      ← Real.rpow_add hτ, ← Real.rpow_add hτ,
      show -ε * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + (-1 + 2 * ε) = 1 by push_cast; ring,
      Real.rpow_one]
  have : (lam ^ (ε - 1) * τ ^ (-ε) * τ) ^ 2 * (8 * (lam ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε))) =
      8 * ((lam ^ (ε - 1)) ^ 2 * lam ^ (2 - 2 * ε)) * ((τ ^ (-ε)) ^ 2 * τ ^ 2 * τ ^ (-1 + 2 * ε)) := by
    ring
  rw [this, e1, e2]; linarith

/-- The full dyadic sum of piece `I`: rate `τ^{-ε}` for `0 < ε < t`. -/
theorem sumI_real_le {ε t τ : ℝ} (hεt : ε < t) (hτ : 0 < τ) (K J : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
      (if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then
        ((2 : ℝ) ^ k) ^ (1 - t) * (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) else 0) ≤
      16 / (1 - (2 : ℝ) ^ (ε - t)) * τ ^ (-ε) := by
  set r : ℝ := (2 : ℝ) ^ (ε - t)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hk : ∀ k : ℕ, ∑ j ∈ Finset.range (J + 1),
      (if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then
        ((2 : ℝ) ^ k) ^ (1 - t) * (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) else 0) ≤
      16 * τ ^ (-ε) * r ^ k := by
    intro k
    have hl : (0 : ℝ) < 2 ^ k := by positivity
    rw [show (∑ j ∈ Finset.range (J + 1),
      (if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then
        ((2 : ℝ) ^ k) ^ (1 - t) * (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) else 0)) =
      ((2 : ℝ) ^ k) ^ (1 - t) * ∑ j ∈ Finset.range (J + 1),
      (if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then
        (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) else 0) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp]
    calc ((2 : ℝ) ^ k) ^ (1 - t) * ∑ j ∈ Finset.range (J + 1),
          (if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then
            (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) else 0)
        ≤ ((2 : ℝ) ^ k) ^ (1 - t) * (16 * (((2 : ℝ) ^ k) ^ (ε - 1) * τ ^ (-ε))) := by
          gcongr
          exact (sum_shell_le hτ (by positivity) J).trans (shell_bound_le hτ hl)
      _ = 16 * τ ^ (-ε) * (((2 : ℝ) ^ k) ^ (1 - t) * ((2 : ℝ) ^ k) ^ (ε - 1)) := by ring
      _ = 16 * τ ^ (-ε) * r ^ k := by
          rw [← Real.rpow_add hl, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 2; ring
  calc _ ≤ ∑ k ∈ Finset.range (K + 1), 16 * τ ^ (-ε) * r ^ k := Finset.sum_le_sum fun k _ => hk k
    _ = 16 * τ ^ (-ε) * ∑ k ∈ Finset.range (K + 1), r ^ k := by rw [Finset.mul_sum]
    _ ≤ 16 * τ ^ (-ε) * (1 - r)⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ => by positivity
    _ = _ := by ring

/-! ### One term of piece `I` -/

/-- The constant `‖b_{≤N}‖₆ ≤ c6 ‖b‖∞`. -/
def c6 : ℝ≥0∞ := (kLow * (volume (Metric.closedBall (0 : R3) 1) ^ (1 / 3 : ℝ) * kLow)) ^ (1 / 2 : ℝ)

theorem c6_ne_top : c6 ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top kLow_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      measure_closedBall_lt_top.ne) kLow_ne_top))

/-- The constant of a term of piece `I`. -/
def cI (t : ℝ) : ℝ≥0∞ := (kLow + wD t + cD t) * c6

theorem cI_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : cI t ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨kLow_ne_top, wD_ne_top ht0 ht1⟩,
    cD_ne_top ht0 ht1⟩) c6_ne_top

theorem fourier_db {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b)
    (hb' : Integrable (fderiv ℝ b)) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (i : Fin 3) (ξ : R3) :
    𝓕 (db i) ξ = dMul (habE i) (𝓕 b) ξ := by
  rw [hdb i]; exact fourier_fderiv_apply hb hbd hb' (habE i) ξ

theorem integrable_db {b : R3 → ℂ} (hb' : Integrable (fderiv ℝ b)) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (i : Fin 3) : Integrable (db i) := by
  rw [hdb i]
  exact (ContinuousLinearMap.apply ℝ ℂ (habE i)).integrable_comp hb'

/-- The `(k, j)` term with amplitude `b_{≤N}` after moving the derivative onto `q`. -/
theorem aqKJ_low_eq {τ N : ℝ} (hN : 0 < N) (F : HabFrame) (J : ℕ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ} (hb : Integrable b)
    (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b)) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) (k j : ℕ) :
    aqKJ τ F J g0 g (lpLow N b) (fun i => lpLow N (db i)) v k j =
      tri (qLad k g0) (lpLow N b) (vCut (modSet τ F J j) v) + ∑ i,
        tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) (lpLow N b) (vCut (modSet τ F J j) v) := by
  have hS : MeasurableSet (modSet τ F J j) := measurableSet_modSet τ F J j
  have e : aqKJ τ F J g0 g (lpLow N b) (fun i => lpLow N (db i)) v k j =
      aqW (qLad k g0) (fun i => mcut (qm k) ((2 : ℝ) ^ k) (g i)) (mcut lpBump N b)
        (fun i => mcut lpBump N (db i)) (vCut (modSet τ F J j) v) (vCutD (modSet τ F J j) v) := by
    simp only [aqKJ, aqP_eq, qLad_eq_mcut]; rfl
  rw [e, aqW_ibp_mcut (by positivity) hN (qm k) lpBump _ hg hb (integrable_db hb' hdb)
    (fourier_db hb hbd hb' hdb) hS v]
  rfl

theorem eLpNorm_vCut_shell_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {J j : ℕ} (hj : j < J)
    (v : 𝓢(R3, ℂ)) :
    eLpNorm (vCut (modSet τ F J j) v) 2 volume ≤
      ENNReal.ofReal ((2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ)) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  have hl : 0 < habLev τ j := by unfold habLev; positivity
  have h8 : 8 * habLev τ j ≤ τ := by
    unfold habLev
    rw [show 8 * (τ / (8 * 2 ^ j)) = τ / 2 ^ j by field_simp]
    exact div_le_self hτ.le (one_le_pow₀ (by norm_num))
  have e : vCut (modSet τ F J j) v = habQ τ F (habLev τ j) v := by
    simp only [modSet, if_pos hj]; rfl
  rw [e]
  refine (eLpNorm_habQ_two_le hτ hl h8 F v).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  gcongr
  exact (ENNReal.le_tsum j).trans (tsum_habQX_le hτ F v)

/-- Every cut of `v` has `‖vCut S v‖₂ ≤ τ^{-1/2} X^{1/2}`: the weight `(|p| + τ)` is at least `τ`. -/
theorem eLpNorm_vCut_two_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {S : Set R3}
    (hS : MeasurableSet S) (v : 𝓢(R3, ℂ)) :
    eLpNorm (vCut S v) 2 volume ≤
      ENNReal.ofReal (τ⁻¹) ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  set H : 𝓢(R3, ℂ) := 𝓕 v
  set g := S.indicator ⇑H
  have hg1 : Integrable g := H.integrable.indicator hS
  have hg2 : MemLp g 2 volume := (H.memLp 2).indicator hS.nullMeasurableSet
  rw [vCut, eLpNorm_fourierInv_two_eq hg1 hg2]
  refine rpow_half_le_of_sq_le ?_
  rw [eLpNorm_two_pow hg1.aestronglyMeasurable, habX, habXHat, two_mul_half,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  have hgξ : ‖g ξ‖ₑ ≤ ‖H ξ‖ₑ := by
    simp only [g]; by_cases h : ξ ∈ S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; simp
  have h1le : 1 ≤ ENNReal.ofReal τ⁻¹ * (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (1 : ℝ) := by
    rw [ENNReal.rpow_one, ← ENNReal.ofReal_one]
    calc ENNReal.ofReal 1 = ENNReal.ofReal τ⁻¹ * ENNReal.ofReal τ := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hτ.ne']
      _ ≤ _ := mul_le_mul' le_rfl le_add_self
  calc ‖g ξ‖ₑ ^ 2 ≤ 1 * ‖H ξ‖ₑ ^ 2 := by rw [one_mul]; gcongr
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' h1le le_rfl

/-- The `L²` bound of a modulation cut for every `j ≤ J`, the bottom shell included once
`habLev τ J ≤ 2`. -/
theorem eLpNorm_vCut_mod_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {J j : ℕ} (hj : j ≤ J)
    (hJ : habLev τ J ≤ 2) (v : 𝓢(R3, ℂ)) :
    eLpNorm (vCut (modSet τ F J j) v) 2 volume ≤
      ENNReal.ofReal ((2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ)) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  rcases hj.lt_or_eq with hj | rfl
  · exact eLpNorm_vCut_shell_le hτ F hj v
  · refine (eLpNorm_vCut_two_le hτ F (measurableSet_modSet τ F j j) v).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    gcongr
    have hl : 0 < habLev τ j := by unfold habLev; positivity
    rw [le_div_iff₀ (by positivity)]
    calc τ⁻¹ * (τ * habLev τ j) = habLev τ j := by field_simp
      _ ≤ 2 := hJ

/-- **One term of `I`**: `‖(k, j)-term‖ₑ ≤ cI · λ^{1-t} (2/(τμ_j))^{1/2} · M · ‖b‖∞ · X^{1/2}`. -/
theorem aqKJ_low_le {t τ N ρ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hτ : 0 < τ) (hN : 0 < N)
    (hρ : ρ ≤ 1) (F : HabFrame) {J j : ℕ} (hj : j ≤ J) (hJ : habLev τ J ≤ 2) (k : ℕ)
    {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    (hsb : Function.support b ⊆ Metric.closedBall 0 ρ) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqKJ τ F J g0 g (lpLow N b) (fun i => lpLow N (db i)) v k j‖ₑ ≤
      cI t * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t) * (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ)) *
        dataNorm t g0 g * eLpNorm b ⊤ volume * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  rw [aqKJ_low_eq hN F J hg hb hbd hb' hdb v k j]
  set w := vCut (modSet τ F J j) v
  set β := lpLow N b
  set Λ := ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t))
  set R := ENNReal.ofReal ((2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ))
  set Xh := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set E := eLpNorm b ⊤ volume
  have hwm : AEStronglyMeasurable w volume :=
    (memLp_top_vCut (measurableSet_modSet τ F J j) v).aestronglyMeasurable
  have hβm : AEStronglyMeasurable β volume := (memLp_top_lpLow hN hb).aestronglyMeasurable
  have hβ6 : eLpNorm β 6 volume ≤ c6 * E := eLpNorm_lpLow_six_le hN hρ hb hsb
  have hw2 : eLpNorm w 2 volume ≤ R * Xh := eLpNorm_vCut_mod_le hτ F hj hJ v
  have hBW : eLpNorm β 6 volume * eLpNorm w 2 volume ≤ c6 * E * (R * Xh) :=
    mul_le_mul' hβ6 hw2
  have h0 : ‖tri (qLad k g0) β w‖ₑ ≤ (kLow + wD t) * Λ * slobNorm t g0 * (c6 * E * (R * Xh)) :=
    (tri_le (integrable_qLad k hg0).aestronglyMeasurable hβm hwm).trans
      (mul_le_mul' (eLpNorm_qLad_le ht0 ht1 k hg0) hBW)
  have h1 : ∀ i, ‖tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) β w‖ₑ ≤
      cD t * Λ * slobNorm t (g i) * (c6 * E * (R * Xh)) := fun i =>
    (tri_le (integrable_fourierInv_dMul_piece _ (by positivity) (qm k) (hg i)).aestronglyMeasurable
      hβm hwm).trans (mul_le_mul' (eLpNorm_qLadD_le ht0 ht1 k (hg i) i) hBW)
  have hR : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t) * (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ)) =
      Λ * R := ENNReal.ofReal_mul (by positivity)
  rw [hR]
  calc ‖tri (qLad k g0) β w + ∑ i, tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) β w‖ₑ
      ≤ ‖tri (qLad k g0) β w‖ₑ + ∑ i, ‖tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) β w‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
    _ ≤ (kLow + wD t) * Λ * slobNorm t g0 * (c6 * E * (R * Xh)) +
        ∑ i, cD t * Λ * slobNorm t (g i) * (c6 * E * (R * Xh)) :=
        add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i)
    _ = ((kLow + wD t) * slobNorm t g0 + cD t * ∑ i, slobNorm t (g i)) *
        (c6 * Λ * R * E * Xh) := by
        rw [add_mul (a := (kLow + wD t) * slobNorm t g0), Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (kLow + wD t + cD t) * dataNorm t g0 g * (c6 * Λ * R * E * Xh) := by
        gcongr
        unfold dataNorm
        rw [mul_add]
        exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
    _ = _ := by rw [cI]; ring

/-! ### Piece `I` -/

theorem cutA_one_le {ε τ : ℝ} (hε1 : ε ≤ 1) (hτ : 0 < τ) (k : ℕ) :
    cutA ε 1 τ ≤ cutA ε ((2 : ℝ) ^ k) τ := by
  unfold cutA
  rw [Real.one_rpow, one_mul]
  exact le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith))

/-- **Piece `I` on every frame** (H:l.743-752): rate `τ^{-ε}` for `0 < ε < t ≤ 1`, with the
bottom shell `Q_{≤ habLev τ J}` at modulation at most `1` (Haberman's `Q₁`). -/
theorem aqI_le {ε t : ℝ} (hε : 0 < ε) (hεt : ε < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 1 ≤ τ → ∀ (F : HabFrame) {ρ : ℝ}, ρ ≤ 1 → ∀ (K J : ℕ),
      habLev τ J ≤ 1 → ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} {b : R3 → ℂ}
      {db : Fin 3 → R3 → ℂ}, Integrable g0 → (∀ i, Integrable (g i)) → Integrable b →
      Differentiable ℝ b → Integrable (fderiv ℝ b) →
      Function.support b ⊆ Metric.closedBall 0 ρ →
      (∀ i, db i = fun x => fderiv ℝ b x (habE i)) → ∀ v : 𝓢(R3, ℂ),
      ‖aqI τ F K J ε g0 g b db v‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-ε)) * dataNorm t g0 g *
        ampNorm τ b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := hε.trans hεt
  set c := 16 / (1 - (2 : ℝ) ^ (ε - t))
  refine ⟨cI t * ENNReal.ofReal c, ENNReal.mul_ne_top (cI_ne_top ht0 ht1) ENNReal.ofReal_ne_top,
    ?_⟩
  intro τ hτ1 F ρ hρ K J hJ g0 g b db hg0 hg hb hbd hb' hsb hdb v
  have hτ : 0 < τ := by linarith
  set P := dataNorm t g0 g * eLpNorm b ⊤ volume * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set s : ℕ → ℕ → ℝ := fun k j =>
    if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then
      ((2 : ℝ) ^ k) ^ (1 - t) * (2 / (τ * (τ / (8 * 2 ^ j)))) ^ (1 / 2 : ℝ) else 0
  have hs0 : ∀ k j, 0 ≤ s k j := fun k j => by
    simp only [s]; split_ifs <;> positivity
  have hpt : ∀ k ∈ Finset.range (K + 1), ∀ j ∈ Finset.range (J + 1),
      ‖(if isI ε τ k j then aqKJ τ F J g0 g (lpLow ((2 : ℝ) ^ K) b)
        (fun i => lpLow ((2 : ℝ) ^ K) (db i)) v k j else 0)‖ₑ ≤
        cI t * ENNReal.ofReal (s k j) * P := by
    intro k _ j hj
    simp only [s]
    split_ifs with h1 h2
    · have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine (aqKJ_low_le ht0 ht1 hτ (by positivity) hρ F hjJ (by linarith) k hg0 hg hb hbd hb'
        hsb hdb v).trans
        (le_of_eq ?_)
      simp only [P, habLev]; ring
    · exact absurd h1 h2
    · simp
    · simp
  have hsum : ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), s k j ≤ c * τ ^ (-ε) :=
    sumI_real_le hεt hτ K J
  calc ‖aqI τ F K J ε g0 g b db v‖ₑ
      ≤ ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
          ‖(if isI ε τ k j then aqKJ τ F J g0 g (lpLow ((2 : ℝ) ^ K) b)
            (fun i => lpLow ((2 : ℝ) ^ K) (db i)) v k j else 0)‖ₑ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => eNorm_sum_le _ _)
    _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), cI t * ENNReal.ofReal (s k j) * P :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => hpt k hk j hj
    _ = cI t * ENNReal.ofReal (∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), s k j) *
          P := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ => hs0 k j]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hs0 k j, Finset.mul_sum, Finset.sum_mul]
    _ ≤ cI t * ENNReal.ofReal (c * τ ^ (-ε)) * P := by gcongr
    _ ≤ cI t * ENNReal.ofReal c * ENNReal.ofReal (τ ^ (-ε)) * dataNorm t g0 g * ampNorm τ b *
          habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_mul (by
          have : (2 : ℝ) ^ (ε - t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
            (by linarith)
          exact div_nonneg (by norm_num) (by linarith))]
        simp only [P]
        have hE : eLpNorm b ⊤ volume ≤ ampNorm τ b :=
          le_self_add.trans (le_self_add.trans le_self_add)
        calc cI t * (ENNReal.ofReal c * ENNReal.ofReal (τ ^ (-ε))) *
              (dataNorm t g0 g * eLpNorm b ⊤ volume * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))
            ≤ cI t * (ENNReal.ofReal c * ENNReal.ofReal (τ ^ (-ε))) *
              (dataNorm t g0 g * ampNorm τ b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by gcongr
          _ = _ := by ring
