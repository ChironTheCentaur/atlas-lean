/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Unbounded magnetic stability: Haberman's Lemma aq, averaged over `(τ, U)` (`HabAqGood`)

Haberman, arXiv 1512.01580, Lemma aq. `qPair = HM + I + II + III + IV + V + HH`
(`qPair_eq_pieces`). The pieces `HM`, `I`, `III`, `HH` are bounded on every frame; `II`, `IV`, `V`
are bounded on every frame by a frame constant free of the amplitude and of `v`, whose mean over
`τ ∈ [T, 2T]` and rotations decays. A Markov bad set in `(τ, U)` then gives Lemma aq off the bad
set, for every amplitude at once (`habAqGood`).

Ladder cut-offs: `Kc τ = ⌈log₂ τ⌉` (`τ ≤ 2^K < 2τ`), `Jc τ = ⌈log₂ (τ/8)⌉`
(`1/2 < habLev τ J ≤ 1`); parameter `ε = min (t/2) (1/8)`; rate `c = min (t/4) (1/8)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate Real

namespace MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceHH3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D
open MathlibExt.Analysis.Scattering.HabermanAvgMeas3D
open MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D (slobNorm)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Ladder cut-offs -/

/-- `⌈log₂ x⌉`. -/
def clog2 (x : ℝ) : ℕ := ⌈Real.logb 2 x⌉₊

theorem clog2_spec {x : ℝ} (hx : 1 ≤ x) :
    x ≤ (2 : ℝ) ^ clog2 x ∧ (2 : ℝ) ^ clog2 x < 2 * x := by
  have hx0 : 0 < x := by linarith
  have hy : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have e : (2 : ℝ) ^ Real.logb 2 x = x := Real.rpow_logb (by norm_num) (by norm_num) hx0
  unfold clog2
  constructor
  · calc x = (2 : ℝ) ^ Real.logb 2 x := e.symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ ⌈Real.logb 2 x⌉₊ := Real.rpow_natCast _ _
  · calc (2 : ℝ) ^ ⌈Real.logb 2 x⌉₊ = (2 : ℝ) ^ ((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ < (2 : ℝ) ^ (Real.logb 2 x + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hy)
      _ = 2 * x := by rw [Real.rpow_add (by norm_num), e, Real.rpow_one]; ring

theorem clog2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : clog2 x ≤ clog2 y :=
  Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) hx hxy)

theorem measurable_clog2 : Measurable clog2 := by
  unfold clog2
  have : Measurable fun x : ℝ => Real.logb 2 x := by
    unfold Real.logb; exact Real.measurable_log.div_const _
  exact Nat.measurable_ceil.comp this

/-- The `q`-ladder cut-off `K τ = ⌈log₂ τ⌉`. -/
def Kc (τ : ℝ) : ℕ := clog2 τ

/-- The modulation-ladder cut-off `J τ = ⌈log₂ (τ/8)⌉`. -/
def Jc (τ : ℝ) : ℕ := clog2 (τ / 8)

theorem measurable_Kc : Measurable Kc := measurable_clog2

theorem measurable_Jc : Measurable Jc := measurable_clog2.comp (measurable_id.div_const _)

theorem Kc_spec {τ : ℝ} (hτ : 1 ≤ τ) : τ ≤ (2 : ℝ) ^ Kc τ ∧ (2 : ℝ) ^ Kc τ ≤ 2 * τ :=
  ⟨(clog2_spec hτ).1, (clog2_spec hτ).2.le⟩

theorem habLev_Jc {τ : ℝ} (hτ : 8 ≤ τ) : 1 / 2 < habLev τ (Jc τ) ∧ habLev τ (Jc τ) ≤ 1 := by
  have h := clog2_spec (x := τ / 8) (by linarith)
  have hp : (0 : ℝ) < 2 ^ Jc τ := by positivity
  unfold habLev
  unfold Jc at hp ⊢
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith [h.2]
  · rw [div_le_one (by positivity)]; nlinarith [h.1]

/-! ### Parameters -/

/-- The ladder parameter `ε = min (t/2) (1/8)`. -/
def epsAq (t : ℝ) : ℝ := min (t / 2) (1 / 8)

/-- The rate `c = min (t/4) (1/8)`. -/
def cAq (t : ℝ) : ℝ := min (t / 4) (1 / 8)

theorem epsAq_facts {t : ℝ} (ht0 : 0 < t) :
    0 < epsAq t ∧ epsAq t < t ∧ epsAq t ≤ 1 / 8 ∧ cAq t ≤ epsAq t ∧ 0 < cAq t := by
  unfold epsAq cAq
  refine ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_left _ _) (by linarith),
    min_le_right _ _, min_le_min (by linarith) le_rfl, lt_min (by linarith) (by norm_num)⟩

theorem rpow_neg_le_cAq {t T a : ℝ} (hT : 1 ≤ T) (ha : cAq t ≤ a) : T ^ (-a) ≤ T ^ (-cAq t) :=
  Real.rpow_le_rpow_of_exponent_le hT (by linarith)


/-! ### The data constant of `II`, `IV` -/

theorem eLpNorm_fourierInv_schwartz_ne_top (m : 𝓢(R3, ℂ)) :
    eLpNorm (𝓕⁻ (m : R3 → ℂ)) 1 volume ≠ ⊤ := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (memLp_one_iff_integrable.2 (𝓕⁻ m : 𝓢(R3, ℂ)).integrable).eLpNorm_lt_top.ne

theorem cQ_ne_top : cQ ≠ ⊤ := by
  unfold cQ
  exact ENNReal.add_ne_top.2 ⟨eLpNorm_fourierInv_schwartz_ne_top _,
    eLpNorm_fourierInv_schwartz_ne_top _⟩

theorem cQD_ne_top : cQD ≠ ⊤ := by
  unfold cQD
  exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.add_ne_top.2
    ⟨eLpNorm_fourierInv_schwartz_ne_top _, eLpNorm_fourierInv_schwartz_ne_top _⟩

theorem quarter_mul_eq (a b v s : ℝ≥0∞) :
    (a * (s * v)) ^ (1 / 4 : ℝ) * (b * s) ^ (3 / 4 : ℝ) =
      (a * v) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * s := by
  have e1 : a * (s * v) = (a * v) * s := by ring
  rw [e1, ENNReal.mul_rpow_of_nonneg (a * v) s (by norm_num),
    ENNReal.mul_rpow_of_nonneg b s (by norm_num)]
  have e2 : s ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) = s := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  calc (a * v) ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * (b ^ (3 / 4 : ℝ) * s ^ (3 / 4 : ℝ))
      = (a * v) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * (s ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ)) := by ring
    _ = _ := by rw [e2]

/-- The constant with `Dq ≤ cDq · dataNorm`. -/
def cDq (t : ℝ) : ℝ≥0∞ :=
  (cQ * volume (Metric.closedBall (0 : R3) 1) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) *
      (kLow + wD t) ^ (3 / 4 : ℝ) +
    (cQD * volume (Metric.closedBall (0 : R3) 1) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) * cD t ^ (3 / 4 : ℝ)

theorem cDq_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : cDq t ≠ ⊤ := by
  have hV : volume (Metric.closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  unfold cDq
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ?_ ?_, ENNReal.mul_ne_top ?_ ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top cQ_ne_top hV)
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.add_ne_top.2 ⟨kLow_ne_top, wD_ne_top ht0 ht1⟩)
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top cQD_ne_top hV)
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cD_ne_top ht0 ht1)

theorem Dq_le (t : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) :
    Dq t g0 g ≤ cDq t * dataNorm t g0 g := by
  unfold Dq dataNorm cDq
  simp_rw [quarter_mul_eq]
  rw [mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · gcongr; exact le_self_add
  · gcongr; exact le_add_self

/-! ### The rates as `const · T^{-c}` -/

theorem lin2_le {A B x y z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : x ≤ z) (hy : y ≤ z) :
    A * x + B * y ≤ (A + B) * z := by nlinarith

theorem rateII_le_rate {t T : ℝ} (ht0 : 0 < t) (hT : 1 ≤ T) :
    rateII t T ≤ rateII t 1 * T ^ (-cAq t) := by
  have hpi := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hc := epsAq_facts ht0
  have r1 : (1 / 2 : ℝ) ^ (1 / 64 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have r2 : (1 / 2 : ℝ) ^ (1 / 16 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have r3 : (2 : ℝ) ^ (-(3 * t / 4)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set A : ℝ := 4 * (1 + 4 * π) / π *
      (1 / (1 - (1 / 2 : ℝ) ^ (1 / 64 : ℝ)) * (1 / (1 - (1 / 2 : ℝ) ^ (1 / 16 : ℝ)))) with hA
  set B : ℝ := 32 ^ (1 / 2 : ℝ) * (1 + 4 * π) / (2 * π) * (1 / (1 - (2 : ℝ) ^ (-(3 * t / 4))))
    with hB
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (mul_nonneg (one_div_pos.2 (sub_pos.2 r1)).le
    (one_div_pos.2 (sub_pos.2 r2)).le)
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (one_div_pos.2 (sub_pos.2 r3)).le
  have eT : ∀ τ : ℝ, rateII t τ = A * τ ^ (-(3 * t / 4)) + B * τ⁻¹ ^ (1 / 2 : ℝ) := by
    intro τ; unfold rateII; rw [hA, hB]; ring
  have e1 : rateII t 1 = A + B := by rw [eT]; simp
  rw [eT, e1]
  refine lin2_le hA0 hB0
    (rpow_neg_le_cAq hT (by unfold cAq; exact (min_le_left _ _).trans (by linarith))) ?_
  rw [Real.inv_rpow hT0.le, ← Real.rpow_neg hT0.le]
  exact rpow_neg_le_cAq hT (by unfold cAq; exact (min_le_right _ _).trans (by norm_num))

theorem rateB_le_rate {t T : ℝ} (ht0 : 0 < t) (hT : 16 * π ≤ T) :
    rateB t T ≤ rateB t (16 * π) * (16 * π) ^ cAq t * T ^ (-cAq t) := by
  have hpi := Real.pi_pos
  have hs : 0 < 16 * π := by positivity
  have hT0 : 0 < T := by linarith
  have hc := epsAq_facts ht0
  have e : rateB t T = rateB t (16 * π) * (T / (16 * π)) ^ (-(3 * t / 8)) := by
    unfold rateB; rw [div_self hs.ne', Real.one_rpow]; ring
  have h1 : 1 ≤ T / (16 * π) := (one_le_div hs).2 hT
  have h2 : (T / (16 * π)) ^ (-(3 * t / 8)) ≤ (T / (16 * π)) ^ (-cAq t) :=
    rpow_neg_le_cAq h1 (by unfold cAq; exact (min_le_left _ _).trans (by linarith))
  have h3 : (T / (16 * π)) ^ (-cAq t) = (16 * π) ^ cAq t * T ^ (-cAq t) := by
    rw [Real.div_rpow hT0.le hs.le, Real.rpow_neg hs.le]; field_simp
  rw [e, mul_assoc, ← h3]
  exact mul_le_mul_of_nonneg_left h2 (rateB_nonneg ht0 hs.le)

theorem rateIVT_le_rate {t ε T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε0 : 0 ≤ ε) (hT : 1 ≤ T) :
    rateIVT t ε T ≤ rateIVT t ε 1 * T ^ (-cAq t) := by
  have hT0 : 0 < T := by linarith
  have e : rateIVT t ε T = rateIVT t ε 1 * T ^ (-(t / 4)) := by
    rw [rateIVT_eq hT0, rateIVT_eq one_pos, Real.one_rpow, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_left (rpow_neg_le_cAq hT (by unfold cAq; exact min_le_left _ _))
    (rateIVT_nonneg ht0 ht1 hε0 zero_le_one)

/-! ### The combined frame constant of `II`, `IV`, `V` and its `(τ, U)` mean -/

/-- The frame constant of `II + IV + V` at the ladder `Kc`, `Jc`, `ε = epsAq t`, without the
amplitude: `‖II + IV + V‖ ≤ Yav · ampNorm · X^{1/2}`. -/
def Yav (t : ℝ) (F : HabFrame) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (q : ℝ × Rot) : ℝ≥0∞ :=
  kLow * Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) (epsAq t) g0 g +
    2 * kLow * YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) (epsAq t) g0 g +
    YVt t q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) (epsAq t) g0 g

theorem measurable_Yav (t : ℝ) (F : HabFrame) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) : Measurable (Yav t F g0 g) := by
  unfold Yav
  exact (((measurable_Yq_tau_rot F measurable_Kc measurable_Jc _ hg0 hg).const_mul _).add
    ((measurable_YIVq_tau_rot F measurable_Kc measurable_Jc _ hg0 hg).const_mul _)).add
    (measurable_YVt_tau_rot t F measurable_Kc measurable_Jc _ hg0 hg)

/-- The rate constant of `II`. -/
def aII (t : ℝ) : ℝ := rateII t 1 + rateB t (16 * π) * (16 * π) ^ cAq t

/-- The weight of `rateIVT` in the band part of `IV`. -/
def kIV : ℝ := 4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ)

/-- The rate constant of `IV`. -/
def aIV (t : ℝ) : ℝ :=
  rateII t 1 + 16 * rateIVT t (epsAq t) 1 + (rateB t (16 * π) * (16 * π) ^ cAq t +
    kIV * rateIVT t (epsAq t) 1)

theorem kIV_nonneg : 0 ≤ kIV := by
  have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
  unfold kIV; positivity

theorem rateB16_nonneg {t : ℝ} (ht0 : 0 < t) : 0 ≤ rateB t (16 * π) * (16 * π) ^ cAq t :=
  mul_nonneg (rateB_nonneg ht0 (by positivity)) (by positivity)

theorem aII_nonneg {t : ℝ} (ht0 : 0 < t) : 0 ≤ aII t :=
  add_nonneg (rateII_nonneg ht0.le zero_le_one) (rateB16_nonneg ht0)

theorem aIV_nonneg {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : 0 ≤ aIV t := by
  have h4 := rateIVT_nonneg ht0 ht1 (epsAq_facts ht0).1.le (zero_le_one (α := ℝ))
  unfold aIV
  have := rateII_nonneg ht0.le (zero_le_one (α := ℝ))
  have := rateB16_nonneg ht0
  have := kIV_nonneg
  positivity

theorem rate_II_le {t T : ℝ} (ht0 : 0 < t) (hT : 16 * π ≤ T) :
    rateII t T + rateB t T ≤ aII t * T ^ (-cAq t) := by
  have hT1 : 1 ≤ T := by nlinarith [Real.pi_gt_three]
  unfold aII
  rw [add_mul]
  exact add_le_add (rateII_le_rate ht0 hT1) (rateB_le_rate ht0 hT)

theorem rate_IV_le {t T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hT : 16 * π ≤ T) :
    rateII t T + 16 * rateIVT t (epsAq t) T +
        (rateB t T + 4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) *
          rateIVT t (epsAq t) T) ≤ aIV t * T ^ (-cAq t) := by
  have hT1 : 1 ≤ T := by nlinarith [Real.pi_gt_three]
  have hε0 := (epsAq_facts ht0).1.le
  have h1 := rateII_le_rate ht0 hT1
  have h2 := rateIVT_le_rate ht0 ht1 hε0 hT1 (ε := epsAq t)
  have h3 := rateB_le_rate ht0 hT
  have hk := kIV_nonneg
  have e : 4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) = kIV := rfl
  rw [e]
  unfold aIV
  nlinarith [mul_le_mul_of_nonneg_left h2 hk]

/-! ### The `(τ, U)` mean of `Yav` -/

/-- The data of Lemma aq: supported in `closedBall 0 ρ`. -/
def HabAqData (ρ : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : Prop :=
  Integrable g0 ∧ Measurable g0 ∧ Function.support g0 ⊆ Metric.closedBall 0 ρ ∧
    ∀ i, Integrable (g i) ∧ Measurable (g i) ∧ Function.support (g i) ⊆ Metric.closedBall 0 ρ

/-- The constant of the `(τ, U)` mean of `Yav`. -/
def cAv (t : ℝ) : ℝ≥0∞ :=
  kLow * cDq t * ENNReal.ofReal (aII t) + 2 * kLow * cDq t * ENNReal.ofReal (aIV t) +
    CVtot t (epsAq t)

theorem cAv_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : cAv t ≠ ⊤ := by
  have h1 := kLow_ne_top; have h2 := cDq_ne_top ht0 ht1; have h3 := CVtot_ne_top ht0 ht1 (epsAq t)
  unfold cAv
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top h1 h2)
    ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (by norm_num) h1) h2) ENNReal.ofReal_ne_top⟩, h3⟩

theorem cutA_one_le_half {ε τ : ℝ} (hε : ε ≤ 1 / 4) (hτ : 4 ≤ τ) : cutA ε 1 τ ≤ 1 / 2 := by
  have hτ0 : 0 < τ := by linarith
  unfold cutA
  rw [Real.one_rpow, one_mul]
  have h1 : τ ^ (-1 + 2 * ε) ≤ τ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (2 : ℝ) ≤ τ ^ (1 / 2 : ℝ) := by
    have e : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := e.symm
      _ ≤ τ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hτ (by norm_num)
  rw [Real.rpow_neg hτ0.le] at h1
  calc τ ^ (-1 + 2 * ε) ≤ (τ ^ (1 / 2 : ℝ))⁻¹ := h1
    _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    _ = 1 / 2 := by norm_num

theorem cAq_le_cV {t : ℝ} (ht0 : 0 < t) : cAq t ≤ cV t := by
  unfold cAq cV; exact min_le_min (by linarith) (by norm_num)

/-- **The `(τ, U)` mean of the frame constant of `II + IV + V`**:
`∫_{[T,2T] × O(3)} Yav ≤ T · cAv · T^{-c} · dataNorm`. -/
theorem lintegral_Yav_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (F : HabFrame) {ρ : ℝ}
    (hρ : ρ ≤ 1) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hd : HabAqData ρ g0 g) {T : ℝ}
    (hT : 16 * π ≤ T) :
    ∫⁻ q, Yav t F g0 g q ∂((volume.restrict (Icc T (2 * T))).prod rotRho) ≤
      ENNReal.ofReal T * (cAv t * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g) := by
  obtain ⟨hg0, hg0m, hs0, hgd⟩ := hd
  have hg : ∀ i, Integrable (g i) := fun i => (hgd i).1
  have hgm : ∀ i, Measurable (g i) := fun i => (hgd i).2.1
  have hsg : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ := fun i => (hgd i).2.2
  have hpi := Real.pi_gt_three
  have hT8 : 8 ≤ T := by nlinarith
  have hT0 : 0 < T := by linarith
  obtain ⟨hε0, _, hε8, _, _⟩ := epsAq_facts ht0
  set ε := epsAq t with hεdef
  -- the cut-off facts on the window
  have hK : ∀ τ ∈ Icc T (2 * T), Kc τ ≤ Kc (2 * T) := fun τ hτ =>
    clog2_mono (by linarith [hτ.1]) hτ.2
  have hJm : ∀ τ ∈ Icc T (2 * T), Jc τ ≤ Jc (2 * T) := fun τ hτ =>
    clog2_mono (by linarith [hτ.1]) (by linarith [hτ.2])
  have hKm : (2 : ℝ) ^ Kc (2 * T) ≤ 4 * T := by
    have := (Kc_spec (τ := 2 * T) (by linarith)).2; linarith
  have hJ : ∀ τ ∈ Icc T (2 * T), habLev τ (Jc τ) ≤ 1 := fun τ hτ =>
    (habLev_Jc (by linarith [hτ.1])).2
  have hJh : ∀ τ ∈ Icc T (2 * T), 1 / 2 ≤ habLev τ (Jc τ) := fun τ hτ =>
    (habLev_Jc (by linarith [hτ.1])).1.le
  have hJmh : 1 / 2 ≤ habLev (2 * T) (Jc (2 * T)) := (habLev_Jc (by linarith)).1.le
  have hJlow : ∀ τ ∈ Icc T (2 * T), cutA ε 1 τ ≤ habLev τ (Jc τ) := fun τ hτ =>
    (cutA_one_le_half (by linarith) (by linarith [hτ.1])).trans (hJh τ hτ)
  -- measurability
  have m1 := measurable_Yq_tau_rot F measurable_Kc measurable_Jc ε hg0 hg
  have m2 := measurable_YIVq_tau_rot F measurable_Kc measurable_Jc ε hg0 hg
  have m3 := measurable_YVt_tau_rot t F measurable_Kc measurable_Jc ε hg0 hg
  set μ := (volume.restrict (Icc T (2 * T))).prod rotRho with hμ
  -- the three means
  have I1 : ∫⁻ q, Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g ∂μ ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T + rateB t T)) := by
    rw [hμ, lintegral_prod _ m1.aemeasurable]
    exact lintegral_tau_rot_Yq_rate F ht0 ht1 hε8 hT Kc Jc (Kc (2 * T)) (Jc (2 * T)) hK hJm hJ
      hJlow hρ hg0 hg0m hs0 hg hgm hsg
  have I2 : ∫⁻ q, YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) ε g0 g ∂μ ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T + 16 * rateIVT t ε T +
        (rateB t T + 4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) *
          rateIVT t ε T))) := by
    rw [hμ, lintegral_prod _ m2.aemeasurable]
    exact lintegral_tau_rot_YIVq_rate F ht0 ht1 hε0.le hε8 hT Kc Jc (Kc (2 * T)) (Jc (2 * T))
      hK hJm hKm hJ hJh hJmh hJlow hρ hg0 hg0m hs0 hg hgm hsg
  have I3 : ∫⁻ q, YVt t q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g ∂μ ≤
      ENNReal.ofReal T * (CVtot t ε * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g) := by
    rw [hμ, lintegral_prod _ m3.aemeasurable]
    calc ∫⁻ τ in Icc T (2 * T), ∫⁻ U, YVt t τ (F.map (rotU U)) (Kc τ) (Jc τ) ε g0 g ∂rotRho
        ≤ ∫⁻ _ in Icc T (2 * T), CVtot t ε * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g := by
          refine setLIntegral_mono measurable_const fun τ hτ => ?_
          have hτ1 : 1 ≤ τ := by linarith [hτ.1]
          have hτ0 : 0 < τ := by linarith
          obtain ⟨hJlo, hJ1⟩ := habLev_Jc (τ := τ) (by linarith [hτ.1])
          obtain ⟨hKlo, hKhi⟩ := Kc_spec hτ1
          refine (lintegral_rot_YVt_le ht0 ht1 hτ1 hε0.le (by linarith) F hJlo hJ1 hKlo hKhi
            hg0 hg).trans ?_
          gcongr
          calc τ ^ (-cV t) ≤ τ ^ (-cAq t) := rpow_neg_le_cAq hτ1 (cAq_le_cV ht0)
            _ ≤ T ^ (-cAq t) := Real.rpow_le_rpow_of_nonpos hT0 hτ.1
                (by linarith [(epsAq_facts ht0).2.2.2.2])
      _ = ENNReal.ofReal T * (CVtot t ε * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g) := by
          rw [setLIntegral_const, Real.volume_Icc, show 2 * T - T = T by ring, mul_comm]
  -- combine
  have hY : (fun q => Yav t F g0 g q) = fun q =>
      kLow * Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g +
        2 * kLow * YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) ε g0 g +
        YVt t q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g := rfl
  have hm12 : Measurable fun q : ℝ × Rot =>
      kLow * Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g +
        2 * kLow * YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) ε g0 g :=
    (m1.const_mul _).add (m2.const_mul _)
  have eA : ∫⁻ q, (kLow * Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g +
        2 * kLow * YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) ε g0 g +
        YVt t q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g) ∂μ =
      ∫⁻ q, (kLow * Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g +
        2 * kLow * YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) ε g0 g) ∂μ +
      ∫⁻ q, YVt t q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g ∂μ :=
    lintegral_add_left hm12 _
  have eB : ∫⁻ q, (kLow * Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g +
        2 * kLow * YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) ε g0 g) ∂μ =
      kLow * ∫⁻ q, Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g ∂μ +
      2 * kLow * ∫⁻ q, YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) ε
        g0 g ∂μ := by
    rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2]
  rw [hY, eA, eB]
  have hII := rate_II_le ht0 hT
  have hIV := rate_IV_le ht0 ht1 hT
  have hD := Dq_le t g0 g
  have e1 : ENNReal.ofReal (aII t * T ^ (-cAq t)) =
      ENNReal.ofReal (aII t) * ENNReal.ofReal (T ^ (-cAq t)) := ENNReal.ofReal_mul (aII_nonneg ht0)
  have e2 : ENNReal.ofReal (aIV t * T ^ (-cAq t)) =
      ENNReal.ofReal (aIV t) * ENNReal.ofReal (T ^ (-cAq t)) :=
    ENNReal.ofReal_mul (aIV_nonneg ht0 ht1)
  calc kLow * (∫⁻ q, Yq q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g ∂μ) +
        2 * kLow * (∫⁻ q, YIVq q.1 (F.map (rotU q.2)) (Finset.range (Kc q.1 + 1)) (Jc q.1) ε
          g0 g ∂μ) + ∫⁻ q, YVt t q.1 (F.map (rotU q.2)) (Kc q.1) (Jc q.1) ε g0 g ∂μ
      ≤ kLow * (ENNReal.ofReal T * (cDq t * dataNorm t g0 g *
          (ENNReal.ofReal (aII t) * ENNReal.ofReal (T ^ (-cAq t))))) +
        2 * kLow * (ENNReal.ofReal T * (cDq t * dataNorm t g0 g *
          (ENNReal.ofReal (aIV t) * ENNReal.ofReal (T ^ (-cAq t))))) +
        ENNReal.ofReal T * (CVtot t ε * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g) := by
        refine add_le_add (add_le_add ?_ ?_) I3
        · gcongr
          refine I1.trans ?_
          gcongr
          rw [← e1]; exact ENNReal.ofReal_le_ofReal hII
        · gcongr
          refine I2.trans ?_
          gcongr
          rw [← e2]; exact ENNReal.ofReal_le_ofReal hIV
    _ = ENNReal.ofReal T * (cAv t * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g) := by
        unfold cAv; ring

/-! ### Lemma aq on one frame: four fixed pieces plus `Yav` -/

/-- Lemma aq on one frame, with constant `C`. -/
def HabAqLe (τ : ℝ) (F : HabFrame) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (b : R3 → ℂ)
    (C : ℝ≥0∞) : Prop :=
  ∀ v : 𝓢(R3, ℂ), ‖qPair g0 g b v‖ₑ ≤ C * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)

/-- The amplitudes of Lemma aq. -/
def HabAqAmp (ρ : ℝ) (b : R3 → ℂ) : Prop :=
  Integrable b ∧ Differentiable ℝ b ∧ Integrable (fderiv ℝ b) ∧ MemLp (fderiv ℝ b) 2 volume ∧
    Function.support b ⊆ Metric.closedBall 0 ρ ∧ (∃ B : ℝ, ∀ x, ‖b x‖ ≤ B) ∧
    (∃ B' : ℝ, ∀ x, ‖fderiv ℝ b x‖ ≤ B')

theorem enorm_add7 (a b c d e f g : ℂ) :
    ‖a + b + c + d + e + f + g‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ + ‖c‖ₑ + ‖d‖ₑ + ‖e‖ₑ + ‖f‖ₑ + ‖g‖ₑ := by
  refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact eNorm_add_le _ _

theorem eLpNorm_top_le_ampNorm (τ : ℝ) (b : R3 → ℂ) : eLpNorm b ⊤ volume ≤ ampNorm τ b := by
  unfold ampNorm
  exact le_self_add.trans (le_self_add.trans le_self_add)

/-- **Lemma aq on one rotated frame**: `‖qPair‖ ≤ (C τ^{-c} dataNorm + Yav) · ampNorm · X^{1/2}`
for `τ ≥ 16π`, every frame and every amplitude. -/
theorem qPair_le_Yav {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : HabFrame) {ρ : ℝ}, ρ ≤ 1 → ∀ {g0 : R3 → ℂ}
      {g : Fin 3 → R3 → ℂ}, HabAqData ρ g0 g → ∀ {τ : ℝ}, 16 * π ≤ τ → ∀ (U : Rot)
      {b : R3 → ℂ}, HabAqAmp ρ b → ∀ v : 𝓢(R3, ℂ),
      ‖qPair g0 g b v‖ₑ ≤ (C * ENNReal.ofReal (τ ^ (-cAq t)) * dataNorm t g0 g +
        Yav t F g0 g (τ, U)) * ampNorm τ b * habX τ (F.map (rotU U)) (1 / 2) v ^ (1 / 2 : ℝ) := by
  obtain ⟨hε0, hεt, hε8, hcε, hc0⟩ := epsAq_facts ht0
  obtain ⟨C1, hC1, h1⟩ := aqHM_le_amp ht0 ht1
  obtain ⟨C2, hC2, h2⟩ := aqI_le hε0 hεt ht1
  obtain ⟨C3, hC3, h3⟩ := aqIII_le hε0 (by linarith) hεt ht1
  obtain ⟨C4, hC4, h4⟩ := aqHH_le ht0 ht1
  refine ⟨C1 + C2 + C3 + C4, by simp [hC1, hC2, hC3, hC4], ?_⟩
  intro F ρ hρ g0 g hd τ hτ U b hamp v
  obtain ⟨hg0, -, -, hgd⟩ := hd
  have hg : ∀ i, Integrable (g i) := fun i => (hgd i).1
  obtain ⟨hb, hbd, hb', hb2, hsb, ⟨B, hB⟩, ⟨B', hB'⟩⟩ := hamp
  have hpi := Real.pi_gt_three
  have hτ8 : 8 ≤ τ := by nlinarith
  have hτ1 : 1 ≤ τ := by linarith
  have hτ0 : 0 < τ := by linarith
  set ε := epsAq t with hεdef
  set F' := F.map (rotU U) with hF'
  set K := Kc τ
  set J := Jc τ
  have hJ : habLev τ J ≤ 1 := (habLev_Jc hτ8).2
  have hK : τ ≤ (2 : ℝ) ^ K := (Kc_spec hτ1).1
  set db : Fin 3 → R3 → ℂ := fun i x => fderiv ℝ b x (habE i) with hdbdef
  have hdbeq : ∀ i, db i = fun x => fderiv ℝ b x (habE i) := fun i => rfl
  have hdbi : ∀ i, Integrable (db i) := fun i =>
    (ContinuousLinearMap.apply ℝ ℂ (habE i)).integrable_comp hb'
  have hbt : MemLp b ⊤ volume :=
    memLp_top_of_bound hbd.continuous.aestronglyMeasurable B (ae_of_all _ hB)
  have hdbt : ∀ i, MemLp (db i) ⊤ volume := by
    intro i
    refine memLp_top_of_bound (hdbi i).aestronglyMeasurable B' (ae_of_all _ fun x => ?_)
    calc ‖fderiv ℝ b x (habE i)‖ ≤ ‖fderiv ℝ b x‖ * ‖habE i‖ := (fderiv ℝ b x).le_opNorm _
      _ = ‖fderiv ℝ b x‖ := by
          rw [show ‖habE i‖ = 1 by unfold habE; simp, mul_one]
      _ ≤ B' := hB' x
  rw [qPair_eq_pieces hτ0 F' K J ε hg0 hg hb hbt hdbi hdbt hbd (fun i x => rfl) v]
  set X := habX τ F' (1 / 2) v ^ (1 / 2 : ℝ)
  set A := ampNorm τ b
  set D := dataNorm t g0 g
  set r := ENNReal.ofReal (τ ^ (-cAq t))
  have rt : ENNReal.ofReal (τ ^ (-t)) ≤ r :=
    ENNReal.ofReal_le_ofReal (rpow_neg_le_cAq hτ1 (by linarith))
  have rε : ENNReal.ofReal (τ ^ (-ε)) ≤ r := ENNReal.ofReal_le_ofReal (rpow_neg_le_cAq hτ1 hcε)
  have ha := eLpNorm_top_le_ampNorm τ b
  have bHM := h1 hτ1 F' hρ hg0 hg hbd hsb hB hB' hdbeq v
  have bI := h2 hτ1 F' hρ K J hJ hg0 hg hb hbd hb' hsb hdbeq v
  have bIII := h3 hτ1 F' K J hJ hg0 hg hb hbd hb' hb2 hdbeq v
  have bHH := h4 hτ1 F' hρ K hK hg0 hg hb hbd hb' hb2 hsb hB hB' hdbeq v
  have bII := aqII_le_frame hτ0 F' K J ε hg0 hg hb hbd hb' hdbeq v
  rw [YII_eq] at bII
  have bIV := aqIV_le_frame hτ0 F' K J ε hg0 hg hb hbd hb' hdbeq v
  have bV := aqV_le_YVt (t := t) ht0 hτ0 F' K J hJ ε hg0 hg hb hbd hb' hb2 hdbeq v
  refine (enorm_add7 _ _ _ _ _ _ _).trans ?_
  calc _ ≤ C1 * r * D * A * X + C2 * r * D * A * X +
        Yq τ F' K J ε g0 g * (kLow * A) * X + C3 * r * D * A * X +
        YIVq τ F' (Finset.range (K + 1)) J ε g0 g * (2 * kLow * A) * X +
        YVt t τ F' K J ε g0 g * A * X + C4 * r * D * A * X := by
        gcongr
        · exact bHM.trans (by gcongr)
        · exact bI.trans (by gcongr)
        · exact bII.trans (by gcongr)
        · exact bIII.trans (by gcongr)
        · exact bIV.trans (by gcongr)
        · exact bHH.trans (by gcongr)
    _ = ((C1 + C2 + C3 + C4) * r * D + Yav t F g0 g (τ, U)) * A * X := by
        unfold Yav; ring

/-! ### The averaged Lemma aq -/

/-- **Averaged Lemma aq.** For `0 < t ≤ 1` there are `C ≠ ⊤`, `c > 0`, `T₀` such that for every
frame `F`, data in `closedBall 0 ρ` (`ρ ≤ 1`), window `[T, 2T]` with `T₀ ≤ T` and threshold
`η ≠ 0`, a measurable `Bad ⊆ ℝ × Rot` of `(Leb|[T,2T] ⊗ rotRho)`-measure
`≤ T · C T^{-c} dataNorm / η` has: off `Bad`, Lemma aq holds on the frame `F.map (rotU U)` with
constant `(C τ^{-c} dataNorm + η) · ampNorm τ b`, for EVERY amplitude `b` at once (the bad set does
not depend on `b`, so `b` may depend on `(τ, U)`). -/
theorem habAqGood {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (F : HabFrame) {ρ : ℝ}, ρ ≤ 1 → ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ},
      HabAqData ρ g0 g → ∀ {T : ℝ}, T₀ ≤ T → ∀ {η : ℝ≥0∞}, η ≠ 0 →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c)) * dataNorm t g0 g) / η ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ b : R3 → ℂ, HabAqAmp ρ b →
          HabAqLe τ (F.map (rotU U)) g0 g b
            ((C * ENNReal.ofReal (τ ^ (-c)) * dataNorm t g0 g + η) * ampNorm τ b) := by
  obtain ⟨Cp, hCp, hp⟩ := qPair_le_Yav ht0 ht1
  have hpi := Real.pi_gt_three
  refine ⟨Cp + cAv t, ENNReal.add_ne_top.2 ⟨hCp, cAv_ne_top ht0 ht1⟩, cAq t,
    (epsAq_facts ht0).2.2.2.2, 16 * π, by nlinarith, ?_⟩
  intro F ρ hρ g0 g hd T hT η hη
  have hg0 := hd.1
  have hg : ∀ i, Integrable (g i) := fun i => (hd.2.2.2 i).1
  have hm := measurable_Yav t F hg0 hg
  refine ⟨{q | η < Yav t F g0 g q}, measurableSet_lt measurable_const hm, ?_, ?_⟩
  · set μ := (volume.restrict (Icc T (2 * T))).prod rotRho
    have hI := lintegral_Yav_le ht0 ht1 F hρ hd hT
    by_cases hηt : η = ⊤
    · have : {q | η < Yav t F g0 g q} = ∅ := by
        ext q; simp [hηt]
      rw [this, measure_empty]; exact zero_le
    calc μ {q | η < Yav t F g0 g q} ≤ μ {q | η ≤ Yav t F g0 g q} :=
          measure_mono fun q (hq : η < Yav t F g0 g q) => (show η ≤ Yav t F g0 g q from hq.le)
      _ ≤ (∫⁻ q, Yav t F g0 g q ∂μ) / η := meas_ge_le_lintegral_div hm.aemeasurable hη hηt
      _ ≤ ENNReal.ofReal T * (cAv t * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g) / η := by
          gcongr
      _ ≤ ENNReal.ofReal T * ((Cp + cAv t) * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g) /
          η := by gcongr; exact le_add_self
  · intro τ hτ U hU b hb v
    have hY : Yav t F g0 g (τ, U) ≤ η := not_lt.1 hU
    refine (hp F hρ hd (le_trans hT hτ.1) U hb v).trans ?_
    gcongr
    · exact le_self_add

end MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
