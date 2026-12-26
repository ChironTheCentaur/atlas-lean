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
  have r1 : (1 / 2 : ℝ) ^ (1 / 64 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have r2 : (1 / 2 : ℝ) ^ (1 / 16 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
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

end MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
