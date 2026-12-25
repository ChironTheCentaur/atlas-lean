/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D
public import MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg
public import MathlibExt.Analysis.Scattering.HyperbolicBackground3D

/-!
# Smallness of the semigeodesic gauge on a curved height background (BR1-Curved R4)

Background `g₀ = e^{2m(x₀)} δ` (cometric `G₀ = heightCometric m`, any smooth `m`), start plane
`x₀ = c`, Euclidean ball `B = ball 0 r` above the plane (`c ≤ -r`, `|c| + 3r ≤ R`). For every
`ε > 0` there is `δ > 0` such that every cometric `G = g⁻¹` with `‖D^k (G - G₀)‖ ≤ δ`
(`k ≤ 18`, all `x`) has, at every `x ∈ B`, with `ψ = gaugeMap hG hR m c` and
`f = gaugeTensor hG hR g m c`:

* (S1) `‖Dψ x - id‖ ≤ ε`, (S2) `‖D^16 f_ij x‖ ≤ ε`, (S3) `|f_ij x| ≤ ε`

(`exists_gaugeSmall_height`), and the hyperbolic instance `exists_gaugeSmall_hyp`
(`m = hypProfile`). This is the curved analogue of `SemigeodesicGaugeSmall3D.exists_gaugeSmall`
(flat `m = 0`, cube).

Route. On `B` the gauge is `ψ̂_G = π ∘ Φ_G ∘ ι` with `Φ_G` the time-1 flow of the time-lifted cut-off
field (`liftFlow`) and `ι x = ((c, x'; e^{m(c)} e₀), τ̃(x₀))`, `τ̃` the gauge time `∫_c^{x₀} e^m`
multiplied by a bump that is `1` on `[-r₁, r₁]` (so `ι` has globally bounded derivatives).
`MetricFieldDifferenceBg.exists_fieldDiffBg` + `flowDiffBound` + Faà di Bruno give
`‖D^j (ψ̂_G - ψ̂_{G₀})‖ ≤ C δ` everywhere, and `ψ̂_{G₀} = id` on `B` since the `x₀`-lines are
`g₀`-geodesics (`gaugeMap_eq_self_of_segment`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D

open Real Metric Set Filter Function
open scoped RealInnerProductSpace NNReal Nat
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.MetricFieldDifference
open MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D
open MathlibExt.Analysis.ODE.FlowDifference
open MathlibExt.Analysis.ODE.FlowTimeLift
open MathlibExt.Analysis.Calculus.CompDifference

open ContinuousLinearMap (compL compL_apply norm_compL_le)

noncomputable section

local notation "E3" => Ed 3
local notation "P3" => Phase 3

local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance

/-! ## Bounds on compact sets -/

/-- Finitely many derivatives of a smooth map are bounded on a compact set. -/
theorem exists_bound_iteratedFDeriv_on {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set X} (hK : IsCompact K) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  have hc : Continuous fun x => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i f x‖ :=
    continuous_finsetSum _ fun i _ =>
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun i hi x hx => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ i f x‖ ≤ ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i f x‖ :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have h2 := hB x hx
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h2
  exact h1.trans (h2.trans (le_max_left _ _))

/-! ## The bumped gauge time and the input map `ι` -/

variable (m : ℝ → ℝ) (c : ℝ)

/-- `1` on `[-r₁, r₁]`, `0` off `(-(r₁ + 1), r₁ + 1)`. -/
def timeBump {r₁ : ℝ} (hr₁ : 0 < r₁) : ContDiffBump (0 : ℝ) := ⟨r₁, r₁ + 1, hr₁, by linarith⟩

/-- The bumped gauge time `τ̃ = β · τ`. -/
def tauHat {r₁ : ℝ} (hr₁ : 0 < r₁) (s : ℝ) : ℝ := timeBump hr₁ s * gaugeTime m c s

lemma tauHat_eq {r₁ : ℝ} (hr₁ : 0 < r₁) {s : ℝ} (hs : |s| ≤ r₁) :
    tauHat m c hr₁ s = gaugeTime m c s := by
  rw [tauHat, (timeBump hr₁).one_of_mem_closedBall (by
    simpa [timeBump, mem_closedBall, Real.dist_eq] using hs), one_mul]

variable {m}

lemma contDiff_tauHat (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ContDiff ℝ (⊤ : ℕ∞) (tauHat m c hr₁) := by
  have : ContDiff ℝ (⊤ : ℕ∞) (gaugeTime m c) :=
    contDiff_infty.mpr fun n => contDiff_gaugeTime hm c n
  exact (timeBump hr₁).contDiff.mul this

lemma tauHat_eq_zero {r₁ : ℝ} (hr₁ : 0 < r₁) (s : ℝ) (hs : r₁ + 1 ≤ ‖s‖) :
    tauHat m c hr₁ s = 0 := by
  rw [tauHat, (timeBump hr₁).zero_of_le_dist (by simpa [timeBump, Real.dist_eq] using hs),
    zero_mul]

/-- The affine part of `ι`. -/
def inAff : E3 →L[ℝ] P3 × ℝ :=
  (((ContinuousLinearMap.id ℝ E3) - proj0.smulRight e0).prod 0).prod 0

/-- The time part of `ι`. -/
def inTime : ℝ →L[ℝ] P3 × ℝ := ContinuousLinearMap.inr ℝ P3 ℝ

variable (m)

/-- The input map `ι x = ((c, x'; e^{m(c)} e₀), τ̃(x₀))`. -/
def gaugeInHat {r₁ : ℝ} (hr₁ : 0 < r₁) (x : E3) : P3 × ℝ :=
  (gaugeDatum m c x, tauHat m c hr₁ (x 0))

variable {m}

lemma gaugeInHat_eq {r₁ : ℝ} (hr₁ : 0 < r₁) :
    gaugeInHat m c hr₁ = fun x => (inAff x + (((c • e0, gaugeCovector m c) : P3), (0 : ℝ))) +
      inTime (tauHat m c hr₁ (proj0 x)) := by
  funext x
  simp only [gaugeInHat, gaugeDatum, gaugeBase, inAff, inTime]
  ext <;> simp [ContinuousLinearMap.prod_apply, sub_smul]
  · abel

lemma contDiff_gaugeInHat (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ContDiff ℝ (⊤ : ℕ∞) (gaugeInHat m c hr₁) := by
  rw [gaugeInHat_eq]
  exact (inAff.contDiff.add contDiff_const).add
    (inTime.contDiff.comp ((contDiff_tauHat c hm hr₁).comp proj0.contDiff))

/-- **`ι` has globally bounded derivatives of order `≥ 1`.** -/
theorem exists_bound_gaugeInHat (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r₁ : ℝ} (hr₁ : 0 < r₁) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i (gaugeInHat m c hr₁) x‖ ≤ D
    := by
  have hτb : IsBoundedContDiff n (tauHat m c hr₁) :=
    isBoundedContDiff_of_compact_support (contDiff_tauHat c hm hr₁) (tauHat_eq_zero c hr₁) n
  obtain ⟨Bτ, hBτ0, hBτ⟩ := exists_uniform_bound hτb.2
  have hpos : 0 ≤ ‖inAff‖ + ‖inTime‖ * Bτ := by positivity
  refine ⟨‖inAff‖ + ‖inTime‖ * Bτ + 1, by linarith, fun i hi1 hi x => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have ha : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E3 => inAff x + (((c • e0, gaugeCovector m c) : P3), (0 : ℝ))) :=
    inAff.contDiff.add contDiff_const
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => inTime (tauHat m c hr₁ (proj0 x))) :=
    inTime.contDiff.comp ((contDiff_tauHat c hm hr₁).comp proj0.contDiff)
  rw [gaugeInHat_eq, show (fun x : E3 => (inAff x + (((c • e0, gaugeCovector m c) : P3),
      (0 : ℝ))) + inTime (tauHat m c hr₁ (proj0 x))) =
      (fun x : E3 => inAff x + (((c • e0, gaugeCovector m c) : P3), (0 : ℝ))) +
        fun x : E3 => inTime (tauHat m c hr₁ (proj0 x)) from rfl,
    iteratedFDeriv_add_apply (ha.of_le hi').contDiffAt (ht.of_le hi').contDiffAt]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖iteratedFDeriv ℝ i
      (fun x : E3 => inAff x + (((c • e0, gaugeCovector m c) : P3), (0 : ℝ))) x‖ ≤ ‖inAff‖ := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [iteratedFDeriv_succ_add_const]
    have := inAff.norm_iteratedFDeriv_comp_left (f := fun x : E3 => x)
      contDiff_id.contDiffAt (le_refl ((j + 1 : ℕ) : WithTop ℕ∞)) (x := x)
    refine this.trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_iteratedFDeriv_id_le hi1 x)
  have h2 : ‖iteratedFDeriv ℝ i (fun x : E3 => inTime (tauHat m c hr₁ (proj0 x))) x‖ ≤
      ‖inTime‖ * Bτ := by
    have hc : ContDiff ℝ i (fun x : E3 => tauHat m c hr₁ (proj0 x)) :=
      ((contDiff_tauHat c hm hr₁).comp proj0.contDiff).of_le hi'
    refine (inTime.norm_iteratedFDeriv_comp_left hc.contDiffAt le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcomp : (fun x : E3 => tauHat m c hr₁ (proj0 x)) = tauHat m c hr₁ ∘ proj0 := rfl
    rw [hcomp, proj0.iteratedFDeriv_comp_right ((contDiff_tauHat c hm hr₁).of_le hi') x le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : ‖proj0‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [proj0_apply, one_mul]
      exact PiLp.norm_apply_le w 0
    calc ‖iteratedFDeriv ℝ i (tauHat m c hr₁) (proj0 x)‖ * ∏ _ : Fin i, ‖proj0‖
        ≤ Bτ * 1 := by
          refine mul_le_mul (hBτ i hi _) ?_ (by positivity) hBτ0
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hp
      _ = Bτ := mul_one _
  linarith


/-! ## The global gauge map `ψ̂` -/

section Hat

variable {T : ℝ} (hT : 0 ≤ T) {R : ℝ} (hR : 0 < R)

variable (m) in
/-- The global gauge map `ψ̂ = π ∘ Φ ∘ ι`. -/
def gaugeHatB {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {r₁ : ℝ} (hr₁ : 0 < r₁) (x : E3) : E3 :=
  (liftFlow hT hR hG (gaugeInHat m c hr₁ x)).1.1

lemma contDiff_gaugeHatB (hm : ContDiff ℝ (⊤ : ℕ∞) m) {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (n : ℕ) : ContDiff ℝ n (gaugeHatB m c hT hR hG hr₁) :=
  contDiff_fst.comp (contDiff_fst.comp ((contDiff_liftFlow hT hR hG n).comp
    ((contDiff_gaugeInHat c hm hr₁).of_le (by exact_mod_cast le_top))))

/-- **`ψ̂ = ψ` where `|x₀| ≤ r₁` and the gauge time is at most `T + 1`.** -/
theorem gaugeHatB_eq_gaugeMap {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {r₁ : ℝ}
    (hr₁ : 0 < r₁) {x : E3} (hx : |x 0| ≤ r₁) (hτ : |gaugeTime m c (x 0)| ≤ T + 1) :
    gaugeHatB m c hT hR hG hr₁ x = gaugeMap hG hR m c x := by
  have e : gaugeInHat m c hr₁ x = (gaugeDatum m c x, gaugeTime m c (x 0)) := by
    simp only [gaugeInHat, tauHat_eq m c hr₁ hx]
  have hb := hamCutoffField_bounds (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R)
  have h := odeGlobalFlow_timeLift_one hb.choose_spec.choose_spec.1 hb.choose_spec.choose_spec.2
    (liftBounds hT hR hG).choose_spec.choose_spec.1 (liftBounds hT hR hG).choose_spec.choose_spec.2
    (gaugeDatum m c x) (gaugeTime m c (x 0)) 1
  rw [one_mul, timeWeight_eq hT hτ] at h
  simp only [gaugeHatB, liftFlow, e, h, gaugeMap]
  rfl

/-- **The background gauge is the identity on the ball.** -/
theorem gaugeHatB_bg_eventuallyEq (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r r₁ : ℝ} (hr₁ : 0 < r₁)
    (hrr : r ≤ r₁) (hcr : c ≤ -r) (hRr : 2 * |c| + 3 * r ≤ R)
    (hTt : ∀ y ∈ ball (0 : E3) r, |gaugeTime m c (y 0)| ≤ T + 1) {x : E3}
    (hx : x ∈ ball (0 : E3) r) :
    gaugeHatB m c hT hR (isCometric_height hm) hr₁ =ᶠ[nhds x] fun y => y := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have hyn : ‖y‖ < r := mem_ball_zero_iff.mp hy
  have hy0 : |y 0| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y 0
    rwa [Real.norm_eq_abs] at this
  have hcy : c ≤ y 0 := by linarith [neg_abs_le (y 0)]
  rw [gaugeHatB_eq_gaugeMap c hT hR _ hr₁ (by linarith) (hTt y hy)]
  refine (gaugeMap_eq_self_of_segment (isCometric_height hm) hR hm hcy
    (fun _ _ => EventuallyEq.rfl) fun s hs => ?_).2
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hc : |c| = -c := abs_of_nonpos (by linarith [hcr, (show (0 : ℝ) ≤ r by
    linarith [norm_nonneg y])])
  simp only [linePoint, gaugeBase]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le y ((y 0 - c) • e0)) ‖(s - c) • e0‖).trans ?_
  rw [norm_smul, norm_smul, he0, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ y 0 - c), abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - c)]
  linarith [hs.2, le_abs_self (y 0)]

end Hat

/-- **Order-`k` closeness of `ψ̂_G` to `ψ̂_{G₀}`, everywhere.** -/
theorem exists_gaugeHatB_diff (hm : ContDiff ℝ (⊤ : ℕ∞) m) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C δ₁ : ℝ, 0 ≤ C ∧ 0 < δ₁ ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G, ∀ δ : ℝ,
      δ ≤ δ₁ →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G y - heightCometric m y) x‖ ≤ δ) →
      ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => gaugeHatB m c hT hR hG hr₁ y -
        gaugeHatB m c hT hR (isCometric_height hm) hr₁ y) x‖ ≤ C * δ := by
  have hG₀ := isCometric_height hm
  obtain ⟨CF, BF, δ₀, hCF, hBF, hδ₀, hfield⟩ := exists_fieldDiffBg hG₀ hR k
  obtain ⟨B0, hB00, hB0⟩ := exists_uniform_bound (isBoundedContDiff_cutField hG₀ hR (k + 1)).2
  obtain ⟨Kh, hKh0, hKh⟩ := exists_bound_timeWeight hT (k + 1)
  obtain ⟨D, hD1, hD⟩ := exists_bound_gaugeInHat c hm hr₁ k
  set B : ℝ := 2 ^ (k + 1) * Kh * max BF B0
  obtain ⟨Cφ, hCφ, hflow⟩ := flowDiffBound k hk (P3 × ℝ) 1 B
  refine ⟨k ! * (Cφ * (2 ^ k * Kh * CF)) * D ^ k, δ₀, by positivity, hδ₀,
    fun G hG δ hδ hGb j hj x => ?_⟩
  obtain ⟨hdiff, hVGb⟩ := hfield G hG δ hδ hGb
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
  set η := 2 ^ k * Kh * (CF * δ)
  have hw : ∀ n : ℕ, ContDiff ℝ n (timeWeight T hT) := fun n =>
    (contDiff_timeWeight hT).of_le (by exact_mod_cast le_top)
  have hcG : ∀ n : ℕ, ContDiff ℝ n (cutField G hR) := fun n =>
    (contDiff_cutField hG hR).of_le (by exact_mod_cast le_top)
  have hc0 : ∀ n : ℕ, ContDiff ℝ n (cutField (heightCometric m) hR) := fun n =>
    (contDiff_cutField hG₀ hR).of_le (by exact_mod_cast le_top)
  have hpow : ∀ i ≤ k + 1, (2 : ℝ) ^ i ≤ 2 ^ (k + 1) := fun i hi =>
    pow_le_pow_right₀ (by norm_num) hi
  have hVb : ∀ i, 1 ≤ i → i ≤ k → ∀ p,
      ‖iteratedFDeriv ℝ i (liftField hT hR G) p‖ ≤ B := fun i _ hi p => by
    refine (norm_iteratedFDeriv_timeLift_le (n := k) (hw k) (hcG k) hBF
      (fun i hi a => hKh i (by omega) a) hVGb i hi p).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hpow i (by omega)) hKh0) (le_max_left _ _)
      hBF (by positivity)
  have hWb : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ p,
      ‖iteratedFDeriv ℝ i (liftField hT hR (heightCometric m)) p‖ ≤ B := fun i _ hi p => by
    refine (norm_iteratedFDeriv_timeLift_le (n := k + 1) (hw (k + 1)) (hc0 (k + 1)) hB00 hKh hB0
      i hi p).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hpow i hi) hKh0) (le_max_right _ _)
      hB00 (by positivity)
  have hη : ∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i
      (fun y => liftField hT hR G y - liftField hT hR (heightCometric m) y) p‖ ≤ η := by
    intro i hi p
    have heq : (fun y => liftField hT hR G y - liftField hT hR (heightCometric m) y) =
        timeLift (timeWeight T hT)
          (fun y => cutField G hR y - cutField (heightCometric m) hR y) :=
      funext (timeLift_sub _ _ _)
    rw [heq]
    refine (norm_iteratedFDeriv_timeLift_le (n := k) (hw k) ((hcG k).sub (hc0 k))
      (by positivity) (fun i hi a => hKh i (by omega) a) hdiff i hi p).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) hKh0) (by positivity)
  have hfl := hflow (liftField hT hR G) (liftField hT hR (heightCometric m)) _ _ _ _
    (liftBounds hT hR hG).choose_spec.choose_spec.1 (liftBounds hT hR hG).choose_spec.choose_spec.2
    (liftBounds hT hR hG₀).choose_spec.choose_spec.1
    (liftBounds hT hR hG₀).choose_spec.choose_spec.2 η
    (contDiff_timeLift (hw k) (hcG k)) (contDiff_timeLift (hw (k + 1)) (hc0 (k + 1)))
    hVb hWb hη 1 ⟨zero_le_one, le_rfl⟩
  set Pr : P3 × ℝ →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp
    (ContinuousLinearMap.fst ℝ P3 ℝ)
  have hPr : ‖Pr‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ E3 E3)
      (ContinuousLinearMap.norm_fst_le ℝ P3 ℝ) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  set H : P3 × ℝ → E3 := fun p => Pr (liftFlow hT hR hG p - liftFlow hT hR hG₀ p)
  have hHc : ContDiff ℝ j H := Pr.contDiff.comp
    ((contDiff_liftFlow hT hR hG j).sub (contDiff_liftFlow hT hR hG₀ j))
  have heq : (fun y => gaugeHatB m c hT hR hG hr₁ y - gaugeHatB m c hT hR hG₀ hr₁ y) =
      H ∘ gaugeInHat m c hr₁ := by
    funext y; simp [H, Pr, gaugeHatB]
  rw [heq]
  have hH1 : ∀ i ≤ j, ∀ p, ‖iteratedFDeriv ℝ i H p‖ ≤ Cφ * η := by
    intro i hi p
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ i := le_rfl
    refine (Pr.norm_iteratedFDeriv_comp_left ((contDiff_liftFlow hT hR hG i).sub
      (contDiff_liftFlow hT hR hG₀ i)).contDiffAt hi').trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hPr).trans ?_
    rw [show (fun y => liftFlow hT hR hG y - liftFlow hT hR hG₀ y) =
        liftFlow hT hR hG - liftFlow hT hR hG₀ from rfl,
      iteratedFDeriv_sub_apply (contDiff_liftFlow hT hR hG i).contDiffAt
        (contDiff_liftFlow hT hR hG₀ i).contDiffAt]
    exact hfl i (by omega) p
  have hcomp := norm_iteratedFDeriv_comp_le hHc
    ((contDiff_gaugeInHat c hm hr₁).of_le (by exact_mod_cast le_top)) le_rfl x
    (C := Cφ * η) (D := D) (fun i hi => hH1 i hi _)
    (fun i hi1 hi => (hD i hi1 (by omega) x).trans (le_self_pow₀ hD1 (by omega)))
  refine hcomp.trans ?_
  have hf : (j ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hj
  have hp : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD1 hj
  calc (j ! : ℝ) * (Cφ * η) * D ^ j ≤ k ! * (Cφ * η) * D ^ k :=
        mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) hp (by positivity)
          (by positivity)
    _ = k ! * (Cφ * (2 ^ k * Kh * CF)) * D ^ k * δ := by simp only [η]; ring


/-! ## The background metric and a local inverse layer -/

variable (m) in
/-- The background metric `g₀ = e^{2m(x₀)} I`. -/
def metric0 (y : E3) : E3 →L[ℝ] E3 := Real.exp (2 * m (y 0)) • ContinuousLinearMap.id ℝ E3

lemma contDiff_expHeight (hm : ContDiff ℝ (⊤ : ℕ∞) m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : E3 => Real.exp (2 * m (y 0))) :=
  (contDiff_const.mul (hm.comp proj0.contDiff)).exp

lemma contDiff_metric0 (hm : ContDiff ℝ (⊤ : ℕ∞) m) : ContDiff ℝ (⊤ : ℕ∞) (metric0 m) :=
  (contDiff_expHeight hm).smul contDiff_const

lemma heightCometric_apply (y : E3) :
    heightCometric m y = Real.exp (-2 * m (y 0)) • ContinuousLinearMap.id ℝ E3 := rfl

/-- **Local inverse layer.** If `g ∘ G = id` and `‖D^j (G - G₀)‖ ≤ δ` (`j ≤ n`) then on
`closedBall 0 (ρ + 1)` the metric `g` agrees with a smooth `g_l` with `‖D^j (g_l - g₀)‖ ≤ C δ`.
Proof by conformal rescaling: `G̃ = id + χ e^{2μ} (G - G₀)` is globally close to `id`, so
`MetricFieldDifference.exists_inverseDiff` applies, and `g = e^{2μ} G̃⁻¹` where `χ = 1`. -/
theorem exists_localInverse (hm : ContDiff ℝ (⊤ : ℕ∞) m) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∃ C δ₂ : ℝ, 0 ≤ C ∧ 0 < δ₂ ∧ ∀ (G g : E3 → E3 →L[ℝ] E3) (δ : ℝ), δ ≤ δ₂ →
      ContDiff ℝ (⊤ : ℕ∞) G → (∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G y - heightCometric m y) x‖ ≤ δ) →
      ∃ gl : E3 → E3 →L[ℝ] E3, ContDiff ℝ (⊤ : ℕ∞) gl ∧ (∀ y : E3, ‖y‖ ≤ ρ + 1 → g y = gl y) ∧
        ∀ j ≤ n, ∀ x : E3, ‖x‖ ≤ ρ + 1 →
          ‖iteratedFDeriv ℝ j (fun y => gl y - metric0 m y) x‖ ≤ C * δ := by
  set bw : E3 → ℝ := fun y => locBump hρ y * Real.exp (2 * m (y 0))
  have hφs : ContDiff ℝ (⊤ : ℕ∞) bw := (contDiff_locBump hρ).mul (contDiff_expHeight hm)
  have hφb : IsBoundedContDiff n bw :=
    isBoundedContDiff_of_compact_support hφs (R := ρ + 2)
      (fun y hy => by simp [bw, locBump_eq_zero hρ y hy]) n
  obtain ⟨Bφ, hBφ0, hBφ⟩ := exists_uniform_bound hφb.2
  obtain ⟨Be, hBe0, hBe⟩ := exists_bound_iteratedFDeriv_on (contDiff_expHeight hm)
    (isCompact_closedBall (0 : E3) (ρ + 1)) n
  obtain ⟨Cinv, hCinv0, hinv⟩ := exists_inverseDiff (d := 3) n
  refine ⟨2 ^ n * (Be * (Cinv * (2 ^ n * Bφ))), 1 / (4 * (2 ^ n * (Bφ + 1))), by positivity,
    by positivity, fun G g δ hδ hGs hgG hGb => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
  have hG₀s : ContDiff ℝ (⊤ : ℕ∞) (heightCometric m) := (isCometric_height hm).smooth
  set Gt : E3 → E3 →L[ℝ] E3 := fun y =>
    ContinuousLinearMap.id ℝ E3 + bw y • (G y - heightCometric m y)
  have hGts : ContDiff ℝ (⊤ : ℕ∞) Gt := contDiff_const.add (hφs.smul (hGs.sub hG₀s))
  set δ' : ℝ := 2 ^ n * (Bφ * δ)
  have hδ'4 : δ' ≤ 1 / 4 := by
    have h1 : δ * (4 * (2 ^ n * (Bφ + 1))) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact hδ
    have : δ' ≤ δ * (2 ^ n * (Bφ + 1)) := by
      simp only [δ']; nlinarith [pow_pos (two_pos (α := ℝ)) n]
    nlinarith
  have hGtb : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j
      (fun y => Gt y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ' := by
    intro j hj x
    have heq : (fun y => Gt y - ContinuousLinearMap.id ℝ E3) =
        fun y => bw y • (G y - heightCometric m y) := by
      funext y; simp [Gt]
    rw [heq]
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    refine (norm_iteratedFDeriv_smul_le' (hφs.of_le hj') ((hGs.sub hG₀s).of_le hj') x
      (fun i hi => hBφ i (by omega) x) (fun i hi => hGb i (by omega) x)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
  have hu : ∀ y, IsUnit (Gt y) := fun y => by
    have := hGtb 0 (Nat.zero_le _) y
    rw [norm_iteratedFDeriv_zero] at this
    exact isUnit_of_norm_sub_id_lt (this.trans_lt (by linarith))
  set gt : E3 → E3 →L[ℝ] E3 := fun y => Ring.inverse (Gt y)
  have hgt : ∀ y, (gt y).comp (Gt y) = ContinuousLinearMap.id ℝ E3 := fun y => by
    have := Ring.inverse_mul_cancel _ (hu y)
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] at this
  obtain ⟨hgts, hgtb⟩ := hinv Gt gt δ' hδ'4 hGts hgt hGtb
  refine ⟨fun y => Real.exp (2 * m (y 0)) • gt y, (contDiff_expHeight hm).smul hgts,
    fun y hy => ?_, fun j hj x hx => ?_⟩
  · have hχ : locBump hρ y = 1 := (locBump hρ).one_of_mem_closedBall (by
      simpa [locBump, mem_closedBall, dist_zero_right] using hy)
    set a := Real.exp (2 * m (y 0))
    have ha : Real.exp (-2 * m (y 0)) = a⁻¹ := by
      rw [show -2 * m (y 0) = -(2 * m (y 0)) by ring, Real.exp_neg]
    have hapos : a ≠ 0 := (Real.exp_pos _).ne'
    have hbw : bw y = a := by simp only [bw, hχ, one_mul, a]
    have hGty : Gt y = a • G y := by
      show ContinuousLinearMap.id ℝ E3 + bw y • (G y - heightCometric m y) = a • G y
      rw [hbw, heightCometric_apply, ha, smul_sub, smul_smul, mul_inv_cancel₀ hapos, one_smul]
      abel
    have h1 : gt y * Gt y = (a⁻¹ • g y) * Gt y := by
      rw [show gt y * Gt y = (gt y).comp (Gt y) from rfl, hgt y, hGty]
      show ContinuousLinearMap.id ℝ E3 = (a⁻¹ • g y).comp (a • G y)
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        inv_mul_cancel₀ hapos, one_smul, hgG y]
    have h2 : gt y = a⁻¹ • g y := (hu y).mul_left_inj.mp h1
    show g y = a • gt y
    rw [h2, smul_smul, mul_inv_cancel₀ hapos, one_smul]
  · have heq : (fun y => Real.exp (2 * m (y 0)) • gt y - metric0 m y) =
        fun y => Real.exp (2 * m (y 0)) • (gt y - ContinuousLinearMap.id ℝ E3) := by
      funext y; simp [metric0, smul_sub]
    rw [heq]
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    have hxK : x ∈ closedBall (0 : E3) (ρ + 1) := by
      simpa [mem_closedBall, dist_zero_right] using hx
    refine (norm_iteratedFDeriv_smul_le' ((contDiff_expHeight hm).of_le hj')
      ((hgts.sub contDiff_const).of_le hj') x (fun i hi => hBe i (by omega) x hxK)
      (fun i hi => hgtb i (by omega) x)).trans ?_
    calc 2 ^ j * (Be * (Cinv * δ')) ≤ 2 ^ n * (Be * (Cinv * δ')) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      _ = 2 ^ n * (Be * (Cinv * (2 ^ n * Bφ))) * δ := by simp only [δ']; ring

end

end MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D
