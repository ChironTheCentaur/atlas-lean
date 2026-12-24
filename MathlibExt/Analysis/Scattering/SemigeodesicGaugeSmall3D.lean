/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D
public import MathlibExt.Analysis.ODE.FlowTimeLift

/-!
# Smallness of the semigeodesic gauge in `C^16` (BR1 smallness, pieces P4-P6)

Flat background `m = 0`, plane `x₀ = c = -L/2`, open cube `Q_L = openCube 3 L` with `L ≤ R`.
If the cometric `G = g⁻¹` satisfies `‖D^k (G - id)‖ ≤ δ` for `k ≤ 18`, then on `Q_L`

* (S1) `‖Dψ - id‖ ≤ ε`,  (S2) `‖D^16 f_ij‖ ≤ ε`,  (S3) `|f_ij| ≤ ε`,

for `ψ = gaugeMap hG hR 0 c` and `f = gaugeTensor hG hR g 0 c` (`exists_gaugeSmall`).

Route for (S2). On the cube `ψ_G = ψ̂_G := π ∘ Φ_G ∘ ι`, `ι x = ((c, x'; e₀), x₀ - c)` affine and
`Φ_G` the time-1 flow of the lifted field `(q, a) ↦ (w(a) • V_G q, 0)` (`FlowTimeLift`), so the
joint `(q, t)` derivatives of the flow are space derivatives of `Φ_G` and `flowDiffBound 17` bounds
`D^j(ψ̂_G - ψ̂_flat)` for `j ≤ 17` (`exists_gaugeHat_diff`). Since `ψ̂_flat = id` on the cube,
`P = Dψ̂_G` has `D^i(P - id)` small, `A = g ∘ ψ̂_G` has `D^i(A - id)` small (inverse layer +
Faà di Bruno bound `norm_iteratedFDeriv_comp_le'`), and
`f = ⟨(A - id)P e_i, P e_j⟩ + ⟨(P - id)e_i, e_j⟩ + ⟨e_i, (P - id)e_j⟩ + ⟨(P - id)e_i, (P - id)e_j⟩`
is a sum of bilinear expressions with one small factor each (Leibniz).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D

open Real Metric Set Filter Topology Function
open scoped RealInnerProductSpace NNReal Nat
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.MetricFieldDifference
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D
open MathlibExt.Analysis.ODE.FlowDifference
open MathlibExt.Analysis.ODE.FlowTimeLift
open MathlibExt.Analysis.Calculus.CompDifference

open ContinuousLinearMap (compL compL_apply norm_compL_le)

noncomputable section

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-! ## Leibniz with one small factor -/

section Leibniz

variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem norm_iteratedFDeriv_bilinear_le (B : Y →L[ℝ] Z →L[ℝ] W) {f : X → Y} {g : X → Z} {n : ℕ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (x : X) {a b : ℝ}
    (ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a) (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤ ‖B‖ * (2 ^ n * (a * b)) := by
  refine (B.norm_iteratedFDeriv_le_of_bilinear hf hg x le_rfl).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg B)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hsum : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (n - i) g x‖ ≤ (n.choose i : ℝ) * (a * b) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i hin) (hb (n - i) (by omega))
      (norm_nonneg _) ha0) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hsum).trans_eq ?_
  rw [← Finset.sum_mul]
  have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [this]

end Leibniz

/-! ## The time-lifted flow and the global gauge map `ψ̂` -/

section Hat

variable {L : ℝ} (hL : 0 ≤ L) {R : ℝ} (hR : 0 < R)

/-- The lifted cut-off geodesic field on `P3 × ℝ`. -/
abbrev liftField (G : E3 → E3 →L[ℝ] E3) : P3 × ℝ → P3 × ℝ :=
  timeLift (timeWeight L hL) (cutField G hR)

lemma isBoundedContDiff_liftField {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (n : ℕ) :
    IsBoundedContDiff n (liftField hL hR G) := by
  refine ⟨contDiff_timeLift ((contDiff_timeWeight hL).of_le (by exact_mod_cast le_top))
    ((contDiff_cutField hG hR).of_le (by exact_mod_cast le_top)), fun k hk => ?_⟩
  obtain ⟨Kh, -, hKh⟩ := exists_bound_timeWeight hL n
  obtain ⟨β, hβ0, hβ⟩ := exists_uniform_bound (isBoundedContDiff_cutField hG hR n).2
  exact ⟨_, norm_iteratedFDeriv_timeLift_le (n := n)
    ((contDiff_timeWeight hL).of_le (by exact_mod_cast le_top))
    ((contDiff_cutField hG hR).of_le (by exact_mod_cast le_top)) hβ0 hKh hβ k hk⟩

lemma liftBounds {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) :
    ∃ M K : ℝ≥0, (∀ p, ‖liftField hL hR G p‖ ≤ M) ∧ LipschitzWith K (liftField hL hR G) :=
  isBoundedContDiff_bounds le_rfl (isBoundedContDiff_liftField hL hR hG 1)

/-- The time-1 flow of the lifted field. -/
def liftFlow {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (p : P3 × ℝ) : P3 × ℝ :=
  odeGlobalFlow (liftBounds hL hR hG).choose_spec.choose_spec.1
    (liftBounds hL hR hG).choose_spec.choose_spec.2 1 p

lemma contDiff_liftFlow {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (n : ℕ) :
    ContDiff ℝ n (liftFlow hL hR hG) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := odeGlobalFlow_contDiff 1 le_rfl (isBoundedContDiff_liftField hL hR hG 1)
      (liftBounds hL hR hG).choose_spec.choose_spec.1
      (liftBounds hL hR hG).choose_spec.choose_spec.2
    exact (h.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  · have h := odeGlobalFlow_contDiff n hn (isBoundedContDiff_liftField hL hR hG n)
      (liftBounds hL hR hG).choose_spec.choose_spec.1
      (liftBounds hL hR hG).choose_spec.choose_spec.2
    exact h.comp (contDiff_id.prodMk contDiff_const)

/-- The affine input `ι x = ((c, x'; e₀), x₀ - c)`, `c = -L/2`. -/
def gaugeIn (L : ℝ) (x : E3) : P3 × ℝ := (gaugeDatum m0 (-(L / 2)) x, x 0 + L / 2)

/-- `ι = Dι + b` with `Dι = gaugeInDeriv m0 0`. -/
lemma gaugeIn_eq (L : ℝ) (x : E3) :
    gaugeIn L x = gaugeInDeriv m0 0 x + ((((-(L / 2)) • e0, e0) : P3), L / 2) := by
  rw [gaugeInDeriv_apply]
  simp only [gaugeIn, gaugeDatum, gaugeBase, gaugeCovector, m0, Real.exp_zero, one_smul, one_mul]
  ext <;> simp [add_comm] <;>
    first | abel | (simp only [neg_smul, one_smul, zsmul_eq_mul, smul_eq_mul]; ring)

/-- The global gauge map `ψ̂ = π ∘ Φ ∘ ι`. -/
def gaugeHat {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (x : E3) : E3 :=
  (liftFlow hL hR hG (gaugeIn L x)).1.1

lemma contDiff_gaugeHat {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (n : ℕ) :
    ContDiff ℝ n (gaugeHat hL hR hG) := by
  have hin : ContDiff ℝ n (gaugeIn L) := by
    have : gaugeIn L = fun x => gaugeInDeriv m0 0 x + ((((-(L / 2)) • e0, e0) : P3), L / 2) :=
      funext (gaugeIn_eq L)
    rw [this]; exact (gaugeInDeriv m0 0).contDiff.add contDiff_const
  exact (contDiff_fst.comp (contDiff_fst.comp ((contDiff_liftFlow hL hR hG n).comp hin)))

/-- **`ψ̂ = ψ` where the gauge time is at most `L + 1`.** -/
theorem gaugeHat_eq_gaugeMap {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {x : E3}
    (hx : |x 0 + L / 2| ≤ L + 1) :
    gaugeHat hL hR hG x = gaugeMap hG hR m0 (-(L / 2)) x := by
  have hb := hamCutoffField_bounds (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R)
  have h := odeGlobalFlow_timeLift_one hb.choose_spec.choose_spec.1 hb.choose_spec.choose_spec.2
    (liftBounds hL hR hG).choose_spec.choose_spec.1 (liftBounds hL hR hG).choose_spec.choose_spec.2
    (gaugeDatum m0 (-(L / 2)) x) (x 0 + L / 2) 1
  rw [one_mul, timeWeight_eq hL hx] at h
  simp only [gaugeHat, liftFlow, gaugeIn, h, gaugeMap, gaugeTime_m0]
  rw [show x 0 - -(L / 2) = x 0 + L / 2 by ring]
  rfl

theorem gaugeHat_eventuallyEq {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {x : E3}
    (hx : x ∈ openCube 3 L) :
    gaugeHat hL hR hG =ᶠ[nhds x] gaugeMap hG hR m0 (-(L / 2)) := by
  filter_upwards [(isOpen_openCube L).mem_nhds hx] with y hy
  refine gaugeHat_eq_gaugeMap hL hR hG ?_
  have := abs_lt.mp (hy 0)
  rw [abs_le]; constructor <;> linarith

theorem gaugeHat_flat_eventuallyEq (hRL : L ≤ R) {x : E3} (hx : x ∈ openCube 3 L) :
    gaugeHat hL hR (isCometric_flat 3) =ᶠ[nhds x] fun y => y := by
  filter_upwards [gaugeHat_eventuallyEq hL hR (isCometric_flat 3) hx,
    (isOpen_openCube L).mem_nhds hx] with y h1 hy
  rw [h1]; exact gaugeMap_flat_eq_self hR hRL fun i => (hy i).le

/-- Precomposition with the affine `ι` costs at most `2^n`. -/
theorem norm_iteratedFDeriv_comp_gaugeIn_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : P3 × ℝ → F} {n : ℕ} (hH : ContDiff ℝ n H) (x : E3) :
    ‖iteratedFDeriv ℝ n (fun y => H (gaugeIn L y)) x‖ ≤
      ‖iteratedFDeriv ℝ n H (gaugeIn L x)‖ * 2 ^ n := by
  set b : P3 × ℝ := ((((-(L / 2)) • e0, e0) : P3), L / 2)
  set D := gaugeInDeriv m0 0
  have h1 : (fun y => H (gaugeIn L y)) = (fun z => H (z + b)) ∘ D := by
    funext y; simp [gaugeIn_eq, D, b]
  have hHb : ContDiff ℝ n (fun z => H (z + b)) := hH.comp (contDiff_id.add contDiff_const)
  rw [h1, D.iteratedFDeriv_comp_right hHb x le_rfl, iteratedFDeriv_comp_add_right' n b]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hD : ‖D‖ ≤ 2 := norm_gaugeInDeriv_le 0
  have hx : D x + b = gaugeIn L x := by rw [gaugeIn_eq]
  simp only [hx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD n) (norm_nonneg _)

end Hat

/-- **Order-`k` closeness of `ψ̂_G` to `ψ̂_flat`.** -/
theorem exists_gaugeHat_diff {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G, ∀ δ : ℝ, δ ≤ 1 / 4 →
      (∀ j ≤ k + 1, ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j
        (fun y => gaugeHat hL hR hG y - gaugeHat hL hR (isCometric_flat 3) y) x‖ ≤ C * δ := by
  obtain ⟨CF, BF, hCF, hBF, hfield⟩ := exists_fieldDiff (d := 3) hR k
  obtain ⟨B0, hB00, hB0⟩ :=
    exists_uniform_bound (isBoundedContDiff_cutField (isCometric_flat 3) hR (k + 1)).2
  obtain ⟨Kh, hKh0, hKh⟩ := exists_bound_timeWeight hL (k + 1)
  set B : ℝ := 2 ^ (k + 1) * Kh * max BF B0
  obtain ⟨Cφ, hCφ, hflow⟩ := flowDiffBound k hk (P3 × ℝ) 1 B
  refine ⟨2 ^ k * (Cφ * (2 ^ k * Kh * CF)), by positivity, fun G hG δ hδ hGb j hj x => ?_⟩
  obtain ⟨hdiff, hVGb⟩ := hfield G hG δ hδ hGb
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
  set η := 2 ^ k * Kh * (CF * δ)
  have hw : ∀ n : ℕ, ContDiff ℝ n (timeWeight L hL) := fun n =>
    (contDiff_timeWeight hL).of_le (by exact_mod_cast le_top)
  have hcG : ∀ n : ℕ, ContDiff ℝ n (cutField G hR) := fun n =>
    (contDiff_cutField hG hR).of_le (by exact_mod_cast le_top)
  have hc0 : ∀ n : ℕ, ContDiff ℝ n (cutField (flatCometric 3) hR) := fun n =>
    (contDiff_cutField (isCometric_flat 3) hR).of_le (by exact_mod_cast le_top)
  have hpow : ∀ i ≤ k + 1, (2 : ℝ) ^ i ≤ 2 ^ (k + 1) := fun i hi =>
    pow_le_pow_right₀ (by norm_num) hi
  have hVb : ∀ i, 1 ≤ i → i ≤ k → ∀ p,
      ‖iteratedFDeriv ℝ i (liftField hL hR G) p‖ ≤ B := fun i _ hi p => by
    refine (norm_iteratedFDeriv_timeLift_le (n := k) (hw k) (hcG k) hBF
      (fun i hi a => hKh i (by omega) a) hVGb i hi p).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hpow i (by omega)) hKh0) (le_max_left _ _)
      hBF (by positivity)
  have hWb : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ p,
      ‖iteratedFDeriv ℝ i (liftField hL hR (flatCometric 3)) p‖ ≤ B := fun i _ hi p => by
    refine (norm_iteratedFDeriv_timeLift_le (n := k + 1) (hw (k + 1)) (hc0 (k + 1)) hB00 hKh hB0
      i hi p).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hpow i hi) hKh0) (le_max_right _ _)
      hB00 (by positivity)
  have hη : ∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i
      (fun y => liftField hL hR G y - liftField hL hR (flatCometric 3) y) p‖ ≤ η := by
    intro i hi p
    have heq : (fun y => liftField hL hR G y - liftField hL hR (flatCometric 3) y) =
        timeLift (timeWeight L hL) (fun y => cutField G hR y - cutField (flatCometric 3) hR y) :=
      funext (timeLift_sub _ _ _)
    rw [heq]
    refine (norm_iteratedFDeriv_timeLift_le (n := k) (hw k) ((hcG k).sub (hc0 k))
      (by positivity) (fun i hi a => hKh i (by omega) a) hdiff i hi p).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) hKh0) (by positivity)
  have hfl := hflow (liftField hL hR G) (liftField hL hR (flatCometric 3)) _ _ _ _
    (liftBounds hL hR hG).choose_spec.choose_spec.1 (liftBounds hL hR hG).choose_spec.choose_spec.2
    (liftBounds hL hR (isCometric_flat 3)).choose_spec.choose_spec.1
    (liftBounds hL hR (isCometric_flat 3)).choose_spec.choose_spec.2 η
    (contDiff_timeLift (hw k) (hcG k)) (contDiff_timeLift (hw (k + 1)) (hc0 (k + 1)))
    hVb hWb hη 1 ⟨zero_le_one, le_rfl⟩
  -- precompose with `ι` and project
  set Pr : P3 × ℝ →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp
    (ContinuousLinearMap.fst ℝ P3 ℝ)
  have hPr : ‖Pr‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ P3 ℝ))
  set H : P3 × ℝ → E3 := fun p => Pr (liftFlow hL hR hG p - liftFlow hL hR (isCometric_flat 3) p)
  have hHc : ContDiff ℝ j H := Pr.contDiff.comp
    ((contDiff_liftFlow hL hR hG j).sub (contDiff_liftFlow hL hR (isCometric_flat 3) j))
  have heq : (fun y => gaugeHat hL hR hG y - gaugeHat hL hR (isCometric_flat 3) y) =
      fun y => H (gaugeIn L y) := by
    funext y; simp [H, Pr, gaugeHat]
  rw [heq]
  refine (norm_iteratedFDeriv_comp_gaugeIn_le hHc x).trans ?_
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ j := le_rfl
  have hH1 : ‖iteratedFDeriv ℝ j H (gaugeIn L x)‖ ≤ Cφ * η := by
    refine (Pr.norm_iteratedFDeriv_comp_left ((contDiff_liftFlow hL hR hG j).sub
      (contDiff_liftFlow hL hR (isCometric_flat 3) j)).contDiffAt hj').trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hPr).trans ?_
    exact hfl j hj (gaugeIn L x)
  calc ‖iteratedFDeriv ℝ j H (gaugeIn L x)‖ * 2 ^ j ≤ Cφ * η * 2 ^ k :=
        mul_le_mul hH1 (pow_le_pow_right₀ (by norm_num) hj) (by positivity) (by positivity)
    _ = 2 ^ k * (Cφ * (2 ^ k * Kh * CF)) * δ := by simp only [η]; ring

/-! ## The gauged tensor as four bilinear terms -/

/-- `⟨g P a, P b⟩ - ⟨a, b⟩` with every term carrying `g - id` or `P - id`. -/
theorem inner_pullback_sub_eq (g P : E3 →L[ℝ] E3) (a b : E3) :
    ⟪g (P a), P b⟫ - ⟪a, b⟫ =
      ⟪(g - ContinuousLinearMap.id ℝ E3) (P a), P b⟫ +
        (⟪(P - ContinuousLinearMap.id ℝ E3) a, b⟫ + ⟪a, (P - ContinuousLinearMap.id ℝ E3) b⟫ +
          ⟪(P - ContinuousLinearMap.id ℝ E3) a, (P - ContinuousLinearMap.id ℝ E3) b⟫) := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    inner_sub_right]
  ring

/-- The bilinear form `(M, N) ↦ ⟨M e_i, N e_j⟩`. -/
def pairForm (i j : Fin 3) : (E3 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (E3 →L[ℝ] E3) E3 ℝ).flip
    (ContinuousLinearMap.apply ℝ E3 (ev j) : (E3 →L[ℝ] E3) →L[ℝ] E3)).comp
      ((innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ E3 (ev i) : (E3 →L[ℝ] E3) →L[ℝ] E3))

lemma pairForm_apply (i j : Fin 3) (M N : E3 →L[ℝ] E3) : pairForm i j M N = ⟪M (ev i), N (ev j)⟫ := by
  simp [pairForm]

lemma norm_pairForm_le (i j : Fin 3) : ‖pairForm i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun M N => ?_
  rw [pairForm_apply, one_mul]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := M.le_opNorm (ev i); have h2 := N.le_opNorm (ev j)
  rw [norm_ev, mul_one] at h1 h2
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-! ## (S2) -/

/-- **(S2) `C^16` smallness of the gauged tensor on the cube.** -/
theorem exists_iteratedFDeriv_gaugeTensor_le {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hRL : L ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G, ∀ g : E3 → E3 →L[ℝ] E3,
      (∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ k ≤ 18, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      ∀ x ∈ openCube 3 L, ∀ i j : Fin 3,
        ‖iteratedFDeriv ℝ 16 (gaugeTensor hG hR g m0 (-(L / 2)) i j) x‖ ≤ ε := by
  have hL0 : 0 ≤ L := hL.le
  obtain ⟨Cψ, hCψ, hhat⟩ := exists_gaugeHat_diff hL0 hR 17 (by norm_num)
  obtain ⟨Cg, hCg, hinv⟩ := exists_inverseDiff (d := 3) 16
  -- the constants
  set aA : ℝ := (16 ! : ℝ) * Cg * 2 ^ 16
  set K : ℝ := 2 ^ 16 * (2 ^ 16 * (aA * 2) * 2) + 2 ^ 16 * Cψ + 2 ^ 16 * Cψ +
    2 ^ 16 * (Cψ * Cψ)
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := min (min (1 / 4) (1 / (Cψ + 1))) (ε / (K + 1))
  have hδ0 : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  refine ⟨δ, hδ0, fun G hG g hgG hGb x hx i j => ?_⟩
  have hδ4 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδC : Cψ * δ ≤ 1 := by
    have : δ ≤ 1 / (Cψ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    calc Cψ * δ ≤ (Cψ + 1) * δ := by nlinarith
      _ ≤ (Cψ + 1) * (1 / (Cψ + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by field_simp
  have hδε : K * δ ≤ ε := by
    have : δ ≤ ε / (K + 1) := min_le_right _ _
    calc K * δ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left this hK0
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hGb17 : ∀ k ≤ 17 + 1, ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ := hGb
  have hdψ := hhat G hG δ hδ4 hGb17
  obtain ⟨hgs, hgb⟩ := hinv G g δ hδ4 hG.smooth hgG fun k hk x => hGb k (by omega) x
  -- names
  set ψ := gaugeHat hL0 hR hG
  set ψ0 := gaugeHat hL0 hR (isCometric_flat 3)
  set P : E3 → E3 →L[ℝ] E3 := fun y => fderiv ℝ ψ y
  set Pb : E3 → E3 →L[ℝ] E3 := fun y => P y - ContinuousLinearMap.id ℝ E3
  set Ab : E3 → E3 →L[ℝ] E3 := fun y => g (ψ y) - ContinuousLinearMap.id ℝ E3
  have hψc : ∀ n : ℕ, ContDiff ℝ n ψ := contDiff_gaugeHat hL0 hR hG
  have hψ0c : ∀ n : ℕ, ContDiff ℝ n ψ0 := contDiff_gaugeHat hL0 hR (isCometric_flat 3)
  have hPc : ContDiff ℝ 16 P := (hψc 17).fderiv_right (by norm_num)
  have hPbc : ContDiff ℝ 16 Pb := hPc.sub contDiff_const
  have hAbc : ContDiff ℝ 16 Ab :=
    ((contDiff_infty.mp hgs 16).comp (hψc 16)).sub contDiff_const
  -- `ψ0 = id` near `x`
  have hψ0 : ψ0 =ᶠ[nhds x] fun y => y := gaugeHat_flat_eventuallyEq hL0 hR hRL hx
  have hP0 : fderiv ℝ ψ0 =ᶠ[nhds x] fun _ => ContinuousLinearMap.id ℝ E3 := by
    filter_upwards [hψ0.fderiv] with y hy
    rw [hy, fderiv_fun_id]
  -- bounds on `Pb`
  have hPbb : ∀ n ≤ 16, ‖iteratedFDeriv ℝ n Pb x‖ ≤ Cψ * δ := by
    intro n hn
    have hev : Pb =ᶠ[nhds x] fun y => fderiv ℝ (fun z => ψ z - ψ0 z) y := by
      filter_upwards [hP0] with y hy
      simp only [Pb, P]
      rw [fderiv_fun_sub ((hψc 1).differentiable (by simp) y)
        ((hψ0c 1).differentiable (by simp) y), hy]
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, norm_iteratedFDeriv_fderiv]
    exact hdψ (n + 1) (by omega) x
  have hPb1 : ∀ n ≤ 16, ‖iteratedFDeriv ℝ n Pb x‖ ≤ 1 := fun n hn => (hPbb n hn).trans hδC
  -- bounds on `P = Pb + id`
  have hPb2 : ∀ n ≤ 16, ‖iteratedFDeriv ℝ n P x‖ ≤ 2 := by
    intro n hn
    have hPeq : P = fun y => Pb y + ContinuousLinearMap.id ℝ E3 := by
      funext y; simp [Pb]
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero]
      have h0 := hPb1 0 (Nat.zero_le _); rw [norm_iteratedFDeriv_zero] at h0
      have := norm_add_le (Pb x) (ContinuousLinearMap.id ℝ E3)
      have h1 : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      rw [hPeq]; linarith
    · rw [hPeq, iteratedFDeriv_succ_add_const]
      exact (hPb1 (n + 1) hn).trans (by norm_num)
  -- bounds on `Ab` (Faà di Bruno)
  have hψd : ∀ n, 1 ≤ n → n ≤ 16 → ‖iteratedFDeriv ℝ n ψ x‖ ≤ 2 ^ n := by
    intro n hn1 hn
    have hsum : ψ = ψ0 + fun y => ψ y - ψ0 y := by funext y; simp
    have hid : iteratedFDeriv ℝ n ψ0 x = iteratedFDeriv ℝ n (fun y : E3 => y) x :=
      (hψ0.iteratedFDeriv ℝ n).eq_of_nhds
    rw [hsum, iteratedFDeriv_add_apply (hψ0c n).contDiffAt ((hψc n).sub (hψ0c n)).contDiffAt, hid]
    refine (norm_add_le _ _).trans ?_
    have e1 := norm_iteratedFDeriv_id_le (E := E3) hn1 x
    have e2 := (hdψ n (by omega) x).trans hδC
    have : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn1
    linarith
  have hAbb : ∀ n ≤ 16, ‖iteratedFDeriv ℝ n Ab x‖ ≤ aA * δ := by
    intro n hn
    have hcomp : Ab = (fun z => g z - ContinuousLinearMap.id ℝ E3) ∘ ψ := rfl
    rw [hcomp]
    have hgc : ContDiff ℝ n (fun z => g z - ContinuousLinearMap.id ℝ E3) :=
      (contDiff_infty.mp hgs n).sub contDiff_const
    have := norm_iteratedFDeriv_comp_le' (t := univ) (subset_univ _) uniqueDiffOn_univ
      hgc.contDiffOn (hψc n) le_rfl x (C := Cg * δ) (D := 2)
      (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hgb i (by omega) _)
      (fun i hi1 hi => hψd i hi1 (by omega))
    refine this.trans ?_
    have hf : (n ! : ℝ) ≤ 16 ! := by exact_mod_cast Nat.factorial_le hn
    have hp : (2 : ℝ) ^ n ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) hn
    have hδ0' : 0 ≤ δ := hδ0.le
    calc (n ! : ℝ) * (Cg * δ) * 2 ^ n ≤ 16 ! * (Cg * δ) * 2 ^ 16 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) hp (by positivity)
            (by positivity)
      _ = aA * δ := by simp only [aA]; ring
  -- the tensor near `x`
  have hψU : ψ =ᶠ[nhds x] gaugeMap hG hR m0 (-(L / 2)) := gaugeHat_eventuallyEq hL0 hR hG hx
  set F4 : E3 → ℝ := fun y =>
    pairForm i j (compL ℝ E3 E3 E3 (Ab y) (P y)) (P y) +
      (pairForm i j (Pb y) (ContinuousLinearMap.id ℝ E3) +
        pairForm i j (ContinuousLinearMap.id ℝ E3) (Pb y) + pairForm i j (Pb y) (Pb y))
  have hfeq : gaugeTensor hG hR g m0 (-(L / 2)) i j =ᶠ[nhds x] F4 := by
    filter_upwards [hψU, hψU.fderiv] with y hy hdy
    simp only [gaugeTensor, gaugePullback, F4, pairForm_apply, Ab, Pb, P, m0, mul_zero,
      Real.exp_zero, compL_apply, ContinuousLinearMap.coe_comp', comp_apply,
      ContinuousLinearMap.id_apply]
    rw [← hy, ← hdy]
    have hij : (if i = j then (1 : ℝ) else 0) = ⟪ev i, ev j⟫ := (inner_ev i j).symm
    rw [hij, inner_pullback_sub_eq]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
  rw [(hfeq.iteratedFDeriv ℝ 16).eq_of_nhds]
  -- Leibniz on the four terms
  have hid0 : ∀ n ≤ 16, ‖iteratedFDeriv ℝ n (fun _ : E3 => ContinuousLinearMap.id ℝ E3) x‖ ≤ 1 := by
    intro n _
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
    · exact (norm_iteratedFDeriv_const_le (by omega) _ x).trans zero_le_one
  have hAP : ∀ n ≤ 16, ‖iteratedFDeriv ℝ n (fun y => compL ℝ E3 E3 E3 (Ab y) (P y)) x‖ ≤
      2 ^ 16 * (aA * δ * 2) := by
    intro n hn
    have hAbn : ContDiff ℝ n Ab := hAbc.of_le (by exact_mod_cast hn)
    have hPn : ContDiff ℝ n P := hPc.of_le (by exact_mod_cast hn)
    refine (norm_iteratedFDeriv_bilinear_le (compL ℝ E3 E3 E3) hAbn hPn x
      (fun i hi => hAbb i (by omega)) (fun i hi => hPb2 i (by omega))).trans ?_
    refine (mul_le_of_le_one_left (by positivity) (norm_compL_le ℝ E3 E3 E3)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
  have c1 : ContDiff ℝ 16 (fun y => compL ℝ E3 E3 E3 (Ab y) (P y)) := hAbc.clm_comp hPc
  have t1 := norm_iteratedFDeriv_bilinear_le (pairForm i j) c1 hPc x hAP hPb2
  have t2 := norm_iteratedFDeriv_bilinear_le (pairForm i j) hPbc contDiff_const x hPbb hid0
  have t3 := norm_iteratedFDeriv_bilinear_le (pairForm i j) contDiff_const hPbc x hid0 hPbb
  have t4 := norm_iteratedFDeriv_bilinear_le (pairForm i j) hPbc hPbc x hPbb hPbb
  have hB := norm_pairForm_le i j
  have g1 : ContDiff ℝ 16 (fun y => pairForm i j (compL ℝ E3 E3 E3 (Ab y) (P y)) (P y)) :=
    (pairForm i j).contDiff.clm_apply c1 |>.clm_apply hPc
  have g2 : ContDiff ℝ 16 (fun y => pairForm i j (Pb y) (ContinuousLinearMap.id ℝ E3)) :=
    ((pairForm i j).contDiff.comp hPbc).clm_apply contDiff_const
  have g3 : ContDiff ℝ 16 (fun y => pairForm i j (ContinuousLinearMap.id ℝ E3) (Pb y)) :=
    (pairForm i j (ContinuousLinearMap.id ℝ E3)).contDiff.comp hPbc
  have g4 : ContDiff ℝ 16 (fun y => pairForm i j (Pb y) (Pb y)) :=
    ((pairForm i j).contDiff.comp hPbc).clm_apply hPbc
  have hF4 : F4 = (fun y => pairForm i j (compL ℝ E3 E3 E3 (Ab y) (P y)) (P y)) +
      ((fun y => pairForm i j (Pb y) (ContinuousLinearMap.id ℝ E3)) +
        (fun y => pairForm i j (ContinuousLinearMap.id ℝ E3) (Pb y)) +
          (fun y => pairForm i j (Pb y) (Pb y))) := rfl
  rw [hF4, iteratedFDeriv_add_apply g1.contDiffAt ((g2.add g3).add g4).contDiffAt,
    iteratedFDeriv_add_apply (g2.add g3).contDiffAt g4.contDiffAt,
    iteratedFDeriv_add_apply g2.contDiffAt g3.contDiffAt]
  have hδ0' : 0 ≤ δ := hδ0.le
  have s1 : ‖pairForm i j‖ * (2 ^ 16 * (2 ^ 16 * (aA * δ * 2) * 2)) ≤
      2 ^ 16 * (2 ^ 16 * (aA * 2) * 2) * δ := by
    calc _ ≤ 1 * (2 ^ 16 * (2 ^ 16 * (aA * δ * 2) * 2)) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by ring
  have s2 : ‖pairForm i j‖ * (2 ^ 16 * (Cψ * δ * 1)) ≤ 2 ^ 16 * Cψ * δ := by
    calc _ ≤ 1 * (2 ^ 16 * (Cψ * δ * 1)) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by ring
  have s3 : ‖pairForm i j‖ * (2 ^ 16 * (1 * (Cψ * δ))) ≤ 2 ^ 16 * Cψ * δ := by
    calc _ ≤ 1 * (2 ^ 16 * (1 * (Cψ * δ))) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by ring
  have s4 : ‖pairForm i j‖ * (2 ^ 16 * (Cψ * δ * (Cψ * δ))) ≤ 2 ^ 16 * (Cψ * Cψ) * δ := by
    have : Cψ * δ * (Cψ * δ) ≤ Cψ * Cψ * δ := by
      have : Cψ * δ * (Cψ * δ) = Cψ * Cψ * δ * δ := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) (hδ4.trans (by norm_num))
    calc _ ≤ 1 * (2 ^ 16 * (Cψ * Cψ * δ)) :=
          mul_le_mul hB (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)
            zero_le_one
      _ = _ := by ring
  have hsum := (norm_add_le _ _).trans (add_le_add (t1.trans s1)
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (t2.trans s2) (t3.trans s3))) (t4.trans s4))))
  refine hsum.trans (le_trans ?_ hδε)
  simp only [K]; nlinarith

/-! ## The assembled statement -/

/-- **Smallness of the semigeodesic gauge** (BR1): on the open cube `Q_L` (`0 < L ≤ R`), for
every `ε > 0` there is `δ > 0` such that every cometric `G` with `g ∘ G = id` and
`‖D^k (G - id)‖ ≤ δ` for `k ≤ 18` has, with `ψ = gaugeMap hG hR 0 (-L/2)` and
`f = gaugeTensor hG hR g 0 (-L/2)`, at every `x ∈ Q_L`:
(S1) `‖Dψ x - id‖ ≤ ε`, (S2) `‖D^16 f_ij x‖ ≤ ε`, (S3) `|f_ij x| ≤ ε`. -/
theorem exists_gaugeSmall {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hRL : L ≤ R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G, ∀ g : E3 → E3 →L[ℝ] E3,
      (∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ k ≤ 18, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      ∀ x ∈ openCube 3 L,
        ‖fderiv ℝ (gaugeMap hG hR m0 (-(L / 2))) x - ContinuousLinearMap.id ℝ E3‖ ≤ ε ∧
        (∀ i j : Fin 3, ‖iteratedFDeriv ℝ 16 (gaugeTensor hG hR g m0 (-(L / 2)) i j) x‖ ≤ ε) ∧
        (∀ i j : Fin 3, |gaugeTensor hG hR g m0 (-(L / 2)) i j x| ≤ ε) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_gaugeSmall_C1 hL hR hRL hε
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_iteratedFDeriv_gaugeTensor_le hL hR hRL hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun G hG g hgG hGb x hx => ?_⟩
  obtain ⟨hS1, hS3⟩ := h1 G hG g hgG (fun k hk y => (hGb k (by omega) y).trans (min_le_left _ _))
    x hx
  exact ⟨hS1, h2 G hG g hgG (fun k hk y => (hGb k hk y).trans (min_le_right _ _)) x hx, hS3⟩

end

end MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D
