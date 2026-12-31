/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
public import MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

/-!
# A curved geodesic family near a rest point (thin-cap route, piece of A2)

For a `C³` metric `g` on `E3` with every `g x` coercive, and any point `x₁`, the geodesics
launched near the rest point `(x₁, 0)` of the geodesic field form an `IsGeodesicFamily` on the
time interval `(-2, 2)`: `exists_isGeodesicFamily_near_rest`.

The flow is built from the forward flow `fwdFlow` of `ConformalChordFlowOfMetric3D` (#1602) for
the spray cut off by a smooth bump, which is globally Lipschitz. Negative times use the forward
flow of the negated field. Near the rest point the bump is `1`, so the curves solve the geodesic
equation there, and the Lipschitz bound in the initial point keeps them within distance `1/2`
of `(x₁, 0)` for `|s| < 2`.

## Assumed

`ContDiff ℝ 3 g` and `∀ x, IsCoercive (g x)` on all of `E3` (the `smooth` and `coercive` fields
of `SmoothMetric` in the thin-cap statements); nothing about `fderiv ℝ g x₁`.

No novelty is claimed: standard ODE theory.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D

namespace MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section TwoSided

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {K K' : ℝ≥0}

/-- The two-sided flow: forward flow of `X` for `s ≥ 0`, forward flow of `-X` at `-s` for
`s < 0`. -/
noncomputable def twoFlow (hX : LipschitzWith K X) (hY : LipschitzWith K' fun p => -X p)
    (q : E) (s : ℝ) : E :=
  if 0 ≤ s then fwdFlow hX q s else fwdFlow hY q (-s)

variable (hX : LipschitzWith K X) (hY : LipschitzWith K' fun p => -X p)

lemma twoFlow_zero (q : E) : twoFlow hX hY q 0 = q := by
  simp [twoFlow, fwdFlow_zero]

/-- The two-sided flow is a solution of `X` at every time. -/
theorem hasDerivAt_twoFlow (q : E) (s : ℝ) :
    HasDerivAt (twoFlow hX hY q) (X (twoFlow hX hY q s)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 := (hasDerivWithinAt_fwdFlow hY q (-s + 1) (-s) ⟨by linarith, by linarith⟩).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))
    have h2 := h1.scomp s (hasDerivAt_neg s)
    have hev : twoFlow hX hY q =ᶠ[𝓝 s] (fwdFlow hY q ∘ fun t => -t) := by
      filter_upwards [eventually_lt_nhds hs] with t ht
      simp [twoFlow, not_le.2 ht]
    have hval : twoFlow hX hY q s = fwdFlow hY q (-s) := by simp [twoFlow, not_le.2 hs]
    rw [hval]
    convert h2.congr_of_eventuallyEq hev using 1
    simp
  · have hR := ((hasDerivWithinAt_fwdFlow hX q 1 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE zero_lt_one)).congr (f₁ := twoFlow hX hY q)
      (fun t ht => by simp [twoFlow, show (0 : ℝ) ≤ t from ht]) (by simp [twoFlow])
    have hL0 : HasDerivWithinAt (fwdFlow hY q) (-X (fwdFlow hY q 0)) (Ici 0) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact (hasDerivWithinAt_fwdFlow hY q 1 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE zero_lt_one)
    have hL1 := hL0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      (s := Iic 0) (fun t ht => by simpa using ht)
    have hL := hL1.congr (f₁ := twoFlow hX hY q) (fun t ht => by
        rcases eq_or_lt_of_le (show t ≤ 0 from ht) with h | h
        · simp [h, twoFlow, fwdFlow_zero]
        · simp [twoFlow, not_le.2 h])
      (by simp [twoFlow_zero, fwdFlow_zero])
    rw [fwdFlow_zero] at hR
    rw [fwdFlow_zero] at hL
    have hL' : HasDerivWithinAt (twoFlow hX hY q) (X q) (Iic 0) 0 := by
      convert hL using 1; simp
    rw [twoFlow_zero]
    have := hL'.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have h1 := (hasDerivWithinAt_fwdFlow hX q (s + 1) s ⟨hs.le, by linarith⟩).hasDerivAt
      (Icc_mem_nhds hs (by linarith))
    have hev : twoFlow hX hY q =ᶠ[𝓝 s] fwdFlow hX q := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      simp [twoFlow, ht.le]
    have hval : twoFlow hX hY q s = fwdFlow hX q s := by simp [twoFlow, hs.le]
    rw [hval]
    exact h1.congr_of_eventuallyEq hev

/-- A rest point of `X` is fixed by the forward flow. -/
lemma fwdFlow_rest {z : E} (hz : X z = 0) {s : ℝ} (hs : 0 ≤ s) : fwdFlow hX z s = z := by
  refine fwdFlow_eq_of_solution hX (α := fun _ => z) (T := s) rfl (fun u _ => ?_) ⟨hs, le_rfl⟩
  rw [hz]
  exact hasDerivWithinAt_const _ _ _

/-- Distance from a rest point grows at most exponentially, in both time directions. -/
theorem dist_twoFlow_rest_le {z : E} (hz : X z = 0) (q : E) (s : ℝ) :
    dist (twoFlow hX hY q s) z ≤ dist q z * Real.exp ((K + K' : ℝ) * |s|) := by
  have hKK : (0 : ℝ) ≤ K := K.2
  have hKK' : (0 : ℝ) ≤ K' := K'.2
  have hd0 := dist_nonneg (x := q) (y := z)
  by_cases hs : 0 ≤ s
  · have h := dist_fwdFlow_le hX q z hs
    rw [fwdFlow_rest hX hz hs] at h
    simp only [twoFlow, hs, ite_true]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hd0)
    rw [abs_of_nonneg hs]; nlinarith
  · push Not at hs
    have hz' : (fun p => -X p) z = 0 := by simp [hz]
    have h := dist_fwdFlow_le hY q z (neg_nonneg.2 hs.le)
    rw [fwdFlow_rest hY hz' (neg_nonneg.2 hs.le)] at h
    simp only [twoFlow, not_le.2 hs, ite_false]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hd0)
    rw [abs_of_neg hs]; nlinarith

end TwoSided

section Family

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}

/-- The spray cut off by a bump equal to `1` on `‖x‖ ≤ ‖x₁‖ + 1`, `‖v‖ ≤ 1`. -/
noncomputable def restField (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x₁ : E3) (p : E3 × E3) : E3 × E3 :=
  (p.2, cutBump (‖x₁‖ + 1) 1 p • christoffel g (metricDeriv g) p.1 p.2)

theorem exists_lipschitz_restField (hg : ContDiff ℝ 3 g) (hco : ∀ x, IsCoercive (g x))
    (x₁ : E3) : ∃ K, LipschitzWith K (restField g x₁) := by
  have hΓ : ContDiff ℝ 2 (fun p : E3 × E3 => christoffel g (metricDeriv g) p.1 p.2) := by
    have := contDiffOn_christoffel isOpen_univ hg.contDiffOn (fun x _ => hco x)
    rwa [univ_prod_univ, contDiffOn_univ] at this
  have hcd : ContDiff ℝ 1
      (fun p : E3 × E3 => cutBump (‖x₁‖ + 1) 1 p • christoffel g (metricDeriv g) p.1 p.2) :=
    (cutBump (‖x₁‖ + 1) 1).contDiff.smul (hΓ.of_le (by norm_num))
  have hcs : HasCompactSupport
      (fun p : E3 × E3 => cutBump (‖x₁‖ + 1) 1 p • christoffel g (metricDeriv g) p.1 p.2) :=
    (cutBump (‖x₁‖ + 1) 1).hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hcd one_ne_zero
  exact ⟨max 1 C, LipschitzWith.prod_snd.prodMk hC⟩

lemma restField_eq {x₁ : E3} {p : E3 × E3} (hp : dist p (x₁, 0) ≤ 1) :
    restField g x₁ p = geodesicField g (metricDeriv g) p := by
  rw [Prod.dist_eq] at hp
  have h1 : ‖p.1‖ ≤ ‖x₁‖ + 1 := by
    have := norm_le_norm_add_norm_sub' p.1 x₁
    rw [← dist_eq_norm] at this
    linarith [le_max_left (dist p.1 x₁) (dist p.2 0)]
  have h2 : ‖p.2‖ ≤ 1 := by
    rw [← dist_zero_right]; linarith [le_max_right (dist p.1 x₁) (dist p.2 0)]
  have hb := cutBump_eq_one h1 h2
  rw [Prod.mk.eta] at hb
  rw [restField, geodesicField, hb, one_smul]

lemma restField_rest (hco : ∀ x, IsCoercive (g x)) (x₁ : E3) : restField g x₁ (x₁, 0) = 0 := by
  simp [restField, christoffel_zero (hco x₁)]

/-- **A curved geodesic family near a rest point.** For a `C³` metric with every `g x`
coercive, the geodesics launched in a ball around `(x₁, 0)` form an `IsGeodesicFamily` on
`(-2, 2)`, with `W = univ`. -/
theorem exists_isGeodesicFamily_near_rest (hg : ContDiff ℝ 3 g) (hco : ∀ x, IsCoercive (g x))
    (x₁ : E3) :
    ∃ (C S P : Set (E3 × E3)) (δ : ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (r : ℝ),
      0 < r ∧ IsGeodesicFamily g univ C S δ 2 φ P ∧ ball ((x₁, 0) : E3 × E3) r ⊆ P := by
  obtain ⟨K, hX⟩ := exists_lipschitz_restField hg hco x₁
  have hY : LipschitzWith K fun p => -restField g x₁ p := hX.neg
  set z₀ : E3 × E3 := (x₁, 0)
  have hz : restField g x₁ z₀ = 0 := restField_rest hco x₁
  set L := Real.exp (((K : ℝ) + K) * 2)
  have hL : 0 < L := Real.exp_pos _
  refine ⟨closedBall z₀ 1, closedBall z₀ (1 / 2), ball z₀ (1 / (2 * L)), 1 / 2,
    twoFlow hX hY, 1 / (2 * L), by positivity, ?_, subset_rfl⟩
  have hmem : ∀ q ∈ ball z₀ (1 / (2 * L)), ∀ s ∈ Ioo (-2 : ℝ) 2,
      twoFlow hX hY q s ∈ closedBall z₀ (1 / 2) := by
    intro q hq s hs
    rw [mem_closedBall]
    have h := dist_twoFlow_rest_le hX hY hz q s
    have hs' : |s| ≤ 2 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    have hKK : (0 : ℝ) ≤ K := K.2
    have he : Real.exp (((K : ℝ) + K) * |s|) ≤ L :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs' (by positivity))
    have hq' : dist q z₀ < 1 / (2 * L) := hq
    have : dist q z₀ * L ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hq'.le hL.le
      rwa [div_mul_eq_mul_div, one_mul, mul_comm 2 L, ← div_div, div_self hL.ne'] at this
    nlinarith [dist_nonneg (x := q) (y := z₀)]
  exact
  { isOpen_W := isOpen_univ
    contDiffOn_g := hg.contDiffOn
    coercive := fun x _ => hco x
    isCompact_C := isCompact_closedBall _ _
    C_subset := by rw [univ_prod_univ]; exact subset_univ _
    δ_pos := by norm_num
    ball_subset := fun z hz' => closedBall_subset_closedBall' (by
      rw [mem_closedBall] at hz'; linarith)
    isOpen_P := isOpen_ball
    init := fun q _ => twoFlow_zero hX hY q
    deriv := fun q hq s hs => by
      have h := hasDerivAt_twoFlow hX hY q s
      rwa [restField_eq (by
        have := hmem q hq s hs
        rw [mem_closedBall] at this; linarith)] at h
    mem := hmem
    one_lt := by norm_num }

end Family

end MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D
