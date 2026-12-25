/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D
public import MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D

/-!
# Global conformal stability on the 3D cube: geometric forms and a two-metric witness (G2)

The stability estimate of `ConformalMukhometovStability3D` restated under the geometric
hypotheses already used for Mukhometov's rigidity:
* `mukhometov_conformal_stability_3D_simpleOn`: simple on an open set around a larger cube;
* `mukhometov_conformal_stability_3D_noConjugatePoints`: no conjugate points + strictly convex
  boundary + non-trapping;
* `mukhometov_conformal_stability_3D_curved_ball`: small-gradient conformal factors on a ball;
* `mukhometov_conformal_stability_3D_bowl_pair`: two bowl metrics `ε_j ‖x‖²` (`ε₁ ≠ ε₂`
  allowed, `ε = 0` is flat), nothing assumed but smallness of `ε_j` and the data bound;
* `bowl_pair_dist_bound`: the data bound holds for an explicit finite `η`, so the bowl-pair
  statement is not vacuous.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D

open MeasureTheory Set Filter _root_.Topology Real Metric
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D

/-- **Stability for simple metrics (`IsSimpleOn` form).** -/
theorem mukhometov_conformal_stability_3D_simpleOn {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hLR : Real.sqrt 3 * (L' / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L' T₁) (hNT₂ : IsNonTrapping hμ₂ hR L' T₂)
    {U₁ U₂ : Set (Ed 3)} (hU₁ : IsSimpleOn hμ₁ hR U₁) (hU₂ : IsSimpleOn hμ₂ hR U₂)
    (hK₁ : closure (openCube 3 L') ⊆ U₁) (hK₂ : closure (openCube 3 L') ⊆ U₂)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (μ₁ x) + Real.exp (μ₂ x)) *
        (Real.exp (μ₁ x) - Real.exp (μ₂ x)) ^ 2 ≤
      2 / Real.sqrt 3 * η * (santaloMass μ₁ L + santaloMass μ₂ L) := by
  have hLR' : Real.sqrt 3 * (L / 2) ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)) hLR
  have hb : Real.sqrt ((3 : ℕ) : ℝ) * L' / 2 ≤ R := sqrt_three_half hLR
  exact mukhometov_conformal_stability_3D_simple hμ₁ hμ₂ hR hL hLR'
    (isNonTrapping_mono hμ₁ hR hLL.le hNT₁) (isNonTrapping_mono hμ₂ hR hLL.le hNT₂)
    (chordsCalibrated_of_isSimpleOn hμ₁ hR hU₁ hLL hK₁ (hNT₁.band hμ₁ hR hb))
    (chordsCalibrated_of_isSimpleOn hμ₂ hR hU₂ hLL hK₂ (hNT₂.band hμ₂ hR hb)) hη hdist

/-- **Stability from no conjugate points** (strictly convex boundary, non-trapping). -/
theorem mukhometov_conformal_stability_3D_noConjugatePoints {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L') (hL'L : L' ≤ L'')
    (hLR : Real.sqrt 3 * (L'' / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L'' T₁) (hNT₂ : IsNonTrapping hμ₂ hR L'' T₂)
    {ρ₁ ρ₂ : Ed 3 → ℝ} (hρ₁ : ContDiff ℝ 2 ρ₁) (hρ₂ : ContDiff ℝ 2 ρ₂)
    {U₁ U₂ : Set (Ed 3)} (hUρ₁ : U₁ = {x | ρ₁ x < 0}) (hUρ₂ : U₂ = {x | ρ₂ x < 0})
    (hUc₁ : Convex ℝ U₁) (hUc₂ : Convex ℝ U₂)
    (hK₁ : closure (openCube 3 L') ⊆ U₁) (hK₂ : closure (openCube 3 L') ⊆ U₂)
    (hUL₁ : U₁ ⊆ openCube 3 L'') (hUL₂ : U₂ ⊆ openCube 3 L'')
    (hcvx₁ : IsStrictlyConvexBoundary μ₁ R ρ₁) (hcvx₂ : IsStrictlyConvexBoundary μ₂ R ρ₂)
    (hconj₁ : NoConjugatePointsOn hμ₁ hR U₁) (hconj₂ : NoConjugatePointsOn hμ₂ hR U₂)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (μ₁ x) + Real.exp (μ₂ x)) *
        (Real.exp (μ₁ x) - Real.exp (μ₂ x)) ^ 2 ≤
      2 / Real.sqrt 3 * η * (santaloMass μ₁ L + santaloMass μ₂ L) := by
  have hB := openCube_three_subset_closedBall hLR
  have h0 : (0 : Ed 3) ∈ closure (openCube 3 L') :=
    subset_closure fun i => by simp; linarith
  have hLR' : Real.sqrt 3 * (L' / 2) ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)) hLR
  exact mukhometov_conformal_stability_3D_simpleOn hμ₁ hμ₂ hR hL hLL hLR'
    (isNonTrapping_mono hμ₁ hR hL'L hNT₁) (isNonTrapping_mono hμ₂ hR hL'L hNT₂)
    (isSimpleOn_of_strictlyConvex hμ₁ hR hρ₁ hUρ₁ hUc₁ ⟨0, hK₁ h0⟩ (hUL₁.trans hB) hcvx₁
      hUL₁ hNT₁ hconj₁)
    (isSimpleOn_of_strictlyConvex hμ₂ hR hρ₂ hUρ₂ hUc₂ ⟨0, hK₂ h0⟩ (hUL₂.trans hB) hcvx₂
      hUL₂ hNT₂ hconj₂) hK₁ hK₂ hη hdist

/-- **Stability for small-gradient conformal factors on a ball** (the curved-ball witness class
of Mukhometov's rigidity). -/
theorem mukhometov_conformal_stability_3D_curved_ball {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L') (hL'L : Real.sqrt 3 * L' < L'')
    (hRL : Real.sqrt 3 * (L'' / 2) ≤ R) {M₁ M₂ : ℝ}
    (hg₁ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ₁ x‖) ≤ 1)
    (hg₂ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ₂ x‖) ≤ 1)
    (hM₁ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ₁ x| ≤ M₁)
    (hM₂ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ₂ x| ≤ M₂)
    (hc₁ : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ₁ x x)
    (hc₂ : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ₂ x x)
    (hconj₁ : NoConjugatePointsOn hμ₁ hR (ball 0 (L'' / 2)))
    (hconj₂ : NoConjugatePointsOn hμ₂ hR (ball 0 (L'' / 2)))
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (μ₁ x) + Real.exp (μ₂ x)) *
        (Real.exp (μ₁ x) - Real.exp (μ₂ x)) ^ 2 ≤
      2 / Real.sqrt 3 * η * (santaloMass μ₁ L + santaloMass μ₂ L) := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL' : 0 < L' := hL.trans hLL
  have hL'' : 0 < L'' := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) hL'.le) hL'L
  have hL'L'' : L' ≤ L'' := by nlinarith [mul_nonneg (sub_nonneg.2 hs3) hL'.le]
  obtain ⟨T₁, hNT₁⟩ := isNonTrapping_of_small_gradient (by norm_num) hμ₁ hR (L := L'')
    (by exact_mod_cast hRL) (by exact_mod_cast hg₁) (by exact_mod_cast hM₁)
  obtain ⟨T₂, hNT₂⟩ := isNonTrapping_of_small_gradient (by norm_num) hμ₂ hR (L := L'')
    (by exact_mod_cast hRL) (by exact_mod_cast hg₂) (by exact_mod_cast hM₂)
  have hUρ := ball_eq_setOf_sq_sub_sq_neg (d := 3) (r := L'' / 2) (by linarith)
  have hK : closure (openCube 3 L') ⊆ ball (0 : Ed 3) (L'' / 2) :=
    closure_openCube_subset_ball (by linarith)
  exact mukhometov_conformal_stability_3D_noConjugatePoints hμ₁ hμ₂ hR hL hLL hL'L'' hRL
    hNT₁ hNT₂ (contDiff_sq_sub_sq _) (contDiff_sq_sub_sq _) hUρ hUρ (convex_ball _ _)
    (convex_ball _ _) hK hK ball_subset_openCube ball_subset_openCube
    (isStrictlyConvexBoundary_ball R _ hc₁) (isStrictlyConvexBoundary_ball R _ hc₂)
    hconj₁ hconj₂ hη hdist

/-- The side conditions of the curved-ball class for a small bowl factor `ε ‖x‖²`. -/
lemma bowl_side {ε B : ℝ} (hε : 0 ≤ ε) (hεB : 12 * ε * B ^ 2 ≤ 1) :
    (∀ x : Ed 3, ‖x‖ ≤ B → 6 * (‖x‖ * ‖gradient (bowlFactor (d := 3) ε) x‖) ≤ 1) ∧
    (∀ x : Ed 3, ‖x‖ ≤ B → |bowlFactor (d := 3) ε x| ≤ ε * B ^ 2) ∧
    (∀ x : Ed 3, -1 < fderiv ℝ (bowlFactor (d := 3) ε) x x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [gradient_bowlFactor, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h0 := norm_nonneg x
    have : ‖x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 hx 2
    nlinarith
  · rw [bowlFactor, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hε
  · rw [fderiv_bowlFactor, real_inner_self_eq_norm_sq]
    have := sq_nonneg ‖x‖
    nlinarith

/-- **Two-bowl stability, nothing assumed on either metric.** For `μ_j = ε_j ‖x‖²` with
`0 ≤ ε_j`, `400 ε_j (5 B + 1)² ≤ 1` (`B = √3 L'' / 2`), and boundary distances on `Q_L` that
differ by at most `η`:
`∫_{Q_L} (e^{μ₁} + e^{μ₂})(e^{μ₁} - e^{μ₂})² ≤ (2/√3) η (K₁ + K₂)`. -/
theorem mukhometov_conformal_stability_3D_bowl_pair {ε₁ ε₂ R : ℝ} (hR : 0 < R)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L')
    (hL'L : Real.sqrt 3 * L' < L'') (hRL : Real.sqrt 3 * (L'' / 2) ≤ R)
    (hsmall₁ : 400 * ε₁ * (5 * (Real.sqrt 3 * (L'' / 2)) + 1) ^ 2 ≤ 1)
    (hsmall₂ : 400 * ε₂ * (5 * (Real.sqrt 3 * (L'' / 2)) + 1) ^ 2 ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric (bowlFactor ε₁)) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric (bowlFactor ε₂)) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (bowlFactor ε₁ x) + Real.exp (bowlFactor ε₂ x)) *
        (Real.exp (bowlFactor ε₁ x) - Real.exp (bowlFactor ε₂ x)) ^ 2 ≤
      2 / Real.sqrt 3 * η * (santaloMass (bowlFactor ε₁) L + santaloMass (bowlFactor ε₂) L) := by
  set B := Real.sqrt 3 * (L'' / 2) with hB
  have hL'' : 0 < L'' := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) (hL.trans hLL).le) hL'L
  have hB0 : 0 < B := by positivity
  have hεB₁ : 12 * ε₁ * B ^ 2 ≤ 1 := by nlinarith
  have hεB₂ : 12 * ε₂ * B ^ 2 ≤ 1 := by nlinarith
  obtain ⟨hg₁, hM₁, hc₁⟩ := bowl_side hε₁ hεB₁
  obtain ⟨hg₂, hM₂, hc₂⟩ := bowl_side hε₂ hεB₂
  exact mukhometov_conformal_stability_3D_curved_ball (contDiff_bowlFactor ε₁)
    (contDiff_bowlFactor ε₂) hR hL hLL hL'L hRL hg₁ hg₂ hM₁ hM₂ (fun x _ => hc₁ x)
    (fun x _ => hc₂ x) (bowl_noConjugatePointsOn_ball hR hε₁ hL'' hRL hsmall₁)
    (bowl_noConjugatePointsOn_ball hR hε₂ hL'' hRL hsmall₂) hη hdist

/-! ## The data bound is always satisfiable -/

lemma convex_openCube (d : ℕ) (L : ℝ) : Convex ℝ (openCube d L) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < L / 2 := by
        rcases ha.lt_or_eq with ha' | ha'
        · have hs : a * (L / 2) + b * (L / 2) = L / 2 := by rw [← add_mul, hab, one_mul]
          linarith [mul_lt_mul_of_pos_left hxi ha', mul_le_mul_of_nonneg_left hyi.le hb]
        · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hyi

/-- The `e^{2μ} I`-distance between two points of the closed cube is at most `e^M` times their
Euclidean distance, when `μ ≤ M` on the closed cube (straight segment as test curve). -/
lemma riemDist_expConformal_le_segment {μ : Ed 3 → ℝ} (hμ : Continuous μ) {L M : ℝ}
    (hM : ∀ y ∈ closure (openCube 3 L), μ y ≤ M) {p p' : Ed 3}
    (hp : p ∈ closure (openCube 3 L)) (hp' : p' ∈ closure (openCube 3 L)) :
    riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' ≤ Real.exp M * ‖p' - p‖ := by
  set γ : ℝ → Ed 3 := fun s => p + s • (p' - p) with hγ
  have hderiv : ∀ s, HasDerivAt γ (p' - p) s := fun s => by
    exact (((hasDerivAt_id s).smul_const (p' - p)).const_add p).congr_deriv (one_smul ℝ _)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ closure (openCube 3 L) := fun s hs =>
    (convex_openCube 3 L).closure.add_smul_sub_mem hp hp' hs
  have hadm : AdmissibleCurve (closure (openCube 3 L)) p p' γ :=
    ⟨by simp [hγ], by simp [hγ], hmem, by rw [hγ]; fun_prop⟩
  refine (riemDist_le_riemCurveLen hadm).trans ?_
  have hcong : ∀ s ∈ uIcc (0 : ℝ) 1, riemSpeed (expConformalMetric μ) (γ s) (deriv γ s) =
      Real.exp (μ (γ s)) * ‖p' - p‖ := fun s _ => by
    rw [(hderiv s).deriv, riemSpeed_expConformalMetric]
  rw [riemCurveLen, intervalIntegral.integral_congr hcong]
  have hc : Continuous fun s => Real.exp (μ (γ s)) * ‖p' - p‖ := by rw [hγ]; fun_prop
  calc ∫ s in (0 : ℝ)..1, Real.exp (μ (γ s)) * ‖p' - p‖
      ≤ ∫ _s in (0 : ℝ)..1, Real.exp M * ‖p' - p‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
          intervalIntegrable_const fun s hs => ?_
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hM _ (hmem s hs))) (norm_nonneg _)
    _ = Real.exp M * ‖p' - p‖ := by simp

lemma riemDist_nonneg' (Ω : Set (Ed 3))
    (g : MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.AnisoMatR 3) (p q : Ed 3) :
    0 ≤ riemDist Ω g p q :=
  Real.sInf_nonneg (by rintro _ ⟨γ, -, rfl⟩; exact riemCurveLen_nonneg g γ)

/-- **The data bound is satisfiable**: for continuous `μ₁`, `μ₂` the boundary distance
functions on `Q_L` differ by at most an explicit finite `η = e^M √3 L` (`|μ_j| ≤ M` on the
closed cube), so the stability theorems are never vacuous through `hdist`. -/
theorem exists_dist_bound {μ₁ μ₂ : Ed 3 → ℝ} (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {L : ℝ} (hL : 0 < L) :
    ∃ η : ℝ, 0 ≤ η ∧ ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_closure_openCube 3 L).exists_bound_of_continuousOn
    hμ₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closure_openCube 3 L).exists_bound_of_continuousOn
    hμ₂.continuousOn
  set M := max M₁ M₂
  have hb : ∀ {μ : Ed 3 → ℝ} {M' : ℝ}, (∀ y ∈ closure (openCube 3 L), ‖μ y‖ ≤ M') → M' ≤ M →
      ∀ y ∈ closure (openCube 3 L), μ y ≤ M := fun h hM' y hy =>
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h y hy)).trans hM'
  refine ⟨Real.exp M * (Real.sqrt 3 * L), by positivity, fun p hp p' hp' => ?_⟩
  have hpc := frontier_subset_closure hp
  have hpc' := frontier_subset_closure hp'
  have hn : ‖p' - p‖ ≤ Real.sqrt 3 * L := by
    have h1 := norm_le_of_mem_closure_openCube (d := 3) (by norm_num) hpc
    have h2 := norm_le_of_mem_closure_openCube (d := 3) (by norm_num) hpc'
    push_cast at h1 h2
    linarith [norm_sub_le p' p]
  have hexp := (Real.exp_pos M).le
  have d₁ := (riemDist_expConformal_le_segment hμ₁ (hb hM₁ (le_max_left _ _)) hpc hpc').trans
    (mul_le_mul_of_nonneg_left hn hexp)
  have d₂ := (riemDist_expConformal_le_segment hμ₂ (hb hM₂ (le_max_right _ _)) hpc hpc').trans
    (mul_le_mul_of_nonneg_left hn hexp)
  have n₁ := riemDist_nonneg' (closure (openCube 3 L)) (expConformalMetric μ₁) p p'
  have n₂ := riemDist_nonneg' (closure (openCube 3 L)) (expConformalMetric μ₂) p p'
  rw [abs_le]; constructor <;> linarith

/-- **Concrete instance with two distinct metrics**: the flat metric (`ε = 0`) and the bowl
metric `e^{2‖x‖²/200000} I` on the unit cube (`L = 1`, `L' = 2`, `L'' = 4`, `R = 4`). For every
`η` bounding the boundary-distance difference (one exists: `exists_dist_bound`),
`∫_{Q_1} (1 + e^{μ})(1 - e^{μ})² ≤ (2/√3) η (K_flat + K_bowl)`. -/
theorem mukhometov_conformal_stability_3D_flat_vs_bowl {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 1), ∀ p' ∈ frontier (openCube 3 1),
      |riemDist (closure (openCube 3 1)) (expConformalMetric (bowlFactor 0)) p p' -
        riemDist (closure (openCube 3 1)) (expConformalMetric (bowlFactor (1 / 200000))) p p'|
          ≤ η) :
    ∫ x in openCube 3 1, (Real.exp (bowlFactor 0 x) + Real.exp (bowlFactor (1 / 200000) x)) *
        (Real.exp (bowlFactor 0 x) - Real.exp (bowlFactor (1 / 200000) x)) ^ 2 ≤
      2 / Real.sqrt 3 * η *
        (santaloMass (bowlFactor 0) 1 + santaloMass (bowlFactor (1 / 200000)) 1) := by
  have hs3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  have hsm : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 200000 →
      400 * ε * (5 * (Real.sqrt 3 * (4 / 2)) + 1) ^ 2 ≤ 1 := fun ε h0 h1 => by
    have hB : 5 * (Real.sqrt 3 * (4 / 2)) + 1 ≤ 21 := by linarith
    have hB0 : 0 ≤ 5 * (Real.sqrt 3 * (4 / 2)) + 1 := by positivity
    have hsq : (5 * (Real.sqrt 3 * (4 / 2)) + 1) ^ 2 ≤ 441 := by nlinarith
    nlinarith
  exact mukhometov_conformal_stability_3D_bowl_pair (L' := 2) (L'' := 4) (by norm_num : (0 : ℝ) < 4)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
    (hsm 0 le_rfl (by norm_num)) (hsm _ (by norm_num) le_rfl) hη hdist

end MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D
