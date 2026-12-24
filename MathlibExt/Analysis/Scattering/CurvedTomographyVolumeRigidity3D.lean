/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
public import MathlibExt.Analysis.Scattering.ConformalCurvedWitness3D
public import MathlibExt.Analysis.Scattering.MetricBoundaryDistance3D

/-!
# Curved 3D tensor tomography and volume rigidity for a negatively curved metric (AH99)

This file joins three lines for one conformal metric `g₀ = e^{2μ} δ` on `ℝ³`:

1. **2-tensor tomography** (AH84, #1099/#1124/#1140): the geodesic ray transform of symmetric
   2-tensors is injective up to potential fields, `I₂ f = 0 ⇒ f = dˢW`, `W = 0` on `∂Ω`.
2. **Conformal boundary rigidity** (Mukhometov, AH66E, #1116/#1134): a conformal metric
   `e^{2μ'} δ` with the same boundary distances on `∂Q_L` equals `g₀` on the closed cube.
3. **Volume rigidity** (Croke's corollary, AH66H, #1125/#1147): an arbitrary smooth metric `g'`
   with the same boundary distances has the same volume, `∫_{Q_L} √det g' = ∫_{Q_L} e^{3μ}`.

Only the third item compares `g₀` with a **non-conformal** metric, and it gives equal volume,
not `g' = g₀`: boundary rigidity for general simple metrics in dimension `≥ 3` (Michel's
conjecture) is open and is not claimed here.

## Bridges proved here
* `isNonTrappingBandMetric_conformal`: non-trapping of the conformal flow on the unit shell over
  the closed cube gives non-trapping of the general-metric flow of `G = e^{-2μ} I`
  (momentum conjugacy `toMomentum_conformalGeodesicFlow` of #1115).
* `expConformalMetric_mulVec_conformalCometric`: `g₀ = e^{2μ} I` inverts `G = e^{-2μ} I`.
* `sqrt_det_conformalCometric_inv`: `(√det G)⁻¹ = e^{3μ}`.
* `volume_eq_of_boundaryDist_eq_conformal`: Croke's corollary with `g₁ = g₀` conformal.

## Capstone
* `tilt_tomography_and_rigidity`: for the tilt `μ = ε x₀` (`K ≤ 0`, `0 ≤ ε`, `ε (R + 1) ≤ 1/6`)
  all three conclusions at once. Every geometric hypothesis on `g₀` that the three lines use is
  proved, except two that other threads own:
  - `NoConjugatePointsOn` for `g₀` on `ball 0 (L''/2)` (used by Mukhometov), and
  - `MetricChordsMinimize`, `HasBoundaryFirstVariation` for `g₀` (used by Croke via #1147).
  The competing metrics `μ'`, `G'` carry their own hypotheses of the same kind, plus `G' = G₀` on
  `∂Q_L` for the volume statement.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D

open Real Metric Set Filter _root_.Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (tilt contDiff_tilt fderiv_tilt
  abs_apply_le_norm)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D (XRayLineVanishes
  exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D (tensorDatum)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv)

noncomputable section

variable {d : ℕ}

/-! ### Bridges from the conformal flow to the general-metric flow -/

/-- **Non-trapping transfers to the general-metric flow** of `G = e^{-2μ} I`: if every unit
conformal trajectory from the closed cube leaves the open cube, so does every trajectory of the
general-metric flow on the unit shell `H = 1/2`. -/
theorem isNonTrappingBandMetric_conformal {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) {L T : ℝ} (hNT : IsNonTrapping hμ hR L T) :
    IsNonTrappingBandMetric (isCometric_conformal hμ) hR L (1 / 2) (1 / 2) := by
  intro q hq hE
  set p : Phase d := (q.1, Real.exp (-2 * μ q.1) • q.2)
  have hp : toMomentum μ p = q := by
    simp only [toMomentum, p, smul_smul]
    rw [← Real.exp_add, show 2 * μ q.1 + -2 * μ q.1 = 0 by ring, Real.exp_zero, one_smul]
  have hEp : conformalEnergy μ p = 1 := by
    have h := metricHam_toMomentum (μ := μ) p
    rw [hp] at h
    have : metricHam (conformalCometric μ) q = 1 / 2 := le_antisymm hE.2 hE.1
    linarith
  obtain ⟨t, ht, hout⟩ := hNT p (subset_closure hq) hEp
  refine ⟨t, ht.1, ?_⟩
  have h := toMomentum_conformalGeodesicFlow hμ hR t p
  rw [hp] at h
  change (metricFlow (isCometric_conformal hμ) hR t q).1 ∉ openCube d L
  rw [← h]
  exact hout

/-- `g₀ = e^{2μ} I` is the inverse of the cometric `G = e^{-2μ} I`. -/
lemma expConformalMetric_mulVec_conformalCometric (μ : Ed d → ℝ) (x v : Ed d) :
    (expConformalMetric μ x).mulVec (conformalCometric μ x v).ofLp = v.ofLp := by
  simp only [expConformalMetric, conformalCometric, smul_apply,
    ContinuousLinearMap.id_apply, WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul]
  rw [← Real.exp_add, show 2 * μ x + -2 * μ x = 0 by ring, Real.exp_zero, one_smul]

/-- The Riemannian density of `e^{2μ} δ` on `ℝ³`: `(√det G)⁻¹ = e^{3μ}` for `G = e^{-2μ} I`. -/
lemma sqrt_det_conformalCometric_inv (μ : Ed 3 → ℝ) (x : Ed 3) :
    (Real.sqrt (conformalCometric μ x).det)⁻¹ = Real.exp (3 * μ x) := by
  have hdet : (conformalCometric μ x).det = Real.exp (-2 * μ x) ^ 3 := by
    rw [conformalCometric, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul]
    simp
  rw [hdet, show Real.exp (-2 * μ x) ^ 3 = Real.exp (-3 * μ x) ^ 2 by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg]
  ring_nf

/-- **Croke's volume corollary against a conformal metric**: a smooth metric `g'` (cometric
`G'`) with the boundary distances of `g₀ = e^{2μ} δ` on `∂Q_L` and `G' = e^{-2μ} I` on `∂Q_L`
has the volume of `g₀`, `∫_{Q_L} √det g' = ∫_{Q_L} e^{3μ}`. -/
theorem volume_eq_of_boundaryDist_eq_conformal {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    {G' : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG' : IsCometric G') {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hL : 0 < L) (hRL : Real.sqrt 3 * L / 2 ≤ R) {T : ℝ} (hNT : IsNonTrapping hμ hR L T)
    {g' : AnisoMatR 3} (hg' : ∀ x v, (g' x).mulVec (G' x v).ofLp = v.ofLp)
    (hNT' : IsNonTrappingBandMetric hG' hR L (1 / 2) (1 / 2))
    (hbd : ∀ y ∈ frontier (openCube 3 L), G' y = conformalCometric μ y)
    (hmin₀ : MetricChordsMinimize (isCometric_conformal hμ) hR (expConformalMetric μ) L)
    (hfv₀ : HasBoundaryFirstVariation (isCometric_conformal hμ) hR (expConformalMetric μ) L)
    (hmin' : MetricChordsMinimize hG' hR g' L) (hfv' : HasBoundaryFirstVariation hG' hR g' L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) g' p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p') :
    ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.sqrt (G' x).det)⁻¹ =
      ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (3 * μ x)) := by
  have := volume_eq_of_boundaryDist_eq (by norm_num) hG' (isCometric_conformal hμ) hR hL hRL hg'
    (expConformalMetric_mulVec_conformalCometric μ) hNT'
    (isNonTrappingBandMetric_conformal hμ hR hNT) hbd hmin' hmin₀ hfv' hfv₀ hdist
  simpa only [sqrt_det_conformalCometric_inv] using this

/-! ### The tilt `μ = ε x₀` on the cube -/

lemma gradient_tilt (ε : ℝ) (x : Ed 3) :
    gradient (tilt ε) x = ε • (EuclideanSpace.single 0 1 : Ed 3) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient, fderiv_tilt, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp

lemma norm_gradient_tilt {ε : ℝ} (hε : 0 ≤ ε) (x : Ed 3) : ‖gradient (tilt ε) x‖ = ε := by
  rw [gradient_tilt, norm_smul, Real.norm_of_nonneg hε]
  simp

/-- The Mukhometov criteria of #1134 hold for the tilt on the ball of radius `B ≤ R`:
`6 ‖x‖ ‖∇μ‖ ≤ 1`, `|μ| ≤ 1`, and `1 + Dμ(x) x > 0`. -/
lemma tilt_mukhometov_criteria {ε R B : ℝ} (hε : 0 ≤ ε)
    (hεR : ε * (R + 1) ≤ 1 / 6) (hBR : B ≤ R) :
    (∀ x : Ed 3, ‖x‖ ≤ B → 6 * (‖x‖ * ‖gradient (tilt ε) x‖) ≤ 1) ∧
    (∀ x : Ed 3, ‖x‖ ≤ B → |tilt ε x| ≤ 1) ∧
    (∀ x : Ed 3, ‖x‖ ≤ B → -1 < fderiv ℝ (tilt ε) x x) := by
  have hεR' : ε * R ≤ 1 / 6 := by nlinarith
  have hsmall : ∀ x : Ed 3, ‖x‖ ≤ B → |ε * x 0| ≤ 1 / 6 := fun x hx => by
    rw [abs_mul, abs_of_nonneg hε]
    have := abs_apply_le_norm x
    have : ε * |x 0| ≤ ε * R := mul_le_mul_of_nonneg_left (by linarith) hε
    linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [norm_gradient_tilt hε]
    have : ‖x‖ * ε ≤ R * ε := mul_le_mul_of_nonneg_right (hx.trans hBR) hε
    nlinarith
  · simp only [tilt]; linarith [hsmall x hx]
  · rw [fderiv_tilt]; linarith [(abs_le.mp (hsmall x hx)).1]

/-- **AH99 capstone on the negatively curved tilt metric** `g₀ = e^{2εx₀} δ` (`K ≤ 0`), with
`0 ≤ ε`, `ε (R + 1) ≤ 1/6`:

1. **Tensor tomography** on `Ω = ball 0 ρ`, `ρ ≤ R`: a symmetric `C³` tensor `f` supported in
   `Ω` whose geodesic ray transform vanishes is `f = dˢW` with `W = 0` on `∂Ω`.
2. **Conformal rigidity** on the cube `Q_L` (`L < L'`, `√3 L' < L''`, `√3 L''/2 ≤ R`): a conformal
   metric `e^{2μ'} δ` meeting the #1134 criteria with the boundary distances of `g₀` equals `g₀`
   on `closure Q_L`.
3. **Volume rigidity**: a smooth metric `g'` with the boundary distances of `g₀` and `g' = g₀` on
   `∂Q_L` has `∫_{Q_L} √det g' = ∫_{Q_L} e^{3εx₀}`.

Open hypotheses on `g₀`: `NoConjugatePointsOn` (item 2) and `MetricChordsMinimize`,
`HasBoundaryFirstVariation` (item 3). Item 1 has none. -/
theorem tilt_tomography_and_rigidity {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε)
    (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L') (hL'L : Real.sqrt 3 * L' < L'')
    (hRL : Real.sqrt 3 * (L'' / 2) ≤ R)
    (hconj : NoConjugatePointsOn (contDiff_tilt ε) hR (ball 0 (L'' / 2)))
    (hmin₀ : MetricChordsMinimize (isCometric_conformal (contDiff_tilt ε)) hR
      (expConformalMetric (tilt ε)) L)
    (hfv₀ : HasBoundaryFirstVariation (isCometric_conformal (contDiff_tilt ε)) hR
      (expConformalMetric (tilt ε)) L) :
    -- 1. tensor tomography
    (∀ {φ : ℝ → ℝ}, ContDiff ℝ 3 φ → ∀ {a b : ℝ}, 3 / 4 ≤ a → b ≤ 5 / 4 →
      (∀ t, φ t ≠ 0 → t ∈ Icc a b) → ∀ {s : ℝ}, 0 < s → φ (s ^ 2) ≠ 0 →
      ∀ {f : Fin 3 → Fin 3 → Ed 3 → ℝ}, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : Ed 3) ρ) →
      XRayLineVanishes (contDiff_tilt ε) hR (ball (0 : Ed 3) ρ) (tensorDatum (tilt ε) φ f) →
      ∃ W : Fin 3 → Ed 3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : Ed 3) ρ), W k x = 0) ∧
        ∀ x ∈ ball (0 : Ed 3) ρ, ∀ i j, f i j x = symDeriv (tilt ε) W i j x) ∧
    -- 2. conformal boundary rigidity
    (∀ {μ' : Ed 3 → ℝ} (hμ' : ContDiff ℝ (⊤ : ℕ∞) μ') {M' : ℝ},
      (∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ' x‖) ≤ 1) →
      (∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ' x| ≤ M') →
      (∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ' x x) →
      NoConjugatePointsOn hμ' hR (ball 0 (L'' / 2)) →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) (expConformalMetric μ') p p' =
          riemDist (closure (openCube 3 L)) (expConformalMetric (tilt ε)) p p') →
      ∀ x ∈ closure (openCube 3 L), μ' x = tilt ε x) ∧
    -- 3. volume rigidity against any smooth metric
    (∀ {G' : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG' : IsCometric G') {g' : AnisoMatR 3},
      (∀ x v, (g' x).mulVec (G' x v).ofLp = v.ofLp) →
      IsNonTrappingBandMetric hG' hR L (1 / 2) (1 / 2) →
      (∀ y ∈ frontier (openCube 3 L), G' y = conformalCometric (tilt ε) y) →
      MetricChordsMinimize hG' hR g' L → HasBoundaryFirstVariation hG' hR g' L →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g' p p' =
          riemDist (closure (openCube 3 L)) (expConformalMetric (tilt ε)) p p') →
      ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.sqrt (G' x).det)⁻¹ =
        ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (3 * tilt ε x))) := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL' : 0 < L' := hL.trans hLL
  have hL'' : 0 < L'' := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) hL'.le) hL'L
  have hB : Real.sqrt 3 * (L'' / 2) ≤ R := hRL
  obtain ⟨hg₀, hM₀, hc₀⟩ := tilt_mukhometov_criteria hε hεR hB
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ a b ha hb hφE s hs hφs f hf hfs hfΩ hI
    exact exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex hR hε hεR hρ hρR hφ ha hb hφE hs
      hφs hf hfs hfΩ hI
  · intro μ' hμ' M' hg' hM' hc' hconj' hdist
    have hc₀' : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ (tilt ε) x x := by
      intro x hx
      have hx' : ‖x‖ = L'' / 2 := by
        rwa [sq_eq_sq₀ (norm_nonneg _) (by positivity)] at hx
      exact hc₀ x (by rw [hx']; nlinarith [mul_le_mul_of_nonneg_right hs3 hL''.le])
    exact mukhometov_conformal_rigidity_3D_curved_ball hμ' (contDiff_tilt ε) hR hL hLL hL'L hRL
      hg' hg₀ hM' hM₀ hc' hc₀' hconj' hconj hdist
  · intro G' hG' g' hg' hNT' hbd hmin' hfv' hdist
    -- non-trapping of the tilt on the unit shell over `closure Q_L`
    have hLL'' : Real.sqrt 3 * L / 2 ≤ R := by
      have : Real.sqrt 3 * L ≤ Real.sqrt 3 * L' :=
        mul_le_mul_of_nonneg_left hLL.le (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hs3 hL''.le]
    obtain ⟨T, hNT⟩ := isNonTrapping_of_small_gradient (by norm_num) (contDiff_tilt ε) hR (L := L)
      (by exact_mod_cast (show Real.sqrt 3 * (L / 2) ≤ R by linarith))
      (fun x hx => hg₀ x (by
        have : Real.sqrt 3 * (L / 2) ≤ Real.sqrt 3 * (L'' / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)
        exact_mod_cast hx.trans (by exact_mod_cast this)))
      (fun x hx => hM₀ x (by
        have : Real.sqrt 3 * (L / 2) ≤ Real.sqrt 3 * (L'' / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)
        exact_mod_cast hx.trans (by exact_mod_cast this)))
    exact volume_eq_of_boundaryDist_eq_conformal (contDiff_tilt ε) hG' hR hL hLL'' hNT hg' hNT'
      hbd hmin₀ hfv₀ hmin' hfv' hdist

end

end MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D
