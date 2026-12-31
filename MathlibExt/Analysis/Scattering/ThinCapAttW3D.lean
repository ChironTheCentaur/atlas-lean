/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
public import MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D
public import MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
public import MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D

/-!
# The attenuation weight of the shell (BR-13n, `attW`)

DOCSTRING
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal ContDiff InnerProductSpace Manifold
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D
open MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
open MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D
open MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D
open MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D
open MathlibExt.Analysis.Scattering.ChordTransversalExit3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.ThinCapAttW3D

/-! ## Flows: rest points and an added coordinate -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {K K' : ℝ≥0}
variable (hX : LipschitzWith K X) (hY : LipschitzWith K' fun p => -X p)

/-- A state whose two-sided flow reaches a rest point of `X` is that rest point. -/
theorem twoFlow_eq_of_rest (q : E) {s : ℝ} (h : X (twoFlow hX hY q s) = 0) :
    twoFlow hX hY q s = q := by
  by_cases hs : 0 ≤ s
  · have e : twoFlow hX hY q s = fwdFlow hX q s := by simp [twoFlow, hs]
    rw [e] at h ⊢
    have h1 := fwdFlow_reverse hX hY (fun p => rfl) q hs
    rwa [fwdFlow_rest hY (by simp [h]) hs] at h1
  · have hs' : 0 ≤ -s := by linarith
    have e : twoFlow hX hY q s = fwdFlow hY q (-s) := by simp [twoFlow, hs]
    rw [e] at h ⊢
    have h1 := fwdFlow_reverse hY hX (fun p => by simp) q hs'
    rwa [fwdFlow_rest hX h hs'] at h1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Xa : E × F → E × F} {Ka Ka' : ℝ≥0}
  (hXa : LipschitzWith Ka Xa) (hYa : LipschitzWith Ka' fun p => -Xa p)

include hXa hYa in
/-- If the first component of `Xa` is `X` of the first component, the first component of the
flow of `Xa` is the flow of `X`. -/
theorem twoFlow_fst_of_fst (hfst : ∀ z, (Xa z).1 = X z.1) (z : E × F) (s : ℝ) :
    (twoFlow hXa hYa z s).1 = twoFlow hX hY z.1 s := by
  by_cases hs : 0 ≤ s
  · have e1 : twoFlow hXa hYa z s = fwdFlow hXa z s := by simp [twoFlow, hs]
    have e2 : twoFlow hX hY z.1 s = fwdFlow hX z.1 s := by simp [twoFlow, hs]
    rw [e1, e2]
    refine (fwdFlow_eq_of_solution hX (α := fun u => (fwdFlow hXa z u).1) (T := s)
      (by simp [fwdFlow_zero]) (fun u hu => ?_) ⟨hs, le_rfl⟩).symm
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := fwdFlow hXa z u)).comp_hasDerivWithinAt u
      (hasDerivWithinAt_fwdFlow hXa z s u hu)
    simp only [ContinuousLinearMap.coe_fst', hfst] at h
    exact h
  · have hs' : 0 ≤ -s := by linarith
    have e1 : twoFlow hXa hYa z s = fwdFlow hYa z (-s) := by simp [twoFlow, hs]
    have e2 : twoFlow hX hY z.1 s = fwdFlow hY z.1 (-s) := by simp [twoFlow, hs]
    rw [e1, e2]
    refine (fwdFlow_eq_of_solution hY (α := fun u => (fwdFlow hYa z u).1) (T := -s)
      (by simp [fwdFlow_zero]) (fun u hu => ?_) ⟨hs', le_rfl⟩).symm
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := fwdFlow hYa z u)).comp_hasDerivWithinAt u
      (hasDerivWithinAt_fwdFlow hYa z (-s) u hu)
    simp only [ContinuousLinearMap.coe_fst', Prod.fst_neg, hfst] at h
    exact h

end Generic

/-! ## The modified spray -/

section Field

variable {G : Form3D} {κ R V : ℝ}

/-- The radial momentum `⟪x, v⟫`. Its zero set is the crossing surface. -/
def radMom (p : E3 × E3) : ℝ := ⟪p.1, p.2⟫_ℝ

/-- `‖v‖² + ⟪x, Γ(x, v)⟫`: the second derivative of `‖γ‖² / 2` along a geodesic. -/
def convF (G : Form3D) (p : E3 × E3) : ℝ := ‖p.2‖ ^ 2 + ⟪p.1, gamma G p.1 p.2⟫_ℝ

/-- The cut-off: `cutBump` times a smooth step of `convF / κ`. It vanishes where `convF ≤ 0`. -/
def wChi (κ R V : ℝ) (G : Form3D) (p : E3 × E3) : ℝ :=
  cutBump R V p * smoothTransition (convF G p / κ)

/-- The modified acceleration `χ Γ`. -/
def wAccel (κ R V : ℝ) (G : Form3D) (x v : E3) : E3 := wChi κ R V G (x, v) • gamma G x v

lemma wChi_nonneg (p : E3 × E3) : 0 ≤ wChi κ R V G p :=
  mul_nonneg (cutBump R V).nonneg (smoothTransition.nonneg _)

lemma wChi_le_one (p : E3 × E3) : wChi κ R V G p ≤ 1 := by
  unfold wChi
  nlinarith [(cutBump R V).le_one (x := p), (cutBump R V).nonneg (x := p),
    smoothTransition.nonneg (convF G p / κ), smoothTransition.le_one (convF G p / κ)]

lemma kz_zero (G : Form3D) (x : E3) : kz G x 0 = 0 := by
  ext w; simp [kz, metricD]

lemma gamma_zero (G : Form3D) (x : E3) : gamma G x 0 = 0 := by
  simp [gamma, kz_zero]

lemma geoField_wAccel_rest (x : E3) : geoField (wAccel κ R V G) (x, 0) = 0 := by
  simp [geoField, wAccel, gamma_zero]

theorem contDiff_convF (hG : ContDiff ℝ 3 G) (hco : PointwiseCoercive G) :
    ContDiff ℝ 2 (convF G) := by
  have hγ : ContDiff ℝ 2 (fun p : E3 × E3 => gamma G p.1 p.2) := contDiff_gamma_of hG hco
  exact (contDiff_snd.norm_sq ℝ).add (contDiff_fst.inner ℝ hγ)

theorem contDiff_wChi (hG : ContDiff ℝ 3 G) (hco : PointwiseCoercive G) :
    ContDiff ℝ 2 (wChi κ R V G) :=
  (cutBump R V).contDiff.mul (smoothTransition.contDiff.comp
    ((contDiff_convF hG hco).div_const κ))

theorem contDiff_wAccel (hG : ContDiff ℝ 3 G) (hco : PointwiseCoercive G) :
    ContDiff ℝ 2 (fun p : E3 × E3 => wAccel κ R V G p.1 p.2) :=
  (contDiff_wChi hG hco).smul (contDiff_gamma_of hG hco)

theorem hasCompactSupport_wAccel :
    HasCompactSupport (fun p : E3 × E3 => wAccel κ R V G p.1 p.2) := by
  have h : HasCompactSupport (wChi κ R V G) :=
    (cutBump R V).hasCompactSupport.mul_right
  exact h.smul_right (f' := fun p : E3 × E3 => gamma G p.1 p.2)

theorem contDiff_geoField_wAccel (hG : ContDiff ℝ 3 G) (hco : PointwiseCoercive G) :
    ContDiff ℝ 2 (geoField (wAccel κ R V G)) :=
  contDiff_snd.prodMk (contDiff_wAccel hG hco)

theorem exists_lipschitz_geoField_wAccel (hG : ContDiff ℝ 3 G) (hco : PointwiseCoercive G) :
    ∃ K, LipschitzWith K (geoField (wAccel κ R V G)) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hasCompactSupport_wAccel
    ((contDiff_wAccel (κ := κ) (R := R) (V := V) hG hco).of_le (by norm_num)) one_ne_zero
  exact ⟨max 1 C, LipschitzWith.prod_snd.prodMk hC⟩

/-- **The radial momentum increases along the modified spray** wherever `v ≠ 0`. -/
theorem radMom_deriv_pos (hκ : 0 < κ) {p : E3 × E3} (hv : p.2 ≠ 0) :
    0 < ‖p.2‖ ^ 2 + wChi κ R V G p * ⟪p.1, gamma G p.1 p.2⟫_ℝ := by
  have hn : 0 < ‖p.2‖ ^ 2 := by positivity
  have h0 := wChi_nonneg (κ := κ) (R := R) (V := V) (G := G) p
  have h1 := wChi_le_one (κ := κ) (R := R) (V := V) (G := G) p
  rcases h0.eq_or_lt with he | hlt
  · rw [← he, zero_mul, add_zero]; exact hn
  · have hst : 0 < smoothTransition (convF G p / κ) := by
      rcases (smoothTransition.nonneg (convF G p / κ)).eq_or_lt with h | h
      · rw [wChi, ← h, mul_zero] at hlt; exact absurd hlt (lt_irrefl 0)
      · exact h
    have hq : 0 < convF G p := by
      by_contra hc
      push Not at hc
      have : convF G p / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hκ.le
      rw [smoothTransition.zero_of_nonpos this] at hst
      exact lt_irrefl 0 hst
    simp only [convF] at hq
    nlinarith

end Field

end MathlibExt.Analysis.Scattering.ThinCapAttW3D
