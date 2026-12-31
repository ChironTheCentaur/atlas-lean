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

/-! ## The crossing time -/

section Cross

variable {G : Form3D} {κ R V : ℝ} {K K' : ℝ≥0}
  (hX : LipschitzWith K (geoField (wAccel κ R V G)))
  (hY : LipschitzWith K' fun p => -geoField (wAccel κ R V G) p)

/-- The derivative of the radial momentum along the flow. -/
def radMomDot (κ R V : ℝ) (G : Form3D) (q : E3 × E3) : ℝ :=
  ‖q.2‖ ^ 2 + wChi κ R V G q * ⟪q.1, gamma G q.1 q.2⟫_ℝ

theorem hasDerivAt_radMom (p : E3 × E3) (s : ℝ) :
    HasDerivAt (fun s => radMom (twoFlow hX hY p s))
      (radMomDot κ R V G (twoFlow hX hY p s)) s := by
  have h := hasDerivAt_twoFlow hX hY p s
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := twoFlow hX hY p s)).comp_hasDerivAt s h
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := twoFlow hX hY p s)).comp_hasDerivAt s h
  have h3 := h1.inner ℝ h2
  convert h3 using 1
  · rfl
  · simp only [radMomDot, geoField, wAccel, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring

include hX hY in
/-- The flow never brings a moving state to rest. -/
theorem twoFlow_snd_ne {p : E3 × E3} (hv : p.2 ≠ 0) (s : ℝ) : (twoFlow hX hY p s).2 ≠ 0 := by
  intro h0
  have hr : geoField (wAccel κ R V G) (twoFlow hX hY p s) = 0 := by
    have e : twoFlow hX hY p s = ((twoFlow hX hY p s).1, 0) := Prod.ext rfl h0
    rw [e]; exact geoField_wAccel_rest _
  have e := twoFlow_eq_of_rest hX hY p hr
  exact hv (e ▸ h0)

theorem strictMono_radMom (hκ : 0 < κ) {p : E3 × E3} (hv : p.2 ≠ 0) :
    StrictMono (fun s => radMom (twoFlow hX hY p s)) :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_radMom hX hY p s).deriv]
    exact radMom_deriv_pos hκ (twoFlow_snd_ne hX hY hv s)

open Classical in
/-- The time to the surface `⟪x, v⟫ = 0`, when the flow reaches it (unique for `v ≠ 0`). -/
def crossT (p : E3 × E3) : ℝ :=
  if h : ∃ s, radMom (twoFlow hX hY p s) = 0 then h.choose else 0

theorem crossT_eq (hκ : 0 < κ) {p : E3 × E3} (hv : p.2 ≠ 0) {s : ℝ}
    (hs : radMom (twoFlow hX hY p s) = 0) : crossT hX hY p = s := by
  have h : ∃ s, radMom (twoFlow hX hY p s) = 0 := ⟨s, hs⟩
  simp only [crossT, h, ↓reduceDIte]
  exact (strictMono_radMom hX hY hκ hv).injective (h.choose_spec.trans hs.symm)

/-- The states that cross. -/
def crossDom : Set (E3 × E3) := {p | p.2 ≠ 0 ∧ ∃ s, radMom (twoFlow hX hY p s) = 0}

/-- **The crossing time is `C²`**, near every crossing state (implicit function theorem). -/
theorem crossT_local (hκ : 0 < κ) (hG : ContDiff ℝ 3 G) (hco : PointwiseCoercive G)
    {p₀ : E3 × E3} (hp₀ : p₀ ∈ crossDom hX hY) :
    ∃ W : Set (E3 × E3), IsOpen W ∧ p₀ ∈ W ∧ W ⊆ crossDom hX hY ∧
      ∀ p ∈ W, ContDiffAt ℝ 2 (crossT hX hY) p := by
  obtain ⟨hv₀, s₀, hs₀⟩ := hp₀
  have hX2 := contDiff_geoField_wAccel (κ := κ) (R := R) (V := V) hG hco
  set φ := fun z : (E3 × E3) × ℝ => twoFlow hX hY z.1 z.2
  have hφ : ContDiff ℝ 2 φ := contDiff_twoFlow hX hY hX2
  set H := fun z : (E3 × E3) × ℝ => radMom (φ z)
  have hH : ContDiff ℝ 2 H := (contDiff_fst.inner ℝ contDiff_snd).comp hφ
  set u : (E3 × E3) × ℝ := (p₀, s₀)
  have hHu : H u = 0 := hs₀
  have hDu : 0 < radMomDot κ R V G (φ u) :=
    radMom_deriv_pos hκ (twoFlow_snd_ne hX hY hv₀ s₀)
  have hinv : (fderiv ℝ H u ∘L ContinuousLinearMap.inr ℝ (E3 × E3) ℝ).IsInvertible := by
    refine isInvertible_of_apply_one_ne ?_
    have h1 := ((hH.differentiable (by norm_num) u).hasFDerivAt).comp_hasDerivAt s₀
      ((hasDerivAt_const s₀ p₀).prodMk (hasDerivAt_id s₀))
    have h2 := (hasDerivAt_radMom hX hY p₀ s₀).unique h1
    have : (fderiv ℝ H u ∘L ContinuousLinearMap.inr ℝ (E3 × E3) ℝ) 1 =
        radMomDot κ R V G (φ u) := by
      rw [h2]; rfl
    rw [this]; exact hDu.ne'
  have cdf : ContDiffAt ℝ 2 H u := hH.contDiffAt
  have pn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  set ψ := cdf.implicitFunction pn hinv
  have hψc : ContDiffAt ℝ 2 ψ p₀ := cdf.contDiffAt_implicitFunction pn hinv
  have hψev : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 2 ψ p := hψc.eventually (by norm_num)
  have hψeq : ∀ᶠ p in 𝓝 p₀, H (p, ψ p) = 0 := by
    have := cdf.eventually_apply_implicitFunction pn hinv
    rw [hHu] at this; exact this
  have hvne : ∀ᶠ p in 𝓝 p₀, p.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hv₀
  have hfirst : ∀ᶠ p in 𝓝 p₀, p ∈ crossDom hX hY ∧ crossT hX hY p = ψ p := by
    filter_upwards [hψeq, hvne] with p hp hpv
    exact ⟨⟨hpv, ψ p, hp⟩, crossT_eq hX hY hκ hpv hp⟩
  obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 (hfirst.and hψev)
  refine ⟨W, hWo, hpW, fun p hp => (hW p hp).1.1, fun p hp => ?_⟩
  have heq : crossT hX hY =ᶠ[𝓝 p] ψ :=
    Filter.eventually_of_mem (hWo.mem_nhds hp) fun q hq => (hW q hq).1.2
  exact (hW p hp).2.congr_of_eventuallyEq heq

theorem isOpen_crossDom (hκ : 0 < κ) (hG : ContDiff ℝ 3 G) (hco : PointwiseCoercive G) :
    IsOpen (crossDom hX hY) :=
  isOpen_iff_forall_mem_open.2 fun p hp => by
    obtain ⟨W, hWo, hpW, hWD, -⟩ := crossT_local hX hY hκ hG hco hp
    exact ⟨W, hWD, hWo, hpW⟩

theorem contDiffOn_crossT (hκ : 0 < κ) (hG : ContDiff ℝ 3 G) (hco : PointwiseCoercive G) :
    ContDiffOn ℝ 2 (crossT hX hY) (crossDom hX hY) := fun p hp => by
  obtain ⟨W, -, hpW, -, hWc⟩ := crossT_local hX hY hκ hG hco hp
  exact (hWc p hpW).contDiffWithinAt

end Cross

/-! ## Along the chords -/

section Chord

variable {G : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}

/-- `Γ(x, v)` solves the geodesic equation's pointwise identity on the shell. -/
lemma gamma_ode (hR : 0 < R) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hd : Differentiable ℝ G) (hco : PointwiseCoercive G) {x : E3} (hx : x ∈ outerShell3D r₀ R)
    (v w : E3) : G x (gamma G x v) w + koszulForm Dg x v w = 0 := by
  rw [gamma_spec hco, koszulForm_eq_kz hR hg hd (shell_subset_ball hx)]
  ring

/-- **Convexity on the shell:** `κ ≤ ‖v‖² + ⟪x, Γ(x, v)⟫` for `‖v‖² ≥ 1 / C`. -/
theorem convF_ge (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hR : 0 < R) (hg : CollarMetricBounds G Dg r₀ R c₀ C M) (hd : Differentiable ℝ G)
    (hco : PointwiseCoercive G) {x v : E3} (hx : x ∈ outerShell3D r₀ R) (hv : 1 / C ≤ ‖v‖ ^ 2) :
    convexConst c₀ C M R ≤ convF G (x, v) := by
  set a := gamma G x v
  have h1 := hg.lower x hx a
  have h2 := gamma_ode hR hg hd hco hx v a
  have h3 := koszul_bound (hg.deriv_bd x hx) v a
  have h4 : ‖a‖ ≤ 3 / (2 * c₀) * M * ‖v‖ ^ 2 := by
    have h5 : c₀ * ‖a‖ ^ 2 ≤ 3 / 2 * M * ‖v‖ ^ 2 * ‖a‖ := by
      linarith [(abs_le.1 h3).1]
    have h6 : 3 / (2 * c₀) * M * ‖v‖ ^ 2 = 3 / 2 * M * ‖v‖ ^ 2 / c₀ := by field_simp
    rw [h6, le_div_iff₀ hc₀]
    rcases (norm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · nlinarith
  have hxR : ‖x‖ ≤ R := hx.2
  have h7 : -(R * (3 / (2 * c₀) * M * ‖v‖ ^ 2)) ≤ ⟪x, a⟫_ℝ := by
    refine (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_real_inner_le_norm x a))
    exact mul_le_mul hxR h4 (norm_nonneg _) hR.le
  have e : convF G (x, v) = ‖v‖ ^ 2 + ⟪x, a⟫_ℝ := rfl
  rw [e]
  calc convexConst c₀ C M R = (1 - 3 / (2 * c₀) * M * R) * (1 / C) := by
        rw [convexConst]; ring
    _ ≤ (1 - 3 / (2 * c₀) * M * R) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hv (by linarith)
    _ ≤ _ := by linarith

lemma one_div_le_normSq (hC : 0 < C) (hg : CollarMetricBounds G Dg r₀ R c₀ C M) {x v : E3}
    (hx : x ∈ outerShell3D r₀ R) (hv : G x v v = 1) : 1 / C ≤ ‖v‖ ^ 2 := by
  have h := hg.upper x hx v
  rw [hv] at h
  rw [div_le_iff₀ hC]; linarith

/-- On `G`-unit states of the shell the cut-off is `1`. -/
theorem wChi_eq_one (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hR : 0 < R) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hd : Differentiable ℝ G) (hco : PointwiseCoercive G) {x v : E3}
    (hx : x ∈ outerShell3D r₀ R) (hv : G x v v = 1) :
    wChi (convexConst c₀ C M R) R (chordSpeed c₀) G (x, v) = 1 := by
  have hκ := convexConst_pos hC hconv
  have h1 := convF_ge hc₀ hM hconv hR hg hd hco hx (one_div_le_normSq hC hg hx hv)
  rw [wChi, cutBump_eq_one hx.2 (norm_le_chordSpeed hc₀ hg hx hv), one_mul]
  exact smoothTransition.one_of_one_le ((one_le_div hκ).2 h1)

variable {γ γ' γ'' : ℝ → E3} {a b : ℝ}

/-- Along a unit geodesic of the shell the modified acceleration is the geodesic one. -/
theorem wAccel_eq (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hR : 0 < R) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hd : Differentiable ℝ G) (hco : PointwiseCoercive G)
    (h : ShellGeodesicOn G Dg γ γ' γ'' r₀ R a b) {t : ℝ} (ht : t ∈ Icc a b) :
    wAccel (convexConst c₀ C M R) R (chordSpeed c₀) G (γ t) (γ' t) = γ'' t := by
  have hs := h.in_shell t ht
  rw [wAccel, wChi_eq_one hc₀ hC hM hconv hR hg hd hco hs (h.unit t ht), one_smul]
  refine eq_of_coercive hc₀ (hg.lower _ hs) fun w => ?_
  have h1 := gamma_ode hR hg hd hco hs (γ' t) w
  have h2 := h.ode t ht w
  linarith

variable {K K' : ℝ≥0}
  (hX : LipschitzWith K (geoField (wAccel (convexConst c₀ C M R) R (chordSpeed c₀) G)))
  (hY : LipschitzWith K' fun p => -geoField (wAccel (convexConst c₀ C M R) R (chordSpeed c₀) G) p)

/-- **The flow follows the chord**, forwards and backwards, while it stays on `[a, b]`. -/
theorem twoFlow_chord (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hR : 0 < R) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hd : Differentiable ℝ G) (hco : PointwiseCoercive G)
    (h : ShellGeodesicOn G Dg γ γ' γ'' r₀ R a b) {t s : ℝ} (ht : t ∈ Icc a b)
    (hs : t + s ∈ Icc a b) :
    twoFlow hX hY (γ t, γ' t) s = (γ (t + s), γ' (t + s)) := by
  have hacc := fun {u : ℝ} (hu : u ∈ Icc a b) => wAccel_eq hc₀ hC hM hconv hR hg hd hco h hu
  by_cases hs0 : 0 ≤ s
  · have e : twoFlow hX hY (γ t, γ' t) s = fwdFlow hX (γ t, γ' t) s := by simp [twoFlow, hs0]
    rw [e]
    have hm : MapsTo (fun u : ℝ => t + u) (Icc 0 s) (Icc a b) := fun u hu =>
      ⟨by linarith [hu.1, ht.1], by linarith [hu.2, hs.2]⟩
    refine fwdFlow_eq_of_solution hX (α := fun u => (γ (t + u), γ' (t + u))) (by simp)
      (fun u hu => ?_) ⟨hs0, le_rfl⟩
    have hdu : HasDerivWithinAt (fun u : ℝ => t + u) 1 (Icc 0 s) u :=
      ((hasDerivAt_id u).const_add t).hasDerivWithinAt
    have h1 := (h.hasDeriv_γ _ (hm hu)).scomp u hdu hm
    have h2 := (h.hasDeriv_γ' _ (hm hu)).scomp u hdu hm
    rw [one_smul] at h1 h2
    have h3 := h1.prodMk h2
    have e2 : geoField (wAccel (convexConst c₀ C M R) R (chordSpeed c₀) G)
        (γ (t + u), γ' (t + u)) = (γ' (t + u), γ'' (t + u)) := by
      simp only [geoField]; rw [hacc (hm hu)]
    rw [e2]
    exact h3
  · have hs' : 0 ≤ -s := by linarith
    have e : twoFlow hX hY (γ t, γ' t) s = fwdFlow hY (γ t, γ' t) (-s) := by simp [twoFlow, hs0]
    rw [e]
    have hm : MapsTo (fun u : ℝ => t - u) (Icc 0 (-s)) (Icc a b) := fun u hu =>
      ⟨by linarith [hu.2, hs.1], by linarith [hu.1, ht.2]⟩
    have hα : ∀ u ∈ Icc 0 (-s), HasDerivWithinAt (fun u => (γ (t - u), γ' (t - u)))
        (-geoField (wAccel (convexConst c₀ C M R) R (chordSpeed c₀) G)
          (γ (t - u), γ' (t - u))) (Icc 0 (-s)) u := by
      intro u hu
      have hdu : HasDerivWithinAt (fun u : ℝ => t - u) (-1) (Icc 0 (-s)) u :=
        ((hasDerivAt_id u).const_sub t).hasDerivWithinAt
      have h1 := (h.hasDeriv_γ _ (hm hu)).scomp u hdu hm
      have h2 := (h.hasDeriv_γ' _ (hm hu)).scomp u hdu hm
      rw [neg_one_smul] at h1 h2
      have h3 := h1.prodMk h2
      have e2 : -geoField (wAccel (convexConst c₀ C M R) R (chordSpeed c₀) G)
          (γ (t - u), γ' (t - u)) = (-γ' (t - u), -γ'' (t - u)) := by
        simp only [geoField]; rw [hacc (hm hu)]; rfl
      rw [e2]
      exact h3
    rw [fwdFlow_eq_of_solution hY (x := (γ t, γ' t)) (by simp) hα ⟨hs', le_rfl⟩]
    simp [sub_neg_eq_add]

/-- The length bound of the shell chords. -/
def chordLen (c₀ C M R : ℝ) : ℝ := 2 * R * chordSpeed c₀ / convexConst c₀ C M R

/-- **Every chord crosses `⟪x, v⟫ = 0`**, and it is at most `chordLen` long. -/
theorem exists_chord_cross (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hab : a < b) (h : ShellGeodesicOn G Dg γ γ' γ'' r₀ R a b) (ha : ‖γ a‖ = R)
    (hb : ‖γ b‖ = R) :
    (∃ t ∈ Icc a b, radMom (γ t, γ' t) = 0) ∧ b - a ≤ chordLen c₀ C M R := by
  have hκ := convexConst_pos hC hconv
  have hA : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hB : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have e1 := normSq_ge hc₀ hC hM hconv hg h hA hB
  have e2 := normSq_ge hc₀ hC hM hconv hg h hB hA
  rw [ha, hb] at e1 e2
  set κ := convexConst c₀ C M R
  have hba : 0 < b - a := by linarith
  have i1 : ⟪γ a, γ' a⟫_ℝ ≤ -(κ * (b - a)) / 2 := by nlinarith
  have i2 : κ * (b - a) / 2 ≤ ⟪γ b, γ' b⟫_ℝ := by nlinarith
  refine ⟨?_, ?_⟩
  · have c1 : ContinuousOn γ (Icc a b) := fun t ht => (h.hasDeriv_γ t ht).continuousWithinAt
    have c2 : ContinuousOn γ' (Icc a b) := fun t ht => (h.hasDeriv_γ' t ht).continuousWithinAt
    have hf : ContinuousOn (fun t => ⟪γ t, γ' t⟫_ℝ) (Icc a b) := c1.inner c2
    have h0 : (0 : ℝ) ∈ Icc (⟪γ a, γ' a⟫_ℝ) (⟪γ b, γ' b⟫_ℝ) :=
      ⟨by nlinarith, by nlinarith⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hab.le hf h0
    exact ⟨t, ht, ht0⟩
  · have hV := norm_le_chordSpeed hc₀ hg (h.in_shell a hA) (h.unit a hA)
    have hi : -(R * chordSpeed c₀) ≤ ⟪γ a, γ' a⟫_ℝ := by
      refine (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
      rw [ha]; exact mul_le_mul_of_nonneg_left hV (by linarith [norm_nonneg (γ a)])
    unfold chordLen
    rw [le_div_iff₀ hκ]
    nlinarith

end Chord

end MathlibExt.Analysis.Scattering.ThinCapAttW3D
