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

For a `C³` metric `G` with the collar bounds and the convexity condition `3MR/(2c₀) < 1` on the
shell `r₀ ≤ ‖x‖ ≤ R`, and a `C³` attenuation `att`, `attW : AttWStatement` (#1662's
`ThinCapAttDefs3D`) gives a scalar weight `W`, `C²` and invertible on all of `E3 × E3` (so it
meets the product form of `IsShellWeight` with `V = E3`), with
`W(γ t, γ' t) = κ e^{-∫_t^b att(γ)}` along every unit shell chord `γ : [a, b]` with both ends on
`S_R`, for a constant `κ ≠ 0` of the chord.

## The route

The weight is `W = exp(-ψ I)`, where `I(p)` is the integral of `att` along the flow from `p` to
the surface `⟪x, v⟫ = 0`, and `ψ` is a cut-off that is `1` on the chord states. Along a chord
`I(γ t, γ' t) = ∫_t^{t₀} att(γ)` for the chord's crossing time `t₀`, so `κ = e^{∫_{t₀}^b att(γ)}`.

* `wAccel`: the geodesic acceleration `Γ` times the cut-off `wChi = cutBump · θ(convF / κ)`, where
  `convF(x, v) = ‖v‖² + ⟪x, Γ(x, v)⟫` and `θ` is Mathlib's `smoothTransition`. The step `θ`
  vanishes where `convF ≤ 0`, so `d/ds ⟪x, v⟫ = ‖v‖² + wChi ⟪x, Γ⟫ > 0` along EVERY orbit with
  `v ≠ 0` (`radMom_deriv_pos`), with no estimate off the shell. On `G`-unit states of the shell
  `convF ≥ κ = convexConst` (`convF_ge`, from the convexity condition), so `wChi = 1` there and
  the flow follows the chords both ways (`twoFlow_chord`).
* `crossT`: the unique time to `⟪x, v⟫ = 0` (strict monotonicity, and `v ≠ 0` is kept because a
  rest point is reached only from itself, `twoFlow_eq_of_rest`). It is `C²` on the open set of
  crossing states by Mathlib's implicit function theorem (`crossT_local`).
* `I` is the last coordinate of the flow of the field `(X, attCut ∘ π)` at the crossing time
  (`twoFlow_augField_snd`), so it is `C²` where `crossT` is, by #1634's `contDiff_twoFlow`.
* Every chord crosses (`exists_chord_cross`, intermediate values and #1637's `normSq_ge`) and is at
  most `chordLen` long, so the chord states lie in the closed set `Kset` of states with
  `‖v‖² ≥ 1 / C` that cross within time `chordLen`. `ψ` is a smooth Urysohn function, `1` on
  `Kset` and supported in the crossing states.

No flow past `S_R` is used, and no bound beyond the shell: the crossing surface is met inside
every chord. This replaces the exit-time route through a larger sphere.

## References

No mathematical novelty is claimed: `W` is the integrating factor of the transport equation
`X W = att · W` along the geodesic flow, the standard reduction of the attenuated transform to one
with a weight, as in

* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707–1750.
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

/-! ## The attenuation integral, by an added coordinate -/

section Aug

/-- The added coordinate integrates `φ` along the flow: the field `(X, φ ∘ π)`. -/
def augField (X : E3 × E3 → E3 × E3) (φ : E3 → ℝ) (z : (E3 × E3) × ℝ) : (E3 × E3) × ℝ :=
  (X z.1, φ z.1.1)

/-- A bump, `1` on `B̄(0, |R|)`. -/
def xBump (R : ℝ) : ContDiffBump (0 : E3) where
  rIn := |R| + 1
  rOut := |R| + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The attenuation, cut off outside a ball. -/
def attCut (R : ℝ) (att : E3 → ℝ) (x : E3) : ℝ := xBump R x * att x

lemma attCut_eq {R : ℝ} {att : E3 → ℝ} {x : E3} (hx : ‖x‖ ≤ R) : attCut R att x = att x := by
  have h : xBump R x = 1 := by
    refine (xBump R).one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ |R| + 1
    linarith [le_abs_self R]
  rw [attCut, h, one_mul]

theorem contDiff_attCut {R : ℝ} {att : E3 → ℝ} (hatt : ContDiff ℝ 3 att) :
    ContDiff ℝ 3 (attCut R att) :=
  (xBump R).contDiff.mul hatt

theorem hasCompactSupport_attCut (R : ℝ) (att : E3 → ℝ) : HasCompactSupport (attCut R att) :=
  (xBump R).hasCompactSupport.mul_right

variable {X : E3 × E3 → E3 × E3} {φ : E3 → ℝ} {K K' : ℝ≥0}

theorem exists_lipschitz_augField (hX : LipschitzWith K X) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : ∃ Ka, LipschitzWith Ka (augField X φ) := by
  obtain ⟨Cφ, hCφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero
  exact ⟨_, (hX.comp LipschitzWith.prod_fst).prodMk
    ((hCφ.comp LipschitzWith.prod_fst).comp LipschitzWith.prod_fst)⟩

theorem contDiff_augField (hX : ContDiff ℝ 2 X) (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (augField X φ) :=
  (hX.comp contDiff_fst).prodMk (hφ.comp (contDiff_fst.comp contDiff_fst))

variable (hX : LipschitzWith K X) (hY : LipschitzWith K' fun p => -X p) {Ka Ka' : ℝ≥0}
  (hXa : LipschitzWith Ka (augField X φ)) (hYa : LipschitzWith Ka' fun p => -augField X φ p)

/-- **The added coordinate is the integral of `φ` along the flow of `X`.** -/
theorem twoFlow_augField_snd (hφ : Continuous φ) (p : E3 × E3) (τ : ℝ) :
    (twoFlow hXa hYa (p, 0) τ).2 = ∫ s in (0 : ℝ)..τ, φ (twoFlow hX hY p s).1 := by
  have hfst := twoFlow_fst_of_fst hX hY hXa hYa (fun z => rfl)
  have hc : Continuous fun s => twoFlow hX hY p s :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_twoFlow hX hY p s).continuousAt
  have hd : ∀ s, HasDerivAt (fun s => (twoFlow hXa hYa (p, 0) s).2)
      (φ (twoFlow hX hY p s).1) s := by
    intro s
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := twoFlow hXa hYa (p, 0) s)).comp_hasDerivAt s
      (hasDerivAt_twoFlow hXa hYa (p, 0) s)
    simp only [ContinuousLinearMap.coe_snd', augField] at h
    rw [hfst] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((hφ.comp (continuous_fst.comp hc)).intervalIntegrable _ _), twoFlow_zero, sub_zero]

end Aug

/-! ## The weight -/

/-- **`attW`.** The scalar weight `W(x, v) = exp(-ψ(x, v) I(x, v))`, where `I` is the
attenuation integral from `(x, v)` to the surface `⟪x, v⟫ = 0` along a modified spray and `ψ`
is a cut-off, `1` on the chord states. -/
theorem attW : AttWStatement := by
  intro G r₀ R c₀ C M att hsm hr₀ hrR hc₀ hC hM hg hconv hatt
  have hR : 0 < R := hr₀.trans hrR
  have hG3 := hsm.smooth
  have hd : Differentiable ℝ G := hG3.differentiable (by norm_num)
  have hco : PointwiseCoercive G := fun x => by
    obtain ⟨c, hc, h⟩ := hsm.coercive x
    exact ⟨c, hc, fun w => by have := h w; rw [sq, ← mul_assoc]; exact this⟩
  have hκ := convexConst_pos hC hconv
  have hX2 := contDiff_geoField_wAccel (κ := convexConst c₀ C M R) (R := R)
    (V := chordSpeed c₀) hG3 hco
  obtain ⟨K, hX⟩ := exists_lipschitz_geoField_wAccel (κ := convexConst c₀ C M R) (R := R)
    (V := chordSpeed c₀) hG3 hco
  have hY := lipschitzWith_neg hX
  have hφ3 := contDiff_attCut (R := R) hatt
  obtain ⟨Ka, hXa⟩ := exists_lipschitz_augField hX (hφ3.of_le (by norm_num))
    (hasCompactSupport_attCut R att)
  have hYa := lipschitzWith_neg hXa
  have hΦa : ContDiff ℝ 2 (fun z : ((E3 × E3) × ℝ) × ℝ => twoFlow hXa hYa z.1 z.2) :=
    contDiff_twoFlow hXa hYa (contDiff_augField hX2 (hφ3.of_le (by norm_num)))
  have hΦ : ContDiff ℝ 2 (fun z : (E3 × E3) × ℝ => twoFlow hX hY z.1 z.2) :=
    contDiff_twoFlow hX hY hX2
  -- the attenuation integral to the crossing
  set I : E3 × E3 → ℝ := fun p => (twoFlow hXa hYa (p, 0) (crossT hX hY p)).2 with hIdef
  have hDo := isOpen_crossDom hX hY hκ hG3 hco
  have hIc : ContDiffOn ℝ 2 I (crossDom hX hY) := by
    have h1 : ContDiffOn ℝ 2 (fun p : E3 × E3 => ((p, (0 : ℝ)), crossT hX hY p))
        (crossDom hX hY) :=
      (contDiffOn_id.prodMk contDiffOn_const).prodMk (contDiffOn_crossT hX hY hκ hG3 hco)
    exact (contDiff_snd.comp hΦa).comp_contDiffOn h1
  -- the states where the cut-off is `1`
  set L := chordLen c₀ C M R
  set Kset : Set (E3 × E3) := {p | 1 / C ≤ ‖p.2‖ ^ 2 ∧
    ∃ s ∈ Icc (-L) L, radMom (twoFlow hX hY p s) = 0} with hKdef
  have hKcl : IsClosed Kset := by
    have : CompactSpace (Icc (-L) L) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hS : IsClosed {z : (E3 × E3) × Icc (-L) L |
        radMom (twoFlow hX hY z.1 (z.2 : ℝ)) = 0} := by
      have hc : Continuous fun z : (E3 × E3) × Icc (-L) L => twoFlow hX hY z.1 (z.2 : ℝ) :=
        hΦ.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      exact isClosed_eq ((continuous_fst.comp hc).inner (continuous_snd.comp hc))
        continuous_const
    have hP := isClosedMap_fst_of_compactSpace _ hS
    have e : Kset = {p : E3 × E3 | 1 / C ≤ ‖p.2‖ ^ 2} ∩ (Prod.fst '' {z : (E3 × E3) ×
        Icc (-L) L | radMom (twoFlow hX hY z.1 (z.2 : ℝ)) = 0}) := by
      ext p
      constructor
      · rintro ⟨h1, s, hs, h0⟩
        exact ⟨h1, ⟨(p, ⟨s, hs⟩), h0, rfl⟩⟩
      · rintro ⟨h1, ⟨z, h0, rfl⟩⟩
        exact ⟨h1, z.2, z.2.2, h0⟩
    rw [e]
    exact (isClosed_le continuous_const (continuous_snd.norm.pow 2)).inter hP
  have hKD : Kset ⊆ crossDom hX hY := fun p ⟨h1, s, _, h0⟩ => by
    refine ⟨fun h => ?_, s, h0⟩
    rw [h, norm_zero] at h1
    have : 0 < 1 / C := by positivity
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  obtain ⟨U', hU'o, hKU', hU'D⟩ := normal_exists_closure_subset hKcl hDo hKD
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, E3 × E3)) (n := 2)
    hU'o.isClosed_compl hKcl (disjoint_compl_left_iff_subset.2 hKU')
  have hψs : ContDiff ℝ 2 ψ := contMDiff_iff_contDiff.1 ψ.contMDiff
  have hψout : ∀ q, q ∉ U' → ψ q = 0 := fun q hq => by
    simpa using hψ0 (show q ∈ U'ᶜ from hq)
  -- the exponent
  set F : E3 × E3 → ℝ := fun q => ψ q * I q with hFdef
  have hF : ContDiff ℝ 2 F := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q ∈ closure U'
    · have hqD : q ∈ crossDom hX hY := hU'D hq
      exact hψs.contDiffAt.mul ((hIc q hqD).contDiffAt (hDo.mem_nhds hqD))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with q' hq'
      have h0 : ψ q' = 0 := hψout q' fun h => hq' (subset_closure h)
      simp [hFdef, h0]
  refine ⟨fun x v => rexp (-F (x, v)) • ContinuousLinearMap.id ℝ (Vec 1), ?_, ?_⟩
  · refine ⟨univ, isOpen_univ, subset_univ _, ?_, fun x _ v _ => ?_⟩
    · exact ((hF.neg.exp).smul contDiff_const).contDiffOn
    · have hc : rexp (-F (x, v)) ≠ 0 := (exp_pos _).ne'
      refine ⟨⟨rexp (-F (x, v)) • ContinuousLinearMap.id ℝ (Vec 1),
        (rexp (-F (x, v)))⁻¹ • ContinuousLinearMap.id ℝ (Vec 1), ?_, ?_⟩, rfl⟩ <;>
      · ext1 u
        simp [smul_smul, hc]
  · intro γ γ' γ'' a b hab h ha hb
    obtain ⟨⟨t₀, ht₀, hcross⟩, hlen⟩ := exists_chord_cross hc₀ hC hM hconv hg hab h ha hb
    refine ⟨rexp (∫ s in t₀..b, att (γ s)), (exp_pos _).ne', fun t ht u => ?_⟩
    have hflow : ∀ {s : ℝ}, t + s ∈ Icc a b →
        twoFlow hX hY (γ t, γ' t) s = (γ (t + s), γ' (t + s)) := fun hs =>
      twoFlow_chord hX hY hc₀ hC hM hconv hR hg hd hco h ht hs
    have hft : twoFlow hX hY (γ t, γ' t) (t₀ - t) = (γ t₀, γ' t₀) := by
      have := hflow (s := t₀ - t) (by rw [add_sub_cancel]; exact ht₀)
      rwa [add_sub_cancel] at this
    have hv : (γ t, γ' t).2 ≠ 0 := fun h0 => by
      have hu := h.unit t ht
      simp only at h0
      rw [h0] at hu
      simp at hu
    have hcT : crossT hX hY (γ t, γ' t) = t₀ - t :=
      crossT_eq hX hY hκ hv (by rw [hft]; exact hcross)
    have hKt : (γ t, γ' t) ∈ Kset := by
      refine ⟨one_div_le_normSq hC hg (h.in_shell t ht) (h.unit t ht), t₀ - t,
        ⟨by linarith [ht.2, ht₀.1], by linarith [ht.1, ht₀.2]⟩, by rw [hft]; exact hcross⟩
    have hψt : ψ (γ t, γ' t) = 1 := by simpa using hψ1 hKt
    -- the integral along the chord
    have c1 : ContinuousOn γ (Icc a b) := fun t ht => (h.hasDeriv_γ t ht).continuousWithinAt
    have hattc : ContinuousOn (fun s => att (γ s)) (Icc a b) :=
      hatt.continuous.comp_continuousOn c1
    have hIt : I (γ t, γ' t) = ∫ s in t..t₀, att (γ s) := by
      rw [hIdef]
      simp only
      rw [hcT, twoFlow_augField_snd hX hY hXa hYa hφ3.continuous]
      have e1 : ∫ s in (0 : ℝ)..t₀ - t, attCut R att (twoFlow hX hY (γ t, γ' t) s).1 =
          ∫ s in (0 : ℝ)..t₀ - t, att (γ (t + s)) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs' : t + s ∈ Icc a b := by
          rcases le_total 0 (t₀ - t) with h0 | h0
          · rw [uIcc_of_le h0] at hs
            exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht₀.2]⟩
          · rw [uIcc_of_ge h0] at hs
            exact ⟨by linarith [hs.1, ht₀.1], by linarith [hs.2, ht.2]⟩
        rw [hflow hs', attCut_eq (h.in_shell _ hs').2]
      rw [e1, intervalIntegral.integral_comp_add_left (fun x => att (γ x)) t, add_zero,
        add_sub_cancel]
    have hsplit : (∫ s in t..t₀, att (γ s)) + ∫ s in t₀..b, att (γ s) =
        ∫ s in t..b, att (γ s) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hattc.mono (uIcc_subset_Icc ht ht₀)).intervalIntegrable (μ := volume))
        ((hattc.mono (uIcc_subset_Icc ht₀ ⟨hab.le, le_rfl⟩)).intervalIntegrable (μ := volume))
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq]
    congr 1
    rw [hFdef]
    simp only
    rw [hψt, hIt, one_mul, ← exp_add]
    congr 1
    linarith

end MathlibExt.Analysis.Scattering.ThinCapAttW3D
