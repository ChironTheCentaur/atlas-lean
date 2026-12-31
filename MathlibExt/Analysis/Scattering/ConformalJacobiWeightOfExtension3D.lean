/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
public import MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D

/-!
# The variational hypothesis of the conformal weight bound, discharged (BR-12j, J1b)

`ConformalJacobiWeightPerturbation3D` (#1608) bounds the conformal weight `DΦ₂` against the flat
one by `O(√η)` on thin caps, under a named hypothesis `hD`: `τ ↦ DΦ₂ p τ` solves the variational
equation `Y' = G τ ∘ Y` (`IsVarEqOn`) with `‖G τ − flatGen‖ ≤ K`. This file discharges `hD` for
the flow package `conformalChordFlowOfMetric` of #1602, built from any `ConformalC2Extension`.

## Main results

Route (b), every launch point and every time, any `C²` extension `g₁`, `f`:
* `exists_fderiv_cutSpray_sub_flatGen_le`: the cut-off spray of #1602 is within one constant `K`
  of the flat generator on all of phase space (its acceleration is `C¹` with compact support).
* `isVarEqOn_DΦ₂`: #1602's `varEq_DΦ₂` in #1608's form.
* `exists_varEq_near_flat`: `hD` itself, with one `K` for all launch points and all `T ≥ 0`.
* `weight_sub_flat_le_of_extension`, `chordTransform_sub_flat_le_of_extension` (headlines): #1608's
  two bounds with `hD` gone. The chords of `chordTransform` are chords of `g₁`, whose launches need
  not lie on a `g₂`-chord, which is why this route is needed.

Route (a), launches on `g₂`-unit shell chords, `g₁ = euclid3D`, explicit constant:
* `isVarEqOn_chordGen`: #1602's `chord_varEq_conformalGen` in #1608's form, with the conformal
  coefficient `chordGen` (`conformalGen_eq`: #1602's copy of the generator is #1608's, by `rfl`).
* `chordGen_sub_flatGen_le`: `K = 3 C₂ V² + 6 C₁ V` from bounds `‖∇f‖ ≤ C₁`, `‖∇²f‖ ≤ C₂` on the
  shell (`exists_gradient_bounds` gives such bounds on any ball), `V = chordV c₀ c₀'`.
* `chordGen_eq_flatGen`: the coefficient is the flat generator where `f` vanishes nearby (for
  launches on `g₂`-chords only; see below for J1′).
* `weight_sub_flat_le_chord` (headline): #1608's bound along `g₂`-chords with that constant.

For the window of J1′ (#1612), whose launches `(z + tω, ω)` are `g₁`-chords, use route (b)'s
coefficient with:
* `cutSpray_fderiv_eq_flatGen`: for `g₁ = euclid3D`, the cut-off spray's derivative at `(x, v)` is
  the flat generator for EVERY speed `v` once `∇f x = 0` and `∇²f x = 0`;
* `gradient_eq_zero_of_mem_closure`: both hold on the closure of an open set where `f = 0`, which
  covers a window's exit endpoint on `S_r`.

#1602 asks for the flow derivative only at positive times. `DPhi_zero` (`DΦ₂ p 0 = id`) is now
#1602's field `D_zero`; #1608's file also proves it from the other fields
(`DPhi_zero_of_continuity`), so the field is redundant.

## Not proved here

* The constant of route (b) is not explicit: it bounds the derivative of the cut-off acceleration,
  bump included. Route (a)'s constant is explicit but only for launches on `g₂`-chords.
* The windowed bound J1′ itself lives in #1612; only its `hout` input is supplied here.

## References

Standard ODE theory (variational equation); see P. Hartman, *Ordinary Differential Equations*,
Ch. V. No novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
  (ConformalC2Extension conformalChordFlowOfMetric cutAccel chordV PointwiseCoercive
    contDiff_cutAccel hasCompactSupport_cutAccel varEq_DΦ₂ chord_varEq_conformalGen
    chord_flow_mem_and_speed_le conformalGen_eq_flat_of_eventuallyEq_zero confAccel cutBump
    hasFDerivAt_geoField_confAccel gamma_conformal_euclid conformalGen_zero)
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D

noncomputable section

set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Route (b): every launch point, every time -/

/-- The derivative of a spray `(x, v) ↦ (v, a x v)` differs from the flat generator by the
derivative of the acceleration alone. -/
theorem fderiv_geoField_sub_flatGen {a : E3 → E3 → E3}
    (ha : Differentiable ℝ fun q : E6 => a q.1 q.2) (q : E6) :
    fderiv ℝ (geoField a) q - flatGen =
      (0 : E6 →L[ℝ] E3).prod (fderiv ℝ (fun q : E6 => a q.1 q.2) q) := by
  have h : HasFDerivAt (geoField a)
      ((ContinuousLinearMap.snd ℝ E3 E3).prod (fderiv ℝ (fun q : E6 => a q.1 q.2) q)) q :=
    (hasFDerivAt_snd).prodMk (ha q).hasFDerivAt
  rw [h.fderiv]
  refine ContinuousLinearMap.ext fun u => ?_
  simp [flatGen_apply]

/-- **The cut-off spray is uniformly close to the flat generator.** Its acceleration is `C¹` with
compact support, so its derivative is bounded on all of phase space. -/
theorem exists_fderiv_cutSpray_sub_flatGen_le {g : Form3D} (hg : ContDiff ℝ 2 g)
    (hco : PointwiseCoercive g) (R V : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ q : E6, ‖fderiv ℝ (geoField (cutAccel R V g)) q - flatGen‖ ≤ K := by
  have h1 := contDiff_cutAccel (R := R) (V := V) hg hco
  have hs := (hasCompactSupport_cutAccel R V g).fderiv (𝕜 := ℝ)
  obtain ⟨K, hK⟩ := (h1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support hs
  refine ⟨max K 0, le_max_right _ _, fun q => ?_⟩
  rw [fderiv_geoField_sub_flatGen (h1.differentiable one_ne_zero) q]
  refine (ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun u => ?_)
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def, zero_apply, norm_zero]
  refine max_le (by positivity) (((fderiv ℝ _ q).le_opNorm u).trans ?_)
  exact mul_le_mul_of_nonneg_right ((hK q).trans (le_max_left _ _)) (norm_nonneg _)

variable {f : E3 → ℝ} {g₁ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {r₀ R c₀ C M c₀' C' M' : ℝ}

/-- The flow derivative of #1602's package solves #1608's variational equation, for every launch
point and every time, with the derivative of the cut-off spray as coefficient. -/
theorem isVarEqOn_DΦ₂ (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (p : E6) {T : ℝ} (hT : 0 ≤ T) :
    IsVarEqOn ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p)
      (fun τ => fderiv ℝ (geoField (cutAccel R (chordV c₀ c₀') (conformalChange f g₁)))
        ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ p τ)) T :=
  ⟨(varEq_DΦ₂ hR hc₀ hc₀' hg₁ hg₂ hE p hT).1, (varEq_DΦ₂ hR hc₀ hc₀' hg₁ hg₂ hE p hT).2⟩

/-- **#1608's hypothesis `hD`, discharged.** For every `C²` extension there is one constant `K`
such that, for every launch point and every time `T ≥ 0`, the flow derivative solves the
variational equation on `[0, T]` with a coefficient within `K` of the flat generator. -/
theorem exists_varEq_near_flat (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) :
    ∃ K, 0 ≤ K ∧ ∀ (p : E6) (T : ℝ), 0 ≤ T → ∃ G : ℝ → E6 →L[ℝ] E6,
      IsVarEqOn ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p) G T ∧
        ∀ τ ∈ Ico 0 T, ‖G τ - flatGen‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_fderiv_cutSpray_sub_flatGen_le hE.contDiff₂
    (hE.coercive₂ hc₀) R (chordV c₀ c₀')
  exact ⟨K, hK0, fun p T hT => ⟨_, isVarEqOn_DΦ₂ hR hc₀ hc₀' hg₁ hg₂ hE p hT, fun τ _ => hK _⟩⟩

/-- **#1608's weight bound for every `C²` extension** (headline). There is one constant `K` such
that for every launch point `p`, and every half-time `T` with `T² ≤ 2 r η`, `η ≤ η₀`, the weight
of #1602's package is within `weightConst K r η₀ · √η` of the flat weight on `[0, 2T]`. -/
theorem weight_sub_flat_le_of_extension (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) :
    ∃ K, 0 ≤ K ∧ ∀ (p : E6) (r η η₀ T : ℝ), 0 ≤ r → η ≤ η₀ → 0 ≤ T → T ^ 2 ≤ 2 * r * η →
      ∀ τ ∈ Icc 0 (2 * T), ‖(conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p τ -
        flatD τ‖ ≤ weightConst K r η₀ * √η := by
  obtain ⟨K, hK0, hK⟩ := exists_varEq_near_flat hR hc₀ hc₀' hg₁ hg₂ hE
  refine ⟨K, hK0, fun p r η η₀ T hr hη₀ hT hTη => ?_⟩
  obtain ⟨G, hG, hGK⟩ := hK p (2 * T) (by linarith)
  exact weight_sub_flat_le _ p hr hη₀ hK0 hT hTη hG hGK

/-- **#1608's chord-transform bound for every `C²` extension.** The hypothesis `hD` of
`chordTransform_sub_flat_le` is gone; the constant `K` is one for all chords. -/
theorem chordTransform_sub_flat_le_of_extension (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) :
    ∃ K, 0 ≤ K ∧ ∀ (w : E3 → E3) (γ γ' : ℝ → E3) (r η η₀ T P : ℝ), 0 ≤ r → η ≤ η₀ → 0 ≤ T →
      T ^ 2 ≤ 2 * r * η →
      (∀ s ∈ Icc 0 (2 * T), ‖projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T)))‖ ≤ P) →
      IntervalIntegrable (fun s => (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂
        (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T))))) MeasureTheory.volume 0 (2 * T) →
      IntervalIntegrable (fun s => flatWeight (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T))))) MeasureTheory.volume 0 (2 * T) →
      ‖chordTransform g₁ (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ w γ γ' T -
        chordTransform g₁ flatWeight w γ γ' T‖ ≤ weightConst K r η₀ * √η * P * (2 * T) := by
  obtain ⟨K, hK0, hK⟩ := exists_varEq_near_flat hR hc₀ hc₀' hg₁ hg₂ hE
  refine ⟨K, hK0, fun w γ γ' r η η₀ T P hr hη₀ hT hTη hP hi₂ hi₁ => ?_⟩
  exact chordTransform_sub_flat_le _ w γ γ' hr hη₀ hK0 hT hTη
    (fun s _ => hK _ (2 * T) (by linarith)) hP hi₂ hi₁

/-! ## Route (a): chords of the unknown metric, conformally flat, explicit constant -/

section ConformalFlat

/-- #1602's copy of the generator is #1608's. -/
theorem conformalGen_eq (G : E3) (H : E3 →L[ℝ] E3) (v : E3) :
    ConformalChordFlowOfMetric3D.conformalGen G H v = conformalGen G H v := rfl

/-- The coefficient of the variational equation at time `τ` from the launch `p`, conformally flat
case: `conformalGen (∇f xτ) (∇²f xτ) vτ` with `(xτ, vτ) = Φ₂ p τ`. -/
def chordGen (Φ₂ : E6 → ℝ → E6) (f : E3 → ℝ) (p : E6) (τ : ℝ) : E6 →L[ℝ] E6 :=
  conformalGen (gradient f (Φ₂ p τ).1) (fderiv ℝ (gradient f) (Φ₂ p τ).1) (Φ₂ p τ).2

variable (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
  (hg₁ : CollarMetricBounds euclid3D Dg₁ r₀ R c₀ C M)
  (hg₂ : CollarMetricBounds (conformalChange f euclid3D) Dg₂ r₀ R c₀' C' M')
  (hE : ConformalC2Extension f euclid3D c₀)

include hR hc₀ hc₀' hg₁ hg₂ hE in
/-- Along a `g₂`-unit shell chord, `DΦ₂` solves #1608's variational equation on `[0, 2T]` with the
conformal coefficient `chordGen`. -/
theorem isVarEqOn_chordGen {η η' η'' : ℝ → E3} {T : ℝ}
    (hη : IsUnitShellGeodesic3D (conformalChange f euclid3D) Dg₂ η η' η'' r₀ R T) :
    IsVarEqOn ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ (η (-T), η' (-T)))
      (chordGen (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ f (η (-T), η' (-T)))
      (2 * T) :=
  ⟨(chord_varEq_conformalGen hR hc₀ hc₀' hg₁ hg₂ hE hη).1,
    (chord_varEq_conformalGen hR hc₀ hc₀' hg₁ hg₂ hE hη).2⟩

include hR hc₀ hc₀' hg₁ hg₂ hE in
/-- **Explicit constant.** If `‖∇f‖ ≤ C₁` and `‖∇²f‖ ≤ C₂` on the shell, then along a `g₂`-unit
shell chord the coefficient is within `3 C₂ V² + 6 C₁ V` of the flat generator, `V = chordV`. -/
theorem chordGen_sub_flatGen_le {η η' η'' : ℝ → E3} {T C₁ C₂ : ℝ}
    (hη : IsUnitShellGeodesic3D (conformalChange f euclid3D) Dg₂ η η' η'' r₀ R T)
    (hC₁ : ∀ x ∈ outerShell3D r₀ R, ‖gradient f x‖ ≤ C₁)
    (hC₂ : ∀ x ∈ outerShell3D r₀ R, ‖fderiv ℝ (gradient f) x‖ ≤ C₂) :
    ∀ τ ∈ Icc 0 (2 * T),
      ‖chordGen (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ f (η (-T), η' (-T)) τ -
        flatGen‖ ≤ 3 * C₂ * chordV c₀ c₀' ^ 2 + 6 * C₁ * chordV c₀ c₀' := by
  intro τ hτ
  obtain ⟨hx, hv⟩ := chord_flow_mem_and_speed_le hR hc₀ hc₀' hg₁ hg₂ hE hη τ hτ
  exact conformalGen_sub_le (hC₁ _ hx) (hC₂ _ hx) hv

include hR hc₀ hc₀' hg₁ hg₂ hE in
/-- **Flat where `f` vanishes** (the hypothesis `hout` of the windowed bound J1′): at a time
whose position has `f = 0` nearby, the coefficient is the flat generator. -/
theorem chordGen_eq_flatGen {p : E6} {τ : ℝ}
    (h : f =ᶠ[𝓝 ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ p τ).1] 0) :
    chordGen (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ f p τ = flatGen :=
  conformalGen_eq_flat_of_eventuallyEq_zero h _

include hR hc₀ hc₀' hg₁ hg₂ hE in
/-- **Weight bound along chords of the unknown metric, explicit constant** (headline of route
(a)). For a `g₂`-unit shell chord of half-time `T` with `T² ≤ 2 r η`, `η ≤ η₀`, and bounds
`‖∇f‖ ≤ C₁`, `‖∇²f‖ ≤ C₂` on the shell, the weight at its launch is within
`weightConst (3 C₂ V² + 6 C₁ V) r η₀ · √η` of the flat one on `[0, 2T]`. -/
theorem weight_sub_flat_le_chord {η η' η'' : ℝ → E3} {T C₁ C₂ r ρ ρ₀ : ℝ}
    (hη : IsUnitShellGeodesic3D (conformalChange f euclid3D) Dg₂ η η' η'' r₀ R T)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ x ∈ outerShell3D r₀ R, ‖gradient f x‖ ≤ C₁)
    (hC₂ : ∀ x ∈ outerShell3D r₀ R, ‖fderiv ℝ (gradient f) x‖ ≤ C₂)
    (hr : 0 ≤ r) (hρ₀ : ρ ≤ ρ₀) (hTρ : T ^ 2 ≤ 2 * r * ρ) :
    ∀ τ ∈ Icc 0 (2 * T),
      ‖(conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ (η (-T), η' (-T)) τ - flatD τ‖ ≤
        weightConst (3 * C₂ * chordV c₀ c₀' ^ 2 + 6 * C₁ * chordV c₀ c₀') r ρ₀ * √ρ := by
  have hV : 0 ≤ chordV c₀ c₀' := by unfold chordV; positivity
  exact weight_sub_flat_le _ _ hr hρ₀ (by positivity) hη.hτ.le hTρ
    (isVarEqOn_chordGen hR hc₀ hc₀' hg₁ hg₂ hE hη)
    fun τ hτ => chordGen_sub_flatGen_le hR hc₀ hc₀' hg₁ hg₂ hE hη hC₁ hC₂ τ ⟨hτ.1, hτ.2.le⟩

end ConformalFlat

/-! ## Flat coefficient where `f` is flat to second order (for the window of J1′) -/

/-- **The cut-off spray is flat where `∇f` and `∇²f` vanish**, for `g₁ = euclid3D`, at every
speed `v`: the acceleration and its derivative both vanish there, bump included. -/
theorem cutSpray_fderiv_eq_flatGen {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hco : PointwiseCoercive (conformalChange f euclid3D)) (R V : ℝ) {x : E3}
    (h1 : gradient f x = 0) (h2 : fderiv ℝ (gradient f) x = 0) (v : E3) :
    fderiv ℝ (geoField (cutAccel R V (conformalChange f euclid3D))) (x, v) = flatGen := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hc : HasFDerivAt (fun q : E6 => confAccel f q.1 q.2)
      ((ContinuousLinearMap.snd ℝ E3 E3).comp
        (ConformalChordFlowOfMetric3D.conformalGen (gradient f x) (fderiv ℝ (gradient f) x) v))
      (x, v) :=
    (hasFDerivAt_geoField_confAccel hf x v).snd
  rw [h1, h2, conformalGen_zero] at hc
  have hc0 : (ContinuousLinearMap.snd ℝ E3 E3).comp
      ((ContinuousLinearMap.snd ℝ E3 E3).prod (0 : E6 →L[ℝ] E3)) = 0 := by
    refine ContinuousLinearMap.ext fun q => ?_; simp
  rw [hc0] at hc
  have hb : HasFDerivAt (fun q : E6 => cutBump R V q) (fderiv ℝ (cutBump R V) (x, v)) (x, v) :=
    ((cutBump R V).contDiff (n := 1)).differentiable one_ne_zero _ |>.hasFDerivAt
  have hA : HasFDerivAt (fun q : E6 => cutAccel R V (conformalChange f euclid3D) q.1 q.2)
      (0 : E6 →L[ℝ] E3)
      (x, v) := by
    have hfun : (fun q : E6 => cutAccel R V (conformalChange f euclid3D) q.1 q.2) =
        fun q : E6 => cutBump R V q • confAccel f q.1 q.2 := by
      funext q; simp only [cutAccel, gamma_conformal_euclid hfd hco]
    rw [hfun]
    have hz : confAccel f x v = 0 := by simp [confAccel, h1]
    refine (hb.smul hc).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    simp [hz]
  have hgeo : HasFDerivAt (geoField (cutAccel R V (conformalChange f euclid3D)))
      ((ContinuousLinearMap.snd ℝ E3 E3).prod 0) (x, v) :=
    hasFDerivAt_snd.prodMk hA
  rw [hgeo.fderiv]; rfl

/-- Where `f` vanishes on an open set, `∇f` and `∇²f` vanish on its closure (`f ∈ C²`); this
covers the exit endpoint of a window on the sphere `S_r`. -/
theorem gradient_eq_zero_of_mem_closure {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) {U : Set E3}
    (hU : IsOpen U) (h0 : ∀ y ∈ U, f y = 0) {x : E3} (hx : x ∈ closure U) :
    gradient f x = 0 ∧ fderiv ℝ (gradient f) x = 0 := by
  have hg : ContDiff ℝ 1 (gradient f) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    exact (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp h1
  have hU1 : ∀ y ∈ U, gradient f =ᶠ[𝓝 y] 0 := fun y hy => by
    filter_upwards [hU.mem_nhds hy] with z hz
    have hz' : f =ᶠ[𝓝 z] 0 := by
      filter_upwards [hU.mem_nhds hz] with w hw using h0 w hw
    rw [gradient, hz'.fderiv_eq]; simp
  refine ⟨?_, ?_⟩
  · exact (closure_minimal (fun y hy => (hU1 y hy).eq_of_nhds)
      (isClosed_eq hg.continuous continuous_const)) hx
  · exact (closure_minimal (fun y hy => by simpa using (hU1 y hy).fderiv_eq)
      (isClosed_eq (hg.continuous_fderiv one_ne_zero) continuous_const)) hx

/-- A `C²` function has bounded gradient and Hessian on every closed ball. -/
theorem exists_gradient_bounds {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ C₁ C₂, ∀ x ∈ Metric.closedBall (0 : E3) R,
      ‖gradient f x‖ ≤ C₁ ∧ ‖fderiv ℝ (gradient f) x‖ ≤ C₂ := by
  have hg : ContDiff ℝ 1 (gradient f) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    exact (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp h1
  have hk := isCompact_closedBall (0 : E3) R
  obtain ⟨C₁, h1⟩ := hk.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨C₂, h2⟩ := hk.exists_bound_of_continuousOn (hg.continuous_fderiv one_ne_zero).continuousOn
  exact ⟨C₁, C₂, fun x hx => ⟨h1 x hx, h2 x hx⟩⟩

end MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D
