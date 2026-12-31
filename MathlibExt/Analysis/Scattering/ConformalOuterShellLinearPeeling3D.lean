/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

/-!
# Conformal outer-shell rigidity from a linear weighted ray transform (BR-12c-2)

For a conformal pair `g₂ = e^{2f} g₁` the Stefanov–Uhlmann pseudolinearization identity is
**exactly linear** in `∇f`: there is no remainder to absorb. Comparing the two geodesic flows
along a `g₁`-chord `γ` from `S_R` to `S_R` with the same lens data gives

`0 = ∫₀^{2T} DΦ₂(γ(s), γ'(s); 2T - s) (0, P_{γ'(s)} ∇f(γ(s))) ds`,

with `P_v u = |v|² u - 2 ⟨u, v⟩ v` (all in `g₁`). Injectivity of this weighted transform on gradient
fields in a collar of positive depth below each level then peels `f` off layer by layer. No
stability estimate, weighted norm or depth-uniform constant is needed, so the
`exp(-p log²)` obstruction met by the nonlinear route (BR-12c, #1557) does not arise.

## Main results

* `su_identity`: the identity `Φ₁(z,t) - Φ₂(z,t) = ∫₀ᵗ DΦ₂(Φ₁(z,s), t-s)(V₁ - V₂)(Φ₁(z,s)) ds`
  for two flows on a normed space, from the generator transport `DΦ₂(w,τ) V₂(w) = V₂(Φ₂(w,τ))`.
* `conformal_accel_eq_projP`: the accelerations of the implicit geodesic equations of `g₁` and
  `e^{2f} g₁` differ by exactly `P_v ∇f`.
* `chordTransform_grad_eq_zero`: lens data make the weighted transform of `P_v ∇f` vanish on
  every chord.
* `conditional_conformal_outer_shell_rigidity_linear_3D`: `f = 0` on the shell.
* `euclidChordFlow`: the flow package holds for the Euclidean metric.

## What is assumed

The result is **conditional** on two named inputs.

* `ConformalChordFlow`: the phase-space flow of `g₂`, its derivative `DΦ₂` and the acceleration
  fields of both metrics, with the generator transport, joint differentiability and continuity, and
  the fact that `g₂`-geodesics are flow lines. Derivatives and transport are asked only at
  positive times, with the flow and its derivative continuous on `[0, ∞)`. These are standard ODE
  facts for `C²` metrics; `ConformalChordFlowOfMetric3D` derives them from a global `C²`
  extension of `g₁` and `f` (they do not follow from `CollarMetricBounds` alone).
* `CollarGradInjectivity`: injectivity of the linear transform `chordTransform` (weight `DΦ₂`) on
  gradient fields in a collar of some positive depth below every level. This is the
  Uhlmann–Vasy-type step; it is not proved here for any metric. Strict `g₁`-convexity of the levels
  and the smoothness of the weight `DΦ₂` enter only through it. For `g₁ = g₂ = euclid3D` it holds on
  paper: on `S_R` chords the velocity block of the weight gives `∇_⊥ I h`, so the line integrals of
  `h` vanish on lines missing the ball of radius `r_c - δ`, and Helgason's support theorem gives
  `h = 0` outside it. That needs a support theorem, which is not formalized here; the flat model of
  the weighted estimate on straight lines does not discharge this hypothesis.

The Euclidean twin in the test file has `f = 0`, so it witnesses only the flow package, not
`CollarGradInjectivity`.

## References

No mathematical novelty is claimed; this is the route of Stefanov–Uhlmann–Vasy for conformal
factors. The global conformal rigidity results below are the nearest incumbents.

* R. G. Mukhometov, *The reconstruction problem of a two-dimensional Riemannian metric, and
  integral geometry*, Soviet Math. Dokl. 18 (1977); and *On a problem of reconstructing Riemannian
  metrics*, Siberian Math. J. 22 (1981).
* R. G. Mukhometov, V. G. Romanov, *On the problem of finding an isotropic Riemannian metric in an
  n-dimensional space*, Soviet Math. Dokl. 19 (1978).
* G. Beylkin, *Stability and uniqueness of the solution of the inverse kinematic problem in the
  multidimensional case*, J. Soviet Math. 21 (1983) (Russian original 1979).
* C. B. Croke, *Rigidity and the distance between boundary points*, J. Differential Geom. 33
  (1991), 445–464.

* P. Stefanov, G. Uhlmann, *Rigidity for metrics with the same lengths of geodesics*,
  Math. Res. Lett. 5 (1998), 83–96.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*,
  J. Amer. Math. Soc. 29 (2016), 299–332.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D shell_subset_ball uniqueDiff_ball)
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

/-! ## Metric algebra -/

/-- A vector whose pairing with everything vanishes is zero. -/
lemma metric_eq_zero_of_forall {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hc₀ : 0 < c₀) {x : E3}
    (hx : x ∈ outerShell3D r₀ R) {v : E3} (hv : ∀ w, g x v w = 0) : v = 0 := by
  have h := hg.lower x hx v
  rw [hv v] at h
  have : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

/-- Riesz representation of a covector by a positive form on the shell. -/
lemma exists_metric_rep {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hc₀ : 0 < c₀) {x : E3}
    (hx : x ∈ outerShell3D r₀ R) (φ : E3 →L[ℝ] ℝ) : ∃ w, ∀ u, g x w u = φ u := by
  let L : E3 →ₗ[ℝ] Module.Dual ℝ E3 :=
    (ContinuousLinearMap.coeLM ℝ) ∘ₗ (g x : E3 →ₗ[ℝ] E3 →L[ℝ] ℝ)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact metric_eq_zero_of_forall hg hc₀ hx fun w => by
      simpa [L] using LinearMap.congr_fun hv w
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := E3)).symm).mp hinj
  obtain ⟨w, hw⟩ := hsurj (φ : E3 →ₗ[ℝ] ℝ)
  exact ⟨w, fun u => by simpa [L] using LinearMap.congr_fun hw u⟩

/-- `P_v u = g(v,v) u - 2 g(u,v) v`. -/
def projP (g : Form3D) (x v u : E3) : E3 := g x v v • u - (2 * g x u v) • v

/-- The derivative of `e^{2f} g₁`. -/
lemma conformal_deriv_eq {f : E3 → ℝ} {g₁ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M c₀' C' M' : ℝ} (hR : 0 < R) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hf : Differentiable ℝ f) {x : E3} (hx : x ∈ Metric.closedBall (0 : E3) R) (a b u : E3) :
    Dg₂ x a b u = Real.exp (2 * f x) * (2 * fderiv ℝ f x u * g₁ x a b + Dg₁ x a b u) := by
  have h1 : HasFDerivWithinAt (fun y => Real.exp (2 * f y) * g₁ y a b)
      (Real.exp (2 * f x) • Dg₁ x a b + g₁ x a b • (Real.exp (2 * f x) • (2 • fderiv ℝ f x)))
      (Metric.closedBall 0 R) x := by
    have he' : HasFDerivAt (fun y => Real.exp (2 * f y))
        (Real.exp (2 * f x) • (2 • fderiv ℝ f x)) x := by
      convert ((hf x).hasFDerivAt.const_mul (2 : ℝ)).exp using 1
      ext; simp [two_smul, two_mul]
    exact he'.hasFDerivWithinAt.mul (hg₁.deriv x hx a b)
  have h2 := hg₂.deriv x hx a b
  have h := (uniqueDiff_ball hR hx).eq h2 (h1.congr (fun y _ => rfl) rfl)
  rw [h]; simp; ring

/-- The accelerations of `g₁` and `e^{2f} g₁` along the same velocity, paired with `w`. -/
theorem conformal_accel_diff {f : E3 → ℝ} {g₁ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M c₀' C' M' : ℝ} (hR : 0 < R) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hf : Differentiable ℝ f) {x : E3} (hx : x ∈ Metric.closedBall (0 : E3) R) {v a₁ a₂ : E3}
    (h₁ : ∀ w, g₁ x a₁ w + koszulForm Dg₁ x v w = 0)
    (h₂ : ∀ w, conformalChange f g₁ x a₂ w + koszulForm Dg₂ x v w = 0) (w : E3) :
    g₁ x (a₂ - a₁) w = fderiv ℝ f x w * g₁ x v v - 2 * fderiv ℝ f x v * g₁ x v w := by
  have e1 := h₁ w
  have e2 := h₂ w
  simp only [koszulForm, conformalChange_apply, conformal_deriv_eq hR hg₁ hg₂ hf hx] at e1 e2
  have hpos := Real.exp_pos (2 * f x)
  rw [map_sub, sub_apply]
  have : Real.exp (2 * f x) * (g₁ x a₂ w + Dg₁ x v w v - 1 / 2 * Dg₁ x v v w +
      2 * fderiv ℝ f x v * g₁ x v w - fderiv ℝ f x w * g₁ x v v) = 0 := by linear_combination e2
  have h3 := (mul_eq_zero.mp this).resolve_left hpos.ne'
  linear_combination h3 - e1

/-- The acceleration difference is exactly `P_v ∇f`, with no remainder. -/
theorem conformal_accel_eq_projP {f : E3 → ℝ} {g₁ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' : ℝ} (hR : 0 < R)
    (hc₀ : 0 < c₀) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hf : Differentiable ℝ f) {x : E3} (hx : x ∈ outerShell3D r₀ R) {v a₁ a₂ gf : E3}
    (hgrad : ∀ u, g₁ x gf u = fderiv ℝ f x u)
    (h₁ : ∀ w, g₁ x a₁ w + koszulForm Dg₁ x v w = 0)
    (h₂ : ∀ w, conformalChange f g₁ x a₂ w + koszulForm Dg₂ x v w = 0) :
    a₂ - a₁ = projP g₁ x v gf := by
  rw [← sub_eq_zero]
  refine metric_eq_zero_of_forall hg₁ hc₀ hx fun w => ?_
  have hb := shell_subset_ball hx
  rw [map_sub, sub_apply,
    conformal_accel_diff hR hg₁ hg₂ hf hb h₁ h₂ w]
  simp only [projP, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hgrad]
  ring
/-! ## The Stefanov–Uhlmann identity -/

/-- The Stefanov–Uhlmann identity for two flows, in velocity form. -/
theorem su_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V₁ V₂ : E → E} {Φ₁ Φ₂ : E → ℝ → E} {DΦ₂ : E → ℝ → E →L[ℝ] E} {z : E} {t : ℝ}
    (ht : 0 ≤ t) (hΦ₁0 : Φ₁ z 0 = z)
    (hΦ₁ : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt (Φ₁ z) (V₁ (Φ₁ z s)) (Icc 0 t) s)
    (hΦ₂ : ∀ s ∈ Ico (0 : ℝ) t,
      HasFDerivAt (fun p : E × ℝ => Φ₂ p.1 p.2)
        ((DΦ₂ (Φ₁ z s) (t - s)).comp (ContinuousLinearMap.fst ℝ E ℝ) +
          (ContinuousLinearMap.snd ℝ E ℝ).smulRight (V₂ (Φ₂ (Φ₁ z s) (t - s))))
        (Φ₁ z s, t - s))
    (htrans : ∀ s ∈ Ico (0 : ℝ) t,
      DΦ₂ (Φ₁ z s) (t - s) (V₂ (Φ₁ z s)) = V₂ (Φ₂ (Φ₁ z s) (t - s)))
    (hΦ₂0 : Φ₂ (Φ₁ z t) 0 = Φ₁ z t)
    (hFc : ContinuousOn (fun s => Φ₂ (Φ₁ z s) (t - s)) (Icc 0 t))
    (hcont : ContinuousOn (fun s => DΦ₂ (Φ₁ z s) (t - s) (V₁ (Φ₁ z s) - V₂ (Φ₁ z s)))
      (Icc 0 t)) :
    Φ₁ z t - Φ₂ z t =
      ∫ s in (0 : ℝ)..t, DΦ₂ (Φ₁ z s) (t - s) (V₁ (Φ₁ z s) - V₂ (Φ₁ z s)) := by
  set F : ℝ → E := fun s => Φ₂ (Φ₁ z s) (t - s) with hF
  have hderiv : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt F
      (DΦ₂ (Φ₁ z s) (t - s) (V₁ (Φ₁ z s) - V₂ (Φ₁ z s))) (Icc 0 t) s := by
    intro s hs
    have hin : HasDerivWithinAt (fun s => (Φ₁ z s, t - s)) (V₁ (Φ₁ z s), (-1 : ℝ)) (Icc 0 t) s :=
      (hΦ₁ s (Ico_subset_Icc_self hs)).prodMk
        ((hasDerivWithinAt_id s _).const_sub t |>.congr_deriv (by simp))
    have := (hΦ₂ s hs).comp_hasDerivWithinAt s hin
    refine this.congr_deriv ?_
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', neg_one_smul, map_sub, htrans s hs]
    abel
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hFc
    (fun s hs => ((hderiv s (Ioo_subset_Ico_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
    (hcont.intervalIntegrable_of_Icc ht)
  rw [h]; simp [hF, hΦ₁0, hΦ₂0]

/-! ## The flow package and the named hypothesis -/

/-- The geodesic spray `(x, v) ↦ (v, a(x, v))` on phase space. -/
def geoField (a : E3 → E3 → E3) (p : E3 × E3) : E3 × E3 := (p.2, a p.1 p.2)

/-- Flow facts for a conformal pair, taken as a named input. The acceleration fields need to match
the Christoffel symbols only for speeds `‖v‖ ≤ V`, a bound that covers every `g₁`-unit vector on
the shell, so a discharge may cut the fields off at large speed and get a global flow. Only forward
times are used: the flow and `DΦ₂` are continuous on `[0, ∞)`, and the joint derivative and the
generator transport are asked at positive times. The flow satisfies the forward semigroup law
`Φ₂ (Φ₂ p s) τ = Φ₂ p (s + τ)` for `s, τ ≥ 0`. -/
structure ConformalChordFlow (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) where
  a₁ : E3 → E3 → E3
  a₂ : E3 → E3 → E3
  Φ₂ : E3 × E3 → ℝ → E3 × E3
  DΦ₂ : E3 × E3 → ℝ → (E3 × E3) →L[ℝ] (E3 × E3)
  V : ℝ
  speed : ∀ x ∈ outerShell3D r₀ R, ∀ v, g₁ x v v = 1 → ‖v‖ ≤ V
  accel₁ : ∀ x ∈ outerShell3D r₀ R, ∀ v, ‖v‖ ≤ V → ∀ w,
    g₁ x (a₁ x v) w + koszulForm Dg₁ x v w = 0
  accel₂ : ∀ x ∈ outerShell3D r₀ R, ∀ v, ‖v‖ ≤ V → ∀ w,
    g₂ x (a₂ x v) w + koszulForm Dg₂ x v w = 0
  cont_a₁ : Continuous fun p : E3 × E3 => a₁ p.1 p.2
  cont_a₂ : Continuous fun p : E3 × E3 => a₂ p.1 p.2
  cont_Φ : ContinuousOn (fun q : (E3 × E3) × ℝ => Φ₂ q.1 q.2) (univ ×ˢ Ici 0)
  cont_D : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0)
  hasFDeriv : ∀ p, ∀ τ > 0, HasFDerivAt (fun q : (E3 × E3) × ℝ => Φ₂ q.1 q.2)
    ((DΦ₂ p τ).comp (ContinuousLinearMap.fst ℝ (E3 × E3) ℝ) +
      (ContinuousLinearMap.snd ℝ (E3 × E3) ℝ).smulRight (geoField a₂ (Φ₂ p τ))) (p, τ)
  transport : ∀ p, ∀ τ > 0, DΦ₂ p τ (geoField a₂ p) = geoField a₂ (Φ₂ p τ)
  init : ∀ p, Φ₂ p 0 = p
  /-- The flow derivative is the identity at time `0`. -/
  D_zero : ∀ p, DΦ₂ p 0 = ContinuousLinearMap.id ℝ (E3 × E3)
  /-- Forward semigroup (flow) property. -/
  semigroup : ∀ p, ∀ s ≥ 0, ∀ τ ≥ 0, Φ₂ (Φ₂ p s) τ = Φ₂ p (s + τ)
  traj : ∀ (η η' η'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' r₀ R T →
    ∀ s ∈ Icc (0 : ℝ) (2 * T), Φ₂ (η (-T), η' (-T)) s = (η (s - T), η' (s - T))

/-- The weighted ray transform of `P_v w` along a chord, with the flow-derivative weight. -/
def chordTransform (g₁ : Form3D) (DΦ₂ : E3 × E3 → ℝ → (E3 × E3) →L[ℝ] (E3 × E3))
    (w : E3 → E3) (γ γ' : ℝ → E3) (T : ℝ) : E3 × E3 :=
  ∫ s in (0 : ℝ)..2 * T, DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
    (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T))))

/-- **Named hypothesis.** Injectivity of the linear weighted transform on gradient fields in a
collar of positive depth below every level, for the weight `DΦ₂` of this very pair (the local
statement of Stefanov–Uhlmann–Vasy: some `δ > 0`, no constant). The data are taken on chords
staying above depth `δ`, and the conclusion may hold on a thinner collar of depth `δ' ≤ δ`.
Strict `g₁`-convexity of the levels and the smoothness of the weight enter only here. Not proved
for any metric in this file. -/
def CollarGradInjectivity (g₁ : Form3D) (Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (DΦ₂ : E3 × E3 → ℝ → (E3 × E3) →L[ℝ] (E3 × E3)) (r₀ R : ℝ) : Prop :=
  ∀ r_c ∈ Ioc r₀ R, ∃ δ > 0, ∃ δ' ∈ Ioc 0 δ, ∀ (h : E3 → ℝ) (w : E3 → E3),
    ContDiff ℝ 1 h →
    (∀ z, r_c ≤ ‖z‖ → h z = 0) →
    (∀ x ∈ outerShell3D r₀ R, ∀ u, g₁ x (w x) u = fderiv ℝ h x u) →
    (∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
      ‖γ (-T)‖ = R → ‖γ T‖ = R → (∀ t ∈ Icc (-T) T, r_c - δ ≤ ‖γ t‖) →
      chordTransform g₁ DΦ₂ w γ γ' T = 0) →
    ∀ x ∈ outerShell3D r₀ R, r_c - δ' ≤ ‖x‖ → ‖x‖ ≤ r_c → w x = 0

/-- `s ↦ s - T` maps `[0, 2T]` onto `[-T, T]`. -/
lemma shift_mapsTo {T : ℝ} : MapsTo (fun s : ℝ => s - T) (Icc 0 (2 * T)) (Icc (-T) T) :=
  fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- A curve on `[-T, T]` reparametrized on `[0, 2T]`. -/
lemma hasDerivWithinAt_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ γ' : ℝ → F} {T : ℝ} (h : ∀ t ∈ Icc (-T) T, HasDerivWithinAt γ (γ' t) (Icc (-T) T) t) :
    ∀ s ∈ Icc (0 : ℝ) (2 * T),
      HasDerivWithinAt (fun s => γ (s - T)) (γ' (s - T)) (Icc 0 (2 * T)) s := by
  intro s hs
  have hh : HasDerivWithinAt (fun s : ℝ => s - T) (1 : ℝ) (Icc (0 : ℝ) (2 * T)) s :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_id' s).sub_const T)
  have := (h (s - T) (shift_mapsTo hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hh shift_mapsTo
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at this
  exact this

/-! ## The layer step -/

/-- Along a lens-data chord the weighted transform of `P_v ∇f` vanishes, exactly. -/
theorem chordTransform_grad_eq_zero {f : E3 → ℝ} {g₁ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' : ℝ} (hR : 0 < R)
    (hc₀ : 0 < c₀) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hf : Differentiable ℝ f) (F : ConformalChordFlow g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R)
    (hlens : SameShellLensData g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R) {w : E3 → E3}
    (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, g₁ x (w x) u = fderiv ℝ f x u)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (h1 : ‖γ (-T)‖ = R) (h2 : ‖γ T‖ = R) : chordTransform g₁ F.DΦ₂ w γ γ' T = 0 := by
  have hT := hγ.hτ
  let Φ₁ : E3 × E3 → ℝ → E3 × E3 := fun _ s => (γ (s - T), γ' (s - T))
  let z : E3 × E3 := (γ (-T), γ' (-T))
  have hacc : ∀ t ∈ Icc (-T) T, γ'' t = F.a₁ (γ t) (γ' t) := fun t ht => by
    rw [← sub_eq_zero]
    refine metric_eq_zero_of_forall hg₁ hc₀ (hγ.in_shell t ht) fun u => ?_
    rw [map_sub, sub_apply, ← sub_eq_zero]
    linear_combination hγ.ode t ht u - F.accel₁ _ (hγ.in_shell t ht) (γ' t)
      (F.speed _ (hγ.in_shell t ht) _ (hγ.unit t ht)) u
  have hd₁ : ∀ s ∈ Icc (0 : ℝ) (2 * T),
      HasDerivWithinAt (Φ₁ z) (geoField F.a₁ (Φ₁ z s)) (Icc 0 (2 * T)) s := by
    intro s hs
    have := (hasDerivWithinAt_shift hγ.hasDeriv_γ s hs).prodMk
      (hasDerivWithinAt_shift hγ.hasDeriv_γ' s hs)
    rw [hacc _ (shift_mapsTo hs)] at this
    exact this
  have hcγ : ContinuousOn (fun s => γ (s - T)) (Icc 0 (2 * T)) := fun s hs =>
    (hasDerivWithinAt_shift hγ.hasDeriv_γ s hs).continuousWithinAt
  have hcγ' : ContinuousOn (fun s => γ' (s - T)) (Icc 0 (2 * T)) := fun s hs =>
    (hasDerivWithinAt_shift hγ.hasDeriv_γ' s hs).continuousWithinAt
  have hcp : ContinuousOn (Φ₁ z) (Icc 0 (2 * T)) := hcγ.prodMk hcγ'
  have hmaps : MapsTo (fun s => (Φ₁ z s, 2 * T - s)) (Icc 0 (2 * T)) (univ ×ˢ Ici 0) :=
    fun s hs => ⟨trivial, show (0 : ℝ) ≤ 2 * T - s by linarith [hs.2]⟩
  have hFc : ContinuousOn (fun s => F.Φ₂ (Φ₁ z s) (2 * T - s)) (Icc 0 (2 * T)) :=
    F.cont_Φ.comp (hcp.prodMk (continuousOn_const.sub continuousOn_id)) hmaps
  have hcont : ContinuousOn (fun s => F.DΦ₂ (Φ₁ z s) (2 * T - s)
      (geoField F.a₁ (Φ₁ z s) - geoField F.a₂ (Φ₁ z s))) (Icc 0 (2 * T)) := by
    have hD : ContinuousOn (fun s => F.DΦ₂ (Φ₁ z s) (2 * T - s)) (Icc 0 (2 * T)) :=
      F.cont_D.comp (hcp.prodMk (continuousOn_const.sub continuousOn_id)) hmaps
    have hV : ContinuousOn (fun s => geoField F.a₁ (Φ₁ z s) - geoField F.a₂ (Φ₁ z s))
        (Icc 0 (2 * T)) := by
      have e1 := F.cont_a₁.comp_continuousOn hcp
      have e2 := F.cont_a₂.comp_continuousOn hcp
      exact (hcγ'.prodMk e1).sub (hcγ'.prodMk e2)
    exact hD.clm_apply hV
  have hid := su_identity (by linarith : (0 : ℝ) ≤ 2 * T) (by simp [Φ₁, z]) hd₁
    (fun s hs => F.hasFDeriv _ _ (by linarith [hs.2]))
    (fun s hs => F.transport _ _ (by linarith [hs.2])) (F.init _) hFc hcont
  obtain ⟨η, η', η'', hη, e1, e2, e3, e4⟩ := hlens γ γ' γ'' T hγ h1 h2
  have hend : Φ₁ z (2 * T) - F.Φ₂ z (2 * T) = 0 := by
    have := F.traj η η' η'' T hη (2 * T) ⟨by linarith, le_rfl⟩
    simp only [z, e1, e2] at this ⊢
    rw [this]
    change (γ (2 * T - T), γ' (2 * T - T)) - (η (2 * T - T), η' (2 * T - T)) = 0
    rw [show 2 * T - T = T by ring, e3, e4, sub_self]
  rw [hend] at hid
  have hpt : ∀ s ∈ uIcc (0 : ℝ) (2 * T), F.DΦ₂ (Φ₁ z s) (2 * T - s)
      (geoField F.a₁ (Φ₁ z s) - geoField F.a₂ (Φ₁ z s)) =
      -F.DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T)))) := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hx := hγ.in_shell _ (shift_mapsTo hs)
    have hV := F.speed _ hx _ (hγ.unit _ (shift_mapsTo hs))
    have hP := conformal_accel_eq_projP hR hc₀ hg₁ hg₂ hf hx (hw _ hx)
      (F.accel₁ _ hx (γ' (s - T)) hV) (F.accel₂ _ hx (γ' (s - T)) hV)
    rw [← map_neg]
    congr 1
    change (γ' (s - T), F.a₁ (γ (s - T)) (γ' (s - T))) -
      (γ' (s - T), F.a₂ (γ (s - T)) (γ' (s - T))) = _
    rw [Prod.mk_sub_mk, sub_self, ← neg_sub, hP, Prod.neg_mk, neg_zero]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_neg] at hid
  unfold chordTransform
  exact neg_eq_zero.mp hid.symm

/-- Points of the segment from `x` to its radial projection on `S_r` have norm between. -/
lemma norm_mem_of_mem_segment_radial {x p : E3} {r : ℝ} (hx : 0 < ‖x‖) (hxr : ‖x‖ ≤ r)
    (hp : p ∈ segment ℝ x ((r / ‖x‖) • x)) : ‖x‖ ≤ ‖p‖ ∧ ‖p‖ ≤ r := by
  rw [segment_eq_image] at hp
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hp
  have hc : 0 ≤ 1 - θ + θ * (r / ‖x‖) := by
    have : 0 ≤ r / ‖x‖ := div_nonneg (hx.le.trans hxr) hx.le
    nlinarith
  have hn : ‖(1 - θ) • x + θ • ((r / ‖x‖) • x)‖ = (1 - θ) * ‖x‖ + θ * r := by
    rw [smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg hc]
    field_simp
  rw [hn]
  constructor <;> nlinarith

/-- **Conditional linear conformal rigidity on the outer shell (BR-12c-2).** Conditional on the
flow package `F` and on `CollarGradInjectivity` for its weight. -/
theorem conditional_conformal_outer_shell_rigidity_linear_3D {f : E3 → ℝ} {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' : ℝ} (hr₀ : 0 < r₀)
    (hrR : r₀ < R) (hc₀ : 0 < c₀) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M') (hconf : g₂ = conformalChange f g₁)
    (hf : ContDiff ℝ 1 f) (hout : ∀ z, R ≤ ‖z‖ → f z = 0)
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hinj : CollarGradInjectivity g₁ Dg₁ F.DΦ₂ r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  subst hconf
  have hR : 0 < R := hr₀.trans hrR
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hrep : ∀ x ∈ outerShell3D r₀ R, ∃ w, ∀ u, g₁ x w u = fderiv ℝ f x u :=
    fun x hx => exists_metric_rep hg₁ hc₀ hx _
  choose! w hw using hrep
  refine outer_shell_vanishing_of_continuousOn_3D hr₀ hrR hf.continuous.continuousOn ?_
  intro r hr hprev x₀ hx₀
  have hvan : ∀ z, r ≤ ‖z‖ → f z = 0 := fun z hz =>
    eq_zero_of_vanishing_outside hf.continuous (hr₀.trans hr.1)
      (fun z hz => by
        rcases le_total ‖z‖ R with h1 | h1
        · exact hprev z ⟨(hr.1.trans hz).le, h1⟩ hz
        · exact hout z h1) hz
  obtain ⟨δ₀, -, δ, ⟨hδ, -⟩, hstep⟩ := hinj r hr
  have hwz := hstep f w hf hvan hw fun γ γ' γ'' T hγ h1 h2 _ =>
    chordTransform_grad_eq_zero hR hc₀ hg₁ hg₂ hfd F hlens hw hγ h1 h2
  have hcol : ∀ x ∈ outerShell3D r₀ R, r - δ < ‖x‖ → f x = 0 := by
    intro x hx hxr
    rcases le_or_gt r ‖x‖ with h | h
    · exact hvan x h
    have hx0 : 0 < ‖x‖ := hr₀.trans_le hx.1
    have hseg : ∀ p ∈ segment ℝ x ((r / ‖x‖) • x),
        p ∈ outerShell3D r₀ R ∧ r - δ ≤ ‖p‖ ∧ ‖p‖ ≤ r := fun p hp => by
      have := norm_mem_of_mem_segment_radial hx0 h.le hp
      exact ⟨⟨hx.1.trans this.1, this.2.trans hr.2⟩, by linarith [this.1], this.2⟩
    have hD : ∀ p ∈ segment ℝ x ((r / ‖x‖) • x), ‖fderiv ℝ f p‖ ≤ 0 := fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hseg p hp
      have : fderiv ℝ f p = 0 := by
        ext u
        rw [← hw p h1 u, hwz p h1 h2 h3]
        simp
      simp [this]
    have hy : ‖(r / ‖x‖) • x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hx0.le.trans h.le) hx0.le)]
      field_simp
    have := (convex_segment x ((r / ‖x‖) • x)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hfd p) hD (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [hvan _ hy.ge, zero_mul, zero_sub, norm_neg] at this
    exact norm_le_zero_iff.mp this
  refine ⟨δ, hδ, fun z hz => hcol z hz.2 ?_⟩
  have h1 := norm_sub_norm_le x₀ z
  have h2 : ‖x₀‖ = r := by simpa using hx₀
  have h3 : ‖z - x₀‖ < δ := by simpa [dist_eq_norm] using hz.1
  rw [norm_sub_rev] at h1
  linarith

/-! ## The flow package is satisfiable: the Euclidean metric -/

/-- Bounds for the Euclidean metric. -/
lemma euclid_collarMetricBounds {r₀ R : ℝ} :
    CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R 1 1 0 := by
  refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => hasFDerivWithinAt_const _ _ _,
    fun x _ w => ?_, fun x _ w => ?_, fun x _ u v w => by simp⟩
  · rw [euclid3D, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]

/-- A Euclidean unit shell geodesic is a straight line. -/
lemma euclid_geodesic_affine {r₀ R : ℝ} {η η' η'' : ℝ → E3} {T : ℝ}
    (hη : IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) η η' η'' r₀ R T) :
    ∀ t ∈ Icc (-T) T, η' t = η' (-T) ∧ η t = η (-T) + (t + T) • η' (-T) := by
  have hT := hη.hτ
  have hab : -T < T := by linarith
  have h0 : ∀ t ∈ Icc (-T) T, η'' t = 0 := fun t ht => by
    have := hη.ode t ht (η'' t)
    have hk : koszulForm (fun _ _ _ => (0 : E3 →L[ℝ] ℝ)) (η t) (η' t) (η'' t) = 0 := by
      simp [koszulForm]
    rw [hk, add_zero, euclid3D, innerSL_apply_apply] at this
    exact inner_self_eq_zero.mp this
  have hc' : ∀ t ∈ Icc (-T) T, η' t = η' (-T) :=
    constant_of_derivWithin_zero (fun t ht => (hη.hasDeriv_γ' t ht).differentiableWithinAt)
      fun t ht => by
        rw [(hη.hasDeriv_γ' t (Ico_subset_Icc_self ht)).derivWithin
          (uniqueDiffOn_Icc hab t (Ico_subset_Icc_self ht)), h0 t (Ico_subset_Icc_self ht)]
  have hd : ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun t => η t - (t + T) • η' (-T)) 0
      (Icc (-T) T) t := fun t ht => by
    have h1 : HasDerivWithinAt (fun t : ℝ => (t + T) • η' (-T)) ((1 : ℝ) • η' (-T))
        (Icc (-T) T) t :=
      (((hasDerivAt_id' t).add_const T).smul_const (η' (-T))).hasDerivWithinAt
    have := (hη.hasDeriv_γ t ht).sub h1
    rwa [one_smul, hc' t ht, sub_self] at this
  have hc : ∀ t ∈ Icc (-T) T, η t - (t + T) • η' (-T) = η (-T) - (-T + T) • η' (-T) :=
    constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableWithinAt)
      fun t ht => (hd t (Ico_subset_Icc_self ht)).derivWithin
        (uniqueDiffOn_Icc hab t (Ico_subset_Icc_self ht))
  intro t ht
  refine ⟨hc' t ht, ?_⟩
  have := hc t ht
  rw [neg_add_cancel, zero_smul, sub_zero, sub_eq_iff_eq_add] at this
  rw [this, add_comm]

/-- The flow package for `g₁ = g₂ = euclid3D`: free motion `(x, v) ↦ (x + τ v, v)`. -/
def euclidChordFlow (r₀ R : ℝ) :
    ConformalChordFlow euclid3D euclid3D (fun _ _ _ => 0) (fun _ _ _ => 0) r₀ R where
  a₁ := fun _ _ => 0
  a₂ := fun _ _ => 0
  Φ₂ := fun p τ => (p.1 + τ • p.2, p.2)
  DΦ₂ := fun _ τ => (ContinuousLinearMap.fst ℝ E3 E3).prod (ContinuousLinearMap.snd ℝ E3 E3) +
    τ • (ContinuousLinearMap.snd ℝ E3 E3).prod 0
  V := 1
  speed := fun x _ v hv => by
    have : ‖v‖ ^ 2 = 1 := by
      rw [← hv]; exact (real_inner_self_eq_norm_sq (v : E3)).symm
    nlinarith [norm_nonneg v]
  accel₁ := fun x _ v _ w => by simp [koszulForm]
  accel₂ := fun x _ v _ w => by simp [koszulForm]
  cont_a₁ := continuous_const
  cont_a₂ := continuous_const
  cont_Φ := ((continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd)).prodMk
    continuous_fst.snd).continuousOn
  cont_D := (continuous_const.add (continuous_snd.smul continuous_const)).continuousOn
  hasFDeriv := fun p τ _ => by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3 × E3) (F := ℝ) (p := (p, τ))).fst
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := E3 × E3) (F := ℝ) (p := (p, τ))).smul
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E3 × E3) (F := ℝ) (p := (p, τ))).snd
    have := (h1.add h2).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (E := E3 × E3) (F := ℝ) (p := (p, τ))).snd
    convert this using 1
    ext q <;> simp [geoField]
  transport := fun p τ _ => by simp [geoField]
  init := fun p => by simp
  D_zero := fun p => by ext q <;> simp
  semigroup := fun p s _ τ _ => by simp [add_smul, add_assoc]
  traj := fun η η' η'' T hη s hs => by
    have := euclid_geodesic_affine hη (s - T) (shift_mapsTo hs)
    simp only [sub_add_cancel] at this
    rw [this.1, this.2]

end MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
