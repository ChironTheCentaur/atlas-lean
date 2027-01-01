/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

/-!
# The Stefanov–Uhlmann identity for two general metrics on an outer shell (BR-NL-1)

For two metrics `g₁, g₂` on `outerShell3D r₀ R` with the same lens data, the two phase-space flows
compared along a `g₁`-chord `γ` from `S_R` to `S_R` give the exact identity
`∫₀^{2T} DΦ₂(γ(s), γ'(s); 2T - s) (0, a₂ - a₁)(γ(s), γ'(s)) ds = 0`,
where `aⱼ(x, v)` is the acceleration of the `gⱼ`-geodesic equation. With `h = g₂ - g₁`,
`g₂(a₂ - a₁, w) = -h(a₁, w) - K_h(v, w)`, where `K_h(v, w) = Dh(v)(w, v) - ½ Dh(w)(v, v)` is the
Koszul form of `h`. So the identity is linear in `(h, Dh)`, with weights `DΦ₂` and `g₂` that depend
on `g₂` ("pseudo-linear"). It is a phase-space (six-vector) identity: there is no scalar identity
`∫ W · h(γ', γ') = 0` with an invertible weight; the integral of `h(γ', γ')` vanishes only to first
order (that is `NonlinearPseudolinearizationCollar3D`).

## Main results

* `accel_sub_eq_koszul_diff`: `g₂(a₂ - a₁, w) = -(g₂ - g₁)(a₁, w) - K_{Dg₂ - Dg₁}(v, w)`.
* `chord_su_defect`: without lens data, the integral is the endpoint mismatch
  `Φ₂(z, 2T) - Φ₁(z, 2T)` of the two flows.
* `nonlinear_chord_identity`: with `SameShellLensData` the integral vanishes on every chord.
* `nonlinear_chord_identity_koszul`: the same identity with `a₂ - a₁` characterised through `h`
  and `Dh` by `accel_sub_eq_koszul_diff`.

## What is assumed

* The flow package `ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R` of
  `ConformalOuterShellLinearPeeling3D`. Despite its name, none of its fields asks `g₂` to be
  conformal to `g₁`. The flow `Φ₂` is a global flow of some field equal to the `g₂` spray on the
  shell; points `Φ₂(γ(s), γ'(s); τ)` may leave the shell, which is harmless: the integrand is
  evaluated on the `g₁`-chord only.
* `SameShellLensData`: same endpoints, velocities and duration (travel time), and the `g₂`-geodesic
  stays in the shell. Equal scattering relations without travel times would not suffice.
* `r₀` is free and `Dg₂` is an argument, not `fderiv g₂`; nothing is asked below `r₀` or outside
  `‖x‖ ≤ R`, and `g₁ = g₂` outside the shell is not assumed.

## References

No mathematical novelty is claimed. The identity is due to Stefanov and Uhlmann.
* P. Stefanov, G. Uhlmann, *Rigidity for metrics with the same lengths of geodesics*,
  Math. Res. Lett. 5 (1998), 83–96.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*,
  J. Amer. Math. Soc. 29 (2016), 299–332.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}

/-- The pointwise difference of two metric-derivative fields, `Dh = Dg₂ - Dg₁`. -/
def derivSub (Dg₂ Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ) : E3 → E3 → E3 → E3 →L[ℝ] ℝ :=
  fun x a b => Dg₂ x a b - Dg₁ x a b

lemma koszulForm_derivSub (x v w : E3) :
    koszulForm (derivSub Dg₂ Dg₁) x v w = koszulForm Dg₂ x v w - koszulForm Dg₁ x v w := by
  simp only [koszulForm, derivSub, sub_apply]
  ring

/-- **Acceleration difference in terms of `h = g₂ - g₁` and `Dh`.** If `a₁` and `a₂` solve the
implicit geodesic equations of `g₁` and `g₂` at `(x, v)`, then
`g₂(a₂ - a₁, w) = -h(a₁, w) - K_h(v, w)`. -/
theorem accel_sub_eq_koszul_diff {x v a₁ a₂ : E3}
    (h₁ : ∀ w, g₁ x a₁ w + koszulForm Dg₁ x v w = 0)
    (h₂ : ∀ w, g₂ x a₂ w + koszulForm Dg₂ x v w = 0) (w : E3) :
    g₂ x (a₂ - a₁) w = -(g₂ x - g₁ x) a₁ w - koszulForm (derivSub Dg₂ Dg₁) x v w := by
  rw [koszulForm_derivSub, map_sub, sub_apply,
    sub_apply, sub_apply]
  linear_combination h₂ w - h₁ w

/-- The integrand of the identity: the `g₂`-flow derivative applied to `(0, a₂ - a₁)`. -/
def suIntegrand (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (γ γ' : ℝ → E3) (T s : ℝ) :
    E3 × E3 :=
  F.DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
    (0, F.a₂ (γ (s - T)) (γ' (s - T)) - F.a₁ (γ (s - T)) (γ' (s - T)))

/-- **The identity without lens data.** Along a `g₁` unit shell chord, the integral of
`suIntegrand` is the endpoint mismatch `Φ₂(z, 2T) - Φ₁(z, 2T)` of the two flows from the launch
point `z = (γ(-T), γ'(-T))`. -/
theorem chord_su_defect (hc₀ : 0 < c₀) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) {γ γ' γ'' : ℝ → E3} {T : ℝ}
    (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T) :
    ∫ s in (0 : ℝ)..2 * T, suIntegrand F γ γ' T s =
      F.Φ₂ (γ (-T), γ' (-T)) (2 * T) - (γ T, γ' T) := by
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
  have hpt : ∀ s ∈ uIcc (0 : ℝ) (2 * T), F.DΦ₂ (Φ₁ z s) (2 * T - s)
      (geoField F.a₁ (Φ₁ z s) - geoField F.a₂ (Φ₁ z s)) = -suIntegrand F γ γ' T s := by
    intro s _
    rw [suIntegrand, ← map_neg]
    congr 1
    change (γ' (s - T), F.a₁ (γ (s - T)) (γ' (s - T))) -
      (γ' (s - T), F.a₂ (γ (s - T)) (γ' (s - T))) = _
    rw [Prod.mk_sub_mk, sub_self, ← neg_sub, Prod.neg_mk, neg_zero]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_neg] at hid
  have hT2 : Φ₁ z (2 * T) = (γ T, γ' T) := by
    simp only [Φ₁, show 2 * T - T = T by ring]
  rw [hT2] at hid
  rw [← neg_sub, hid, neg_neg]

/-- **The Stefanov–Uhlmann identity for two general metrics (BR-NL-1).** If `g₁` and `g₂` have the
same lens data on the shell, then on every `g₁` unit shell chord with both endpoints on `S_R`,
`∫₀^{2T} DΦ₂(γ, γ'; 2T - s)(0, a₂ - a₁)(γ, γ') ds = 0`. -/
theorem nonlinear_chord_identity (hc₀ : 0 < c₀) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (h1 : ‖γ (-T)‖ = R) (h2 : ‖γ T‖ = R) :
    ∫ s in (0 : ℝ)..2 * T, suIntegrand F γ γ' T s = 0 := by
  have hT := hγ.hτ
  rw [chord_su_defect hc₀ hg₁ F hγ]
  obtain ⟨η, η', η'', hη, e1, e2, e3, e4⟩ := hlens γ γ' γ'' T hγ h1 h2
  have := F.traj η η' η'' T hη (2 * T) ⟨by linarith, le_rfl⟩
  rw [e1, e2, this, show 2 * T - T = T by ring, e3, e4, sub_self]

/-- **The identity in `(h, Dh)`-form.** With the hypotheses of `nonlinear_chord_identity`, there
is a field `u` along the chord (namely `a₂ - a₁`) with
`g₂(u(s), w) = -h(a₁, w) - K_h(γ', w)` for `h = g₂ - g₁`, `Dh = Dg₂ - Dg₁`, and
`∫₀^{2T} DΦ₂(γ, γ'; 2T - s)(0, u(s)) ds = 0`. -/
theorem nonlinear_chord_identity_koszul (hc₀ : 0 < c₀)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) {γ γ' γ'' : ℝ → E3} {T : ℝ}
    (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T) (h1 : ‖γ (-T)‖ = R) (h2 : ‖γ T‖ = R) :
    ∃ u : ℝ → E3,
      (∀ s ∈ Icc (0 : ℝ) (2 * T), ∀ w, g₂ (γ (s - T)) (u s) w =
        -(g₂ (γ (s - T)) - g₁ (γ (s - T))) (F.a₁ (γ (s - T)) (γ' (s - T))) w -
          koszulForm (derivSub Dg₂ Dg₁) (γ (s - T)) (γ' (s - T)) w) ∧
      ∫ s in (0 : ℝ)..2 * T, F.DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s) (0, u s) = 0 := by
  refine ⟨fun s => F.a₂ (γ (s - T)) (γ' (s - T)) - F.a₁ (γ (s - T)) (γ' (s - T)), ?_,
    nonlinear_chord_identity hc₀ hg₁ F hlens hγ h1 h2⟩
  intro s hs w
  have hx := hγ.in_shell _ (shift_mapsTo hs)
  have hV := F.speed _ hx _ (hγ.unit _ (shift_mapsTo hs))
  exact accel_sub_eq_koszul_diff (F.accel₁ _ hx _ hV) (F.accel₂ _ hx _ hV) w

end MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D
