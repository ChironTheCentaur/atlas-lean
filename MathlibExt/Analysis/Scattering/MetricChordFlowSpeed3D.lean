/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
public import MathlibExt.Analysis.Scattering.LegendreHamFlow3D

/-!
# A larger speed cap for #1721's flow package (W1c follow-up)

`metricChordFlowOfMetric` (#1721) cuts the sprays off at speed `chordV c₀ c₀'`, which bounds unit
vectors of either metric. The Legendre bridge (`LegendreHamFlow3D`) evaluates the `g₂` spray at the
mixed vector `u = g₂⁻¹ g₁ v` (`v` a `g₁`-unit vector), so it needs a cap above `‖u‖` (`hspd`).

* `metricChordFlowOfMetricV`: #1721's package with any cap `V ≥ chordV c₀ c₀'`.
* `norm_mixed_le`: on the shell, `‖g₂⁻¹ g₁ v‖ ≤ 1 + C/c₀'²` for `g₁ v v = 1`, from the collar bounds
  (`c₀ ‖w‖² ≤ g₁ w w ≤ C ‖w‖²`, symmetry of `g₁`) and the lower bound `c₀'` of `g₂`.
* `mixedV`, `speed_mixed`: the cap `chordV c₀ c₀' + C/c₀'²` covers the mixed vector.
* `suv_identity_u_of_metric`: SUV's identity in `u₀..u₃` from the extension hypotheses, with `hspd`
  discharged.

No mathematical novelty is claimed.
-/

@[expose] public section

open Set
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D IsUnitShellGeodesic3D CollarMetricBounds shell_subset_ball)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (E3 SameShellLensData)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D
open MathlibExt.Analysis.Scattering.LegendreHamFlow3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.MetricChordFlowSpeed3D

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {r₀ R c₀ C M c₀' C' M' : ℝ}

/-- **#1721's flow package with any speed cap `V ≥ chordV c₀ c₀'`.** -/
def metricChordFlowOfMetricV (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hE : MetricC2Extension g₁ g₂ c₀ c₀') (V : ℝ) (hV : chordV c₀ c₀' ≤ V) :
    ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R where
  a₁ := cutAccel R V g₁
  a₂ := cutAccel R V g₂
  Φ₂ := fwdFlow (exists_lipschitz_geoField_cutAccel (R := R) (V := V)
    hE.metric₂ (hE.coercive₂ hc₀')).choose_spec
  DΦ₂ := fun p τ => fderiv ℝ (fun q => fwdFlow (exists_lipschitz_geoField_cutAccel (R := R)
    (V := V) hE.metric₂ (hE.coercive₂ hc₀')).choose_spec q τ) p
  V := V
  speed := fun x hx v hv => (norm_le_chordV_of_unit hc₀ hc₀' (Or.inl rfl) hg₁ hx hv).trans hV
  accel₁ := fun x hx v hv w => cutAccel_spec hR hg₁ hE.metric₁ (hE.coercive₁ hc₀) hx hv w
  accel₂ := fun x hx v hv w => cutAccel_spec hR hg₂ hE.metric₂ (hE.coercive₂ hc₀') hx hv w
  cont_a₁ := (contDiff_cutAccel hE.metric₁ (hE.coercive₁ hc₀)).continuous
  cont_a₂ := (contDiff_cutAccel hE.metric₂ (hE.coercive₂ hc₀')).continuous
  semigroup := fun p s hs τ hτ => fwdFlow_add _ p hs hτ
  cont_Φ := continuousOn_fwdFlow_joint _
  cont_D := continuousOn_fderiv_fwdFlow _ (contDiff_geoField_cutAccel hE.metric₂
    (hE.coercive₂ hc₀'))
  hasFDeriv := fun p τ hτ => hasFDerivAt_fwdFlow_joint _ (contDiff_geoField_cutAccel
    hE.metric₂ (hE.coercive₂ hc₀')) hτ
  transport := fun p τ hτ => transport_of_flow _ hτ.le (differentiableAt_fwdFlow _
    (contDiff_geoField_cutAccel hE.metric₂ (hE.coercive₂ hc₀')) p hτ.le).hasFDerivAt
  init := fun p => fwdFlow_zero _ p
  D_zero := fun p => by
    simp only [fwdFlow_zero]
    exact fderiv_fun_id
  traj := fun η η' η'' T hη s hs => by
    have hacc : ∀ t ∈ Icc (-T) T, η'' t = cutAccel R V g₂ (η t) (η' t) := by
      intro t ht
      have hx := hη.in_shell t ht
      have hv := (norm_le_chordV_of_unit hc₀ hc₀' (Or.inr rfl) hg₂ hx (hη.unit t ht)).trans hV
      rw [← sub_eq_zero]
      refine metric_eq_zero_of_forall hg₂ hc₀' hx fun u => ?_
      rw [map_sub, sub_apply]
      linear_combination hη.ode t ht u -
        cutAccel_spec hR hg₂ hE.metric₂ (hE.coercive₂ hc₀') hx hv u
    have hd : ∀ s ∈ Icc (0 : ℝ) (2 * T),
        HasDerivWithinAt (fun s => (η (s - T), η' (s - T)))
          (geoField (cutAccel R V g₂) (η (s - T), η' (s - T))) (Icc 0 (2 * T)) s := by
      intro s hs
      have := (hasDerivWithinAt_shift hη.hasDeriv_γ s hs).prodMk
        (hasDerivWithinAt_shift hη.hasDeriv_γ' s hs)
      rw [hacc _ (shift_mapsTo hs)] at this
      exact this
    exact fwdFlow_eq_of_solution _ (α := fun s => (η (s - T), η' (s - T))) (by simp) hd hs

lemma pos_C_of_unit (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) {x : E3}
    (hx : x ∈ outerShell3D r₀ R) {v : E3} (hv : g₁ x v v = 1) : 0 < C := by
  have h1 := hg₁.upper x hx v
  rw [hv] at h1
  by_contra hC; push Not at hC
  nlinarith [sq_nonneg ‖v‖]

/-- **The mixed vector is bounded.** On the shell, for a `g₁`-unit `v`, `u = Gm₂ (g₁ v)` has
`‖u‖ ≤ 1 + C/c₀'²`. Proof: `c₀'‖u‖² ≤ g₂(u, u) = g₁(v, u)` and
`0 ≤ g₁(v - s u, v - s u)` with `s = c₀'/C`. -/
theorem norm_mixed_le {Gm₂ : CoMetric3D} (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ) {x : E3} (hx : x ∈ outerShell3D r₀ R) {v : E3}
    (hv : g₁ x v v = 1) : ‖Gm₂ x (g₁ x v)‖ ≤ 1 + C / c₀' ^ 2 := by
  set u := Gm₂ x (g₁ x v)
  have hxb := shell_subset_ball hx
  have hC : 0 < C := pos_C_of_unit hg₁ hx hv
  have huu : g₂ x u u = g₁ x v u := by
    simp only [u, hLM]
  have hlow := hg₂.lower x hx u
  have hup := hg₁.upper x hx u
  set s := c₀' / C
  have hs : 0 < s := div_pos hc₀' hC
  have hpos := hg₁.lower x hx (v - s • u)
  have hexp : g₁ x (v - s • u) (v - s • u) =
      g₁ x v v - 2 * s * g₁ x v u + s ^ 2 * g₁ x u u := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hg₁.symm x hxb u v]
    ring
  have key : 2 * s * (c₀' * ‖u‖ ^ 2) ≤ 1 + s ^ 2 * (C * ‖u‖ ^ 2) := by
    have h0 : 0 ≤ g₁ x (v - s • u) (v - s • u) :=
      le_trans (mul_nonneg hc₀.le (sq_nonneg _)) hpos
    rw [hexp, hv] at h0
    nlinarith [mul_le_mul_of_nonneg_left hup (sq_nonneg s), huu, hlow]
  have hsq : ‖u‖ ^ 2 ≤ C / c₀' ^ 2 := by
    have e1 : 2 * s * (c₀' * ‖u‖ ^ 2) = 2 * (c₀' ^ 2 / C) * ‖u‖ ^ 2 := by
      simp only [s]; field_simp
    have e2 : s ^ 2 * (C * ‖u‖ ^ 2) = (c₀' ^ 2 / C) * ‖u‖ ^ 2 := by
      simp only [s]; field_simp
    rw [e1, e2] at key
    have hk : (c₀' ^ 2 / C) * ‖u‖ ^ 2 ≤ 1 := by linarith
    rw [div_mul_eq_mul_div, div_le_one hC] at hk
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hn := norm_nonneg u
  by_cases h1 : ‖u‖ ≤ 1
  · linarith [div_nonneg hC.le (sq_nonneg c₀')]
  · push Not at h1
    nlinarith

/-- The cap that covers unit vectors of both metrics and the mixed vector. -/
def mixedV (c₀ c₀' C : ℝ) : ℝ := chordV c₀ c₀' + C / c₀' ^ 2

lemma chordV_le_mixedV (hC : 0 ≤ C) : chordV c₀ c₀' ≤ mixedV c₀ c₀' C := by
  unfold mixedV; have := div_nonneg hC (sq_nonneg c₀'); linarith

lemma speed_mixed {Gm₂ : CoMetric3D} (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ) {x : E3} (hx : x ∈ outerShell3D r₀ R) {v : E3}
    (hv : g₁ x v v = 1) : ‖Gm₂ x (g₁ x v)‖ ≤ mixedV c₀ c₀' C := by
  have h := norm_mixed_le hc₀ hc₀' hg₁ hg₂ hLM hx hv
  have : 1 ≤ chordV c₀ c₀' := by unfold chordV; have := one_div_pos.mpr hc₀
                                 have := one_div_pos.mpr hc₀'; linarith
  unfold mixedV; linarith

/-- **SUV's identity in `u₀..u₃` from the extension hypotheses (W1c, cap discharged).** With
#1721's package at the cap `mixedV c₀ c₀' C`, Legendre-conjugated, the identity of
`suv_identity_u_of_tangent` holds with no speed hypothesis. -/
theorem suv_identity_u_of_metric (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀') (hC : 0 ≤ C)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hE : MetricC2Extension g₁ g₂ c₀ c₀') (hlensT : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    {Gm₁ Gm₂ : CoMetric3D} {DGm₁ DGm₂ : CoDeriv3D}
    (hGm : ContDiff ℝ 1 Gm₂) (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ)
    (hML : ∀ x v, Gm₂ x (g₂ x v) = v)
    (hDg₂ : ∀ x ∈ outerShell3D r₀ R, ∀ u v w, Dg₂ x u v w = fderiv ℝ g₂ x w u v)
    (hDGm₂ : ∀ x ∈ outerShell3D r₀ R, ∀ w (c d : Cov3),
      d (DGm₂ x w c) = -Dg₂ x (Gm₂ x c) (Gm₂ x d) w)
    (hbdy : ∀ x : E3, ‖x‖ = R → g₁ x = g₂ x) (bdf : E3 → ℝ) (Fd : ℝ)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (h1 : ‖γ (-T)‖ = R) (h2 : ‖γ T‖ = R)
    (hDg₁ : ∀ x ∈ outerShell3D r₀ R, ∀ u v w, Dg₁ x u v w = fderiv ℝ g₁ x w u v)
    (hDGm₁ : ∀ x ∈ outerShell3D r₀ R, ∀ w (c d : Cov3),
      d (DGm₁ x w c) = -Dg₁ x (Gm₁ x c) (Gm₁ x d) w)
    (hV₁ : Continuous (hamField Gm₁ DGm₁))
    (hinv : ∀ x ∈ outerShell3D r₀ R, ∀ ξ : Cov3, g₁ x (Gm₁ x ξ) = ξ)
    (hinv' : ∀ x ∈ outerShell3D r₀ R, ∀ v : E3, Gm₁ x (g₁ x v) = v)
    (hsymm : ∀ x ∈ outerShell3D r₀ R, ∀ v w : E3, g₁ x v w = g₁ x w v) :
    ∫ s in (0 : ℝ)..2 * T, suvUIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂
      (legendreFlow (metricChordFlowOfMetricV hR hc₀ hc₀' hg₁ hg₂ hE (mixedV c₀ c₀' C)
        (chordV_le_mixedV hC)) (hE.metric₂.of_le (by norm_num)) hGm hLM hML)
      bdf Fd (chordLift g₁ γ γ' T) (2 * T) s = 0 :=
  suv_identity_u_of_tangent _ hlensT _ hGm hLM hML hDg₂ hDGm₂ hbdy bdf Fd hγ h1 h2
    (fun t ht => speed_mixed hc₀ hc₀' hg₁ hg₂ hLM (hγ.in_shell t ht) (hγ.unit t ht))
    (hE.metric₁.of_le (by norm_num)) hDg₁ hDGm₁ hV₁ hinv hinv' hsymm

end MathlibExt.Analysis.Scattering.MetricChordFlowSpeed3D
