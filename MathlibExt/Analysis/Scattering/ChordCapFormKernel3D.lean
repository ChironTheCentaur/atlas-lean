/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
public import MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

/-!
# `#1541`'s cap form as a kernel integral (`BR-11a-5`, rung 2)

`#1541`'s cap form integrates, for each `z`, the slope weight `W_h(z, ω)` against the chord
integral `chordIntegral g Dg r₀ R F z (launch g z ω)` of `F` along the whole chord of the shell
launched from `z` with the `g`-unit velocity in direction `ω ∈ S²` (`volume.toSphere`). This
file identifies it, on a small ball around `z₀`, with the spatial kernel form of `#1556` and
rung 1 (`#1566`). The identity is local: `F` lives in a small ball around `z₀`, of radius set
by the inverse of `exp`; a cap-wide `F` needs a partition into such balls and the commutator of
the localisation (as in `#1549`, `#1571`):

* `shellGeodesic_eq_expMap`: when `Dg = metricDeriv g`, a shell chord (`ShellGeodesicOn`) is the
  geodesic of the family near its launch point, `γ t = exp_z(t v)` for `|t| < τ`, by the
  uniqueness of solutions of the geodesic ODE (`ODE_solution_unique_of_mem_Ioo`);
* `chordIntegral_eq_integral_expMap`: given that the chord meets the support of `F` only for
  `|t| < τ` (no return), `chordIntegral = ∫_{-τ}^{τ} F(exp_z(t v)) dt`;
* `integral_sphereNeg`: the antipodal map preserves `volume.toSphere`, which turns the backward
  half of each chord into a forward ray in the direction `-ω`;
* `sheet_eq_kernel`: each half is a kernel integral over `exp_z(B_ρ)` (rung 1 and `#1556`);
* `exists_capForm_eq_kernel`: the headline,
  `capForm = ∫_{B(z₀,ρ')} e^{2D(z)/h} F(z) ∫_{exp_z(B_{3ρ'})} (K⁺_h + K⁻_h)(z, y) F(y) dy dz`,
  with `K^±_h = curvedKernel g φ (launchWeight g W^±_h) ψ` the kernels of the forward and
  backward sheets.

## Scope

The no-return condition is a hypothesis (`NoReturnChords`), asked only at points `z` with
`F z ≠ 0` and for launches the weight sees (`W_h(z, ω) ≠ 0`). Its radius `3ρ'` covers the whole
support `B(z₀, ρ')` of `F` seen from `z` with a margin of `ρ'` (two support points are less than
`2ρ'` apart, but a curved chord can take slightly longer than `2ρ'` to join them), so it asks only
that the chord does not come back to the support after leaving it: true for straight lines (the
test file discharges it for the Euclidean metric with a nonzero `F` and `W_h ≡ 1`), a property of
the metric (no trapped returns) in general, not proved here.
The collar hypotheses of `#1541`'s `chordIntegral_eq` are carried as they are. The weight is
frozen at the base point (`launchWeight g W^±_h` depends on `z` only through `g z`), so only
measurability and a bound of `W_h z` in the direction are needed. The kernels carry the
Euclidean `dω` of `#1541`; the Liouville factor of the `g`-unit sphere is not included (see
rung 1). Not here: positivity of `K⁺_h + K⁻_h` or any estimate of the form.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120, doi:10.1007/s00222-015-0631-7 (the cap form and its kernel).
* P. Stefanov, G. Uhlmann, *Stability estimates for the X-ray transform of tensor fields and
  boundary rigidity*, Duke Math. J. 123 (2004), no. 3, 445-467,
  doi:10.1215/S0012-7094-04-12332-2 (kernel of the normal operator).
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology Pointwise
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- The Christoffel identity for `Dg = metricDeriv g`, at a coercive point. -/
lemma christoffel_metricDeriv_spec {x : E3} (hx : IsCoercive (g x)) (v w : E3) :
    g x (christoffel g (metricDeriv g) x v) w + koszulForm (metricDeriv g) x v w = 0 := by
  rw [christoffel, solveLM_spec hx, neg_apply, koszulCLM_metricDeriv, koszulLin_apply]
  ring

/-- At a coercive point the Koszul equation has the Christoffel acceleration as its only
solution. -/
lemma eq_christoffel_of_koszul {x a v : E3} (hx : IsCoercive (g x))
    (h : ∀ w, g x a w + koszulForm (metricDeriv g) x v w = 0) :
    a = christoffel g (metricDeriv g) x v := by
  have h0 : g x (a - christoffel g (metricDeriv g) x v) = 0 := by
    ext w
    have h1 := h w
    have h2 := christoffel_metricDeriv_spec hx v w
    simp only [map_sub, sub_apply, zero_apply]
    linarith
  have := (coerciveEquiv hx).injective (a₁ := a - christoffel g (metricDeriv g) x v) (a₂ := 0)
    (by
      rw [ContinuousLinearEquiv.map_zero]
      have := congrArg
        (fun L : E3 →L[ℝ] (E3 →L[ℝ] ℝ) => L (a - christoffel g (metricDeriv g) x v))
        (coe_coerciveEquiv hx)
      simp only [ContinuousLinearEquiv.coe_coe] at this
      rw [this, h0])
  exact sub_eq_zero.1 this

/-- The rescaled flow curve `s ↦ (γ_q(c s), c γ_q'(c s))` solves the geodesic equation. -/
lemma hasDerivAt_scaleVel_flow (hF : IsGeodesicFamily g W C S δ T φ P) {q : E3 × E3}
    (hq : q ∈ P) (c : ℝ) {s : ℝ} (hs : c * s ∈ Ioo (-T) T) :
    HasDerivAt (fun s => scaleVel c (φ q (c * s)))
      (geodesicField g (metricDeriv g) (scaleVel c (φ q (c * s)))) s := by
  have hΦ : HasDerivAt (fun s => φ q (c * s))
      (c • geodesicField g (metricDeriv g) (φ q (c * s))) s :=
    (hF.deriv _ hq _ hs).scomp s ((hasDerivAt_id s).const_mul c |>.congr_deriv (by simp))
  have hW : (φ q (c * s)).1 ∈ W := (hF.C_subset (hF.mem_C hq hs)).1
  have := (scaleVel c).hasFDerivAt.comp_hasDerivAt s hΦ
  refine (this.congr_deriv ?_ : HasDerivAt _ _ s)
  simp only [scaleVel_apply, geodesicField, Prod.smul_fst, Prod.smul_snd,
    christoffel_smul (hF.coercive _ hW), smul_smul, sq]

/-- **Uniqueness of geodesic phase curves** through `W × E3`, on a symmetric window. -/
lemma geodesic_eqOn (hF : IsGeodesicFamily g W C S δ T φ P) {f k : ℝ → E3 × E3} {b : ℝ}
    (hf : ∀ s ∈ Icc (-b) b,
      HasDerivAt f (geodesicField g (metricDeriv g) (f s)) s ∧ (f s).1 ∈ W)
    (hk : ∀ s ∈ Icc (-b) b,
      HasDerivAt k (geodesicField g (metricDeriv g) (k s)) s ∧ (k s).1 ∈ W)
    (h0 : f 0 = k 0) (hb : 0 < b) : EqOn f k (Ioo (-b) b) := by
  set K : Set (E3 × E3) := f '' Icc (-b) b ∪ k '' Icc (-b) b
  have hKc : IsCompact K := by
    have hI' : IsCompact (Icc (-b) b) := isCompact_Icc
    exact (hI'.image_of_continuousOn fun s hs => (hf s hs).1.continuousAt.continuousWithinAt).union
      (hI'.image_of_continuousOn fun s hs => (hk s hs).1.continuousAt.continuousWithinAt)
  have hKW : K ⊆ W ×ˢ univ := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨(hf s hs).2, trivial⟩
    · exact ⟨(hk s hs).2, trivial⟩
  have hopen : IsOpen (W ×ˢ (univ : Set E3)) := hF.isOpen_W.prod isOpen_univ
  have hcd := contDiffOn_geodesicField hF.isOpen_W hF.contDiffOn_g hF.coercive
  have hloc : LocallyLipschitzOn K (geodesicField g (metricDeriv g)) := by
    intro x hx
    obtain ⟨L, u, hu, hL⟩ :=
      ((hcd x (hKW hx)).contDiffAt (hopen.mem_nhds (hKW hx))).of_le (by norm_num)
        |>.exists_lipschitzOnWith
    exact ⟨L, u, mem_nhdsWithin_of_mem_nhds hu, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hKc
  have hmem : ∀ s ∈ Ioo (-b) b, s ∈ Icc (-b) b := fun s hs => Ioo_subset_Icc_self hs
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => geodesicField g (metricDeriv g))
    (s := fun _ => K) (K := L) (fun _ _ => hL) ⟨by linarith, hb⟩
    (fun s hs => ⟨(hf s (hmem s hs)).1, Or.inl ⟨s, hmem s hs, rfl⟩⟩)
    (fun s hs => ⟨(hk s (hmem s hs)).1, Or.inr ⟨s, hmem s hs, rfl⟩⟩) h0

lemma norm_smul_lt_of_le {τ' τ ρ : ℝ} {v : E3} (hτ' : 0 ≤ τ') (hlt : τ' < τ)
    (hρ : 0 < ρ)
    (hτv : τ * ‖v‖ ≤ ρ) : ‖τ' • v‖ < ρ := by
  rw [norm_smul, Real.norm_of_nonneg hτ']
  rcases (norm_nonneg v).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact hρ
  · exact (mul_lt_mul_of_pos_right hlt h).trans_le hτv

/-- **A shell chord is the exponential map near its launch point.** Let `γ` be a geodesic of `g`
in the shell (`Dg = metricDeriv g`) with `γ 0 = z`, `γ' 0 = v`, where the shell lies in the
family's open set and every `w` with `‖w‖ < ρ` is a launch of the family at `z`. Then
`γ t = exp_z(t v)` for `|t| < τ`, as long as `τ ≤ -a`, `τ ≤ b` and `τ ‖v‖ ≤ ρ`. -/
theorem shellGeodesic_eq_expMap (hF : IsGeodesicFamily g W C S δ T φ P) {γ γ' γ'' : ℝ → E3}
    {r₀ R a b : ℝ} (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a)
    (hτb : τ ≤ b)
    (hτv : τ * ‖v‖ ≤ ρ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) :
    γ t = expMap g φ (z, t • v) := by
  have htτ : |t| < τ := abs_lt.2 ht
  obtain ⟨τ', htτ', hτ'τ⟩ := exists_between htτ
  have hτ'0 : 0 < τ' := (abs_nonneg t).trans_lt htτ'
  set q : E3 × E3 := (z, τ' • v)
  have hq : q ∈ P := hP _ (by
    rw [mem_ball_zero_iff]; exact norm_smul_lt_of_le hτ'0.le hτ'τ hρ hτv)
  have hT1 : (1 : ℝ) < T := hF.one_lt
  have hcs : ∀ s ∈ Icc (-τ') τ', τ'⁻¹ * s ∈ Ioo (-T) T := fun s hs => by
    have h1 : |τ'⁻¹ * s| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hτ'0, inv_mul_le_iff₀ hτ'0, mul_one]; exact abs_le.2 hs
    exact abs_lt.1 (h1.trans_lt hT1)
  set k : ℝ → E3 × E3 := fun s => scaleVel τ'⁻¹ (φ q (τ'⁻¹ * s))
  set f : ℝ → E3 × E3 := fun s => (γ s, γ' s)
  have hab : ∀ s ∈ Icc (-τ') τ', s ∈ Ioo a b := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfk := geodesic_eqOn hF (f := f) (k := k) (b := τ')
    (fun s hs => by
      have hsab := hab s hs
      have hn : Icc a b ∈ 𝓝 s := Icc_mem_nhds hsab.1 hsab.2
      have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hsab
      have hsh := hγ.in_shell s hsI
      have hco : IsCoercive (g (γ s)) := hF.coercive _ (hshell hsh)
      have h1 := (hγ.hasDeriv_γ s hsI).hasDerivAt hn
      have h2 := (hγ.hasDeriv_γ' s hsI).hasDerivAt hn
      refine ⟨(h1.prodMk h2).congr_deriv ?_, hshell hsh⟩
      simp only [geodesicField, f, eq_christoffel_of_koszul hco (hγ.ode s hsI)])
    (fun s hs => ⟨hasDerivAt_scaleVel_flow hF hq _ (hcs s hs), by
      simpa [k, scaleVel_apply] using (hF.C_subset (hF.mem_C hq (hcs s hs))).1⟩)
    (by simp [f, k, h0, h0', hF.init _ hq, scaleVel_apply, q, smul_smul,
      inv_mul_cancel₀ hτ'0.ne'])
    hτ'0
  have htI : t ∈ Ioo (-τ') τ' := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h := congrArg Prod.fst (hfk htI)
  simp only [f, k, scaleVel_apply] at h
  rw [h, fst_flow_eq_expMap hF hq ?_ (hcs t (Ioo_subset_Icc_self htI))]
  · have : τ'⁻¹ * t * τ' = t := by field_simp
    simp [smul_smul, this]
  · have : τ'⁻¹ * t * τ' = t := by field_simp
    simpa [q, smul_smul, this] using hP (t • v) (by
      rw [mem_ball_zero_iff, norm_smul]
      rcases (norm_nonneg v).eq_or_lt with h | h
      · rw [← h, mul_zero]; exact hρ
      · exact (mul_lt_mul_of_pos_right htτ h).trans_le hτv)

/-- **The chord integral is a local ray integral** when the chord does not come back. Under the
hypotheses of `chordIntegral_eq` (with `Dg = metricDeriv g`) and of `shellGeodesic_eq_expMap`, if
`F` vanishes on the chord for `|t| ≥ τ` (no return into the support), then
`chordIntegral F z v = ∫_{-τ}^{τ} F(exp_z(t v)) dt`. -/
theorem chordIntegral_eq_integral_expMap (hF : IsGeodesicFamily g W C S δ T φ P)
    {γ γ' γ'' : ℝ → E3} {r₀ R a b c₀ C' M K : ℝ} {F : E3 → ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C') (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M)
    (hK : DerivLipschitz (metricDeriv g) R K)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b) (ha : a < 0) (hb : 0 < b)
    (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a)
    (hτb : τ ≤ b)
    (hτv : τ * ‖v‖ ≤ ρ) (hNR : ∀ t ∈ Icc a b, τ ≤ |t| → F (γ t) = 0) :
    chordIntegral g (metricDeriv g) r₀ R F z v =
      ∫ t in Ioo (-τ) τ, F (expMap g φ (z, t • v)) := by
  have hsh := fun {t : ℝ} (ht : t ∈ Ioo (-τ) τ) =>
    shellGeodesic_eq_expMap hF hγ hshell h0 h0' hρ hP hτa hτb hτv ht
  subst h0 h0'
  rw [chordIntegral_eq hR hc₀ hC hM hK0 hconv hg hK hγ ha hb hγa hγb,
    intervalIntegral.integral_of_le (by linarith)]
  have hcongr : ∫ t in Ioc a b, F (γ t) =
      ∫ t in Ioc a b,
        (Ioo (-τ) τ).indicator (fun t => F (expMap g φ (γ 0, t • γ' 0))) t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    by_cases htτ : t ∈ Ioo (-τ) τ
    · rw [indicator_of_mem htτ, ← hsh htτ]
    · rw [indicator_of_notMem htτ]
      refine hNR t (Ioc_subset_Icc_self ht) ?_
      by_contra hlt
      exact htτ (abs_lt.1 (not_le.1 hlt))
  rw [hcongr, setIntegral_indicator measurableSet_Ioo]
  have hset : Ioc a b ∩ Ioo (-τ) τ = Ioo (-τ) τ := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  rw [hset]

/-- The antipodal map of the unit sphere. -/
noncomputable def sphereNeg (ω : sphere (0 : E3) 1) : sphere (0 : E3) 1 :=
  ⟨-(ω : E3), by simp⟩

lemma continuous_sphereNeg : Continuous sphereNeg :=
  (continuous_subtype_val.neg).subtype_mk _

lemma measurePreserving_sphereNeg :
    MeasurePreserving sphereNeg (volume : Measure E3).toSphere (volume : Measure E3).toSphere := by
  refine ⟨continuous_sphereNeg.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_sphereNeg.measurable hs,
    Measure.toSphere_apply' volume (continuous_sphereNeg.measurable hs),
    Measure.toSphere_apply' volume hs]
  congr 1
  have : Ioo (0 : ℝ) 1 • ((↑) '' (sphereNeg ⁻¹' s) : Set E3) =
      -(Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, mem_image, mem_preimage, Set.mem_neg]
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨sphereNeg ω, hω, rfl⟩, by simp [sphereNeg]⟩
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨sphereNeg ω, ?_, rfl⟩, ?_⟩
      · rwa [show sphereNeg (sphereNeg ω) = ω by ext1; simp [sphereNeg]]
      · simp [sphereNeg, hx]
  rw [this, Measure.measure_neg]

lemma sphereNeg_sphereNeg (ω : sphere (0 : E3) 1) : sphereNeg (sphereNeg ω) = ω := by
  ext1; simp [sphereNeg]

/-- The antipodal map as a measurable equivalence. -/
noncomputable def sphereNegEquiv : sphere (0 : E3) 1 ≃ᵐ sphere (0 : E3) 1 where
  toFun := sphereNeg
  invFun := sphereNeg
  left_inv := sphereNeg_sphereNeg
  right_inv := sphereNeg_sphereNeg
  measurable_toFun := continuous_sphereNeg.measurable
  measurable_invFun := continuous_sphereNeg.measurable

lemma integral_sphereNeg (G : sphere (0 : E3) 1 → ℝ) :
    ∫ ω, G (sphereNeg ω) ∂(volume : Measure E3).toSphere =
      ∫ ω, G ω ∂(volume : Measure E3).toSphere := by
  have h : MeasurePreserving sphereNegEquiv (volume : Measure E3).toSphere
      (volume : Measure E3).toSphere := measurePreserving_sphereNeg
  exact h.integral_comp' G

/-- The sphere-ray integral of an integrable `k` is integrable in the direction. -/
theorem integrable_sphere_Ioi {k : E3 → ℝ} (hk : Integrable k) :
    Integrable (fun ω : sphere (0 : E3) 1 => ∫ t in Ioi (0 : ℝ), t ^ 2 * k (t • (ω : E3)))
      (volume : Measure E3).toSphere := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
  set G : sphere (0 : E3) 1 × Ioi (0 : ℝ) → ℝ := fun p => k ((p.2 : ℝ) • (p.1 : E3))
  have hG : ∀ x : ({0}ᶜ : Set E3), G (homeomorphUnitSphereProd E3 x) = k x := by
    rintro ⟨x, hx⟩
    have : ‖x‖ ≠ 0 := by simpa using hx
    simp [G, smul_smul, this]
  have hint : Integrable G ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow
      (Module.finrank ℝ E3 - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    simp_rw [Function.comp_def, hG]
    exact (integrableOn_iff_comap_subtypeVal (f := k) (measurableSet_singleton _).compl).1
      hk.integrableOn
  refine hint.integral_prod_left.congr (Eventually.of_forall fun ω => ?_)
  simp only [Measure.volumeIoiPow, G, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a ^ (Module.finrank ℝ E3 - 1)) • k (a • (ω : E3)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt ht) _), smul_eq_mul]
  simp [finrank_euclideanSpace]

/-- The sphere-ray integral over `(0, ρ)` of a bounded measurable `k` is integrable in the
direction. -/
theorem integrable_sphere_Ioo {k : E3 → ℝ} {ρ M : ℝ}
    (hk : AEStronglyMeasurable k (volume.restrict (ball (0 : E3) ρ)))
    (hM : ∀ w ∈ ball (0 : E3) ρ, |k w| ≤ M) :
    Integrable (fun ω : sphere (0 : E3) 1 => ∫ t in Ioo 0 ρ, k (t • (ω : E3)))
      (volume : Measure E3).toSphere := by
  have hrad : IntegrableOn (fun w : E3 => M * (‖w‖ ^ 2)⁻¹) (ball (0 : E3) ρ) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => M * (r ^ 2)⁻¹)]
    refine (integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) ρ) (C := M)
      measure_Ioo_lt_top.ne).congr_fun
      (fun t ht => ?_) measurableSet_Ioo
    have : t ≠ 0 := ht.1.ne'
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    field_simp
  have hint : IntegrableOn (fun w => k w / ‖w‖ ^ 2) (ball (0 : E3) ρ) := by
    simp only [div_eq_mul_inv]
    refine hrad.mono' (hk.mul
      (by fun_prop : Measurable fun w : E3 => (‖w‖ ^ 2)⁻¹).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg ‖w‖))]
    exact mul_le_mul_of_nonneg_right (hM w hw) (inv_nonneg.2 (sq_nonneg ‖w‖))
  refine (integrable_sphere_Ioi ((integrable_indicator_iff measurableSet_ball).2 hint)).congr
    (Eventually.of_forall fun ω => ?_)
  have hω : ‖(ω : E3)‖ = 1 := by simp
  have hI : Ioi (0 : ℝ) ∩ Ioo 0 ρ = Ioo 0 ρ := by
    ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; tauto
  simp only
  rw [← hI, ← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hn : ‖t • (ω : E3)‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht0.le]
  by_cases htρ : t < ρ
  · have hb : t • (ω : E3) ∈ ball (0 : E3) ρ := by simpa [hn] using htρ
    rw [indicator_of_mem hb, indicator_of_mem (show t ∈ Ioo 0 ρ from ⟨ht0, htρ⟩), hn]
    field_simp
  · have hb : t • (ω : E3) ∉ ball (0 : E3) ρ := by simpa [hn] using htρ
    rw [indicator_of_notMem hb,
      indicator_of_notMem fun h => htρ (show t ∈ Ioo 0 ρ from h).2, mul_zero]

/-- **Two sheets of a line integral**: `∫_{-τ}^{τ} H = ∫_0^τ H(t) dt + ∫_0^τ H(-t) dt`. -/
lemma integral_Ioo_symm_eq {H : ℝ → ℝ} (hH : Measurable H) {m : ℝ} (hm : ∀ t, |H t| ≤ m)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ t in Ioo (-τ) τ, H t = (∫ t in Ioo 0 τ, H t) + ∫ t in Ioo 0 τ, H (-t) := by
  have hii : ∀ a b : ℝ, IntervalIntegrable H volume a b := fun a b =>
    (intervalIntegrable_const (c := m)).mono_fun' hH.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hm t)
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hτ,
    ← intervalIntegral.integral_of_le hτ, ← intervalIntegral.integral_add_adjacent_intervals
      (hii (-τ) 0) (hii 0 τ), intervalIntegral.integral_comp_neg, neg_zero, add_comm]


lemma sqrt_metric_le {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {u : E3} (hu : ‖u‖ ≤ 1) : √(B u u) ≤ √‖B‖ := by
  refine Real.sqrt_le_sqrt ((le_abs_self _).trans ?_)
  have h := B.le_opNorm₂ u u
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  calc ‖B‖ * ‖u‖ * ‖u‖ ≤ ‖B‖ * 1 * 1 := by gcongr
    _ = ‖B‖ := by ring

lemma norm_inv_smul_le (w : E3) : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne w 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The weight frozen at the base point `z`, as `#1556`'s change of variables takes it. -/
noncomputable def frozenWeight (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Wl : E3 × E3 × ℝ → ℝ) (z : E3)
    (x : E3 × E3 × ℝ) : ℝ :=
  launchWeight g Wl (z, x.2)

lemma measurable_frozenWeight {Wl : E3 × E3 × ℝ → ℝ} {z : E3}
    (hWm : Measurable fun x : E3 × ℝ => Wl (z, x)) : Measurable (frozenWeight g Wl z) := by
  have hs : Measurable fun x : E3 × E3 × ℝ =>
      √(g z (‖x.2.1‖⁻¹ • x.2.1) (‖x.2.1‖⁻¹ • x.2.1)) := by
    have : Continuous fun u : E3 => g z u u := by fun_prop
    exact (this.measurable.comp (by fun_prop)).sqrt
  exact hs.mul (hWm.comp (measurable_snd.fst.prodMk (hs.mul measurable_snd.snd)))

lemma abs_frozenWeight_le {Wl : E3 × E3 × ℝ → ℝ} {z : E3} {B : ℝ} (hWb : ∀ x, |Wl x| ≤ B)
    (x : E3 × E3 × ℝ) : |frozenWeight g Wl z x| ≤ √‖g z‖ * B := by
  simp only [frozenWeight, launchWeight, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (sqrt_metric_le (norm_inv_smul_le _)) (hWb _) (abs_nonneg _)
    (Real.sqrt_nonneg _)

/-- **One sheet at one base point.** The launch-time sphere-ray integral is integrable in the
direction and equals the kernel integral over `exp_z(B_ρ)`, for bounded weights measurable at
`z`. -/
theorem sheet_eq_kernel {ψ : E3 × E3 → E3} {z : E3} {ρ B m : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, 0 < expJac g φ (z, w))
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψ (z, expMap g φ (z, w)) = w) (hcz : IsCoercive (g z))
    {Wl : E3 × E3 × ℝ → ℝ} (hWm : Measurable fun x : E3 × ℝ => Wl (z, x))
    (hWb : ∀ x, |Wl x| ≤ B) {f : E3 → ℝ} (hfm : Measurable f) (hfb : ∀ y, |f y| ≤ m) :
    Integrable (fun ω : sphere (0 : E3) 1 => ∫ s in Ioo 0 (√(g z ω ω) * ρ),
        Wl (z, (ω : E3), s) * f (expMap g φ (z, s • unitLaunch g z ω)))
      (volume : Measure E3).toSphere ∧
    ∫ ω : sphere (0 : E3) 1, (∫ s in Ioo 0 (√(g z ω ω) * ρ),
        Wl (z, (ω : E3), s) * f (expMap g φ (z, s • unitLaunch g z ω)))
      ∂(volume : Measure E3).toSphere =
    ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
      curvedKernel g φ (launchWeight g Wl) ψ (z, y) * f y := by
  have hpt : ∀ ω : sphere (0 : E3) 1, (∫ s in Ioo 0 (√(g z ω ω) * ρ),
      Wl (z, (ω : E3), s) * f (expMap g φ (z, s • unitLaunch g z ω))) =
      ∫ t in Ioo 0 ρ, frozenWeight g Wl z (z, (ω : E3), t) * f (expMap g φ (z, t • (ω : E3))) :=
    fun ω => integral_Ioo_launch_eq (by simp) hcz Wl (fun y => f (expMap g φ (z, y))) hρ
  have hWm' := measurable_frozenWeight (g := g) hWm
  have hWb' := abs_frozenWeight_le (g := g) (z := z) hWb
  refine ⟨?_, ?_⟩
  · set k : E3 → ℝ := fun w =>
      frozenWeight g Wl z (z, ‖w‖⁻¹ • w, ‖w‖) * f (expMap g φ (z, w))
    have hcont : ContinuousOn (fun w => expMap g φ (z, w)) (ball (0 : E3) ρ) := fun w hw =>
      (hd w hw).continuousAt.continuousWithinAt
    have hk : AEStronglyMeasurable k (volume.restrict (ball (0 : E3) ρ)) := by
      have h1 : Measurable fun w : E3 => frozenWeight g Wl z (z, ‖w‖⁻¹ • w, ‖w‖) :=
        hWm'.comp (by fun_prop)
      exact (h1.aemeasurable.mul (hfm.comp_aemeasurable
        (hcont.aemeasurable measurableSet_ball))).aestronglyMeasurable
    have hkb : ∀ w ∈ ball (0 : E3) ρ, |k w| ≤ √‖g z‖ * B * m := fun w _ => by
      rw [abs_mul]
      exact mul_le_mul (hWb' _) (hfb _) (abs_nonneg _) ((abs_nonneg _).trans (hWb' 0))
    refine (integrable_sphere_Ioo hk hkb).congr (Eventually.of_forall fun ω => ?_)
    simp only
    rw [hpt ω]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hω : ‖(ω : E3)‖ = 1 := by simp
    have hn : ‖t • (ω : E3)‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht.1.le]
    simp only [k, hn, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
  · rw [integral_congr_ae (Eventually.of_forall hpt)]
    exact integral_sphere_ray_eq_curvedKernel hd hJ hinv hWm' hWb' hfm hfb

/-! ## The cap form as a kernel integral -/

/-- A fixed unit vector. -/
noncomputable def e₀ : sphere (0 : E3) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

open Classical in
/-- A point of the unit sphere: `w` itself when `‖w‖ = 1`, else `e₀`. -/
noncomputable def dirOf (w : E3) : sphere (0 : E3) 1 :=
  if h : w ∈ sphere (0 : E3) 1 then ⟨w, h⟩ else e₀

lemma dirOf_coe (ω : sphere (0 : E3) 1) : dirOf (ω : E3) = ω := by
  simp [dirOf]

lemma measurable_dirOf : Measurable dirOf := by
  classical
  exact Measurable.dite (s := sphere (0 : E3) 1)
    (f := fun x : sphere (0 : E3) 1 => (⟨x.1, x.2⟩ : sphere (0 : E3) 1)) measurable_id
    measurable_const isClosed_sphere.measurableSet

/-- `#1541`'s `launch` is `unitLaunch`. -/
lemma launch_eq_unitLaunch (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z w : E3) :
    launch g z w = unitLaunch g z w := rfl

lemma unitLaunch_neg (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z w : E3) :
    unitLaunch g z (-w) = -unitLaunch g z w := by
  simp [unitLaunch]

/-- The forward weight `W⁺(z, ω, s) = W_h(z, ω)` and the backward weight
`W⁻(z, ω, s) = W_h(z, -ω)`. -/
noncomputable def fwdWeight (W : E3 → sphere (0 : E3) 1 → ℝ) (x : E3 × E3 × ℝ) : ℝ :=
  W x.1 (dirOf x.2.1)

/-- The backward weight. -/
noncomputable def bwdWeight (W : E3 → sphere (0 : E3) 1 → ℝ) (x : E3 × E3 × ℝ) : ℝ :=
  W x.1 (dirOf (-x.2.1))

/-- **No return.** Every launch at `z` that the weight sees (`W_h(z, ω) ≠ 0`) lies on a chord of
the shell (`Dg = metricDeriv g`) that runs at least `√(g z ω ω) ρ` in both directions and meets
the support of `F` only for times `|t| < √(g z ω ω) ρ`, i.e. inside `exp_z(B_ρ)`. -/
def NoReturnChords (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (r₀ R : ℝ) (Wh : E3 → sphere (0 : E3) 1 → ℝ)
    (F : E3 → ℝ) (z : E3) (ρ : ℝ) : Prop :=
  ∀ ω : sphere (0 : E3) 1, Wh z ω ≠ 0 → ∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧
    ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b ∧ γ 0 = z ∧
    γ' 0 = launch g z ω ∧ ‖γ a‖ = R ∧ ‖γ b‖ = R ∧
    √(g z ω ω) * ρ ≤ -a ∧ √(g z ω ω) * ρ ≤ b ∧
    ∀ t ∈ Icc a b, √(g z ω ω) * ρ ≤ |t| → F (γ t) = 0

/-- **The inner integral of the cap form at one base point** is the sum of the two kernel
integrals, forward and backward. -/
theorem inner_capForm_eq_kernel (hF : IsGeodesicFamily g W C S δ T φ P) {ψ : E3 × E3 → E3}
    {z : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧
      ψ (z, expMap g φ (z, w)) = w)
    {r₀ R c₀ C' M K : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C') (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M)
    (hK : DerivLipschitz (metricDeriv g) R K) (hshell : outerShell3D r₀ R ⊆ W)
    {Wh : E3 → sphere (0 : E3) 1 → ℝ} {B : ℝ} (hWm : Measurable (Wh z)) (hWb : ∀ z ω, |Wh z ω| ≤ B)
    {F : E3 → ℝ} (hFm : Measurable F) {m : ℝ} (hFb : ∀ y, |F y| ≤ m)
    (hNR : NoReturnChords g r₀ R Wh F z ρ) :
    ∫ ω : sphere (0 : E3) 1, Wh z ω * chordIntegral g (metricDeriv g) r₀ R F z (launch g z ω)
        ∂(volume : Measure E3).toSphere =
      (∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
        curvedKernel g φ (launchWeight g (fwdWeight Wh)) ψ (z, y) * F y) +
      ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
        curvedKernel g φ (launchWeight g (bwdWeight Wh)) ψ (z, y) * F y := by
  have hz0 : (z, (0 : E3)) ∈ P := (hP 0 (mem_ball_self hρ)).1
  have hcz : IsCoercive (g z) := by
    have h := (hF.C_subset (hF.mem_C hz0 hF.zero_mem)).1
    rw [hF.init _ hz0] at h
    exact hF.coercive z h
  have hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w :=
    fun w hw => (hasFDerivAt_expMap_snd hF (p := (z, w)) (hP w hw).1).differentiableAt
  have hJ := fun w hw => (hP w hw).2.1
  have hinv := fun w hw => (hP w hw).2.2
  -- the exponential map, extended by `z` off the ball, is measurable
  classical
  set E : E3 → E3 := (ball (0 : E3) ρ).piecewise (fun w => expMap g φ (z, w)) fun _ => z
  have hEm : Measurable E := ContinuousOn.measurable_piecewise
    (fun w hw => (hd w hw).continuousAt.continuousWithinAt) continuousOn_const
    measurableSet_ball
  have hEb : ∀ w ∈ ball (0 : E3) ρ, E w = expMap g φ (z, w) := fun w hw =>
    piecewise_eq_of_mem _ _ _ hw
  have hsq : ∀ ω : sphere (0 : E3) 1, 0 < √(g z ω ω) := fun ω =>
    sqrt_pos_of_coercive hcz (ω := ω) (by rintro h; simpa [h] using ω.2)
  have hLn : ∀ ω : sphere (0 : E3) 1, ‖unitLaunch g z ω‖ = (√(g z ω ω))⁻¹ := fun ω => by
    rw [unitLaunch, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp
  have hmemb : ∀ ω : sphere (0 : E3) 1, ∀ t, |t| < √(g z ω ω) * ρ →
      t • unitLaunch g z ω ∈ ball (0 : E3) ρ := fun ω t ht => by
    rw [mem_ball_zero_iff, norm_smul, hLn, Real.norm_eq_abs, ← div_eq_mul_inv,
      div_lt_iff₀ (hsq ω), mul_comm]
    exact ht
  -- the chord integral, sheet by sheet
  have hpt : ∀ ω : sphere (0 : E3) 1,
      Wh z ω * chordIntegral g (metricDeriv g) r₀ R F z (launch g z ω) =
        (∫ s in Ioo 0 (√(g z ω ω) * ρ), fwdWeight Wh (z, (ω : E3), s) *
          F (expMap g φ (z, s • unitLaunch g z ω))) +
        ∫ s in Ioo 0 (√(g z (sphereNeg ω) (sphereNeg ω)) * ρ),
          bwdWeight Wh (z, ((sphereNeg ω : sphere (0 : E3) 1) : E3), s) *
          F (expMap g φ (z, s • unitLaunch g z (sphereNeg ω))) := fun ω => by
    by_cases hW0 : Wh z ω = 0
    · have h1 : ∀ s, fwdWeight Wh (z, (ω : E3), s) = 0 := fun s => by
        simp [fwdWeight, dirOf_coe, hW0]
      have h2 : ∀ s, bwdWeight Wh (z, ((sphereNeg ω : sphere (0 : E3) 1) : E3), s) = 0 :=
        fun s => by simp [bwdWeight, sphereNeg, dirOf_coe, hW0]
      simp [hW0, h1, h2]
    obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h0', hγa, hγb, hτa, hτb, hNRω⟩ := hNR ω hW0
    have hτv : √(g z ω ω) * ρ * ‖launch g z ω‖ ≤ ρ := by
      rw [launch_eq_unitLaunch, hLn, mul_right_comm, mul_inv_cancel₀ (hsq ω).ne', one_mul]
    set τ := √(g z ω ω) * ρ
    have hτ0 : 0 ≤ τ := by positivity
    rw [chordIntegral_eq_integral_expMap hF hR hc₀ hC hM hK0 hconv hg hK hγ ha hb hγa hγb hshell
      h0 h0' hρ (fun w hw => (hP w hw).1) hτa hτb hτv hNRω]
    have h1 : ∫ t in Ioo (-τ) τ, F (expMap g φ (z, t • launch g z ω)) =
        ∫ t in Ioo (-τ) τ, F (E (t • unitLaunch g z ω)) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        rw [hEb _ (hmemb ω t (abs_lt.2 ht)), launch_eq_unitLaunch]
    have h2 := integral_Ioo_symm_eq (H := fun t => F (E (t • unitLaunch g z ω)))
      (hFm.comp (hEm.comp (by fun_prop))) (fun t => hFb _) hτ0
    beta_reduce at h2
    rw [h1, h2, mul_add, ← integral_const_mul, ← integral_const_mul]
    have hneg : g z (sphereNeg ω) (sphereNeg ω) = g z ω ω := by simp [sphereNeg]
    rw [hneg]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [hEb _ (hmemb ω t (by rw [abs_of_pos ht.1]; exact ht.2))]
      simp [fwdWeight, dirOf_coe]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hm : (-t) • unitLaunch g z ω ∈ ball (0 : E3) ρ :=
        hmemb ω (-t) (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2)
      rw [hEb _ hm]
      have : (-t) • unitLaunch g z ω = t • unitLaunch g z (sphereNeg ω) := by
        simp [sphereNeg, unitLaunch_neg, neg_smul, smul_neg]
      rw [this]
      simp [bwdWeight, sphereNeg, dirOf_coe]
  have hfwm : Measurable fun x : E3 × ℝ => fwdWeight Wh (z, x) :=
    hWm.comp (measurable_dirOf.comp measurable_fst)
  have hbwm : Measurable fun x : E3 × ℝ => bwdWeight Wh (z, x) :=
    hWm.comp (measurable_dirOf.comp measurable_fst.neg)
  obtain ⟨hI1, hK1⟩ := sheet_eq_kernel (ψ := ψ) hρ.le hd hJ hinv hcz hfwm (fun x => hWb _ _) hFm hFb
  obtain ⟨hI2, hK2⟩ := sheet_eq_kernel (ψ := ψ) hρ.le hd hJ hinv hcz hbwm (fun x => hWb _ _) hFm hFb
  have hI2' : Integrable (fun ω : sphere (0 : E3) 1 =>
      ∫ s in Ioo 0 (√(g z (sphereNeg ω) (sphereNeg ω)) * ρ),
      bwdWeight Wh (z, ((sphereNeg ω : sphere (0 : E3) 1) : E3), s) *
        F (expMap g φ (z, s • unitLaunch g z (sphereNeg ω)))) (volume : Measure E3).toSphere := by
    have h : MeasurePreserving sphereNegEquiv (volume : Measure E3).toSphere
        (volume : Measure E3).toSphere := measurePreserving_sphereNeg
    exact (h.integrable_comp_emb sphereNegEquiv.measurableEmbedding).2 hI2
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hI1 hI2', ← hK1, ← hK2,
    integral_sphereNeg (fun ω => ∫ s in Ioo 0 (√(g z ω ω) * ρ),
      bwdWeight Wh (z, (ω : E3), s) * F (expMap g φ (z, s • unitLaunch g z ω)))]

/-- **The cap form on a small ball is a kernel integral** (`BR-11a-5`, rung 2). For the geodesic
family of a `C³` coercive metric there are `ψ` and `ρ > 0` such that for every `ρ' ≤ ρ / 3`: if `F`
is bounded, measurable and supported in `B(z₀, ρ')`, the slope weights `W_h` are bounded and
measurable in the direction, the chords from each `z` with `F z ≠ 0` do not come back to the support
of `F` after time `3ρ'` (`NoReturnChords`, radius `3ρ'`, which contains the support of `F` seen
from `z`), and the collar bounds of `chordIntegral_eq` hold with `Dg = metricDeriv g`, then
`#1541`'s cap form is
`∫_{B(z₀,ρ')} e^{2D(z)/h} F(z) (∫_{exp_z(B_{3ρ'})} (K⁺_h + K⁻_h)(z, y) F(y) dy) dz`,
with `K^±_h` the kernels of the forward and backward sheets. -/
theorem exists_capForm_eq_kernel (hF : IsGeodesicFamily g W C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) :
    ∃ ψ : E3 × E3 → E3, ∃ ρ > 0, ∀ ρ' ∈ Ioc 0 (ρ / 3),
      ∀ {r₀ R c₀ C' M K : ℝ}, 0 < R → 0 < c₀ → 0 < C' → 0 ≤ M → 0 ≤ K →
      3 / (2 * c₀) * M * R < 1 → CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M →
      DerivLipschitz (metricDeriv g) R K → outerShell3D r₀ R ⊆ W →
      ∀ (x₀ : E3) (d r η h : ℝ) (Wc : ℝ → E3 → sphere (0 : E3) 1 → ℝ) (B : ℝ),
      (∀ z, Measurable (Wc h z)) → (∀ z ω, |Wc h z ω| ≤ B) →
      ∀ (F : E3 → ℝ) (m : ℝ), Measurable F → (∀ y, |F y| ≤ m) →
      (∀ y ∉ ball z₀ ρ', F y = 0) →
      (∀ z ∈ ball z₀ ρ', F z ≠ 0 → NoReturnChords g r₀ R (Wc h) F z (3 * ρ')) →
        capForm g (metricDeriv g) r₀ R x₀ d r η Wc h F =
          ∫ z in ball z₀ ρ', Real.exp (2 * capDepth x₀ d r η z / h) * F z *
            ((∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) (3 * ρ'),
              curvedKernel g φ (launchWeight g (fwdWeight (Wc h))) ψ (z, y) * F y) +
            ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) (3 * ρ'),
              curvedKernel g φ (launchWeight g (bwdWeight (Wc h))) ψ (z, y) * F y) := by
  obtain ⟨V, -, ψ, -, -, -, hψV, U, hU, hUV⟩ := hF.exists_expInv hz
  have hpos : ∀ᶠ p in 𝓝 (z₀, (0 : E3)), 0 < expJac g φ p := by
    have h := (contDiffAt_expJac hF hz).continuousAt
    exact h.eventually (lt_mem_nhds (by rw [expJac_zero hF hz]; exact one_pos))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((Filter.inter_mem hU (hpos.and (hF.isOpen_P.mem_nhds hz))))
  refine ⟨ψ, ρ, hρ, fun ρ' hρ' r₀ R c₀ C' M K hR hc₀ hC hM hK0 hconv hg hK hshell x₀ d r η h Wc B
    hWm hWb F m hFm hFb hFs hNR => ?_⟩
  rw [capForm, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz' : z ∈ ball z₀ ρ'
  · rw [indicator_of_mem hz']
    by_cases hF0 : F z = 0
    · simp [hF0]
    simp only
    congr 1
    refine inner_capForm_eq_kernel hF (by linarith [hρ'.1]) (fun w hw => ?_) hR hc₀ hC hM hK0
      hconv hg hK hshell (hWm z) hWb hFm hFb (hNR z hz' hF0)
    have hm : (z, w) ∈ ball (z₀, (0 : E3)) ρ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.1 hz').trans_le (by linarith [hρ'.2, hρ'.1]),
        by simpa using (mem_ball_zero_iff.1 hw).trans_le (by linarith [hρ'.2])⟩
    exact ⟨(hball hm).2.2, (hball hm).2.1, (hUV _ (hball hm).1).2⟩
  · rw [indicator_of_notMem hz']
    simp [hFs z hz']

end MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
