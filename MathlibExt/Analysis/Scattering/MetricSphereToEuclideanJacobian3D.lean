/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D

/-!
# The metric sphere and the Euclidean sphere of launches (`BR-11a-5`, rung 1)

`#1541`'s cap form launches the geodesic at `z` in direction `w ∈ S²` with the `g`-unit velocity
`launch g z w = (√(g z w w))⁻¹ • w`. This is a positive multiple of `w`, so the map from
`g`-unit launches to Euclidean directions `ω = v / ‖v‖` is the identity of `S²`: its Jacobian is
`1`. This is the Jacobian for the measure `#1541` uses, the Euclidean `dω`
(`volume.toSphere`). Against the `g`-unit sphere with its Liouville measure (as in
Stefanov-Uhlmann and Uhlmann-Vasy), the map `ω ↦ ω / |ω|_g` has Jacobian
`√(det g(z)) · |ω|_g⁻³`, which is not computed here: a later rung that quotes their operator puts
that factor into the weight. With `dω`, the metric enters only through the speed. This file
proves:

* `flow_smul`: flow homogeneity, `φ (z, c v) t = (γ_{z,v}(c t), c γ'_{z,v}(c t))`;
* `fst_flow_eq_expMap`: positions along the family are `exp_z(s v)`;
* `integral_Ioo_launch_eq`: the ray integral in launch time `s` is the ray integral in Euclidean
  time `t = s / √(g z ω ω)` against `launchWeight g W (z, ω, t) = √(g z ω ω) W(z, ω, √(g z ω ω) t)`;
* `exists_curvedKernel_split_cov_launch`: with `#1556`, the launch-time sphere-ray integral is a
  spatial kernel integral over `exp_z(B_ρ)`, uniformly for `z` near `z₀`.

## Scope

`unitLaunch` is `#1541`'s `launch`, restated here because `#1541` sits on another stack; the two
are identified when the stacks meet (rung 2). Not here (rung 2): the bridge from `#1541`'s
`chordIntegral` (the whole chord to `S_R`, with a separate `Dg`) to this local family, which needs
`Dg = metricDeriv g` and a no-return hypothesis, and the assembly of `capForm` as
`∬ e^{2D/h} K_h F F`. The weight hypotheses are stated on `launchWeight g Wl` itself, in the form
`#1556` takes them.

## References

* P. Stefanov, G. Uhlmann, *Stability estimates for the X-ray transform of tensor fields and
  boundary rigidity*, Duke Math. J. 123 (2004), no. 3, 445-467,
  doi:10.1215/S0012-7094-04-12332-2 (kernel of the normal operator).
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- The phase-space rescaling `(x, u) ↦ (x, c u)`. -/
noncomputable def scaleVel (c : ℝ) : (E3 × E3) →L[ℝ] (E3 × E3) :=
  (ContinuousLinearMap.id ℝ E3).prodMap (c • ContinuousLinearMap.id ℝ E3)

lemma scaleVel_apply (c : ℝ) (p : E3 × E3) : scaleVel c p = (p.1, c • p.2) := rfl

/-- **Flow homogeneity.** Launching with velocity `c v` runs the same geodesic `c` times as fast:
`φ (z, c v) t = (γ_{z,v}(c t), c γ'_{z,v}(c t))`. ODE uniqueness, with the geodesic field
Lipschitz on the compact union of the two curves (it is `C²` on `W × E3`) and `christoffel_smul`. -/
theorem flow_smul (hF : IsGeodesicFamily g W C S δ T φ P) {z v : E3} {c : ℝ}
    (hq : (z, v) ∈ P) (hcq : (z, c • v) ∈ P) {t : ℝ} (ht : t ∈ Ioo (-T) T)
    (hct : c * t ∈ Ioo (-T) T) :
    φ (z, c • v) t = scaleVel c (φ (z, v) (c * t)) := by
  -- a window `[-b, b]` that both curves live on
  have hev : ∀ᶠ b in 𝓝 |t|, b < T ∧ |c| * b < T := by
    have h1 : |t| < T := abs_lt.2 ht
    have h2 : |c| * |t| < T := by rw [← abs_mul]; exact abs_lt.2 hct
    exact (eventually_lt_nhds h1).and
      ((continuous_const.mul continuous_id).continuousAt.eventually (eventually_lt_nhds h2))
  obtain ⟨b, ⟨hbT, hcb⟩, htb⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds hev).and
      (self_mem_nhdsWithin (s := Ioi |t|))).exists
  have hb0 : 0 ≤ b := (abs_nonneg t).trans (le_of_lt htb)
  have hI : ∀ s ∈ Icc (-b) b, s ∈ Ioo (-T) T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcI : ∀ s ∈ Icc (-b) b, c * s ∈ Ioo (-T) T := fun s hs => by
    have : |c * s| ≤ |c| * b := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 hs) (abs_nonneg c)
    exact abs_lt.1 (this.trans_lt hcb)
  set f : ℝ → E3 × E3 := φ (z, c • v)
  set k : ℝ → E3 × E3 := fun s => scaleVel c (φ (z, v) (c * s))
  have hΦ : ∀ s ∈ Icc (-b) b, HasDerivAt (fun s => φ (z, v) (c * s))
      (c • geodesicField g (metricDeriv g) (φ (z, v) (c * s))) s := fun s hs =>
    (hF.deriv _ hq _ (hcI s hs)).scomp s ((hasDerivAt_id s).const_mul c |>.congr_deriv
      (by simp))
  have hW : ∀ s ∈ Icc (-b) b, (φ (z, v) (c * s)).1 ∈ W := fun s hs =>
    (hF.C_subset (hF.mem_C hq (hcI s hs))).1
  have hk : ∀ s ∈ Icc (-b) b, HasDerivAt k (geodesicField g (metricDeriv g) (k s)) s :=
    fun s hs => by
      have := (scaleVel c).hasFDerivAt.comp_hasDerivAt s (hΦ s hs)
      refine (this.congr_deriv ?_ : HasDerivAt k _ s)
      simp only [k, scaleVel_apply, geodesicField, Prod.smul_fst, Prod.smul_snd,
        christoffel_smul (hF.coercive _ (hW s hs)), smul_smul, sq]
  have hf : ∀ s ∈ Icc (-b) b, HasDerivAt f (geodesicField g (metricDeriv g) (f s)) s :=
    fun s hs => hF.deriv _ hcq s (hI s hs)
  -- the field is Lipschitz on the compact union of the two images
  set K : Set (E3 × E3) := f '' Icc (-b) b ∪ k '' Icc (-b) b
  have hKc : IsCompact K := by
    have hI' : IsCompact (Icc (-b) b) := isCompact_Icc
    exact (hI'.image_of_continuousOn fun s hs => (hf s hs).continuousAt.continuousWithinAt).union
      (hI'.image_of_continuousOn fun s hs => (hk s hs).continuousAt.continuousWithinAt)
  have hKW : K ⊆ W ×ˢ univ := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hF.C_subset (hF.mem_C hcq (hI s hs))
    · exact ⟨hW s hs, trivial⟩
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
  have key := ODE_solution_unique_of_mem_Ioo (v := fun _ => geodesicField g (metricDeriv g))
    (s := fun _ => K) (K := L) (a := -b) (b := b) (t₀ := 0) (fun _ _ => hL)
    ⟨by linarith [abs_nonneg t, (htb : |t| < b)], by linarith [abs_nonneg t, (htb : |t| < b)]⟩
    (fun s hs => ⟨hf s (hmem s hs), Or.inl ⟨s, hmem s hs, rfl⟩⟩)
    (fun s hs => ⟨hk s (hmem s hs), Or.inr ⟨s, hmem s hs, rfl⟩⟩)
    (by simp [f, k, hF.init _ hcq, hF.init _ hq, scaleVel_apply])
  have htb' : |t| < b := htb
  exact key ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Positions along the family are values of the exponential map: `γ_{z,v}(s) = exp_z(s v)`. -/
theorem fst_flow_eq_expMap (hF : IsGeodesicFamily g W C S δ T φ P) {z v : E3} {s : ℝ}
    (hq : (z, v) ∈ P) (hsq : (z, s • v) ∈ P) (hs : s ∈ Ioo (-T) T) :
    (φ (z, v) s).1 = expMap g φ (z, s • v) := by
  have h := flow_smul hF hq hsq ⟨by linarith [hF.one_lt], hF.one_lt⟩ (by rw [mul_one]; exact hs)
  rw [← hF.flow_one hsq, h, mul_one, scaleVel_apply]

/-- The unit-speed launch of `#1541`: `launch g z w = (√(g z w w))⁻¹ • w`. -/
noncomputable def unitLaunch (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z w : E3) : E3 :=
  (√(g z w w))⁻¹ • w

/-- The weight in Euclidean ray time: `√(g z ω̂ ω̂) · W(z, ω, √(g z ω̂ ω̂) t)`, `ω̂ = ω / |ω|`. -/
noncomputable def launchWeight (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (W : E3 × E3 × ℝ → ℝ)
    (x : E3 × E3 × ℝ) : ℝ :=
  √(g x.1 (‖x.2.1‖⁻¹ • x.2.1) (‖x.2.1‖⁻¹ • x.2.1)) *
    W (x.1, x.2.1, √(g x.1 (‖x.2.1‖⁻¹ • x.2.1) (‖x.2.1‖⁻¹ • x.2.1)) * x.2.2)

lemma sqrt_pos_of_coercive {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hB : IsCoercive B) {ω : E3}
    (hω : ω ≠ 0) : 0 < √(B ω ω) := by
  obtain ⟨c, hc, h⟩ := hB
  exact Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) (h ω))

/-- **The metric sphere is the Euclidean sphere, at another speed.** The direction of the launch
is `ω` itself (Jacobian `1`), and the ray integral in launch time `s` is the ray integral in
Euclidean time `t = s / √(g z ω ω)` against `launchWeight`. -/
theorem integral_Ioo_launch_eq {z ω : E3} (hω : ‖ω‖ = 1) (hg : IsCoercive (g z))
    (W : E3 × E3 × ℝ → ℝ) (F : E3 → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ s in Ioo 0 (√(g z ω ω) * ρ), W (z, ω, s) * F (s • unitLaunch g z ω) =
      ∫ t in Ioo 0 ρ, launchWeight g W (z, ω, t) * F (t • ω) := by
  have ha := sqrt_pos_of_coercive hg (ω := ω) (by rintro rfl; simp at hω)
  have hn : ‖ω‖⁻¹ • ω = ω := by rw [hω, inv_one, one_smul]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_of_le hρ]
  have h := intervalIntegral.integral_comp_mul_left
    (fun s => W (z, ω, s) * F (s • unitLaunch g z ω)) (a := 0) (b := ρ) ha.ne'
  simp only [mul_zero] at h
  rw [eq_inv_smul_iff₀ ha.ne'] at h
  rw [← h, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [launchWeight, hn, unitLaunch, smul_smul, smul_eq_mul]
  rw [mul_comm _ t, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one, mul_assoc]

/-- **The kernel form of the launch-time sphere-ray integral** (`BR-11a-5`, rung 1). Everything
of `exists_curvedKernel_split_cov` for the weight `launchWeight g Wl`, and the ray integral in
launch time: for `z` near `z₀` and bounded measurable `f`,
`∫_{S²} ∫_0^{√(g z ω ω) ρ} Wl(z, ω, s) f(exp_z(s · launch ω)) ds dω`
`= ∫_{exp_z(B_ρ)} K(z, y) f(y) dy`
with `K = curvedKernel` of `launchWeight g Wl`. The direction map of the launch is the identity;
the metric enters through the speed factor `√(g z ω ω)` in the weight and in its time argument. -/
theorem exists_curvedKernel_split_cov_launch (hF : IsGeodesicFamily g W C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) {Wl : E3 × E3 × ℝ → ℝ}
    (hW : ∀ ω : E3, ‖ω‖ = 1 → ContDiffAt ℝ 2 (launchWeight g Wl) (z₀, ω, 0))
    (hWm : Measurable (launchWeight g Wl)) {B : ℝ} (hWb : ∀ x, |launchWeight g Wl x| ≤ B) :
    ∃ V : Set (E3 × E3), IsOpen V ∧ (z₀, z₀) ∈ V ∧ ∃ ψ : E3 × E3 → E3, ∃ Cq C₀ C₁ : ℝ,
      0 ≤ Cq ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ContDiffOn ℝ 2 ψ V ∧
      (∀ p ∈ V, (p.1, ψ p) ∈ P ∧ expMap g φ (p.1, ψ p) = p.2 ∧
        ‖ψ p - (p.2 - p.1)‖ ≤ Cq * ‖p.2 - p.1‖ ^ 2) ∧
      (∀ p ∈ V, p.1 ≠ p.2 → ψ p ≠ 0 ∧ 0 < expJac g φ (p.1, ψ p) ∧
        curvedKernel g φ (launchWeight g Wl) ψ p =
          launchWeight g Wl (p.1, ‖p.2 - p.1‖⁻¹ • (p.2 - p.1), 0) * (‖p.2 - p.1‖ ^ 2)⁻¹ +
            cDiag g φ (launchWeight g Wl) ψ p * (‖p.2 - p.1‖ ^ 2)⁻¹ ∧
        |cDiag g φ (launchWeight g Wl) ψ p| ≤ C₀ * ‖p.2 - p.1‖ ∧
        ContDiffAt ℝ 1 (cDiag g φ (launchWeight g Wl) ψ) p ∧
        ‖fderiv ℝ (cDiag g φ (launchWeight g Wl) ψ) p‖ ≤ C₁) ∧
      ∃ ρ > 0, ∀ z ∈ ball z₀ ρ,
        (∀ w ∈ ball (0 : E3) ρ, (z, expMap g φ (z, w)) ∈ V ∧ ψ (z, expMap g φ (z, w)) = w) ∧
        ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
          ∫ ω : sphere (0 : E3) 1,
              (∫ s in Ioo 0 (√(g z ω ω) * ρ),
                Wl (z, (ω : E3), s) * f (expMap g φ (z, s • unitLaunch g z ω)))
            ∂(volume : Measure E3).toSphere =
          ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
            curvedKernel g φ (launchWeight g Wl) ψ (z, y) * f y := by
  obtain ⟨V, hVo, hVz, ψ, Cq, C₀, C₁, hCq, hC₀, hC₁, hψ, hψV, hsplit, ρ, hρ, hcov⟩ :=
    exists_curvedKernel_split_cov hF hz hW hWm hWb
  refine ⟨V, hVo, hVz, ψ, Cq, C₀, C₁, hCq, hC₀, hC₁, hψ, hψV, hsplit, ρ, hρ, fun z hz' => ?_⟩
  obtain ⟨hinv, hint⟩ := hcov z hz'
  refine ⟨hinv, fun f hfm hfb => ?_⟩
  have hz0 : (z, (0 : E3)) ∈ P := by
    obtain ⟨hV0, hψ0⟩ := hinv 0 (mem_ball_self hρ)
    simpa [hψ0] using (hψV _ hV0).1
  have hcz : IsCoercive (g z) := by
    have h := (hF.C_subset (hF.mem_C hz0 hF.zero_mem)).1
    rw [hF.init _ hz0] at h
    exact hF.coercive z h
  rw [← hint f hfm hfb]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact integral_Ioo_launch_eq (by simp) hcz Wl (fun y => f (expMap g φ (z, y))) hρ.le

end MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
