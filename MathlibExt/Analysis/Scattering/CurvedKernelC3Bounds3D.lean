/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D
public import MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D

/-!
# Third-derivative bounds for the inverse exponential map (B1, `C³` upgrade)

`CurvedKernelUniformCoV3D.exists_uniform_C2` gives one inverse `ψ` of `w ↦ exp_z w` on
`D = {(z, y) : z ∈ U, |y − z| < ρ₁}` with uniform bounds on `Dψ` and `D²ψ`. The box-kernel ray
bounds (rung K2B-4, condition C1 of `HANDOFF_K2B4.md`) need one more derivative: the curve
comparison in box units has a remainder `O(x_j |Δ|³)`, which a `C²` bound cannot give.

For a `C⁴` metric the geodesic flow is `C³` (`GeodesicFlowSmoothDependence3D`), so:

* `contDiffOn_expMap_three`: `(z, w) ↦ exp_z w` is `C³` on the launch set `P`.
* `contDiffAt_of_two_sided_inverse`: a differentiable two-sided local inverse of a `Cⁿ` map is
  `Cⁿ` (the derivative is invertible because both compositions are the identity).
* `exists_uniform_C3` (headline): the SAME `ψ`, `U`, `ρ₁`, `M` as `exists_uniform_C2`, plus: `ψ`
  is `C³` on `{z ∈ U, |y − z| < ρ₁/4}`, `exp` is `C³` on `U × B(0, ρ₁/2)`, and one constant `M₃`
  bounds `‖D³ψ‖` (as `iteratedFDeriv ℝ 3`) on `{z ∈ K, |y − z| ≤ ρ₁/8}` and `‖D³ exp‖` on `K ×
  B̄(0, ρ₁/4)`.

The `C⁴` hypothesis is used exactly once, through `contDiffOn_geodesic_flow_of_le` with `n = 3`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D
open MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D

namespace MathlibExt.Analysis.Scattering.CurvedKernelC3Bounds3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {φ : E3 × E3 → ℝ → E3 × E3}
variable {Ω : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ} {P : Set (E3 × E3)}

/-- **The exponential map of a `C⁴` metric is `C³`** on the launch set. -/
theorem contDiffOn_expMap_three (hF : IsGeodesicFamily g Ω C S δ T φ P)
    (hg4 : ContDiffOn ℝ 4 g Ω) : ContDiffOn ℝ 3 (expMap g φ) P := by
  have hflow := contDiffOn_geodesic_flow_of_le (n := 3) (by norm_num) hF.isOpen_W
    (hg4.of_le (by norm_num)) hF.coercive hF.isOpen_P isOpen_Ioo ordConnected_Ioo hF.zero_mem
    hF.init hF.deriv (fun q hq s hs => (hF.C_subset (hF.mem_C hq hs)).1)
  have hm : ContDiffOn ℝ 3 (fun q : E3 × E3 => (q, (1 : ℝ))) P :=
    contDiffOn_id.prodMk contDiffOn_const
  have h1 : ContDiffOn ℝ 3 (fun q : E3 × E3 => φ q 1) P :=
    ContDiffOn.comp (g := fun z : (E3 × E3) × ℝ => φ z.1 z.2) (t := P ×ˢ Ioo (-T) T)
      (by exact_mod_cast hflow) hm (fun q hq => ⟨hq, hF.Icc_subset ⟨zero_le_one, le_rfl⟩⟩)
  exact (contDiff_fst.comp_contDiffOn h1).congr fun q hq => (hF.flow_one hq).symm

theorem contDiffAt_expPair_three (hF : IsGeodesicFamily g Ω C S δ T φ P)
    (hg4 : ContDiffOn ℝ 4 g Ω) {p : E3 × E3} (hp : p ∈ P) : ContDiffAt ℝ 3 (expPair g φ) p :=
  contDiffAt_fst.prodMk ((contDiffOn_expMap_three hF hg4).contDiffAt (hF.isOpen_P.mem_nhds hp))

/-- **A two-sided local inverse of a `C³` map is `C³`.** If `f (G y) = y` near `a`,
`G (f x) = x` near `G a`, `G` is differentiable at `a` and `f` is `C³` at `G a`, then `G` is `C³`
at `a`. -/
theorem contDiffAt_of_two_sided_inverse {f G : E3 × E3 → E3 × E3} {a : E3 × E3}
    (hf : ContDiffAt ℝ 3 f (G a)) (hG : DifferentiableAt ℝ G a)
    (hright : ∀ᶠ y in 𝓝 a, f (G y) = y) (hleft : ∀ᶠ x in 𝓝 (G a), G (f x) = x) :
    ContDiffAt ℝ 3 G a := by
  have hfa : f (G a) = a := hright.self_of_nhds
  have hfd : DifferentiableAt ℝ f (G a) := hf.differentiableAt (by norm_num)
  have hGd' : DifferentiableAt ℝ G (f (G a)) := by rw [hfa]; exact hG
  -- f ∘ G = id near a, G ∘ f = id near G a
  have h1 : (fderiv ℝ f (G a)).comp (fderiv ℝ G a) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp a hfd hG]
    rw [(show (f ∘ G) =ᶠ[𝓝 a] id from hright).fderiv_eq, fderiv_id]
  have h2 : (fderiv ℝ G a).comp (fderiv ℝ f (G a)) = ContinuousLinearMap.id ℝ _ := by
    have := fderiv_comp (G a) hGd' hfd
    rw [hfa] at this
    rw [← this, (show (G ∘ f) =ᶠ[𝓝 (G a)] id from hleft).fderiv_eq, fderiv_id]
  set e : (E3 × E3) ≃L[ℝ] (E3 × E3) := ContinuousLinearEquiv.equivOfInverse
    (fderiv ℝ f (G a)) (fderiv ℝ G a)
    (fun x => by simpa using congrArg (fun L => L x) h2)
    (fun y => by simpa using congrArg (fun L => L y) h1)
  have he : HasFDerivAt f (e : E3 × E3 →L[ℝ] E3 × E3) (G a) := hfd.hasFDerivAt
  have hloc := hf.to_localInverse he (by norm_num)
  have huniq := (hf.hasStrictFDerivAt he (by norm_num)).localInverse_unique hleft
  rw [hfa] at hloc huniq
  exact hloc.congr_of_eventuallyEq huniq

/-- The third derivative of a `C³` map on an open set is continuous there. -/
theorem cont3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 × E3 → F}
    {s : Set (E3 × E3)} (hf : ContDiffOn ℝ 3 f s) (hs : IsOpen s) :
    ContinuousOn (fun p => iteratedFDeriv ℝ 3 f p) s :=
  (hf.continuousOn_iteratedFDerivWithin (m := 3) le_rfl hs.uniqueDiffOn).congr
    fun _ hp => (iteratedFDerivWithin_of_isOpen 3 hs hp).symm

/-- **S1-C3: the uniform inverse of `exists_uniform_C2` is `C³` with a uniform `‖D³ψ‖` bound**,
for a `C⁴` metric. -/
theorem exists_uniform_C3 (hF : IsGeodesicFamily g Ω C S δ T φ P) (hg4 : ContDiffOn ℝ 4 g Ω)
    {K : Set E3} (hK : IsCompact K) (hKP : ∀ z ∈ K, (z, (0 : E3)) ∈ P) :
    ∃ U : Set E3, IsOpen U ∧ K ⊆ U ∧ ∃ ρ₁ > 0, ∃ ψ : E3 × E3 → E3, ∃ M ≥ 0, Measurable ψ ∧
      (∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 ρ₁ →
        ContDiffAt ℝ 2 ψ p ∧ ‖fderiv ℝ ψ p‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ψ) p‖ ≤ M ∧
        (p.1, ψ p) ∈ P ∧ expMap g φ (p.1, ψ p) = p.2 ∧
        ‖ψ p - (p.2 - p.1)‖ ≤ M * ‖p.2 - p.1‖ ^ 2 ∧ ‖ψ p‖ ≤ 2 * ‖p.2 - p.1‖) ∧
      (∀ z ∈ U, ∀ w ∈ ball (0 : E3) (ρ₁ / 2), (z, w) ∈ P ∧ 1 / 2 < expJac g φ (z, w) ∧
        expMap g φ (z, w) ∈ ball z ρ₁ ∧ ψ (z, expMap g φ (z, w)) = w) ∧
      ∃ M₃ ≥ 0,
      (∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 (ρ₁ / 4) → ContDiffAt ℝ 3 ψ p) ∧
      (∀ p : E3 × E3, p.1 ∈ K → p.2 ∈ closedBall p.1 (ρ₁ / 8) →
        ‖iteratedFDeriv ℝ 3 ψ p‖ ≤ M₃) ∧
      (∀ z ∈ U, ∀ w ∈ ball (0 : E3) (ρ₁ / 2), ContDiffAt ℝ 3 (expMap g φ) (z, w)) ∧
      (∀ z ∈ K, ∀ w ∈ closedBall (0 : E3) (ρ₁ / 4),
        ‖iteratedFDeriv ℝ 3 (expMap g φ) (z, w)‖ ≤ M₃) := by
  obtain ⟨U, hUo, hKU, ρ₁, hρ₁, ψ, M, hM, hψm, hD, hL⟩ := exists_uniform_C2 hF hK hKP
  have hexp3 := contDiffOn_expMap_three hF hg4
  -- ψ is C³ on D₃
  set D₃ : Set (E3 × E3) := {p | p.1 ∈ U ∧ p.2 ∈ ball p.1 (ρ₁ / 4)}
  have hD₃o : IsOpen D₃ := (hUo.preimage continuous_fst).inter
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const)
  set D : Set (E3 × E3) := {p | p.1 ∈ U ∧ p.2 ∈ ball p.1 ρ₁}
  have hDo : IsOpen D := (hUo.preimage continuous_fst).inter
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const)
  set L : Set (E3 × E3) := U ×ˢ ball (0 : E3) (ρ₁ / 2)
  have hLo : IsOpen L := hUo.prod isOpen_ball
  have hψ3 : ∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 (ρ₁ / 4) → ContDiffAt ℝ 3 ψ p := by
    intro p h1 h2
    have h2' : p.2 ∈ ball p.1 ρ₁ := ball_subset_ball (by linarith) h2
    obtain ⟨hc2, -, -, hP, -, -, h2b⟩ := hD p h1 h2'
    set Ψ : E3 × E3 → E3 × E3 := fun q => (q.1, ψ q)
    have hΨp : Ψ p ∈ L := by
      refine ⟨h1, ?_⟩
      rw [mem_ball_zero_iff]
      have : ‖p.2 - p.1‖ < ρ₁ / 4 := by rw [← dist_eq_norm]; exact h2
      exact h2b.trans_lt (by linarith)
    have hright : ∀ᶠ q in 𝓝 p, expPair g φ (Ψ q) = q := by
      filter_upwards [hDo.mem_nhds ⟨h1, h2'⟩] with q hq
      obtain ⟨-, -, -, -, hexp, -, -⟩ := hD q hq.1 hq.2
      simp [Ψ, expPair, hexp]
    have hleft : ∀ᶠ x in 𝓝 (Ψ p), Ψ (expPair g φ x) = x := by
      filter_upwards [hLo.mem_nhds hΨp] with x hx
      have := (hL x.1 hx.1 x.2 hx.2).2.2.2
      simp only [Ψ, expPair, this]
    have hΨd : DifferentiableAt ℝ Ψ p :=
      (contDiffAt_fst.prodMk hc2).differentiableAt (by norm_num)
    have hΨ3 := contDiffAt_of_two_sided_inverse (contDiffAt_expPair_three hF hg4 hP) hΨd
      hright hleft
    exact contDiffAt_snd.comp p hΨ3
  -- the compact sets
  set Kc : Set (E3 × E3) := (fun q : E3 × E3 => (q.1, q.1 + q.2)) '' (K ×ˢ closedBall 0 (ρ₁ / 8))
  have hKc : IsCompact Kc := (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hKcD : Kc ⊆ D₃ := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine ⟨hKU hq1, ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall_zero_iff] at hq2
    linarith
  have hD3on : ContDiffOn ℝ 3 ψ D₃ := fun p hp => (hψ3 p hp.1 hp.2).contDiffWithinAt
  have hb3 : ∃ M', ∀ p ∈ Kc, ‖iteratedFDeriv ℝ 3 ψ p‖ ≤ M' :=
    hKc.exists_bound_of_continuousOn ((cont3 hD3on hD₃o).mono hKcD)
  set Ke : Set (E3 × E3) := K ×ˢ closedBall 0 (ρ₁ / 4)
  have hKe : IsCompact Ke := hK.prod (isCompact_closedBall _ _)
  have hKeP : Ke ⊆ P := fun q hq => (hL q.1 (hKU hq.1) q.2 (by
    have := hq.2; rw [mem_closedBall_zero_iff] at this
    rw [mem_ball_zero_iff]; linarith)).1
  have hbe : ∃ M', ∀ p ∈ Ke, ‖iteratedFDeriv ℝ 3 (expMap g φ) p‖ ≤ M' :=
    hKe.exists_bound_of_continuousOn ((cont3 hexp3 hF.isOpen_P).mono hKeP)
  obtain ⟨Mψ, hMψ⟩ := hb3
  obtain ⟨Me, hMe⟩ := hbe
  refine ⟨U, hUo, hKU, ρ₁, hρ₁, ψ, M, hM, hψm, hD, hL, max (max Mψ Me) 0, le_max_right _ _,
    hψ3, fun p h1 h2 => ?_, fun z hz w hw => ?_, fun z hz w hw => ?_⟩
  · have hpK : p ∈ Kc := ⟨(p.1, p.2 - p.1), ⟨h1, by
      rw [mem_closedBall, dist_eq_norm] at h2; simpa using h2⟩, by simp⟩
    exact (hMψ p hpK).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hexp3.contDiffAt (hF.isOpen_P.mem_nhds (hL z hz w hw).1)
  · exact (hMe (z, w) ⟨hz, hw⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

end MathlibExt.Analysis.Scattering.CurvedKernelC3Bounds3D
