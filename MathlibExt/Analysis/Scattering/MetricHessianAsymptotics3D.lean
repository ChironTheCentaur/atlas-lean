/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricDistanceHessian3D
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Yi's Lemma 3.1: the boundary Hessian of the distance at short range (BR3, rung 1c)

PARTIAL. This file builds the chart near the diagonal: `Ψ(y, ξ) = (y, exp_y ξ)` is a local
diffeomorphism at `(p, 0)`, and off the diagonal the polar radius is `r_y(x) = N(y, ψ₂(y, x))` for
its local inverse `ψ`. The asymptotics `s ∂²_a r_{q(a)}(x(s)) → |u|²_g − ⟨θ, u⟩²` come next.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section Diagonal

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

lemma contDiff_lowFlow_fst_joint (n : ℕ) :
    ContDiff ℝ n (fun q : Ed d × Ed d => (lowFlow hG hR 1 q).1) := by
  have h := hamFlow_contDiff (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) n
  exact contDiff_fst.comp (h.comp (contDiff_id.prodMk contDiff_const))

/-- **Uniform low-energy representation.** For `ρ < R` there is `δ > 0` with
`exp_y ξ = x_low(1; y, ξ)` whenever `‖y‖ < ρ` and `N(y, ξ) < δ`. -/
lemma exists_metricExp_eq_lowFlow {ρ : ℝ} (hρ : ρ < R) :
    ∃ δ > 0, ∀ y ξ : Ed d, ‖y‖ < ρ → metricNorm G y ξ < δ →
      metricExp hG hR y ξ = (lowFlow hG hR 1 (y, ξ)).1 := by
  obtain ⟨M, hM0, hM⟩ := exists_metricFlow_speed_bound hG hR
  set δ := min (1 / 2 : ℝ) ((R - ρ) / (M + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  refine ⟨δ, hδ, fun y ξ hy hξN => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; rw [metricExp_zero, lowFlow_zero_momentum]
  refine metricExp_eq_lowFlow hG hR hξ (hξN.le.trans (min_le_left _ _)) fun s hs => ?_
  have h := hM (y, metricDir G y ξ) s hs.1
  have hsδ : s ≤ δ := hs.2.trans hξN.le
  have hδ2 : δ * (M + 1) ≤ R - ρ := by
    have := min_le_right (1 / 2 : ℝ) ((R - ρ) / (M + 1))
    rwa [le_div_iff₀ (by linarith)] at this
  calc ‖(metricFlow hG hR s (y, metricDir G y ξ)).1‖
      = ‖((metricFlow hG hR s (y, metricDir G y ξ)).1 - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖(metricFlow hG hR s (y, metricDir G y ξ)).1 - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ M * s + ‖y‖ := by gcongr
    _ ≤ R := by nlinarith

include hG in
lemma continuous_metricNorm_joint :
    Continuous (fun q : Ed d × Ed d => metricNorm G q.1 q.2) :=
  Real.continuous_sqrt.comp (contDiff_inner_cometric_joint hG).continuous

/-- `(y, ξ) ↦ exp_y ξ` is `C^n` at `(p, 0)`, `‖p‖ < R`. -/
lemma contDiffAt_metricExp_joint_zero {p : Ed d} (hp : ‖p‖ < R) (n : ℕ) :
    ContDiffAt ℝ n (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) (p, 0) := by
  obtain ⟨δ, hδ, hE⟩ := exists_metricExp_eq_lowFlow hG hR (ρ := (‖p‖ + R) / 2) (by linarith)
  refine (contDiff_lowFlow_fst_joint hG hR n).contDiffAt.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ q : Ed d × Ed d in 𝓝 (p, 0), ‖q.1‖ < (‖p‖ + R) / 2 :=
    (continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
      (by simp only [comp_apply]; linarith)
  have h2 : ∀ᶠ q : Ed d × Ed d in 𝓝 (p, 0), metricNorm G q.1 q.2 < δ :=
    (continuous_metricNorm_joint hG).continuousAt.eventually_lt continuousAt_const
      (by simpa using hδ)
  filter_upwards [h1, h2] with q hq1 hq2
  exact hE q.1 q.2 hq1 hq2

/-- **`DΨ(p, 0)` is invertible**: `DΨ(p, 0)(u, w) = (u, u + G p w)`. -/
lemma exists_equiv_hasFDerivAt_metricExpPair_zero {p : Ed d} (hp : ‖p‖ < R) :
    ∃ e : (Ed d × Ed d) ≃L[ℝ] (Ed d × Ed d),
      HasFDerivAt (metricExpPair hG hR) (e : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) (p, 0) ∧
      ∀ u w, e (u, w) = (u, u + G p w) := by
  set E' := fderiv ℝ (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) (p, 0)
  have hE : HasFDerivAt (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) E' (p, 0) :=
    ((contDiffAt_metricExp_joint_zero hG hR hp 1).differentiableAt one_ne_zero).hasFDerivAt
  have hL : HasFDerivAt (metricExpPair hG hR)
      ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod E') (p, 0) := hasFDerivAt_fst.prodMk hE
  have hcomp := HasFDerivAt.comp (g := fun q : Ed d × Ed d => metricExp hG hR q.1 q.2)
    (f := fun v : Ed d => (p, v)) (0 : Ed d) hE (hasFDerivAt_prodMk_right p 0)
  have hB : G p = E'.comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)) := by
    rw [← fderiv_metricExp_zero hG hR hp]; exact hcomp.fderiv
  have hcomp2 := HasFDerivAt.comp (g := fun q : Ed d × Ed d => metricExp hG hR q.1 q.2)
    (f := fun y : Ed d => (y, (0 : Ed d))) p hE (hasFDerivAt_prodMk_left p 0)
  have hid : (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) ∘ (fun y : Ed d => (y, (0 : Ed d)))
      = id := by funext y; simp [metricExp_zero]
  have hA : E'.comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)) = ContinuousLinearMap.id ℝ (Ed d) := by
    have h2 := hcomp2.fderiv
    rw [hid, fderiv_id] at h2
    exact h2.symm
  have hval : ∀ u w, E' (u, w) = u + G p w := by
    intro u w
    have h1 : E' (u, w) = E' (u, 0) + E' (0, w) := by rw [← map_add]; simp
    have h2 : E' (u, 0) = u := by
      have := congrArg (fun T : Ed d →L[ℝ] Ed d => T u) hA; simpa using this
    have h3 : E' (0, w) = G p w := by
      have := congrArg (fun T : Ed d →L[ℝ] Ed d => T w) hB; simpa using this.symm
    rw [h1, h2, h3]
  set L := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod E'
  have hLv : ∀ u w, L (u, w) = (u, u + G p w) := fun u w => by simp [L, hval]
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ⟨u, w⟩ hw => ?_
    rw [hLv] at hw
    simp only [Prod.mk_eq_zero] at hw
    obtain ⟨rfl, h2⟩ := hw
    rw [zero_add] at h2
    have : w = 0 := injective_cometric hG p (by rw [h2, map_zero])
    rw [this]; rfl
  have hsurjL : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : (Ed d × Ed d) →ₗ[ℝ] (Ed d × Ed d)))).1 hinj
  set e := (LinearEquiv.ofBijective (L : (Ed d × Ed d) →ₗ[ℝ] (Ed d × Ed d))
    ⟨hinj, hsurjL⟩).toContinuousLinearEquiv
  have he : (e : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) = L := ContinuousLinearMap.ext fun w => rfl
  refine ⟨e, by rw [he]; exact hL, fun u w => ?_⟩
  change L (u, w) = _
  exact hLv u w

/-- **Chart at the diagonal.** On a simple `U ∋ p`, the local inverse `ψ` of `Ψ` at `(p, 0)` is
`C^n` at `(p, p)` with derivative `e⁻¹`, `e(u, w) = (u, u + G p w)`; near `(p, p)` it keeps the base
point, inverts `exp`, and off the diagonal gives the polar radius: `r_y(x) = N(y, ψ₂(y, x))`. -/
theorem exists_diagChart {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p : Ed d} (hp : p ∈ U)
    (n : ℕ) (hn : n ≠ 0) :
    ∃ ψ : Ed d × Ed d → Ed d × Ed d, ContDiffAt ℝ n ψ (p, p) ∧ ψ (p, p) = (p, 0) ∧
      (∃ e : (Ed d × Ed d) ≃L[ℝ] (Ed d × Ed d),
        HasFDerivAt ψ (e.symm : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) (p, p) ∧
        ∀ u w, e (u, w) = (u, u + G p w)) ∧
      ∀ᶠ y in 𝓝 (p, p), (ψ y).1 = y.1 ∧ metricExp hG hR (ψ y).1 (ψ y).2 = y.2 ∧
        (y.2 ≠ y.1 → metricPolarCalib hG hR U y.1 y.2 = metricNorm G y.1 (ψ y).2) := by
  have hpR := norm_lt_of_mem_open_subset hR hU.isOpen hU.subset_ball hp
  have hΨc : ContDiffAt ℝ n (metricExpPair hG hR) (p, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_metricExp_joint_zero hG hR hpR n)
  obtain ⟨e, he, hev⟩ := exists_equiv_hasFDerivAt_metricExpPair_zero hG hR hpR
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hs := hΨc.hasStrictFDerivAt he hn'
  have hΨ0 : metricExpPair hG hR (p, 0) = (p, p) := by simp [metricExpPair, metricExp_zero]
  set ψ := hΨc.localInverse he hn'
  have hψc : ContDiffAt ℝ n ψ (p, p) := hΨ0 ▸ hΨc.to_localInverse he hn'
  have hψq : ψ (p, p) = (p, 0) := hΨ0 ▸ hΨc.localInverse_apply_image he hn'
  have hψd : HasFDerivAt ψ (e.symm : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) (p, p) :=
    hΨ0 ▸ hs.to_localInverse.hasFDerivAt
  have hright : ∀ᶠ y in 𝓝 (p, p), metricExpPair hG hR (ψ y) = y :=
    hΨ0 ▸ hs.eventually_right_inverse
  -- the tube on which the low-energy segment stays in `U`
  set ρ := (‖p‖ + R) / 2
  obtain ⟨δ, hδ, hE⟩ := exists_metricExp_eq_lowFlow hG hR (ρ := ρ) (by simp only [ρ]; linarith)
  set T : Set (Ed d × Ed d) := {q | ‖q.1‖ < ρ} ∩ {q | metricNorm G q.1 q.2 < δ} ∩
    {q | ∀ l ∈ Icc (0 : ℝ) 1, (lowFlow hG hR 1 (q.1, l • q.2)).1 ∈ U}
  have hT : IsOpen T := by
    refine ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_metricNorm_joint hG) continuous_const)).inter ?_
    have hc : Continuous fun z : (Ed d × Ed d) × ℝ => (lowFlow hG hR 1 (z.1.1, z.2 • z.1.2)).1 :=
      (contDiff_lowFlow_fst_joint hG hR 0).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.smul (continuous_snd.comp continuous_fst)))
    exact isOpen_setOf_forall_Icc hc hU.isOpen 0 1
  have hpT : (p, (0 : Ed d)) ∈ T := by
    refine ⟨⟨by simp only [mem_ofPred_eq, ρ]; linarith, by simpa using hδ⟩, fun l _ => ?_⟩
    simp only [smul_zero, lowFlow_zero_momentum]; exact hp
  have hmem : ∀ᶠ y in 𝓝 (p, p), ψ y ∈ T :=
    hψc.continuousAt.preimage_mem_nhds (by rw [hψq]; exact hT.mem_nhds hpT)
  refine ⟨ψ, hψc, hψq, ⟨e, hψd, hev⟩, ?_⟩
  filter_upwards [hright, hmem] with y hy hT'
  have h1 : (ψ y).1 = y.1 := by have := congrArg Prod.fst hy; exact this
  have h2 : metricExp hG hR (ψ y).1 (ψ y).2 = y.2 := by have := congrArg Prod.snd hy; exact this
  refine ⟨h1, h2, fun hne => ?_⟩
  obtain ⟨⟨hρ', hN'⟩, hseg⟩ := hT'
  set ξ := (ψ y).2
  have hξ : ξ ≠ 0 := by
    rintro h0
    apply hne
    rw [← h2, ← h1, h0, metricExp_zero]
  have hy1U : (ψ y).1 ∈ U := by
    have := hseg 0 ⟨le_rfl, zero_le_one⟩
    simpa [lowFlow_zero_momentum] using this
  have hD : ξ ∈ metricPolarDomain hG hR (ψ y).1 U := by
    refine ⟨hξ, fun s hs => ?_⟩
    have hNs : metricNorm G (ψ y).1 (s • ξ) < δ := by
      rw [metricNorm_smul _ _ hs.1.le]
      have hN0 : 0 ≤ metricNorm G (ψ y).1 ξ := Real.sqrt_nonneg _
      calc s * metricNorm G (ψ y).1 ξ ≤ 1 * metricNorm G (ψ y).1 ξ := by gcongr; exact hs.2
        _ < δ := by rw [one_mul]; exact hN'
    rw [hE _ _ hρ' hNs]
    exact hseg s ⟨hs.1.le, hs.2⟩
  rw [← h1, ← h2, metricPolarCalib, (hU.bijOn _ hy1U).injOn.leftInvOn_invFunOn hD]

end Diagonal

/-! ## Parameter derivatives as one-variable derivatives -/

section DaDeriv

open EikonalHessian

lemma da_eq_deriv {F : Ed d × ℝ → ℝ} {z : Ed d} {b : ℝ} (hF : DifferentiableAt ℝ F (z, b)) :
    da F (z, b) = deriv (fun b' => F (z, b')) b := by
  have hl : HasDerivAt (fun b' : ℝ => ((z, b') : Ed d × ℝ)) ((0 : Ed d), (1 : ℝ)) b :=
    (hasDerivAt_const b z).prodMk (hasDerivAt_id b)
  have h := HasFDerivAt.comp_hasDerivAt (l := F) (f := fun b' : ℝ => ((z, b') : Ed d × ℝ)) b
    hF.hasFDerivAt hl
  exact h.deriv.symm

lemma da_da_eq_deriv {F : Ed d × ℝ → ℝ} {z : Ed d} {a : ℝ} (hF : ContDiffAt ℝ 2 F (z, a)) :
    da (da F) (z, a) = deriv (deriv fun b => F (z, b)) a := by
  have hev : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ F (z, b) := by
    have h1 := hF.eventually (by simp)
    have hc : Continuous fun b : ℝ => ((z, b) : Ed d × ℝ) := by fun_prop
    exact (hc.continuousAt.eventually h1).mono fun b hb => hb.differentiableAt (by norm_num)
  have hFa : DifferentiableAt ℝ (da F) (z, a) :=
    (contDiffAt_da (n := 1) hF).differentiableAt one_ne_zero
  rw [da_eq_deriv hFa]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hev] with b hb using da_eq_deriv hb

/-- If `e = ½ f²` near `a` and `f` is `C²` at `a`, then `e'' = f'² + f f''` at `a`. -/
lemma deriv2_half_sq {e f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 2 f a)
    (he : e =ᶠ[𝓝 a] fun b => 1 / 2 * f b ^ 2) :
    deriv (deriv e) a = deriv f a ^ 2 + f a * deriv (deriv f) a := by
  have hev : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ f b :=
    (hf.eventually (by simp)).mono fun b hb => hb.differentiableAt (by norm_num)
  have hde : deriv e =ᶠ[𝓝 a] fun b => f b * deriv f b := by
    filter_upwards [he.eventuallyEq_nhds, hev] with b hb hfb
    rw [hb.deriv_eq]
    have h : HasDerivAt (fun b => 1 / 2 * f b ^ 2) (1 / 2 * ((2 : ℕ) * f b ^ (2 - 1) * deriv f b)) b :=
      (hfb.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [h.deriv]; push_cast; ring
  have hf1 : DifferentiableAt ℝ (deriv f) a := by
    have h1 : ContDiffAt ℝ 1 (deriv f) a := hf.derivWithin (by norm_num)
    exact h1.differentiableAt one_ne_zero
  rw [hde.deriv_eq]
  have h : HasDerivAt (fun b => f b * deriv f b) (deriv f a * deriv f a + f a * deriv (deriv f) a) a :=
    (hf.differentiableAt (by norm_num)).hasDerivAt.mul hf1.hasDerivAt
  rw [h.deriv]; ring

/-- Second derivative of `½⟪φ, M φ⟫` at a zero of `φ`: `⟪φ', M φ'⟫`. -/
lemma deriv2_half_quad_of_eq_zero {φ : ℝ → Ed d} {M : ℝ → Ed d →L[ℝ] Ed d} {a : ℝ}
    (hφ : ContDiffAt ℝ 2 φ a) (hM : ContDiffAt ℝ 2 M a) (h0 : φ a = 0) :
    deriv (deriv fun b => 1 / 2 * ⟪φ b, M b (φ b)⟫) a = ⟪deriv φ a, M a (deriv φ a)⟫ := by
  have hφe : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ φ b :=
    (hφ.eventually (by simp)).mono fun b hb => hb.differentiableAt (by norm_num)
  have hMe : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ M b :=
    (hM.eventually (by simp)).mono fun b hb => hb.differentiableAt (by norm_num)
  have hQ : ∀ b, DifferentiableAt ℝ φ b → DifferentiableAt ℝ M b →
      HasDerivAt (fun b => 1 / 2 * ⟪φ b, M b (φ b)⟫)
        (1 / 2 * (⟪deriv φ b, M b (φ b)⟫ + ⟪φ b, deriv M b (φ b) + M b (deriv φ b)⟫)) b := by
    intro b h1 h2
    refine HasDerivAt.congr_deriv
      ((h1.hasDerivAt.inner ℝ (h2.hasDerivAt.clm_apply h1.hasDerivAt)).const_mul (1 / 2 : ℝ)) ?_
    ring
  have hde : deriv (fun b => 1 / 2 * ⟪φ b, M b (φ b)⟫) =ᶠ[𝓝 a]
      fun b => 1 / 2 * (⟪deriv φ b, M b (φ b)⟫ + ⟪φ b, deriv M b (φ b) + M b (deriv φ b)⟫) := by
    filter_upwards [hφe, hMe] with b h1 h2 using (hQ b h1 h2).deriv
  rw [hde.deriv_eq]
  have hφ1 : DifferentiableAt ℝ (deriv φ) a :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hM1 : DifferentiableAt ℝ (deriv M) a :=
    (hM.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dφ := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have dM := (hM.differentiableAt (by norm_num)).hasDerivAt
  have t1 := hφ1.hasDerivAt.inner ℝ (dM.clm_apply dφ)
  have t2 := dφ.inner ℝ ((hM1.hasDerivAt.clm_apply dφ).add (dM.clm_apply hφ1.hasDerivAt))
  have h : HasDerivAt (fun b => 1 / 2 * (⟪deriv φ b, M b (φ b)⟫ +
      ⟪φ b, deriv M b (φ b) + M b (deriv φ b)⟫)) _ a := (t1.add t2).const_mul (1 / 2 : ℝ)
  rw [h.deriv]
  simp only [h0, map_zero, inner_zero_left, inner_zero_right, add_zero, zero_add, Pi.add_apply]
  ring

end DaDeriv

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
