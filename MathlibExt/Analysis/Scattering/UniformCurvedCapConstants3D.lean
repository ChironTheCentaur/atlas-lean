/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D

/-!
# Uniform curved constants over a compact set of box centres (BR-11a-8, pieces U1-U3)

The box-patching route to `#1541`'s `LensCapCoercivity` needs one `M` and one `h₀` for all boxes
centred in a compact lens cap `K`, so the local constants of the curved stack must hold uniformly
in the box centre `z₀ ∈ K`. Several already do: #1555's `exists_G_bounds` and
`exists_scaled_phase_bound` and #1565's `exists_bend_lipschitzOn` take an arbitrary compact set of
launches. This file does the ones that are local in `z₀` and needed whichever route wins.

* `exists_uniform_of_local` (U1): a generic compactness lemma. Local radii and constants on balls
  around each point of a compact `K`, monotone in both, give one radius and one constant.
* `exists_uniform_expInv` (U2): #1543's exponential-map inverse with ONE radius `ρ` and ONE
  quadratic-defect constant `Cq` for all `z₀ ∈ K` (`ExpInvOn`): a `C²` inverse `ψ` on `B(z₀, ρ)²`
  with `‖Dψ‖, ‖D²ψ‖ ≤ Cq` there, and `ψ(z, exp_z w) = w` on `B(z₀, ρ) × B_ρ`, a uniform
  injectivity radius.
* `exists_uniform_bend_bounds`, `exists_uniform_frozenBend_bounds` (U3): the bend
  `α(z, v) = ⟪z + c, G(z, v)⟫ + ‖v‖²/2` is bounded above by one `α₁` on the unit tangent launches
  over `K`, and below by one `α₀ > 0` if it is positive at each of them. So #1565's frozen bend
  `α(z₀, θ)` lies in `[α₀, α₁]` for every `z₀ ∈ K`, every orthonormal frame and every `θ`.

## Not in this file (see `herglotz-d1/br11a-8/OPEN_CHECK.md`)

* Pointwise positivity of the bend is a hypothesis of the lower bound. It is strict convexity of
  the levels of `D`, the spheres about `-c`, along launches tangent to them. That is convexity of
  the spheres `S_r` only for `c = 0`; in the global cap chart `c = d x₀` with `d ≥ d₀ > 0`.
* The frame-dependent constants of #1565 (`exists_frame_ball`'s `L`, `exists_scaled_curve_bound`'s
  `K`) need a frame that varies continuously over `K`. There is no global frame on `S²`, but a lens
  cap lies within a small angle of its pole, so projecting the pole frame onto `(z + c)^⊥` and
  applying Gram-Schmidt gives a continuous frame on the cap; not done here.
* The inverses `ψ` that `ExpInvOn` gives at two centres agree at `(z, exp_z w)` whenever `z` is in
  both balls and `‖w‖ < ρ` (`ExpInvOn.eq_of_overlap`). Off those points they may differ.
* #1586's `ρ, C₀, C₁` for the diagonal split, as functions of `‖W_d‖_{C²}`, and the `C¹` bound on
  `expJac` near the diagonal: #1586 is on another stack; not done here.
* The depth `D(y) = (‖y + c‖² - ρ²)/2` of #1555 has `∇D = y + c`, `∇²D = I`, so its bounds on a
  compact set are immediate; #1541's `capDepth` is on another stack.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D
open MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D

/-! ## U1: from local constants to uniform ones -/

/-- **Compactness uniformizer.** Let `Q x r C` be a property of a point `x`, a radius `r` and a
constant `C` that survives shrinking `r` and enlarging `C`. If around every `k ∈ K` there are a
radius `r > 0` and a constant `C` such that `Q x r C` holds for every `x` within `r` of `k`, then
one radius and one constant work for all of `K`. -/
theorem exists_uniform_of_local {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    (Q : X → ℝ → ℝ → Prop)
    (hmono : ∀ x r r' C C', 0 < r' → r' ≤ r → C ≤ C' → Q x r C → Q x r' C')
    (hloc : ∀ k ∈ K, ∃ r > 0, ∃ C : ℝ, ∀ x ∈ ball k r, Q x r C) :
    ∃ ρ > 0, ∃ C : ℝ, ∀ x ∈ K, Q x ρ C := by
  choose! r hr C hC using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun k => ball k (r k))
    (fun k hk => ball_mem_nhds k (hr k hk))
  set sr : Finset ℝ := insert 1 (t.image r)
  set sC : Finset ℝ := insert 0 (t.image C)
  have hsr : sr.Nonempty := Finset.insert_nonempty _ _
  have hsC : sC.Nonempty := Finset.insert_nonempty _ _
  have hpos : 0 < sr.min' hsr := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy
      exact hr k' (htK k' hk')
  refine ⟨sr.min' hsr, hpos, sC.max' hsC, fun x hx => ?_⟩
  · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hcov hx)
    refine hmono x (r k) _ (C k) _ hpos ?_ ?_ (hC k (htK k hk) x hxk)
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hk))
    · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C hk))

section Geodesic

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-! ## U2: the exponential-map inverse with one radius and one constant -/

/-- The local inverse of `(z, w) ↦ (z, exp_z w)` around `z₀`, on the box `B(z₀, r)²`: `C²`, with
quadratic defect constant `Cq`, first and second derivatives bounded by the same `Cq`, and its
left-inverse property on `B(z₀, r) × B_r`. -/
def ExpInvOn (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (P : Set (E3 × E3))
    (z₀ : E3) (r Cq : ℝ) : Prop :=
  0 ≤ Cq ∧ ∃ ψ : E3 × E3 → E3, ContDiffOn ℝ 2 ψ (ball z₀ r ×ˢ ball z₀ r) ∧
    (∀ y ∈ ball z₀ r ×ˢ ball z₀ r, (y.1, ψ y) ∈ P ∧ expMap g φ (y.1, ψ y) = y.2 ∧
      ‖ψ y - (y.2 - y.1)‖ ≤ Cq * ‖y.2 - y.1‖ ^ 2 ∧ ‖ψ y‖ ≤ 2 * ‖y.2 - y.1‖ ∧
      ‖fderiv ℝ ψ y‖ ≤ Cq ∧ ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ Cq) ∧
    ∀ z ∈ ball z₀ r, ∀ w ∈ ball (0 : E3) r, ψ (z, expMap g φ (z, w)) = w

theorem ExpInvOn.mono {z₀ : E3} {r r' Cq Cq' : ℝ} (h : ExpInvOn g φ P z₀ r Cq) (hr : r' ≤ r)
    (hC : Cq ≤ Cq') : ExpInvOn g φ P z₀ r' Cq' := by
  obtain ⟨hC0, ψ, hψ, hprop, hinv⟩ := h
  have hsub : ball z₀ r' ×ˢ ball z₀ r' ⊆ ball z₀ r ×ˢ ball z₀ r :=
    prod_mono (ball_subset_ball hr) (ball_subset_ball hr)
  refine ⟨hC0.trans hC, ψ, hψ.mono hsub, fun y hy => ?_, fun z hz w hw =>
    hinv z (ball_subset_ball hr hz) w (ball_subset_ball hr hw)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hprop y (hsub hy)
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)), h4, h5.trans hC,
    h6.trans hC⟩

/-- The inverses of two centres agree where both apply: at `(z, exp_z w)` with `z` in both balls
and `‖w‖` below both radii, by the left-inverse property. -/
theorem ExpInvOn.eq_of_overlap {z₀ z₁ z : E3} {r₀ r₁ : ℝ} {ψ₀ ψ₁ : E3 × E3 → E3}
    (h₀ : ∀ z ∈ ball z₀ r₀, ∀ w ∈ ball (0 : E3) r₀, ψ₀ (z, expMap g φ (z, w)) = w)
    (h₁ : ∀ z ∈ ball z₁ r₁, ∀ w ∈ ball (0 : E3) r₁, ψ₁ (z, expMap g φ (z, w)) = w)
    (hz₀ : z ∈ ball z₀ r₀) (hz₁ : z ∈ ball z₁ r₁) {w : E3} (hw₀ : w ∈ ball (0 : E3) r₀)
    (hw₁ : w ∈ ball (0 : E3) r₁) :
    ψ₀ (z, expMap g φ (z, w)) = ψ₁ (z, expMap g φ (z, w)) := by
  rw [h₀ z hz₀ w hw₀, h₁ z hz₁ w hw₁]

/-- **Uniform exponential-map inverse.** Over a compact set `K` of base points with zero launches
in `P`, one radius `ρ > 0` and one constant `Cq` serve every `z₀ ∈ K`: on `B(z₀, ρ)²` there is a
`C²` inverse `ψ` of the exponential map with `‖ψ(z, y) - (y - z)‖ ≤ Cq ‖y - z‖²`,
`‖Dψ‖, ‖D²ψ‖ ≤ Cq`, and `ψ(z, exp_z w) = w` for `z ∈ B(z₀, ρ)`, `w ∈ B_ρ` (injectivity radius
`ρ`, uniformly). -/
theorem exists_uniform_expInv (hF : IsGeodesicFamily g W C S δ T φ P) {K : Set E3}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, (z, (0 : E3)) ∈ P) :
    ∃ ρ > 0, ∃ Cq : ℝ, ∀ z₀ ∈ K, ExpInvOn g φ P z₀ ρ Cq := by
  refine exists_uniform_of_local hK (ExpInvOn g φ P)
    (fun x r r' C C' _ hr hC h => h.mono hr hC) fun k hk => ?_
  obtain ⟨V, hV, ψ, Cq, hCq, hψ, hprop, U, hU, hinv⟩ := hF.exists_expInv (hKP k hk)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨ε', hε', hεU⟩ := Metric.mem_nhds_iff.1 hU
  have hψB : ContDiffOn ℝ 2 ψ (ball (k, k) ε) := hψ.mono hεV
  have hD1 : ContinuousOn (fderiv ℝ ψ) (ball (k, k) ε) :=
    hψB.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hD2 : ContinuousOn (iteratedFDeriv ℝ 2 ψ) (ball (k, k) ε) :=
    (hψB.continuousOn_iteratedFDerivWithin (m := 2) le_rfl isOpen_ball.uniqueDiffOn).congr
      fun y hy => (iteratedFDerivWithin_of_isOpen 2 isOpen_ball hy).symm
  have hcl : closedBall (k, k) (ε / 2) ⊆ ball (k, k) ε := closedBall_subset_ball (by linarith)
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (k, k) (ε / 2)).exists_bound_of_continuousOn
    (hD1.mono hcl)
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (k, k) (ε / 2)).exists_bound_of_continuousOn
    (hD2.mono hcl)
  set r := min ε ε' / 4 with hrdef
  have hr : 0 < r := by positivity
  have hrε : r + r ≤ ε / 2 := by have := min_le_left ε ε'; rw [hrdef]; linarith
  have hrε' : r + r ≤ ε' := by have := min_le_right ε ε'; rw [hrdef]; linarith
  refine ⟨r, hr, max Cq (max B₁ B₂), fun x hx => ?_⟩
  have hxk : dist x k < r := hx
  have hbox : ball x r ×ˢ ball x r ⊆ closedBall (k, k) (ε / 2) := by
    intro y hy
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    have h1 : dist y.1 x < r := hy.1
    have h2 : dist y.2 x < r := hy.2
    constructor
    · calc dist y.1 k ≤ dist y.1 x + dist x k := dist_triangle _ _ _
        _ ≤ ε / 2 := by linarith
    · calc dist y.2 k ≤ dist y.2 x + dist x k := dist_triangle _ _ _
        _ ≤ ε / 2 := by linarith
  have hboxV : ball x r ×ˢ ball x r ⊆ V := fun y hy => hεV (hcl (hbox hy))
  refine ⟨le_max_of_le_left hCq, ψ, hψ.mono hboxV, fun y hy => ?_, fun z hz w hw => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hprop y (hboxV hy)
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), h4,
      (hB₁ y (hbox hy)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB₂ y (hbox hy)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hz' : dist z x < r := hz
  have hw' : dist w 0 < r := hw
  have hzw : (z, w) ∈ U := by
    refine hεU ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · calc dist z k ≤ dist z x + dist x k := dist_triangle _ _ _
        _ < ε' := by linarith
    · linarith
  exact (hinv _ hzw).2

/-! ## U3: bend bounds over the unit tangent directions of a compact set -/

/-- The unit launches tangent to the sphere through `z` centred at `-c`, over base points in `K`. -/
def tangentUnits (c : E3) (K : Set E3) : Set (E3 × E3) :=
  {q | q.1 ∈ K ∧ ‖q.2‖ = 1 ∧ ⟪q.2, q.1 + c⟫ = 0}

theorem isCompact_tangentUnits (c : E3) {K : Set E3} (hK : IsCompact K) :
    IsCompact (tangentUnits c K) := by
  have h1 : IsCompact (K ×ˢ sphere (0 : E3) 1) := hK.prod (isCompact_sphere 0 1)
  refine h1.of_isClosed_subset ?_ ?_
  · have hc : Continuous fun q : E3 × E3 => ⟪q.2, q.1 + c⟫ := by fun_prop
    have : tangentUnits c K = (K ×ˢ sphere (0 : E3) 1) ∩ (fun q : E3 × E3 => ⟪q.2, q.1 + c⟫) ⁻¹'
        {0} := by
      ext q; simp [tangentUnits, and_assoc]
    rw [this]
    exact h1.isClosed.inter (isClosed_singleton.preimage hc)
  · intro q hq
    exact ⟨hq.1, mem_sphere_zero_iff_norm.2 hq.2.1⟩

/-- **Uniform bend bounds.** If every unit tangent launch over `K` lies in `P`, the bend
`α(z, v) = ⟪z + c, G(z, v)⟫ + ‖v‖²/2` is bounded by one `α₁` on all of them; if it is positive at
each of them (strict convexity of the levels of `D`, a hypothesis here), it is at least one
`α₀ > 0` on all of them. -/
theorem exists_uniform_bend_bounds (hF : IsGeodesicFamily g W C S δ T φ P) (c : E3) {K : Set E3}
    (hK : IsCompact K) (hKP : tangentUnits c K ⊆ P) :
    (∃ α₁ : ℝ, ∀ q ∈ tangentUnits c K, |bend c q.1 q.2 (geodesicG g φ q 0)| ≤ α₁) ∧
    ((∀ q ∈ tangentUnits c K, 0 < bend c q.1 q.2 (geodesicG g φ q 0)) →
      ∃ α₀ > 0, ∀ q ∈ tangentUnits c K, α₀ ≤ bend c q.1 q.2 (geodesicG g φ q 0)) := by
  set α : E3 × E3 → ℝ := fun q => bend c q.1 q.2 (geodesicG g φ q 0)
  have hα : ContinuousOn α P :=
    ((CurvedHScalePhasePerturbation3D.IsGeodesicFamily.contDiffOn_bend hF) c).continuousOn
  have hcK := isCompact_tangentUnits c hK
  have hαK : ContinuousOn α (tangentUnits c K) := hα.mono hKP
  refine ⟨?_, fun hpos => ?_⟩
  · obtain ⟨B, hB⟩ := hcK.exists_bound_of_continuousOn hαK
    exact ⟨B, fun q hq => by simpa [α, Real.norm_eq_abs] using hB q hq⟩
  · rcases (tangentUnits c K).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun q hq => by rw [he] at hq; exact hq.elim⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hcK.exists_isMinOn hne hαK
      exact ⟨α q₀, hpos q₀ hq₀, fun q hq => hmin hq⟩

/-- The frozen bend of #1565 is a value of the bend on `tangentUnits`, so it inherits the bounds:
for any orthonormal pair `e₁, e₂ ⟂ z₀ + c` with `z₀ ∈ K` and every `θ`. -/
theorem baseLaunch_mem_tangentUnits (c : E3) {K : Set E3} {z₀ e₁ e₂ : E3} (hz₀ : z₀ ∈ K)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (h1p : ⟪e₁, z₀ + c⟫ = 0)
    (h2p : ⟪e₂, z₀ + c⟫ = 0) (θ : ℝ) :
    (z₀, baseLaunch e₁ e₂ θ) ∈ tangentUnits c K := by
  refine ⟨hz₀, ?_, ?_⟩
  · have h : ‖baseLaunch e₁ e₂ θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [baseLaunch, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he₁, he₂, h12, real_inner_comm e₁ e₂, RCLike.conj_to_real]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have h0 : 0 ≤ ‖baseLaunch e₁ e₂ θ‖ := norm_nonneg _
    nlinarith
  · simp only [baseLaunch, inner_add_left, inner_smul_left, h1p, h2p, mul_zero, add_zero,
      RCLike.conj_to_real]

/-- **Uniform frozen-bend bounds.** With the hypotheses of `exists_uniform_bend_bounds` and cap
convexity, there are `0 < α₀ ≤ α₁` (one pair for all of `K`) with
`α₀ ≤ frozenBend g φ c e₁ e₂ z₀ θ ≤ α₁` for every `z₀ ∈ K`, every orthonormal pair
`e₁, e₂ ⟂ z₀ + c` and every `θ`. -/
theorem exists_uniform_frozenBend_bounds (hF : IsGeodesicFamily g W C S δ T φ P) (c : E3)
    {K : Set E3} (hK : IsCompact K) (hKP : tangentUnits c K ⊆ P)
    (hpos : ∀ q ∈ tangentUnits c K, 0 < bend c q.1 q.2 (geodesicG g φ q 0)) :
    ∃ α₀ > 0, ∃ α₁ : ℝ, ∀ z₀ ∈ K, ∀ e₁ e₂ : E3, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫ = 0 →
      ⟪e₁, z₀ + c⟫ = 0 → ⟪e₂, z₀ + c⟫ = 0 → ∀ θ : ℝ,
        α₀ ≤ IsGeodesicFamily.frozenBend g φ c e₁ e₂ z₀ θ ∧
          IsGeodesicFamily.frozenBend g φ c e₁ e₂ z₀ θ ≤ α₁ := by
  obtain ⟨⟨α₁, h₁⟩, h₀⟩ := exists_uniform_bend_bounds hF c hK hKP
  obtain ⟨α₀, hα₀, h₀⟩ := h₀ hpos
  refine ⟨α₀, hα₀, α₁, fun z₀ hz₀ e₁ e₂ he₁ he₂ h12 h1p h2p θ => ?_⟩
  have hq := baseLaunch_mem_tangentUnits c hz₀ he₁ he₂ h12 h1p h2p θ
  exact ⟨h₀ _ hq, (le_abs_self _).trans (h₁ _ hq)⟩

end Geodesic

end MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D
