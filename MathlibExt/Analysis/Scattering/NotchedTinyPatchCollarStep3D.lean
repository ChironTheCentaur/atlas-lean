/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NotchedTinyPatchCollar3D
public import MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D

/-!
# The Tiny-Patch Collar Step on the Notched Cube (`AH88N` rungs 2-3)

Let `Ω = (-L/2, L/2)³ \ B̄_ρ(c)` with the notch centre `c` on the wedge edge
`{x 1 = x 2 = -L/2}` and the notch clear of the four accessible faces. Its accessible boundary
`A` is the part of `∂Ω` on the faces `{x 0 = ±L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}`. This file
proves `NotchedTinyPatchCollarStep L ρ c` (`AH91` step 1 on the concrete `AH94` instance, stated
in `NotchedTinyPatchLocalData3D`): for two Schrödinger potentials that vanish on `Ω ∩ U` for an
open `U ⊇ A` and are well posed, equal localized DtN pairings for sources vanishing near `∂Ω`
outside `A ∩ VD` and receivers vanishing near `∂Ω` outside `A ∩ VN` (`VD, VN` open, each meeting
the open front face, tiny or disjoint allowed) give equal pairings for all sources and receivers
vanishing near `∂Ω` outside `A`, i.e. near the two wedge faces and the notch sphere.

## Route

* One pass (`collar_pass`): fix a `C²` source `g`, let `u₁, u₂` be the two weak Dirichlet lifts
  and `w = u₁ - u₂ ∈ H¹₀(Ω)`. By compactness of `A` there is `R`, `|c 0| + ρ < R < L/2`, such that
  the four collared slabs `{R < x 0} ∪ {R < -x 0} ∪ {R < x 1} ∪ {R < x 2}` of `Ω` lie in `U`,
  where both potentials vanish. The zero extension `W` of `w` is harmonic on the collared
  half-spaces (tests restricted to `Ω` lie in `H¹₀(Ω)` by rung 1b) and has zero normal derivative
  on a closed front rectangle inside `VN` (the data), so `W = 0` a.e. on the slabs by rung 1a
  (`wedgeFree_slabs_vanish_H10`). For a receiver `h` in the `A` class, split
  `h = Ω.indicator (ψ h) + k` with a one-sided cutoff `ψ` equal to `1` near the core and `0` near
  `A`: the first part is a compactly supported test in `Ω` (on `∂Ω \ A` the receiver vanishes,
  near `A` the cutoff does), so it pairs to zero; `k = (1 - ψ) h` lives on the slabs, so its
  pairing is `-∫ W Δk = 0` (`h10_green_laplacian_free_test`).
* Two passes (`notchedTinyPatchCollarStep`): receivers upgraded from `A ∩ VN` to `A` with sources
  in `A ∩ VD`, then by symmetry of the pairing sources upgraded from `A ∩ VD` to `A`.

## Honest scope

* Real potentials, real data; the well-posedness of the Dirichlet problem for both potentials is a
  premise (`localWP`), as in `AH94`.
* The conclusion is equal localized pairings for the `A` class (data transfer), not uniqueness.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.NotchedTinyPatchCollarStep3D

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology Real Metric
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NotchedTestApprox3D
open MathlibExt.Analysis.Scattering.NotchedSlabVanish3D
open MathlibExt.Analysis.Scattering.NotchedTinyPatchCollar3D
open MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D

/-! ## Section 1: Generic facts on `H1Dom Ω` -/

section DomFacts

variable {Ω : Set R3}

/-- Two `C¹` functions that agree on an open `Ω` have the same `H¹(Ω)` embedding. -/
theorem embH1Dom_eq_of_eqOn (hΩo : IsOpen Ω) {u v : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (hmu : MemLp (jet4 u) 2 (μDom Ω)) (hmv : MemLp (jet4 v) 2 (μDom Ω))
    (h : Set.EqOn u v Ω) : embH1Dom u hu hmu = embH1Dom v hv hmv := by
  apply Subtype.ext
  change hmu.toLp (jet4 u) = hmv.toLp (jet4 v)
  rw [MemLp.toLp_eq_toLp_iff]
  refine ae_restrict_of_forall_mem hΩo.measurableSet fun x hx => ?_
  have hev : u =ᶠ[𝓝 x] v := Filter.eventually_of_mem (hΩo.mem_nhds hx) h
  simp only [jet4, gradVec, hev.fderiv_eq, h hx]

/-- The `L²(Ω)` pairing of weak gradients, pointwise. -/
theorem inner_h1GradLpDom (Ω : Set R3) (u v : H1Dom Ω) :
    ⟪h1GradLpDom Ω u, h1GradLpDom Ω v⟫ =
      ∫ x, ∑ i : Fin 3, (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
        (v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ ∂(μDom Ω) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1, gradProjCLM.coeFn_compLp v.1] with x hu hv
  change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp v.1) x) = _
  rw [hu, hv, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, mul_comm]

/-- The value component of an embedded `C¹` function is the function, a.e. on `Ω`. -/
theorem embH1Dom_coeFn_zero {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (hm : MemLp (jet4 u) 2 (μDom Ω)) :
    ∀ᵐ x ∂(μDom Ω), ((embH1Dom u hu hm).1 x : EuclideanSpace ℝ (Fin 4)) 0 = u x := by
  filter_upwards [hm.coeFn_toLp] with x hx
  change ((hm.toLp (jet4 u)) x : EuclideanSpace ℝ (Fin 4)) 0 = u x
  rw [hx]
  rfl

/-- The Schrödinger form is the Dirichlet form when `q v = 0` a.e. -/
theorem schrodFormDom_eq_inner_grad_of_ae (q : Lp ℝ ∞ (μDom Ω)) (u v : H1Dom Ω)
    (h : ∀ᵐ x ∂(μDom Ω), q x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    schrodFormDom Ω q u v = ⟪h1GradLpDom Ω u, h1GradLpDom Ω v⟫ := by
  rw [schrodFormDom_apply, add_eq_left]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with x hx
  simp [hx]

/-- The Schrödinger form against an embedded test is the Dirichlet form when the potential
vanishes wherever the test does not. -/
theorem schrodFormDom_embH1Dom_eq_inner_grad (hΩ : MeasurableSet Ω) {q : R3 → ℝ}
    (hq : MemLp q ∞ (μDom Ω)) (u : H1Dom Ω) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hm : MemLp (jet4 φ) 2 (μDom Ω)) (hz : ∀ x ∈ Ω, φ x ≠ 0 → q x = 0) :
    schrodFormDom Ω (hq.toLp q) u (embH1Dom φ hφ hm) =
      ⟪h1GradLpDom Ω u, h1GradLpDom Ω (embH1Dom φ hφ hm)⟫ := by
  refine schrodFormDom_eq_inner_grad_of_ae _ _ _ ?_
  filter_upwards [hq.coeFn_toLp, embH1Dom_coeFn_zero hφ hm, ae_restrict_mem hΩ] with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : φ x = 0
  · rw [hx, mul_zero]
  · rw [hz x h3 hx, zero_mul]

/-- **Box Dirichlet energy of a zero extension against a `C¹` function** equals the `L²(Ω)`
gradient pairing with its restriction. -/
theorem h1AnisoBilin_one_zeroExtH10_embH1 (hΩ : MeasurableSet Ω) {L : ℝ} (hL : 0 < L)
    (hΩL : Ω ⊆ openCube3 L) (U : H10Dom hΩ) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hm : MemLp (jet4 φ) 2 (μDom Ω)) :
    h1AnisoBilin L (fun _ => 1) (zeroExtH10 hΩ hL hΩL U) (embH1 L hL φ hφ) =
      ⟪h1GradLpDom Ω U.1, h1GradLpDom Ω (embH1Dom φ hφ hm)⟫ := by
  have hΩB := hΩL.trans (openCube3_subset_boxSetND L)
  rw [h1AnisoBilin_zeroExtH10 hΩ hL hΩL, inner_h1GradLpDom, restrict_μBox3_eq_μDom hΩ hΩB]
  have hbox : ∀ᵐ x ∂(μDom Ω),
      ((embH1 L hL φ hφ).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 φ x := by
    rw [← restrict_μBox3_eq_μDom hΩ hΩB]
    exact ae_restrict_of_ae (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hbox, hm.coeFn_toLp] with x h1 h2
  have h2' : ((embH1Dom φ hφ hm).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 φ x := h2
  simp only [Matrix.one_mulVec, dotProduct]
  rw [h1, h2']

/-- **Zero extension of a `C²` function vanishing near `∂Ω`** is a `C²` test compactly
supported in `Ω` (bounded open `Ω`). -/
theorem indicator_contDiff_isDomTest (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hfr : ∀ x ∈ frontier Ω, f =ᶠ[𝓝 x] 0) :
    ContDiff ℝ 2 (Ω.indicator f) ∧ IsDomTest Ω (Ω.indicator f) := by
  have hloc : ∀ x, x ∉ Ω → Ω.indicator f =ᶠ[𝓝 x] 0 := by
    intro x hx
    by_cases hxc : x ∈ closure Ω
    · have hxf : x ∈ frontier Ω := by
        rw [frontier, hΩo.interior_eq]; exact ⟨hxc, hx⟩
      filter_upwards [hfr x hxf] with y hy
      by_cases hyΩ : y ∈ Ω
      · rw [Set.indicator_of_mem hyΩ, hy]
      · rw [Set.indicator_of_notMem hyΩ]; rfl
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      rw [Set.indicator_of_notMem (fun h => hy (subset_closure h))]; rfl
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ Ω
    · have hev : Ω.indicator f =ᶠ[𝓝 x] f :=
        Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy => Set.indicator_of_mem hy f
      exact hf.contDiffAt.congr_of_eventuallyEq hev
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hloc x hx)
  · exact IsCompact.of_isClosed_subset hb.isCompact_closure (isClosed_tsupport _)
      (closure_mono Set.support_indicator_subset)
  · intro x hx
    by_contra hxΩ
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hloc x hxΩ)) hx

/-- The Laplacian of a function vanishing on an open neighbourhood of `x` vanishes at `x`. -/
theorem laplacian_eq_zero_of_zero_on_open {S : Set R3} (hS : IsOpen S) {k : R3 → ℝ}
    (hk : ∀ y ∈ S, k y = 0) {x : R3} (hx : x ∈ S) :
    ∑ j : Fin 3, gradVec (fun z => gradVec k z j) x j = 0 := by
  have hgrad : ∀ y ∈ S, gradVec k y = 0 := fun y hy => by
    have hev : k =ᶠ[𝓝 y] (0 : R3 → ℝ) := Filter.eventually_of_mem (hS.mem_nhds hy) hk
    have hfd : fderiv ℝ k y = 0 := by rw [hev.fderiv_eq]; simp
    funext m; unfold gradVec; rw [hfd]; simp
  refine Finset.sum_eq_zero fun j _ => ?_
  have hev : (fun z => gradVec k z j) =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
    Filter.eventually_of_mem (hS.mem_nhds hx) fun z hz => by
      dsimp only; rw [hgrad z hz]; rfl
  have hfd : fderiv ℝ (fun z => gradVec k z j) x = 0 := by rw [hev.fderiv_eq]; simp
  change fderiv ℝ (fun z => gradVec k z j) x (EuclideanSpace.single j (1 : ℝ)) = 0
  rw [hfd]; simp

end DomFacts

/-! ## Section 2: Geometry of the notched cube -/

section Geometry

/-- `|z i| ≤ ‖z‖` in `ℝ³`. -/
theorem abs_apply_le_norm (z : R3) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

theorem abs_sub_apply_le_norm (x c : R3) (i : Fin 3) : |x i - c i| ≤ ‖x - c‖ := by
  simpa using abs_apply_le_norm (x - c) i

/-- Points far from `c` in the first coordinate are outside the notch. -/
theorem rho_lt_norm_of_coord0 {ρ t : ℝ} {x c : R3} (ht : |c 0| + ρ < t) (hx : t ≤ |x 0|) :
    ρ < ‖x - c‖ := by
  have h1 := abs_sub_apply_le_norm x c 0
  have h2 := abs_sub_abs_le_abs_sub (x 0) (c 0)
  linarith

/-- The closed cube `[-L/2, L/2]³`. -/
def closedCubeN (L : ℝ) : Set R3 := {x | ∀ i : Fin 3, -L / 2 ≤ x i ∧ x i ≤ L / 2}

theorem isClosed_closedCubeN (L : ℝ) : IsClosed (closedCubeN L) := by
  unfold closedCubeN
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)

theorem closure_notchedCubeDom_subset (L ρ : ℝ) (c : R3) :
    closure (notchedCubeDom L ρ c) ⊆ closedCubeN L :=
  closure_minimal (fun _ hx i => ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩) (isClosed_closedCubeN L)

/-- The four closed accessible faces. -/
def accFacesN (L : ℝ) : Set R3 :=
  closedCubeN L ∩ {x | x 0 = L / 2 ∨ x 0 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = L / 2}

theorem isCompact_accFacesN {L : ℝ} (hL : 0 < L) : IsCompact (accFacesN L) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine (isClosed_closedCubeN L).inter ?_
    exact (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
        continuous_const).union ((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
        continuous_const).union ((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
        continuous_const).union (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
        continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : R3)) (r := 2 * L)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_coords hL fun k => abs_le.mpr ⟨by linarith [(hx.1 k).1], (hx.1 k).2⟩

/-- Under `NotchClearN` the closed accessible faces lie in the accessible boundary. -/
theorem accFacesN_subset_accessibleBdryN {L ρ : ℝ} {c : R3} (hc : NotchClearN L ρ c) :
    accFacesN L ⊆ accessibleBdryN L ρ c := by
  obtain ⟨⟨hc1, hc2⟩, hρ, hc0, hρL⟩ := hc
  intro x ⟨hxC, hxF⟩
  refine ⟨hxC, hxF, ?_⟩
  rcases hxF with h | h | h | h
  · exact rho_lt_norm_of_coord0 (t := L / 2) hc0
      (by rw [h, abs_of_pos (by linarith [abs_nonneg (c 0)])])
  · exact rho_lt_norm_of_coord0 (t := L / 2) hc0
      (by rw [h, abs_of_neg (by linarith [abs_nonneg (c 0)])]; linarith)
  · have h1 := abs_sub_apply_le_norm x c 1
    rw [h, hc1, abs_of_pos (by linarith)] at h1
    linarith
  · have h1 := abs_sub_apply_le_norm x c 2
    rw [h, hc2, abs_of_pos (by linarith)] at h1
    linarith

/-- Moving one coordinate of a point of the closed cube to a face. -/
theorem exists_face_point {L δ : ℝ} {x : R3} (hx : x ∈ closedCubeN L) (j : Fin 3) {v : ℝ}
    (hv : -L / 2 ≤ v ∧ v ≤ L / 2) (hclose : |v - x j| < δ) :
    ∃ z ∈ closedCubeN L, z j = v ∧ dist x z < δ := by
  refine ⟨x + (v - x j) • EuclideanSpace.single j (1 : ℝ), fun i => ?_, ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; simpa using hv
    · simpa [PiLp.single_apply, hij] using hx i
  · simp
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs]
    exact hclose

/-- **Collared slabs lie in `U`.** If `U ⊇ A` is open, there is `R` with `|c 0| + ρ < R < L/2`
such that every point of `Ω` on one of the four collared slabs lies in `U`. -/
theorem exists_slab_subset {L ρ : ℝ} {c : R3} (hc : NotchClearN L ρ c) {U : Set R3}
    (hUo : IsOpen U) (hAU : accessibleBdryN L ρ c ⊆ U) :
    ∃ R : ℝ, 0 ≤ R ∧ 2 * R < L ∧ |c 0| + ρ < R ∧ ∀ x ∈ notchedCubeDom L ρ c,
      (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2) → x ∈ U := by
  have hc' := hc
  obtain ⟨⟨hc1, hc2⟩, hρ, hc0, hρL⟩ := hc'
  have hL : 0 < L := by linarith [abs_nonneg (c 0)]
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_accFacesN hL).exists_thickening_subset_open hUo
    ((accFacesN_subset_accessibleBdryN hc).trans hAU)
  set R : ℝ := max ((|c 0| + ρ + L / 2) / 2) (L / 2 - δ / 2) with hRdef
  have hR1 : (|c 0| + ρ + L / 2) / 2 ≤ R := le_max_left _ _
  have hR2 : L / 2 - δ / 2 ≤ R := le_max_right _ _
  have hR3 : R < L / 2 := max_lt (by linarith) (by linarith)
  refine ⟨R, by linarith [abs_nonneg (c 0)], by linarith, by linarith, ?_⟩
  intro x hx hslab
  have hxC : x ∈ closedCubeN L := fun i => ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩
  have hmem : ∀ (j : Fin 3) (v : ℝ), (v = L / 2 ∨ v = -L / 2) →
      (j = 0 ∨ v = L / 2) → |v - x j| < δ → x ∈ U := by
    intro j v hv hjv hclose
    have hv' : -L / 2 ≤ v ∧ v ≤ L / 2 := by
      rcases hv with rfl | rfl <;> constructor <;> linarith
    obtain ⟨z, hzC, hzj, hdist⟩ := exists_face_point hxC j hv' hclose
    refine hthick (Metric.mem_thickening_iff.mpr ⟨z, ⟨hzC, ?_⟩, hdist⟩)
    rcases hjv with rfl | hvL
    · rcases hv with rfl | rfl
      · exact Or.inl hzj
      · exact Or.inr (Or.inl hzj)
    · subst hvL
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
      · exact Or.inl hzj
      · exact Or.inr (Or.inr (Or.inl hzj))
      · exact Or.inr (Or.inr (Or.inr hzj))
  rcases hslab with h | h | h | h
  · exact hmem 0 (L / 2) (Or.inl rfl) (Or.inl rfl)
      (by rw [abs_of_pos (by linarith [(hx.1 0).2])]; linarith)
  · exact hmem 0 (-L / 2) (Or.inr rfl) (Or.inl rfl)
      (by rw [abs_of_neg (by linarith [(hx.1 0).1])]; linarith)
  · exact hmem 1 (L / 2) (Or.inl rfl) (Or.inr rfl)
      (by rw [abs_of_pos (by linarith [(hx.1 1).2])]; linarith)
  · exact hmem 2 (L / 2) (Or.inl rfl) (Or.inr rfl)
      (by rw [abs_of_pos (by linarith [(hx.1 2).2])]; linarith)

/-- Points close to the notch centre lie in the open core. -/
theorem core_of_near_notch {L R r : ℝ} {c : R3} (hc1 : c 1 = -L / 2) (hc2 : c 2 = -L / 2)
    (hL : 0 < L) (hr : r ≤ R - |c 0|) {x : R3} (hx : ‖x - c‖ < r) :
    |x 0| < R ∧ x 1 < R ∧ x 2 < R := by
  have h0 := abs_sub_apply_le_norm x c 0
  have h1 := abs_sub_apply_le_norm x c 1
  have h2 := abs_sub_apply_le_norm x c 2
  have h0' := abs_sub_abs_le_abs_sub (x 0) (c 0)
  have h1' := le_abs_self (x 1 - c 1)
  have h2' := le_abs_self (x 2 - c 2)
  have hc0 := abs_nonneg (c 0)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The collared half-spaces of `wedgeFree_slabs_vanish_H10`: `s · x j ≤ R` on the open core,
and `R < s · x j` puts `x` on a collared slab. -/
theorem half_space_facts {R : ℝ} (hR : 0 ≤ R) (j : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hcore : ∀ x : R3, WedgeCore3D R x → s * x j ≤ R) (x : R3) :
    (|x 0| < R ∧ x 1 < R ∧ x 2 < R → s * x j ≤ R) ∧
      (R < s * x j → (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2)) := by
  have hnot : j ≠ 0 → s = -1 → False := by
    intro hj hs'
    have hy := hcore ((-(R + 1)) • EuclideanSpace.single j (1 : ℝ))
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
    · exact hj rfl
    all_goals
      have := hy ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
      simp [hs'] at this
      linarith
  rcases hs with rfl | rfl <;> rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with
    rfl | rfl | rfl
  · exact ⟨fun h => by linarith [le_abs_self (x 0), h.1], fun h => Or.inl (by linarith)⟩
  · exact ⟨fun h => by linarith [h.2.1], fun h => Or.inr (Or.inr (Or.inl (by linarith)))⟩
  · exact ⟨fun h => by linarith [h.2.2], fun h => Or.inr (Or.inr (Or.inr (by linarith)))⟩
  · exact ⟨fun h => by linarith [neg_abs_le (x 0), h.1], fun h => Or.inr (Or.inl (by linarith))⟩
  · exact (hnot (by decide) rfl).elim
  · exact (hnot (by decide) rfl).elim

/-- **A closed front rectangle inside an open set meeting the open front face**, strictly inside
the face. -/
theorem exists_closed_front_rect {L : ℝ} {V : Set R3} (hVo : IsOpen V)
    (hV : (V ∩ openFrontFaceN L).Nonempty) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, -L / 2 < a₁ ∧ a₁ < b₁ ∧ b₁ < L / 2 ∧ -L / 2 < a₂ ∧ a₂ < b₂ ∧
      b₂ < L / 2 ∧ ∀ x : R3, x 0 = L / 2 → a₁ ≤ x 1 → x 1 ≤ b₁ → a₂ ≤ x 2 → x 2 ≤ b₂ →
        x ∈ V := by
  obtain ⟨p, hpV, hp0, hp1l, hp1u, hp2l, hp2u⟩ := hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo p hpV
  have hp1 : |p 1| < L / 2 := abs_lt.mpr ⟨by linarith, hp1u⟩
  have hp2 : |p 2| < L / 2 := abs_lt.mpr ⟨by linarith, hp2u⟩
  set d : ℝ := min (ε / 4) (min ((L / 2 - |p 1|) / 2) ((L / 2 - |p 2|) / 2)) with hd
  have hd0 : 0 < d := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hdε : d ≤ ε / 4 := min_le_left _ _
  have hd1 : d ≤ (L / 2 - |p 1|) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : d ≤ (L / 2 - |p 2|) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha1 := neg_abs_le (p 1)
  have hb1 := le_abs_self (p 1)
  have ha2 := neg_abs_le (p 2)
  have hb2 := le_abs_self (p 2)
  refine ⟨p 1 - d, p 1 + d, p 2 - d, p 2 + d, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_⟩
  intro x hx0 hx1l hx1u hx2l hx2u
  apply hball
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq,
    Real.dist_eq, hx0, hp0, sub_self, abs_zero, sq_abs, sq_abs, Real.sqrt_lt' hε]
  have e1 : (x 1 - p 1) ^ 2 ≤ d ^ 2 := by nlinarith
  have e2 : (x 2 - p 2) ^ 2 ≤ d ^ 2 := by nlinarith
  nlinarith

end Geometry

/-! ## Section 3: One pass -/

section Pass

/-- The difference functional `D` of one pass, through its two properties: it kills `H¹₀(Ω)`,
and against a test supported (in `Ω`) where both potentials vanish it is the `L²(Ω)` gradient
pairing with `w`. -/
def PassFunctional (L ρ : ℝ) (c : R3) (U : Set R3) (D : H1Dom (notchedCubeDom L ρ c) →L[ℝ] ℝ)
    (w : H1Dom (notchedCubeDom L ρ c)) : Prop :=
  (∀ v ∈ H10Dom (measurableSet_notchedCubeDom L ρ c), D v = 0) ∧
    ∀ (f : R3 → ℝ) (hf : ContDiff ℝ 1 f), (∀ x ∈ notchedCubeDom L ρ c, f x ≠ 0 → x ∈ U) →
      D (embH1Dom f hf (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hf)) =
        ⟪h1GradLpDom _ w, h1GradLpDom _
          (embH1Dom f hf (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hf))⟫

/-- The collared-slab condition. -/
def OnCollarSlab (R : ℝ) (x : R3) : Prop := R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2

/-- **Harmonicity on the collared half-spaces** (the `hharm_half` input of rung 1a). -/
theorem pass_harm {L ρ R : ℝ} {c : R3} (hc1 : c 1 = -L / 2) (hc2 : c 2 = -L / 2) (hL : 0 < L)
    (hR0 : 0 ≤ R) (hcR : |c 0| + ρ < R) {U : Set R3}
    (hslabU : ∀ x ∈ notchedCubeDom L ρ c, OnCollarSlab R x → x ∈ U)
    {D : H1Dom (notchedCubeDom L ρ c) →L[ℝ] ℝ} {w : H1Dom (notchedCubeDom L ρ c)}
    (hw : w ∈ H10Dom (measurableSet_notchedCubeDom L ρ c)) (hD : PassFunctional L ρ c U D w) :
    ∀ (j : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (_hcore : ∀ x : R3, WedgeCore3D R x → s * x j ≤ R)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x j ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1)
        (zeroExtH10 (measurableSet_notchedCubeDom L ρ c) hL
          (notchedCubeDom_subset_openCube3 L ρ c) ⟨w, hw⟩ : H1Box3 L)
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := by
  intro j s hs hcore φ hφ hbdry hzero
  have hfacts := half_space_facts hR0 j s hs hcore
  have hρr : ρ < (ρ + (R - |c 0|)) / 2 := by linarith
  have hrR : (ρ + (R - |c 0|)) / 2 ≤ R - |c 0| := by linarith
  have hφc : ∀ x : R3, ‖x - c‖ < (ρ + (R - |c 0|)) / 2 → φ x = 0 := fun x hx =>
    hzero x ((hfacts x).1 (core_of_near_notch hc1 hc2 hL hrR hx))
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hm := memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hφ1
  have hmem := embH1Dom_mem_H10Dom_notched hL hρr hφ hbdry hφc hm
  have hU : ∀ x ∈ notchedCubeDom L ρ c, φ x ≠ 0 → x ∈ U := fun x hx hφx =>
    hslabU x hx ((hfacts x).2 (lt_of_not_ge fun h => hφx (hzero x h)))
  exact (h1AnisoBilin_one_zeroExtH10_embH1 _ hL _ _ hφ1 hm).trans
    ((hD.2 φ hφ1 hU).symm.trans (hD.1 _ hmem))

/-- **Zero normal derivative on the front rectangle** (the `hpatch` input of rung 1a), from
the data on the `A ∩ V` class. -/
theorem pass_patch {L ρ R a₁ b₁ a₂ b₂ : ℝ} {c : R3} (hL : 0 < L) (hR0 : 0 ≤ R) (hRL : 2 * R < L)
    (hcR : |c 0| + ρ < R) {U V : Set R3}
    (hslabU : ∀ x ∈ notchedCubeDom L ρ c, OnCollarSlab R x → x ∈ U)
    (ha₁ : -L / 2 < a₁) (hb₁ : b₁ < L / 2) (ha₂ : -L / 2 < a₂) (hb₂ : b₂ < L / 2)
    (hrect : ∀ x : R3, x 0 = L / 2 → a₁ ≤ x 1 → x 1 ≤ b₁ → a₂ ≤ x 2 → x 2 ≤ b₂ → x ∈ V)
    {D : H1Dom (notchedCubeDom L ρ c) →L[ℝ] ℝ} {w : H1Dom (notchedCubeDom L ρ c)}
    (hw : w ∈ H10Dom (measurableSet_notchedCubeDom L ρ c)) (hD : PassFunctional L ρ c U D w)
    (hdata : ∀ φ : R3 → ℝ,
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c ∩ V) φ →
      ∀ hφ : ContDiff ℝ 1 φ,
      D (embH1Dom φ hφ (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hφ)) = 0) :
    ∀ (χ η₁ η₂ : ℝ → ℝ)
      (hχ : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂),
      (∀ t, t ≤ (R + L / 2) / 2 → χ t = 0) →
      (∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) →
      (∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) →
      h1AnisoBilin L (fun _ => 1)
        (zeroExtH10 (measurableSet_notchedCubeDom L ρ c) hL
          (notchedCubeDom_subset_openCube3 L ρ c) ⟨w, hw⟩ : H1Box3 L) (embH1 L hL
        (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2))
        ((((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
          (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
          (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).of_le
            (by norm_num))) = 0 := by
  intro χ η₁ η₂ hχ hη₁ hη₂ hχ0 hη₁0 hη₂0
  have hφ1' : ContDiff ℝ 1 (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2)) :=
    (((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).of_le (by norm_num)
  refine Eq.trans (h1AnisoBilin_one_zeroExtH10_embH1 _ hL _ _ hφ1'
    (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hφ1')) ?_
  suffices key : ∀ φ : R3 → ℝ, φ = (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2)) →
      ∀ hφ1 : ContDiff ℝ 1 φ,
      ⟪h1GradLpDom _ w, h1GradLpDom _ (embH1Dom φ hφ1
        (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hφ1))⟫ = 0 from
    key _ rfl _
  intro φ hφdef hφ1
  have hφ2 : ContDiff ℝ 2 φ := hφdef ▸
    ((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  have hRm : R < (R + L / 2) / 2 := by linarith
  have hsupp : ∀ y : R3, φ y ≠ 0 → (R + L / 2) / 2 ≤ y 0 ∧ a₁ ≤ y 1 ∧ y 1 ≤ b₁ ∧
      a₂ ≤ y 2 ∧ y 2 ≤ b₂ := by
    intro y hy
    by_contra hF
    apply hy
    simp only [not_and_or, not_le] at hF
    simp only [hφdef]
    rcases hF with h | h | h | h | h
    · rw [hχ0 _ h.le]; ring
    · rw [hη₁0 _ (Or.inl h.le)]; ring
    · rw [hη₁0 _ (Or.inr h.le)]; ring
    · rw [hη₂0 _ (Or.inl h.le)]; ring
    · rw [hη₂0 _ (Or.inr h.le)]; ring
  have hFc : IsClosed {y : R3 | (R + L / 2) / 2 ≤ y 0 ∧ a₁ ≤ y 1 ∧ y 1 ≤ b₁ ∧
      a₂ ≤ y 2 ∧ y 2 ≤ b₂} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
    ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const).inter
    ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const))))
  have htsF : tsupport φ ⊆ {y : R3 | (R + L / 2) / 2 ≤ y 0 ∧ a₁ ≤ y 1 ∧ y 1 ≤ b₁ ∧
      a₂ ≤ y 2 ∧ y 2 ≤ b₂} := by
    rw [tsupport]; exact closure_minimal (fun y hy => hsupp y hy) hFc
  have hφU : ∀ x ∈ notchedCubeDom L ρ c, φ x ≠ 0 → x ∈ U := fun x hx hφx =>
    hslabU x hx (Or.inl (lt_of_lt_of_le hRm (hsupp x hφx).1))
  have hvan : VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c ∩ V) φ := by
    refine ⟨hφ2, fun x hx hxAV => ?_⟩
    refine notMem_tsupport_iff_eventuallyEq.mp fun hxs => hxAV ?_
    obtain ⟨hF0, hF1, hF1', hF2, hF2'⟩ := htsF hxs
    have hxC := closure_notchedCubeDom_subset L ρ c hx.1
    have hxΩ : x ∉ notchedCubeDom L ρ c := by
      have := hx.2; rwa [(isOpen_notchedCubeDom L ρ c).interior_eq] at this
    have hρx : ρ < ‖x - c‖ := rho_lt_norm_of_coord0 (t := (R + L / 2) / 2) (by linarith)
      (hF0.trans (le_abs_self _))
    have hx0 : x 0 = L / 2 := by
      by_contra hne
      apply hxΩ
      refine ⟨fun i => ?_, hρx⟩
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
      · exact ⟨by linarith, lt_of_le_of_ne (hxC 0).2 hne⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    exact ⟨⟨hxC, Or.inl hx0, hρx⟩, hrect x hx0 hF1 hF1' hF2 hF2'⟩
  exact (hD.2 φ hφ1 hφU).symm.trans (hdata φ hvan hφ1)

/-- **The one-sided collar cutoff**: `ψ ∈ C²`, `ψ = 0` near the accessible boundary, `ψ = 1` on
the open core `{|x 0| < R', x 1 < R', x 2 < R'}` for some `R' > R`. -/
theorem exists_collar_cutoff {L ρ R : ℝ} {c : R3} (hL : 0 < L) (hR0 : 0 ≤ R)
    (hRL : 2 * R < L) :
    ∃ R' : ℝ, R < R' ∧ ∃ ψ : R3 → ℝ, ContDiff ℝ 2 ψ ∧
      (∀ x ∈ accessibleBdryN L ρ c, ψ =ᶠ[𝓝 x] 0) ∧
      ∀ x : R3, |x 0| < R' → x 1 < R' → x 2 < R' → ψ x = 1 := by
  set R₁ : ℝ := (R + L / 2) / 2 with hR₁
  set R' : ℝ := (R + R₁) / 2 with hR'
  have hR'_pos : 0 < R' := by rw [hR', hR₁]; linarith
  have hR'_lt : R' < R₁ := by rw [hR', hR₁]; linarith
  have hR_lt_R' : R < R' := by rw [hR', hR₁]; linarith
  have hR₁_lt : R₁ < L / 2 := by rw [hR₁]; linarith
  let B : ContDiffBump (0 : ℝ) := ⟨R', R₁, hR'_pos, hR'_lt⟩
  let B' : ContDiffBump (R₁ + L) := ⟨L, L + R₁ - R', hL, by linarith⟩
  have hB'_zero : ∀ t : ℝ, t ≤ R' → B' t = 0 := fun t ht => by
    refine B'.zero_of_le_dist ?_
    change L + R₁ - R' ≤ dist t (R₁ + L)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  have hB'_one : ∀ t : ℝ, R₁ ≤ t → t ≤ R₁ + 2 * L → B' t = 1 := fun t ht1 ht2 => by
    refine B'.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -L ≤ t - (R₁ + L) ∧ t - (R₁ + L) ≤ L
    constructor <;> linarith
  have hB_one : ∀ t : ℝ, |t| ≤ R' → B t = 1 := fun t ht => B.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)
  have hB_zero : ∀ t : ℝ, R₁ ≤ |t| → B t = 0 := fun t ht => B.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; exact ht)
  refine ⟨R', hR_lt_R', fun x => B (x 0) * (1 - B' (x 1)) * (1 - B' (x 2)), ?_, ?_, ?_⟩
  · exact (((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      (contDiff_const.sub
        ((B'.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff))).mul
      (contDiff_const.sub
        ((B'.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
  · intro x ⟨_, hxF, _⟩
    rcases hxF with h0 | h0 | h0 | h0
    · have hopen : IsOpen {y : R3 | R₁ < |y 0|} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs)
      filter_upwards [hopen.mem_nhds (show R₁ < |x 0| by
        rw [h0, abs_of_pos (by linarith)]; exact hR₁_lt)] with y hy
      change B (y 0) * _ * _ = 0
      rw [hB_zero _ hy.le]; ring
    · have hopen : IsOpen {y : R3 | R₁ < |y 0|} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs)
      filter_upwards [hopen.mem_nhds (show R₁ < |x 0| by
        rw [h0, abs_of_neg (by linarith)]; linarith)] with y hy
      change B (y 0) * _ * _ = 0
      rw [hB_zero _ hy.le]; ring
    · have hopen : IsOpen {y : R3 | R₁ < y 1 ∧ y 1 < R₁ + 2 * L} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const)
      filter_upwards [hopen.mem_nhds (show R₁ < x 1 ∧ x 1 < R₁ + 2 * L by
        rw [h0]; constructor <;> linarith)] with y hy
      change _ * (1 - B' (y 1)) * _ = 0
      rw [hB'_one _ hy.1.le hy.2.le]; ring
    · have hopen : IsOpen {y : R3 | R₁ < y 2 ∧ y 2 < R₁ + 2 * L} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const)
      filter_upwards [hopen.mem_nhds (show R₁ < x 2 ∧ x 2 < R₁ + 2 * L by
        rw [h0]; constructor <;> linarith)] with y hy
      change _ * _ * (1 - B' (y 2)) = 0
      rw [hB'_one _ hy.1.le hy.2.le]; ring
  · intro x h0 h1 h2
    change B (x 0) * (1 - B' (x 1)) * (1 - B' (x 2)) = 1
    rw [hB_one _ h0.le, hB'_zero _ h1.le, hB'_zero _ h2.le]; ring

/-- Off the open core, a point is on a collared slab. -/
theorem onCollarSlab_of_not_core {R R' : ℝ} (hRR' : R < R') {x : R3}
    (hx : ¬ (|x 0| < R' ∧ x 1 < R' ∧ x 2 < R')) : OnCollarSlab R x := by
  simp only [not_and_or, not_lt] at hx
  rcases hx with h0 | h1x | h2x
  · rcases lt_or_ge (x 0) 0 with hn | hp
    · rw [abs_of_neg hn] at h0; exact Or.inr (Or.inl (by linarith))
    · rw [abs_of_nonneg hp] at h0; exact Or.inl (by linarith)
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- **The final cutoff step**: once `W = 0` a.e. on the collared slabs, `D` kills every receiver
vanishing near `∂Ω` outside `A`. -/
theorem pass_final {L ρ R : ℝ} {c : R3} (hL : 0 < L) (hR0 : 0 ≤ R) (hRL : 2 * R < L)
    {U : Set R3} (hslabU : ∀ x ∈ notchedCubeDom L ρ c, OnCollarSlab R x → x ∈ U)
    {D : H1Dom (notchedCubeDom L ρ c) →L[ℝ] ℝ} {w : H1Dom (notchedCubeDom L ρ c)}
    (hw : w ∈ H10Dom (measurableSet_notchedCubeDom L ρ c)) (hD : PassFunctional L ρ c U D w)
    (hvan : ∀ᵐ x ∂(μBox3 L), (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2) →
      (((zeroExtH10 (measurableSet_notchedCubeDom L ρ c) hL
        (notchedCubeDom_subset_openCube3 L ρ c) ⟨w, hw⟩ : H1Box3 L)).1 x :
          EuclideanSpace ℝ (Fin 4)) 0 = 0)
    (h : R3 → ℝ) (hhA : VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c) h)
    (hh1 : ContDiff ℝ 1 h) :
    D (embH1Dom h hh1 (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hh1)) = 0 := by
  have hΩo := isOpen_notchedCubeDom L ρ c
  have hΩb := isBounded_notchedCubeDom L ρ c
  have hΩm := measurableSet_notchedCubeDom L ρ c
  have hΩL := notchedCubeDom_subset_openCube3 L ρ c
  obtain ⟨R', hRR', ψ, hψ2, hψA, hψ1⟩ := exists_collar_cutoff (ρ := ρ) (c := c) hL hR0 hRL
  have hh2 : ContDiff ℝ 2 h := hhA.1
  have hfr : ∀ x ∈ frontier (notchedCubeDom L ρ c), (fun y => ψ y * h y) =ᶠ[𝓝 x] 0 :=
    fun x hx => by
      by_cases hxA : x ∈ accessibleBdryN L ρ c
      · filter_upwards [hψA x hxA] with y hy
        rw [show ψ y = 0 from hy, zero_mul]; rfl
      · filter_upwards [hhA.2 x hx hxA] with y hy
        rw [show h y = 0 from hy, mul_zero]; rfl
  obtain ⟨he2, heT⟩ := indicator_contDiff_isDomTest hΩo hΩb (hψ2.mul hh2) hfr
  obtain ⟨e, hedef⟩ : ∃ e : R3 → ℝ, e = (notchedCubeDom L ρ c).indicator (fun y => ψ y * h y) :=
    ⟨_, rfl⟩
  rw [← hedef] at he2 heT
  obtain ⟨k, hkdef⟩ : ∃ k : R3 → ℝ, k = fun x => h x - e x := ⟨_, rfl⟩
  have hk2 : ContDiff ℝ 2 k := hkdef ▸ hh2.sub he2
  have hkΩ : ∀ x ∈ notchedCubeDom L ρ c, k x = (1 - ψ x) * h x := fun x hx => by
    rw [hkdef, hedef]; simp only [Set.indicator_of_mem hx]; ring
  have hkU : ∀ x ∈ notchedCubeDom L ρ c, k x ≠ 0 → x ∈ U := fun x hx hkx => by
    refine hslabU x hx (onCollarSlab_of_not_core hRR' fun hxV => hkx ?_)
    rw [hkΩ x hx, hψ1 x hxV.1 hxV.2.1 hxV.2.2]; ring
  let V₀ : Set R3 := {x : R3 | |x 0| < R' ∧ x 1 < R' ∧ x 2 < R'}
  have hV₀ : IsOpen V₀ :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs)
      continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const))
  have hkV₀ : ∀ y ∈ V₀ ∩ notchedCubeDom L ρ c, k y = 0 := fun y hy => by
    rw [hkΩ y hy.2, hψ1 y hy.1.1 hy.1.2.1 hy.1.2.2]; ring
  have he1 : ContDiff ℝ 1 e := he2.of_le (by norm_num)
  have hk1 : ContDiff ℝ 1 k := hk2.of_le (by norm_num)
  have hm : ∀ {f : R3 → ℝ} (hf : ContDiff ℝ 1 f), MemLp (jet4 f) 2 (μDom (notchedCubeDom L ρ c)) :=
    fun hf => memLp_jet4_of_isBounded hΩb hf
  have hsplit : embH1Dom h hh1 (hm hh1) = embH1Dom e he1 (hm he1) + embH1Dom k hk1 (hm hk1) := by
    rw [← embH1Dom_add he1 hk1 (hm he1) (hm hk1) (hm (he1.add hk1))]
    exact embH1Dom_eq_of_eqOn hΩo hh1 (he1.add hk1) _ _ fun x _ => by
      simp only [hkdef]; ring
  have heH10 : embH1Dom e he1 (hm he1) ∈ H10Dom hΩm := embH1Dom_mem_H10Dom hΩm he2 heT _
  have hkpart : D (embH1Dom k hk1 (hm hk1)) = 0 := by
    rw [hD.2 k hk1 hkU, ← h1AnisoBilin_one_zeroExtH10_embH1 hΩm hL hΩL ⟨w, hw⟩ hk1 (hm hk1),
      h10_green_laplacian_free_test hL (zeroExtH10 hΩm hL hΩL ⟨w, hw⟩).2 hk2, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hvan, zeroExtH10_coeFn hΩm hL hΩL ⟨w, hw⟩] with x hx hxe
    simp only [Pi.zero_apply]
    by_cases hxV : x ∈ V₀
    · by_cases hxΩ : x ∈ notchedCubeDom L ρ c
      · rw [laplacian_eq_zero_of_zero_on_open (hV₀.inter hΩo) hkV₀ ⟨hxV, hxΩ⟩, mul_zero]
      · have : (((zeroExtH10 hΩm hL hΩL ⟨w, hw⟩ : H1Box3 L)).1 x :
            EuclideanSpace ℝ (Fin 4)) = 0 := by
          refine hxe.trans ?_
          rw [Set.indicator_of_notMem hxΩ]
        rw [this]; simp
    · rw [hx (onCollarSlab_of_not_core hRR' hxV), zero_mul]
  rw [hsplit, map_add, hD.1 _ heH10, hkpart, add_zero]

/-- **One pass of the collar step.** Fix a `C²` source `g`. If the two localized pairings agree
for every receiver vanishing near `∂Ω` outside `A ∩ V` (`V` open, meeting the open front face),
they agree for every receiver vanishing near `∂Ω` outside `A`. -/
theorem collar_pass {L ρ : ℝ} {c : R3} (hc : NotchClearN L ρ c) {q₁ q₂ : R3 → ℝ}
    {U V : Set R3} (hUo : IsOpen U) (hAU : accessibleBdryN L ρ c ⊆ U)
    (hq0 : ∀ x ∈ notchedCubeDom L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hwp₁ : localWP L ρ c q₁) (hwp₂ : localWP L ρ c q₂) (hVo : IsOpen V)
    (hV : (V ∩ openFrontFaceN L).Nonempty) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hdata : ∀ h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c ∩ V) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ h : R3 → ℝ, VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h := by
  obtain ⟨R, hR0, hRL, hcR, hslabU⟩ := exists_slab_subset hc hUo hAU
  obtain ⟨⟨hc1, hc2⟩, hρ, hc0, hρL⟩ := hc
  have hL : 0 < L := by linarith [abs_nonneg (c 0)]
  have hΩm := measurableSet_notchedCubeDom L ρ c
  have hΩb := isBounded_notchedCubeDom L ρ c
  obtain ⟨hq₁, hB₁⟩ := hwp₁
  obtain ⟨hq₂, hB₂⟩ := hwp₂
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  obtain ⟨gΩ, hgΩ⟩ : ∃ gΩ : H1Dom (notchedCubeDom L ρ c),
      gΩ = embH1Dom g hg1 (memLp_jet4_of_isBounded hΩb hg1) := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u, u = weakDirichletLiftDom (B := schrodFormDom _ _) hB₁ gΩ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u, u = weakDirichletLiftDom (B := schrodFormDom _ _) hB₂ gΩ := ⟨_, rfl⟩
  have hw : u₁ - u₂ ∈ H10Dom hΩm := by
    have hsub := (H10Dom hΩm).sub_mem
      (weakDirichletLiftDom_sub_mem (B := schrodFormDom _ _) hB₁ gΩ)
      (weakDirichletLiftDom_sub_mem (B := schrodFormDom _ _) hB₂ gΩ)
    rw [← hu₁, ← hu₂] at hsub
    have heq : (u₁ - gΩ) - (u₂ - gΩ) = u₁ - u₂ := by abel
    rwa [heq] at hsub
  let D : H1Dom (notchedCubeDom L ρ c) →L[ℝ] ℝ :=
    schrodFormDom _ (hq₁.toLp q₁) u₁ - schrodFormDom _ (hq₂.toLp q₂) u₂
  have hD : PassFunctional L ρ c U D (u₁ - u₂) := by
    refine ⟨fun v hv => ?_, fun f hf hfU => ?_⟩
    · change schrodFormDom _ _ u₁ v - schrodFormDom _ _ u₂ v = 0
      rw [hu₁, hu₂, weakDirichletLiftDom_harmonic (B := schrodFormDom _ _) hB₁ gΩ v hv,
        weakDirichletLiftDom_harmonic (B := schrodFormDom _ _) hB₂ gΩ v hv, sub_zero]
    · change schrodFormDom _ _ u₁ _ - schrodFormDom _ _ u₂ _ = _
      rw [schrodFormDom_embH1Dom_eq_inner_grad hΩm hq₁ u₁ hf _
          (fun x hx hfx => (hq0 x ⟨hx, hfU x hx hfx⟩).1),
        schrodFormDom_embH1Dom_eq_inner_grad hΩm hq₂ u₂ hf _
          (fun x hx hfx => (hq0 x ⟨hx, hfU x hx hfx⟩).2),
        map_sub, inner_sub_left]
  have hpair : ∀ (f : R3 → ℝ) (hf : ContDiff ℝ 1 f),
      localPairing L ρ c q₁ g f - localPairing L ρ c q₂ g f =
        D (embH1Dom f hf (memLp_jet4_of_isBounded hΩb hf)) := fun f hf => by
    rw [localPairing_eq hq₁ hB₁ hg1 hf, localPairing_eq hq₂ hB₂ hg1 hf,
      weakDtNPairingDom_eq_left (B := schrodFormDom _ _) hB₁,
      weakDtNPairingDom_eq_left (B := schrodFormDom _ _) hB₂, ← hgΩ, ← hu₁, ← hu₂]
    rfl
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrect⟩ := exists_closed_front_rect hVo hV
  have hvanW := wedgeFree_slabs_vanish_H10 hL hR0 hRL ha₁.le h1 hb₁.le ha₂.le h2 hb₂.le
    (zeroExtH10 hΩm hL (notchedCubeDom_subset_openCube3 L ρ c) ⟨u₁ - u₂, hw⟩).2
    (pass_harm hc1 hc2 hL hR0 hcR hslabU hw hD)
    (pass_patch hL hR0 hRL hcR hslabU ha₁ hb₁ ha₂ hb₂ hrect hw hD fun φ hφ hφ1 => by
      rw [← hpair φ hφ1, hdata φ hφ, sub_self])
  intro h hhA
  have hh1 : ContDiff ℝ 1 h := hhA.1.of_le (by norm_num)
  have := pass_final hL hR0 hRL hslabU hw hD hvanW h hhA hh1
  rw [← hpair h hh1] at this
  exact sub_eq_zero.mp this

end Pass

/-! ## Section 4: Two passes, the step -/

section Main

/-- **`AH88N`: the tiny-patch collar step on the notched cube** (`AH91` step 1 on the concrete
`AH94` instance). A known zero collar on the accessible boundary, well-posed potentials, and equal
localized pairings for sources in the `A ∩ VD` class and receivers in the `A ∩ VN` class (`VD`,
`VN` open, each meeting the open front face) give equal localized pairings for all sources and
receivers in the `A` class. -/
theorem notchedTinyPatchCollarStep (L ρ : ℝ) (c : R3) : NotchedTinyPatchCollarStep L ρ c := by
  intro hc q₁ q₂ U VD VN hUo hAU hq0 hwp₁ hwp₂ hVDo hVNo hVD hVN hdata g h hg hh
  -- Pass 1: sources in the `A ∩ VD` class, receivers upgraded from `A ∩ VN` to `A`.
  have hpass1 : ∀ g' h' : R3 → ℝ,
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c ∩ VD) g' →
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c) h' →
      localPairing L ρ c q₁ g' h' = localPairing L ρ c q₂ g' h' :=
    fun g' h' hg' hh' => collar_pass hc hUo hAU hq0 hwp₁ hwp₂ hVNo hVN hg'.1
      (fun h'' hh'' => hdata g' h'' hg' hh'') h' hh'
  -- Pass 2: any source in the `A` class; the `A ∩ VD` class in the receiver slot by symmetry.
  refine collar_pass hc hUo hAU hq0 hwp₁ hwp₂ hVDo hVD hg.1 (fun h' hh' => ?_) h hh
  rw [localPairing_symm L ρ c q₁, localPairing_symm L ρ c q₂]
  exact hpass1 h' g hh' hg

end Main

end MathlibExt.Analysis.Scattering.NotchedTinyPatchCollarStep3D
