/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation
public import MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D

/-!
# Unique continuation for weakly harmonic L² functions

`ae_eq_zero_of_weaklyHarmonic`: if `u ∈ L²(ℝᵈ)` is weakly harmonic on a preconnected open set
`V` (`∫ Δφ · u = 0` for every smooth `φ` with compact support in `V`) and `u = 0` a.e. on a
nonempty open `W ⊆ V`, then `u = 0` a.e. on `V`.

The proof mollifies: `mollify ε u` is smooth and harmonic where its `ε`-ball stays in `V`
(`laplacian_re_mollify_eq_zero_of_weaklyHarmonic`, from `BoxMollifierCaccioppoli3D`), and it
vanishes near a point where `u` vanishes a.e. on an `ε`-ball. Smooth unique continuation
(`eq_zero_of_harmonic_of_eq_zero_on_open`) makes it vanish on a whole ball, and
`L²` convergence of mollifications on compacts transfers the vanishing back to `u`. The set of
points near which `u = 0` a.e. is then open, nonempty and relatively closed in `V`.

No `H¹` regularity is assumed: `L²` (global, e.g. a zero extension) and weak harmonicity suffice.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation

namespace MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation

variable {d : ℕ}

local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- A mollification vanishes at `z` if the function vanishes a.e. on `ball z ε`. -/
theorem mollify_eq_zero_of_ae_ball {ε : ℝ} (hε : 0 < ε) {u : Rd → ℝ} {z : Rd}
    (hz : ∀ᵐ y ∂(volume.restrict (ball z ε)), u y = 0) :
    mollify ε (fun y => (u y : ℂ)) z = 0 := by
  rw [mollify_apply]
  rw [ae_restrict_iff' measurableSet_ball] at hz
  refine integral_eq_zero_of_ae (hz.mono fun w hw => ?_)
  by_cases hwb : w ∈ ball z ε
  · simp [hw hwb]
  · have : ε ≤ ‖z - w‖ := by
      rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hwb; exact hwb
    simp [moll_eq_zero_of_norm_ge hε this]

/-- The real part of a mollification is smooth. -/
theorem contDiff_re_mollify {ε : ℝ} (hε : 0 < ε) {u : Rd → ℝ}
    (hu : LocallyIntegrable (fun y => (u y : ℂ)) volume) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (mollify ε (fun y => (u y : ℂ)) z).re) :=
  Complex.reCLM.contDiff.comp (contDiff_mollify hε hu)

/-- The key local step: if `u` vanishes a.e. near a point `y` close to `x₀`, then `u` vanishes
a.e. on a ball around `x₀` of radius `r`, where `ball x₀ (4 r) ⊆ V`. -/
theorem ae_zero_ball_of_near {V : Set Rd} (hV : IsOpen V) {u : Rd → ℝ}
    (hu : MemLp u 2 volume) (hweak : IsWeaklyHarmonicOnReal V u) {x₀ : Rd} {r : ℝ}
    (hr : 0 < r) (hsub : ball x₀ (4 * r) ⊆ V) {y : Rd} (hy : dist y x₀ < r) {ρ : ℝ}
    (hρ : 0 < ρ) (hzero : ∀ᵐ z ∂(volume.restrict (ball y ρ)), u z = 0) :
    ∀ᵐ z ∂(volume.restrict (ball x₀ r)), u z = 0 := by
  have hloc : LocallyIntegrable (fun z => (u z : ℂ)) volume :=
    (hu.ofReal (K := ℂ)).locallyIntegrable (by norm_num)
  have hlocV : LocallyIntegrableOn u V volume :=
    (hu.locallyIntegrable (by norm_num)).locallyIntegrableOn V
  set s := min (ρ / 2) r with hs
  have hs0 : 0 < s := lt_min (by linarith) hr
  -- for small ε the mollification vanishes on `ball x₀ (3 r)`
  have hmz : ∀ ε, 0 < ε → ε < s → ∀ z ∈ ball x₀ (3 * r),
      (mollify ε (fun y => (u y : ℂ)) z).re = 0 := by
    intro ε hε hεs
    set uε : Rd → ℝ := fun z => (mollify ε (fun y => (u y : ℂ)) z).re
    have hsm : ContDiff ℝ (⊤ : ℕ∞) uε := contDiff_re_mollify hε hloc
    have hharm : ∀ x ∈ ball x₀ (3 * r), Laplacian.laplacian uε x = 0 := by
      intro x hx
      refine laplacian_re_mollify_eq_zero_of_weaklyHarmonic hV hlocV hweak hε ?_
      have hεr : ε < r := lt_of_lt_of_le hεs (min_le_right _ _)
      rw [mem_ball] at hx
      exact (closedBall_subset_ball (ε₂ := r) hεr).trans
        ((ball_subset_ball' (ε₁ := r) (by linarith)).trans hsub)
    have hW : ∀ z ∈ ball y s, uε z = 0 := by
      intro z hz
      have : mollify ε (fun y => (u y : ℂ)) z = 0 := by
        refine mollify_eq_zero_of_ae_ball hε (ae_restrict_of_ae_restrict_of_subset ?_ hzero)
        intro w hw
        rw [mem_ball] at hw hz ⊢
        have h1 : dist w y ≤ dist w z + dist z y := dist_triangle _ _ _
        have h2 : s ≤ ρ / 2 := min_le_left _ _
        linarith
      simp [uε, this]
    have hyb : y ∈ ball x₀ (3 * r) := by rw [mem_ball]; linarith
    have hWsub : ball y s ∩ ball x₀ (3 * r) ⊆ ball x₀ (3 * r) := inter_subset_right
    exact eq_zero_of_harmonic_of_eq_zero_on_open hsm isOpen_ball (convex_ball _ _).isPreconnected
      hharm (isOpen_ball.inter isOpen_ball) hWsub ⟨y, mem_ball_self hs0, hyb⟩
      (fun z hz => hW z hz.1)
  -- L² convergence on `closedBall x₀ r`
  have hK : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  have hKV : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hT := tendsto_setIntegral_norm_sq_mollify_sub isOpen_ball hK hKV
    ((hu.ofReal (K := ℂ)).restrict (ball x₀ (2 * r)))
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ z in closedBall x₀ r, (u z) ^ 2 ≤
      ∫ z in closedBall x₀ r, ‖mollify ε (fun y => (u y : ℂ)) z - (u z : ℂ)‖ ^ 2 := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < s :=
      (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (gt_mem_nhds hs0))
    filter_upwards [hev] with ε ⟨hε, hεs⟩
    have hmc : Continuous (mollify ε (fun y => (u y : ℂ))) :=
      (contDiff_mollify (n := 0) hε hloc).continuous
    have : IsFiniteMeasure (volume.restrict (closedBall x₀ r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hmc.continuousOn
    have hm2 : MemLp (mollify ε (fun y => (u y : ℂ))) 2 (volume.restrict (closedBall x₀ r)) :=
      MemLp.of_bound hmc.aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall hC))
    have hmem : MemLp (fun z => mollify ε (fun y => (u y : ℂ)) z - (u z : ℂ)) 2
        (volume.restrict (closedBall x₀ r)) :=
      hm2.sub ((hu.ofReal (K := ℂ)).restrict _)
    refine setIntegral_mono_on (hu.integrable_sq.integrableOn)
      (hmem.integrable_norm_pow (p := 2) (by norm_num))
      measurableSet_closedBall fun z hz => ?_
    have h0 := hmz ε hε hεs z (hKV.trans (ball_subset_ball (by linarith)) hz)
    have hre := Complex.abs_re_le_norm (mollify ε (fun y => (u y : ℂ)) z - (u z : ℂ))
    rw [Complex.sub_re, h0, Complex.ofReal_re, zero_sub, abs_neg] at hre
    have : |u z| ^ 2 ≤ ‖mollify ε (fun y => (u y : ℂ)) z - (u z : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hre 2
    simpa [sq_abs] using this
  have hle : ∫ z in closedBall x₀ r, (u z) ^ 2 ≤ 0 := ge_of_tendsto hT hbound
  have hint0 : ∫ z in closedBall x₀ r, (u z) ^ 2 = 0 :=
    le_antisymm hle (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => sq_nonneg (u z)) hu.integrable_sq.integrableOn).mp hint0
  have hae' := ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hae
  exact hae'.mono fun z hz => by simpa using hz

/-- **Unique continuation for weakly harmonic `L²` functions.** -/
theorem ae_eq_zero_of_weaklyHarmonic {V : Set Rd} (hV : IsOpen V) (hVc : IsPreconnected V)
    {u : Rd → ℝ} (hu : MemLp u 2 volume) (hweak : IsWeaklyHarmonicOnReal V u)
    {W : Set Rd} (hW : IsOpen W) (hWV : W ⊆ V) (hWne : W.Nonempty)
    (hzero : ∀ᵐ x ∂(volume.restrict W), u x = 0) :
    ∀ᵐ x ∂(volume.restrict V), u x = 0 := by
  set Z : Set Rd := {x | ∃ ρ > 0, ∀ᵐ z ∂(volume.restrict (ball x ρ)), u z = 0} with hZ
  have hZo : IsOpen Z := by
    rw [Metric.isOpen_iff]
    rintro x ⟨ρ, hρ, hx⟩
    refine ⟨ρ, hρ, fun x' hx' => ⟨ρ - dist x' x, by rw [mem_ball] at hx'; linarith, ?_⟩⟩
    exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) hx
  have hWZ : W ⊆ Z := by
    intro x hx
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hW x hx
    exact ⟨ρ, hρ, ae_restrict_of_ae_restrict_of_subset hρW hzero⟩
  have hVZ : V ⊆ Z := by
    refine hVc.subset_of_closure_inter_subset hZo ?_ ?_
    · obtain ⟨x, hx⟩ := hWne
      exact ⟨x, hWV hx, hWZ hx⟩
    rintro x₀ ⟨hx₀c, hx₀V⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
    set r := ε / 4 with hr
    have hr0 : 0 < r := by positivity
    have hsub : ball x₀ (4 * r) ⊆ V := by
      have : 4 * r = ε := by rw [hr]; ring
      rw [this]; exact hεV
    obtain ⟨y, ⟨ρ, hρ, hyz⟩, hyd⟩ := Metric.mem_closure_iff.mp hx₀c r hr0
    rw [dist_comm] at hyd
    exact ⟨r, hr0, ae_zero_ball_of_near hV hu hweak hr0 hsub hyd hρ hyz⟩
  rw [ae_restrict_iff' hV.measurableSet]
  have hnull : volume {x ∈ V | u x ≠ 0} = 0 := by
    apply measure_null_of_locally_null
    rintro x ⟨hxV, -⟩
    obtain ⟨ρ, hρ, hx⟩ := hVZ hxV
    refine ⟨{x ∈ V | u x ≠ 0} ∩ ball x ρ,
      inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self hρ)), ?_⟩
    rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hx
    refine measure_mono_null ?_ hx
    rintro z ⟨⟨-, hzu⟩, hzb⟩
    exact fun h => hzu (h hzb)
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro z hz
  by_contra hc
  exact hz fun hzV => by_contra fun hne => hc ⟨hzV, hne⟩

end MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation
