/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D

/-!
# From local to global vanishing on the outer shell by layer peeling (`NC-14`, board job `BR-3`)

A local injectivity result near a sphere `S_r` says: if a field `h` vanishes on the part of the
outer shell `outerShell3D r₀ R` outside `S_r`, then it also vanishes near every point of `S_r`.
This file turns such a local statement into vanishing on the WHOLE shell, by compactness of the
spheres and a continuity induction on the radius. Nothing is assumed about `‖z‖ < r₀`.

## Main results

* `IsLocalVanishingStep`: the local statement at radius `r` (a property of one `h`).
* `collar_vanishing_of_local_oracle_3D`: the oracle at `r` and vanishing for `‖z‖ > r` give a
  UNIFORM collar: vanishing for `‖z‖ > r - δ` (compactness of `S_r`, Lebesgue number lemma, radial
  projection onto `S_r`).
* `outer_shell_vanishing_of_local_oracle_3D`: the oracle at every `r ∈ [r₀, R]` gives `h = 0` on
  the closed shell. The peel set `{r ∈ [r₀, R] | h = 0 where r < ‖z‖}` contains `R` with no
  hypothesis (the strict inequality), and its infimum is pushed down to `r₀` by the collar step.
* For CONTINUOUS `h` and `r₀ < R` the step at `r₀` is automatic
  (`isLocalVanishingStep_inner_of_continuousOn`), so
  `outer_shell_vanishing_of_continuousOn_3D` needs the step only on `(r₀, R]`. For arbitrary `h`
  it cannot be dropped: `oracle_at_inner_radius_needed_3D` (the indicator of `S_{r₀}`, which is
  discontinuous, meets the step at every `r > r₀` and does not vanish).
* Smoke test on `outerShell3D (1/2) 1`: `outer_shell_half_one_example_3D`.

## What it does not claim

The oracle carries all the analysis (local injectivity of a linearized or nonlinear problem near a
strictly convex sphere); this file only globalizes it. The argument is the standard layer-stripping
globalization of Uhlmann–Vasy (Invent. Math. 205 (2016) 83–120) and Stefanov–Uhlmann–Vasy (J. Amer.
Math. Soc. 29 (2016) 299–332; Ann. of Math. 194 (2021) 1–95); no new mathematics. The induction is
close to Mathlib's real induction `IsClosed.Icc_subset_of_forall_mem_nhdsWithin`. A formal
counterpart was searched for only in the ChironTheCentaur repositories (none found).
-/

set_option autoImplicit false

open Set Metric

@[expose] public section

namespace MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D

open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

variable {β : Type*} [Zero β]

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **The local peeling oracle at radius `r`**: if `h` vanishes on the shell outside `S_r`, then
near every point `x₀ ∈ S_r` it vanishes on a ball around `x₀` intersected with the shell. -/
def IsLocalVanishingStep (h : E3 → β) (r₀ R r : ℝ) : Prop :=
  (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) →
    ∀ x₀ ∈ sphere (0 : E3) r, ∃ δ > 0, ∀ z ∈ ball x₀ δ ∩ outerShell3D r₀ R, h z = 0

/-- Radial projection onto `S_r` moves a nonzero point by `|‖z‖ - r|`. -/
theorem dist_radialProj {r : ℝ} {z : E3} (hz : z ≠ 0) :
    dist z ((r / ‖z‖) • z) = |‖z‖ - r| := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [dist_eq_norm]
  have : z - (r / ‖z‖) • z = (1 - r / ‖z‖) • z := by rw [sub_smul, one_smul]
  rw [this, norm_smul, Real.norm_eq_abs]
  rw [show 1 - r / ‖z‖ = (‖z‖ - r) / ‖z‖ by field_simp, abs_div, abs_of_pos hn,
    div_mul_cancel₀ _ hn.ne']

theorem radialProj_mem_sphere {r : ℝ} (hr : 0 ≤ r) {z : E3} (hz : z ≠ 0) :
    (r / ‖z‖) • z ∈ sphere (0 : E3) r := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hr,
    abs_of_pos hn, div_mul_cancel₀ _ hn.ne']

/-- **Uniform collar from the local oracle.** If `h` vanishes on the shell where `‖z‖ > r` and
the oracle holds at `r`, then `h` vanishes on the shell where `‖z‖ > r - δ`, for one `δ > 0`. -/
theorem collar_vanishing_of_local_oracle_3D {h : E3 → β} {r₀ R r : ℝ}
    (hloc : IsLocalVanishingStep h r₀ R r)
    (hout : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) :
    ∃ δ > 0, ∀ z ∈ outerShell3D r₀ R, r - δ < ‖z‖ → h z = 0 := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · -- empty sphere: every point already lies outside `S_r`
    exact ⟨1, one_pos, fun z hz _ => hout z hz (hr.trans_le (norm_nonneg z))⟩
  · subst hr
    obtain ⟨δ, hδ, hδh⟩ := hloc hout 0 (by simp)
    refine ⟨δ, hδ, fun z hz hzr => ?_⟩
    rcases (norm_nonneg z).lt_or_eq with hz0 | hz0
    · exact hout z hz hz0
    · have : z = 0 := norm_eq_zero.1 hz0.symm
      exact hδh z ⟨by simpa [this] using hδ, hz⟩
  · have hδ : ∀ x : sphere (0 : E3) r, ∃ δ > 0,
        ∀ z ∈ ball (x : E3) δ ∩ outerShell3D r₀ R, h z = 0 := fun x => hloc hout x x.2
    choose δ hδpos hδh using hδ
    obtain ⟨ε, hε, hεc⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : E3) r)
      (c := fun x : sphere (0 : E3) r => ball (x : E3) (δ x)) (fun _ => isOpen_ball)
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hδpos _)⟩)
    refine ⟨min ε r, lt_min hε hr, fun z hz hzr => ?_⟩
    rcases lt_or_ge r ‖z‖ with hzr' | hzr'
    · exact hout z hz hzr'
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hzr; linarith [min_le_right ε r]
    obtain ⟨i, hi⟩ := hεc _ (radialProj_mem_sphere hr.le hz0)
    refine hδh i z ⟨hi ?_, hz⟩
    rw [mem_ball, dist_radialProj hz0, abs_of_nonpos (by linarith)]
    linarith [min_le_left ε r]

/-- **Global vanishing on the outer shell by layer peeling.** If the local oracle holds at every
radius `r ∈ [r₀, R]`, then `h = 0` on the whole closed shell `outerShell3D r₀ R`. -/
theorem outer_shell_vanishing_of_local_oracle_3D {h : E3 → β} {r₀ R : ℝ} (hrR : r₀ ≤ R)
    (hloc : ∀ r ∈ Icc r₀ R, IsLocalVanishingStep h r₀ R r) :
    ∀ z ∈ outerShell3D r₀ R, h z = 0 := by
  set A : Set ℝ := {r | r ∈ Icc r₀ R ∧ ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0} with hA
  have hRA : R ∈ A := ⟨⟨hrR, le_rfl⟩, fun z hz hz' => absurd hz.2 (not_le.2 hz')⟩
  have hAne : A.Nonempty := ⟨R, hRA⟩
  have hAbdd : BddBelow A := ⟨r₀, fun r hr => hr.1.1⟩
  set s := sInf A with hs
  have hs_lo : r₀ ≤ s := le_csInf hAne fun r hr => hr.1.1
  have hs_hi : s ≤ R := csInf_le hAbdd hRA
  have hs_out : ∀ z ∈ outerShell3D r₀ R, s < ‖z‖ → h z = 0 := by
    intro z hz hzs
    obtain ⟨a, ha, haz⟩ := exists_lt_of_csInf_lt hAne hzs
    exact ha.2 z hz haz
  obtain ⟨δ, hδ, hδh⟩ := collar_vanishing_of_local_oracle_3D (hloc s ⟨hs_lo, hs_hi⟩) hs_out
  rcases hs_lo.lt_or_eq with hlt | heq
  · exfalso
    have hmem : max r₀ (s - δ) ∈ A :=
      ⟨⟨le_max_left _ _, max_le hrR (by linarith)⟩,
        fun z hz hz' => hδh z hz (lt_of_le_of_lt (le_max_right _ _) hz')⟩
    have := csInf_le hAbdd hmem
    rw [← hs] at this
    rcases le_total r₀ (s - δ) with h1 | h1
    · rw [max_eq_right h1] at this; linarith
    · rw [max_eq_left h1] at this; linarith
  · intro z hz
    exact hδh z hz (by rw [← heq]; linarith [hz.1])

/-! ## The step at the inner radius: automatic for continuous `h`, needed in general -/

/-- **For continuous `h` the step at `r₀` is automatic.** If `0 < r₀ < R`, `h` is continuous on the
shell, and `h = 0` where `r₀ < ‖z‖`, then `h = 0` on `S_{r₀}` too (limits of `(1 + ε) z`), so the
step at `r₀` holds with any `δ`. -/
theorem isLocalVanishingStep_inner_of_continuousOn {γ : Type*} [Zero γ] [TopologicalSpace γ]
    [T2Space γ] {h : E3 → γ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hc : ContinuousOn h (outerShell3D r₀ R)) : IsLocalVanishingStep h r₀ R r₀ := by
  intro hout x₀ _
  refine ⟨1, one_pos, fun z hz => ?_⟩
  rcases hz.2.1.lt_or_eq with hlt | heq
  · exact hout z hz.2 hlt
  have hz0 : ‖z‖ = r₀ := heq.symm
  -- the path `ε ↦ (1 + ε) • z` enters the region `r₀ < ‖·‖` of the shell
  have hpath : Filter.Tendsto (fun ε : ℝ => (1 + ε) • z) (nhdsWithin 0 (Ioo 0 ((R - r₀) / r₀)))
      (nhdsWithin z (outerShell3D r₀ R)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Filter.Tendsto (fun ε : ℝ => (1 + ε) • z) (nhds 0) (nhds z) :=
        (show Continuous fun ε : ℝ => (1 + ε) • z by fun_prop).tendsto' 0 z (by simp)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ⟨?_, ?_⟩ <;> rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hε.1]), hz0]
      · nlinarith [hε.1]
      · have := hε.2; rw [lt_div_iff₀ hr₀] at this; nlinarith
  have hne : (nhdsWithin (0 : ℝ) (Ioo 0 ((R - r₀) / r₀))).NeBot :=
    left_nhdsWithin_Ioo_neBot (div_pos (by linarith) hr₀)
  have h1 := ((hc z hz.2).tendsto).comp hpath
  have h2 : Filter.Tendsto (h ∘ fun ε : ℝ => (1 + ε) • z)
      (nhdsWithin 0 (Ioo 0 ((R - r₀) / r₀))) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hn : ‖(1 + ε) • z‖ = (1 + ε) * r₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hε.1]), hz0]
    have hmem : (1 + ε) • z ∈ outerShell3D r₀ R := by
      refine ⟨by rw [hn]; nlinarith [hε.1], ?_⟩
      rw [hn]; have := hε.2; rw [lt_div_iff₀ hr₀] at this; nlinarith
    exact (hout _ hmem (by rw [hn]; nlinarith [hε.1])).symm
  exact tendsto_nhds_unique h1 h2

/-- **Headline for continuous `h`:** the step on `(r₀, R]` suffices. -/
theorem outer_shell_vanishing_of_continuousOn_3D {γ : Type*} [Zero γ] [TopologicalSpace γ]
    [T2Space γ] {h : E3 → γ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hc : ContinuousOn h (outerShell3D r₀ R))
    (hloc : ∀ r ∈ Ioc r₀ R, IsLocalVanishingStep h r₀ R r) :
    ∀ z ∈ outerShell3D r₀ R, h z = 0 :=
  outer_shell_vanishing_of_local_oracle_3D hrR.le fun r hr =>
    hr.1.lt_or_eq.elim (fun hlt => hloc r ⟨hlt, hr.2⟩)
      (fun heq => heq ▸ isLocalVanishingStep_inner_of_continuousOn hr₀ hrR hc)

/-! ### For arbitrary `h` the step at `r₀` cannot be dropped -/

open Classical in
/-- The indicator of the inner sphere `S_{r₀}`. -/
noncomputable def innerSphereIndicator (r₀ : ℝ) (z : E3) : ℝ :=
  if ‖z‖ = r₀ then 1 else 0

/-- **For arbitrary `h` the step at `r₀` is needed.** For `0 < r₀ < R`, the (discontinuous)
indicator of `S_{r₀}` satisfies the step at every `r ∈ (r₀, R]`, yet does not vanish on the
shell. -/
theorem oracle_at_inner_radius_needed_3D {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R) :
    (∀ r ∈ Ioc r₀ R, IsLocalVanishingStep (innerSphereIndicator r₀) r₀ R r) ∧
      ¬ ∀ z ∈ outerShell3D r₀ R, innerSphereIndicator r₀ z = 0 := by
  constructor
  · intro r hr _ x₀ hx₀
    refine ⟨r - r₀, by linarith [hr.1], fun z hz => ?_⟩
    have hx : ‖x₀‖ = r := by simpa using hx₀
    have h1 : ‖x₀‖ - ‖z‖ ≤ dist z x₀ := by
      rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le x₀ z
    have h2 : dist z x₀ < r - r₀ := hz.1
    have hne : ‖z‖ ≠ r₀ := by intro h; rw [h, hx] at h1; linarith
    simp [innerSphereIndicator, hne]
  · intro hall
    obtain ⟨v, hv⟩ := exists_ne (0 : E3)
    set e : E3 := (r₀ / ‖v‖) • v
    have he : ‖e‖ = r₀ := by simpa using radialProj_mem_sphere hr₀.le hv
    have := hall e ⟨he.ge, he.le.trans hrR.le⟩
    simp [innerSphereIndicator, he] at this

/-! ## Smoke test -/

/-- Smoke test on `outerShell3D (1/2) 1`: the vanishing field meets the oracle everywhere, and the
theorem applies. This only checks the trivial case; it is not a non-vacuity witness. -/
theorem outer_shell_half_one_example_3D :
    ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : ℝ)) z = 0 :=
  outer_shell_vanishing_of_local_oracle_3D (by norm_num)
    fun _ _ _ _ _ => ⟨1, one_pos, fun _ _ => rfl⟩

end MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
