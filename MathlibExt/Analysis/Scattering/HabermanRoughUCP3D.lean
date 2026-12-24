/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanCapVanishing3D
public import MathlibExt.Analysis.Scattering.HabermanKelvin3D

/-!
# Unique continuation for `-Δv + (div a + ‖a‖²) v = 0`, `a ∈ L³(ℝ³)`

`vanish_across_sphere` continues zeros from the outside of a ball to its boundary. The Kelvin
transform turns this around: zeros inside a ball reach its boundary. Growing balls and
connectedness then give unique continuation from an open set.

## Main results (0 hypotheses)

* `vanish_out_of_ball`: a solution that vanishes in a ball near a boundary point `x₀` vanishes
  near `x₀`.
* `unique_continuation_rough`: a local solution on a preconnected open set that vanishes near one
  point vanishes a.e. on the whole set.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanRoughUCP3D

open MeasureTheory Filter Topology Metric Set Real EuclideanGeometry
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
open MathlibExt.Analysis.Scattering.HabermanLocalSource3D
open MathlibExt.Analysis.Scattering.HabermanCapVanishing3D
open MathlibExt.Analysis.Scattering.HabermanKelvin3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: localisation -/

theorem memL2LocV_of_memLp {w : R3 → R3} (hw : MemLp w 2 volume) : MemL2LocV w := by
  intro ψ hψ hψc
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  exact hw.of_le_mul (c := C) (hψ.aestronglyMeasurable.smul hw.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- Multiplying a solution by a cutoff that is `1` on `G'` gives a global `H¹` function that
solves the equation in `G'`. -/
theorem localize {G G' : Set R3} (hG'G : G' ⊆ G) {a : R3 → R3} (ha2 : MemLp a 2 volume)
    {v : R3 → ℝ} {dv : R3 → R3} (hs : HabLocSol G a (fun _ => 0) v dv) {θ : R3 → ℝ}
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθc : HasCompactSupport θ) (hG' : IsOpen G')
    (hθ1 : ∀ x ∈ G', θ x = 1) :
    MemLp (fun x => θ x * v x) 2 volume ∧
    MemLp (fun x => θ x • dv x + v x • gradient θ x) 2 volume ∧
    MemLp (fun x => (θ x * v x) • a x) 2 volume ∧
    HabLocSol G' a (fun _ => 0) (fun x => θ x * v x)
      (fun x => θ x • dv x + v x • gradient θ x) := by
  have h1 : MemLp (fun x => θ x * v x) 2 volume :=
    (hs.v2 θ hθ.continuous hθc).ae_eq (Eventually.of_forall fun x => mul_comm _ _)
  have hg := continuous_gradient_of_contDiff hθ
  have hgc := hasCompactSupport_gradient hθc
  have h2 : MemLp (fun x => v x • gradient θ x) 2 volume := by
    refine (hs.v2 (fun x => ‖gradient θ x‖) hg.norm hgc.norm).mono
      (hs.lv.aestronglyMeasurable.smul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_mul, norm_norm]
  have h3 : MemLp (fun x => θ x • dv x + v x • gradient θ x) 2 volume :=
    (hs.dv2 θ hθ.continuous hθc).add h2
  have h4 : MemLp (fun x => (θ x * v x) • a x) 2 volume :=
    (hs.va2 θ hθ.continuous hθc).ae_eq (Eventually.of_forall fun x => smul_smul _ _ _)
  refine ⟨h1, h3, h4,
    { lv := h1.locallyIntegrable (by norm_num)
      ldv := h3.locallyIntegrable (by norm_num)
      v2 := MemLp.memL2Loc h1
      dv2 := memL2LocV_of_memLp h3
      va2 := memL2LocV_of_memLp h4
      laa := ((integrable_inner_of_memLp h4 ha2).congr
        (Eventually.of_forall fun y => ?_)).locallyIntegrable
      ldva := (integrable_inner_of_memLp h3 ha2).locallyIntegrable
      lva := h4.locallyIntegrable (by norm_num)
      lf := locallyIntegrable_const 0
      weak := hasWeakGrad_smooth_mul hθ hs.lv hs.ldv hs.weak
      eq := fun φ hφ hφc hφG => ?_ }⟩
  · simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  · rw [← hs.eq φ hφ hφc (hφG.trans hG'G)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ tsupport φ
    · have hxG := hφG hx
      have hgr : gradient θ x = 0 := by
        have : θ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (hG'.mem_nhds hxG) hθ1
        rw [this.gradient_eq, gradient_fun_const]
      rw [hθ1 x hxG, hgr]; simp
    · rw [image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx]; simp

/-! ## Section 2: out of a ball -/

/-- **Zeros leave a ball.** -/
theorem vanish_out_of_ball {G : Set R3} (hG : IsOpen G) {a : R3 → R3} (ham : Measurable a)
    (ha3 : MemLp a 3 volume) (hac : HasCompactSupport a) {v : R3 → ℝ} {dv : R3 → R3}
    (hs : HabLocSol G a (fun _ => 0) v dv) {p x₀ : R3} {r : ℝ} (hr : 0 < r)
    (hx₀ : dist x₀ p = r) (hx₀G : x₀ ∈ G) {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ᵐ x ∂volume, x ∈ ball x₀ ρ → dist x p < r → v x = 0) :
    ∃ δ > 0, ∀ᵐ x ∂volume, x ∈ ball x₀ δ → v x = 0 := by
  have ha2 : MemLp a 2 volume := ha3.mono_exponent_of_measure_support_ne_top
    (s := tsupport a) (fun y hy => image_eq_zero_of_notMem_tsupport hy) hac.measure_lt_top.ne
    (by norm_num)
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG x₀ hx₀G
  -- the cutoff
  set ρ₂ := min (min ε ρ) (r / 2) with hρ₂
  have h0 : 0 < ρ₂ := lt_min (lt_min hε hρ) (by linarith)
  have hρ₂r : ρ₂ ≤ r / 2 := min_le_right _ _
  have hρ₂ρ : ρ₂ ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₂ε : ρ₂ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  let b : ContDiffBump x₀ := ⟨ρ₂ / 2, ρ₂, by linarith, by linarith⟩
  set G' := ball x₀ (ρ₂ / 2)
  have hb0 : ∀ x, x ∉ ball x₀ ρ₂ → b x = 0 := fun x hx => by
    have := b.support_eq; by_contra h
    exact hx (this ▸ (Function.mem_support.mpr h) : x ∈ ball x₀ b.rOut)
  have hb0' : ∀ x, x ∉ closedBall x₀ ρ₂ → b x = 0 ∧ gradient b x = 0 := fun x hx => by
    have h : x ∉ tsupport b := by rw [b.tsupport_eq]; exact hx
    exact ⟨image_eq_zero_of_notMem_tsupport h, gradient_of_notMem_tsupport h⟩
  have hshell : ∀ x, ¬ (r / 2 ≤ dist x p ∧ dist x p ≤ 2 * r) → x ∉ closedBall x₀ ρ₂ := by
    intro x hx hxb
    rw [mem_closedBall] at hxb
    refine hx ⟨?_, ?_⟩
    · have := dist_triangle x₀ x p; rw [dist_comm x₀ x] at this; linarith
    · have := dist_triangle x x₀ p; linarith
  obtain ⟨h1, h2, h3, h4⟩ := localize (G' := G')
    ((ball_subset_ball (by linarith)).trans hεG) ha2 hs b.contDiff b.hasCompactSupport isOpen_ball
    (fun x hx => b.one_of_mem_closedBall (ball_subset_closedBall hx))
  set w : R3 → ℝ := fun x => b x * v x with hw
  set dw : R3 → R3 := fun x => b x • dv x + v x • gradient b x with hdw
  have hwS : InShell p (r / 2) (2 * r) w := fun x hx => by
    simp [hw, (hb0' x (hshell x hx)).1]
  have hdwS : InShell p (r / 2) (2 * r) dw := fun x hx => by
    simp [hdw, (hb0' x (hshell x hx)).1, (hb0' x (hshell x hx)).2]
  have hpG' : p ∉ G' := fun h => by
    rw [mem_ball, dist_comm, hx₀] at h; linarith
  have hK := habLocSol_kelvin (p := p) hr (by linarith : 0 < r / 2) hpG' ham ha3 hwS hdwS h1 h2 h3
    h4
  have hGo : IsOpen (inversion p r ⁻¹' G') := by
    have hco : ContinuousOn (inversion p r) {p}ᶜ := fun y hy =>
      (contDiffAt_inv (r := r) hy).continuousAt.continuousWithinAt
    have := hco.isOpen_inter_preimage isClosed_singleton.isOpen_compl (isOpen_ball : IsOpen G')
    rwa [inter_eq_right.mpr] at this
    intro y hy hyp
    rw [mem_singleton_iff] at hyp
    subst hyp
    rw [mem_preimage, inversion_self] at hy
    exact hpG' hy
  have hIx₀ : inversion p r x₀ = x₀ := by
    rw [← hx₀]; exact inversion_dist_center p x₀
  -- `w = 0` inside the ball, so the transform vanishes outside
  have hz' : ∀ᵐ x ∂volume, dist x p < r → w x = 0 := by
    filter_upwards [hz] with x hx hxp
    by_cases hxb : x ∈ ball x₀ ρ₂
    · simp [hw, hx (ball_subset_ball hρ₂ρ hxb) hxp]
    · simp [hw, hb0 x hxb]
  have hz'' : ∀ᵐ y ∂volume, y ∈ ball x₀ 1 → r < dist y p → kel p r w y = 0 := by
    filter_upwards [(quasi_inv (p := p) hr).ae hz'] with y hy _ hyr
    rw [kel, hy, mul_zero]
    rw [dist_inv_center, div_lt_iff₀ (hr.trans hyr)]; nlinarith
  obtain ⟨δ, hδ, hv0⟩ := vanish_across_sphere hGo (measurable_kelA ham)
    (memLp_kelA hr (by linarith) ham ha3) (hasCompactSupport_kelA hr (by linarith) a) hK hr hx₀
    (by rw [mem_preimage, hIx₀]; exact mem_ball_self (by linarith)) one_pos hz''
  -- back
  have hx₀p : x₀ ≠ p := fun h => by rw [h, dist_self] at hx₀; exact hr.ne hx₀
  have hcont : ContinuousAt (inversion p r) x₀ := (contDiffAt_inv (r := r) hx₀p).continuousAt
  obtain ⟨η, hη, hηδ⟩ := Metric.continuousAt_iff.1 hcont δ hδ
  have hne : ∀ᵐ y : R3 ∂volume, y ≠ p := by simp [ae_iff]
  refine ⟨min η (ρ₂ / 2), lt_min hη (by linarith), ?_⟩
  filter_upwards [(quasi_inv (p := p) hr).ae hv0, hne] with x hx hxp hxb
  have h5 : inversion p r x ∈ ball x₀ δ := by
    have := hηδ (mem_ball.1 (ball_subset_ball (min_le_left _ _) hxb))
    rwa [hIx₀] at this
  have h6 := hx h5
  rw [kel, inversion_inversion p hr.ne', mul_eq_zero] at h6
  have h7 := h6.resolve_left (kmu_pos hr (inversion_ne hr hxp)).ne'
  have h8 : b x = 1 :=
    b.one_of_mem_closedBall (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hxb))
  simpa [hw, h8] using h7

/-! ## Section 3: unique continuation -/

/-- The points near which `v = 0` a.e. -/
def zeroSet (v : R3 → ℝ) : Set R3 := {x | ∃ δ > 0, ∀ᵐ y ∂volume, y ∈ ball x δ → v y = 0}

theorem isOpen_zeroSet (v : R3 → ℝ) : IsOpen (zeroSet v) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨δ, hδ, h⟩
  refine ⟨δ / 2, by linarith, fun z hz => ⟨δ / 2, by linarith, ?_⟩⟩
  filter_upwards [h] with y hy hyz
  refine hy ?_
  rw [mem_ball] at *
  linarith [dist_triangle y z x]

theorem ae_zero_of_subset_zeroSet {v : R3 → ℝ} {s : Set R3} (hs : s ⊆ zeroSet v) :
    ∀ᵐ x ∂volume, x ∈ s → v x = 0 := by
  have h : volume (s ∩ {x | v x ≠ 0}) = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨δ, hδ, h⟩ := hs hx.1
    refine ⟨ball x δ ∩ (s ∩ {x | v x ≠ 0}), inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)) self_mem_nhdsWithin, ?_⟩
    refine measure_mono_null (fun y hy => ?_) h
    exact fun hc => hy.2.2 (hc hy.1)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  simpa [Classical.not_imp] using hx

/-- Zeros fill every ball about a zero that stays in the domain. -/
theorem ball_subset_zeroSet {G : Set R3} (hG : IsOpen G) {a : R3 → R3} (ham : Measurable a)
    (ha3 : MemLp a 3 volume) (hac : HasCompactSupport a) {v : R3 → ℝ} {dv : R3 → R3}
    (hs : HabLocSol G a (fun _ => 0) v dv) {q : R3} (hq : q ∈ zeroSet v) {R : ℝ}
    (hR : ball q R ⊆ G) : ball q R ⊆ zeroSet v := by
  by_contra hcon
  obtain ⟨z, hzR, hz⟩ := Set.not_subset.1 hcon
  -- the closest point outside the zero set
  have hcl : IsClosed (zeroSet v)ᶜ := (isOpen_zeroSet v).isClosed_compl
  obtain ⟨x₀, hx₀, hd⟩ := hcl.exists_infDist_eq_dist ⟨z, hz⟩ q
  have hmin : ∀ y, dist y q < dist x₀ q → y ∈ zeroSet v := by
    intro y hy
    by_contra h
    have := infDist_le_dist_of_mem (x := q) (show y ∈ (zeroSet v)ᶜ from h)
    rw [hd, dist_comm q, dist_comm q] at this
    linarith
  have hr : 0 < dist x₀ q := dist_pos.2 fun h => hx₀ (h ▸ hq)
  have hx₀R : x₀ ∈ ball q R := by
    rw [mem_ball] at *
    by_contra h
    exact hz (hmin z (by linarith))
  refine hx₀ (vanish_out_of_ball hG ham ha3 hac hs hr rfl (hR hx₀R) one_pos ?_)
  filter_upwards [ae_zero_of_subset_zeroSet (v := v) (s := ball q (dist x₀ q))
    fun y hy => hmin y hy] with x hx _ hxq
  exact hx hxq

/-- **Unique continuation** for `-Δv + (div a + ‖a‖²) v = 0`, `a ∈ L³`: a local `H¹` solution on a
preconnected open set that vanishes near one point vanishes a.e. on the set. -/
theorem unique_continuation_rough {G : Set R3} (hG : IsOpen G) (hconn : IsPreconnected G)
    {a : R3 → R3} (ham : Measurable a) (ha3 : MemLp a 3 volume) (hac : HasCompactSupport a)
    {v : R3 → ℝ} {dv : R3 → R3} (hs : HabLocSol G a (fun _ => 0) v dv) {q : R3} (hqG : q ∈ G)
    {ρ : ℝ} (hρ : 0 < ρ) (hz : ∀ᵐ x ∂volume, x ∈ ball q ρ → v x = 0) :
    ∀ᵐ x ∂volume, x ∈ G → v x = 0 := by
  refine ae_zero_of_subset_zeroSet (hconn.subset_of_closure_inter_subset (isOpen_zeroSet v)
    ⟨q, hqG, ρ, hρ, hz⟩ ?_)
  rintro x ⟨hxc, hxG⟩
  obtain ⟨δ, hδ, hδG⟩ := Metric.isOpen_iff.1 hG x hxG
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 hxc (δ / 2) (by linarith)
  refine ball_subset_zeroSet hG ham ha3 hac hs hy (R := δ / 2) (fun z hz => hδG ?_)
    (mem_ball.2 hyx)
  rw [mem_ball] at *
  rw [dist_comm] at hyx
  linarith [dist_triangle z y x]

end MathlibExt.Analysis.Scattering.HabermanRoughUCP3D
