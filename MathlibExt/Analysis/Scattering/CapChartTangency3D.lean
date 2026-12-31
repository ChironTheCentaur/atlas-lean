/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# Tangency of a cap chart at the cap point (`BR-13c-V2`, piece 1)

`A5`'s `CapChart` maps the part of the closed ball `‖x‖ ≤ r` in its source into the closed ball of
radius `ρ`, and `GoodMetric` puts the cap point on `S_ρ`. So `x ↦ ‖e x‖²` is maximal at `p` on
`S_r`, and `De(p)` maps the tangent plane `p^⊥` into `(e p)^⊥`. Dually, `D(e⁻¹)(e p)` maps `(e p)^⊥`
into `p^⊥`, which is what turns a small chart slope into a small global slope: the normal
component of a global displacement is a fixed multiple of the normal component of the chart one.

## Main results

* `inner_fderiv_eq_zero`: first-order tangency for any map differentiable at `p` that sends the
  ball near `p` into a ball and `p` to its boundary sphere.
* `fderiv_comp_symm`: `De(p) ∘ D(e⁻¹)(e p) = id` for a partial homeomorphism.
* `capChart_inner_symm`: for a `CapChart` with `‖e p‖ = ρ`, `⟪p, D(e⁻¹)(e p) w⟫ =
  λ ⟪e p, w⟫` with `λ = ⟪p, D(e⁻¹)(e p) (e p)⟫ / ‖e p‖²`.

## Scope

Exact and at the cap point only. The slope bound on chart pairs near `e p` (with the remainder
of `e⁻¹` to first order) is left to the use in `V2`, since its form depends on how `V2` is stated.
The proof uses a curve on `S_r` through `p` with velocity `u`, `(1 - ‖u‖²t²/r²) p + t u`, which
stays in the closed ball for small `t`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D

namespace MathlibExt.Analysis.Scattering.CapChartTangency3D

/-- A curve on the closed ball through `p ∈ S_r` with velocity `u ⊥ p` at `0`. -/
lemma norm_curve_le {p u : E3} {r : ℝ} (hr : 0 < r) (hp : ‖p‖ = r) (hu : inner ℝ p u = 0)
    {t : ℝ} (ht : t ^ 2 * ‖u‖ ^ 2 ≤ r ^ 2) :
    ‖(1 - ‖u‖ ^ 2 / r ^ 2 * t ^ 2) • p + t • u‖ ≤ r := by
  have hr2 : 0 < r ^ 2 := by positivity
  set a := ‖u‖ ^ 2 / r ^ 2 * t ^ 2 with ha
  have hsq : ‖(1 - a) • p + t • u‖ ^ 2 = (1 - a) ^ 2 * r ^ 2 + t ^ 2 * ‖u‖ ^ 2 := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hu, hp]
    simp only [Real.norm_eq_abs, conj_trivial, mul_zero, mul_pow, sq_abs]
    ring
  have hkey : (1 - a) ^ 2 * r ^ 2 + t ^ 2 * ‖u‖ ^ 2 ≤ r ^ 2 := by
    have h1 : a * r ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by
      rw [ha]; field_simp
    have h2 : a ≤ 1 := by
      rw [ha, div_mul_eq_mul_div, div_le_one hr2]; nlinarith
    have h0 : 0 ≤ a := by rw [ha]; positivity
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have : ‖(1 - a) • p + t • u‖ ^ 2 ≤ r ^ 2 := hsq ▸ hkey
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 this

/-- **First-order tangency.** If `e` is differentiable at `p ∈ S_r`, maps the part of the closed
ball `‖x‖ ≤ r` near `p` into the closed ball of radius `ρ`, and `‖e p‖ = ρ`, then `De(p)` maps
`p^⊥` into `(e p)^⊥`. -/
theorem inner_fderiv_eq_zero {e : E3 → E3} {p u : E3} {r ρ : ℝ} (hr : 0 < r) (hp : ‖p‖ = r)
    (hd : DifferentiableAt ℝ e p) (hin : ∀ᶠ x in 𝓝 p, ‖x‖ ≤ r → ‖e x‖ ≤ ρ) (hep : ‖e p‖ = ρ)
    (hu : inner ℝ p u = 0) : inner ℝ (e p) (fderiv ℝ e p u) = 0 := by
  set k := ‖u‖ ^ 2 / r ^ 2 with hk
  set c : ℝ → E3 := fun t => (1 - k * t ^ 2) • p + t • u with hc
  have hc0 : c 0 = p := by simp [hc]
  have hcd : HasDerivAt c u 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - k * t ^ 2)) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul k).const_sub 1
      simpa using this
    have h2 := h1.smul_const p
    have h3 := (hasDerivAt_id (0 : ℝ)).smul_const u
    have := h2.add h3
    simp only [zero_smul, id, one_smul, zero_add] at this
    exact this
  have hcont : Tendsto c (𝓝 0) (𝓝 p) := hc0 ▸ hcd.continuousAt.tendsto
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 * ‖u‖ ^ 2 ≤ r ^ 2 := by
    have : Tendsto (fun t : ℝ => t ^ 2 * ‖u‖ ^ 2) (𝓝 0) (𝓝 (0 ^ 2 * ‖u‖ ^ 2)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have hmax : IsLocalMax (fun t => ‖e (c t)‖ ^ 2) 0 := by
    filter_upwards [hcont.eventually hin, hev] with t h1 h2
    have := h1 (norm_curve_le hr hp hu h2)
    rw [hc0, hep]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hder : HasDerivAt (fun t => ‖e (c t)‖ ^ 2) (2 * inner ℝ (e p) (fderiv ℝ e p u)) 0 := by
    have hec : HasDerivAt (fun t => e (c t)) (fderiv ℝ e p u) 0 := by
      have hdp : HasFDerivAt e (fderiv ℝ e (c 0)) (c 0) := by rw [hc0]; exact hd.hasFDerivAt
      have := hdp.comp_hasDerivAt (0 : ℝ) hcd
      rw [hc0] at this
      exact this
    have := hec.norm_sq
    simpa [hc0] using this
  have := hmax.hasDerivAt_eq_zero hder
  linarith

/-- The dual form: if `A` is a linear map such that `p ↦ ⟪p, A w⟫` vanishes whenever `⟪q, w⟫ = 0`,
the functional is a multiple of `⟪q, ·⟫`. -/
lemma inner_eq_mul_of_ker {q p : E3} (hq : q ≠ 0) {A : E3 →L[ℝ] E3}
    (hA : ∀ w, inner ℝ q w = 0 → inner ℝ p (A w) = 0) (w : E3) :
    inner ℝ p (A w) = inner ℝ p (A q) / ‖q‖ ^ 2 * inner ℝ q w := by
  have hq2 : (0 : ℝ) < ‖q‖ ^ 2 := by positivity
  set s := inner ℝ q w / ‖q‖ ^ 2 with hs
  have hperp : inner ℝ q (w - s • q) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hs]
    field_simp; ring
  have h := hA _ hperp
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right, sub_eq_zero] at h
  rw [h, hs]; ring

/-- `De(p) ∘ D(e⁻¹)(e p) = id` for a chart that is differentiable at both points. -/
lemma fderiv_comp_symm {e : OpenPartialHomeomorph E3 E3} {p : E3} (hp : p ∈ e.source)
    (hd : DifferentiableAt ℝ e p) (hds : DifferentiableAt ℝ e.symm (e p)) (w : E3) :
    fderiv ℝ e p (fderiv ℝ e.symm (e p) w) = w := by
  have hsp : e.symm (e p) = p := e.left_inv hp
  have hd' : HasFDerivAt e (fderiv ℝ e p) (e.symm (e p)) := by rw [hsp]; exact hd.hasFDerivAt
  have hcomp := hd'.comp (e p) hds.hasFDerivAt
  have hid : HasFDerivAt (fun y => y) (ContinuousLinearMap.id ℝ E3) (e p) := hasFDerivAt_id _
  have hev : (fun y => y) =ᶠ[𝓝 (e p)] e ∘ e.symm :=
    (e.eventually_right_inverse (e.map_source hp)).mono fun y hy => hy.symm
  have := (hid.congr_of_eventuallyEq hev.symm).unique hcomp
  have h := congrArg (fun L : E3 →L[ℝ] E3 => L w) this
  simpa using h.symm

/-- **Tangency of a cap chart at the cap point.** For a `CapChart` of `p ∈ S_r` with `‖e p‖ = ρ`,
the functional `w ↦ ⟪p, D(e⁻¹)(e p) w⟫` is a multiple of `w ↦ ⟪e p, w⟫`: `D(e⁻¹)(e p)` maps the
tangent plane `(e p)^⊥` of `S_ρ` into the tangent plane `p^⊥` of `S_r`. -/
theorem capChart_inner_symm {G g : Form3D} {r ρ : ℝ} {p : E3} {e : OpenPartialHomeomorph E3 E3}
    (hc : CapChart G r p e g ρ) (hr : 0 < r) (hp : ‖p‖ = r) (hρ : 0 < ρ) (hep : ‖e p‖ = ρ)
    (w : E3) :
    inner ℝ p (fderiv ℝ e.symm (e p) w) =
      inner ℝ p (fderiv ℝ e.symm (e p) (e p)) / ‖e p‖ ^ 2 * inner ℝ (e p) w := by
  have hsrc : e.source ∈ 𝓝 p := e.open_source.mem_nhds hc.mem
  have htgt : e.target ∈ 𝓝 (e p) := e.open_target.mem_nhds (e.map_source hc.mem)
  have hd : DifferentiableAt ℝ e p :=
    ((hc.smooth.contDiffAt hsrc).differentiableAt (by simp))
  have hds : DifferentiableAt ℝ e.symm (e p) :=
    ((hc.smooth_symm.contDiffAt htgt).differentiableAt (by simp))
  have hin : ∀ᶠ x in 𝓝 p, ‖x‖ ≤ r → ‖e x‖ ≤ ρ :=
    Filter.mem_of_superset hsrc fun x hx hxr => hc.inside x hx hxr
  have hq : e p ≠ 0 := by rw [← norm_pos_iff, hep]; exact hρ
  -- `De(p)` kills the normal direction only on `p^⊥`
  have htan : ∀ u, inner ℝ p u = 0 → inner ℝ (e p) (fderiv ℝ e p u) = 0 :=
    fun u hu => inner_fderiv_eq_zero hr hp hd hin hep hu
  have hr2 : (0 : ℝ) < ‖p‖ ^ 2 := by rw [hp]; positivity
  have hp0 : ‖p‖ ≠ 0 := by rw [hp]; exact hr.ne'
  have hsplit : ∀ u : E3, inner ℝ (e p) (fderiv ℝ e p u) =
      inner ℝ p u / ‖p‖ ^ 2 * inner ℝ (e p) (fderiv ℝ e p p) := by
    intro u
    have hperp : inner ℝ p (u - (inner ℝ p u / ‖p‖ ^ 2) • p) = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp; ring
    have := htan _ hperp
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, sub_eq_zero] at this
    exact this
  have hnz : inner ℝ (e p) (fderiv ℝ e p p) ≠ 0 := by
    intro h0
    have h1 := hsplit (fderiv ℝ e.symm (e p) (e p))
    rw [fderiv_comp_symm hc.mem hd hds, h0, mul_zero, real_inner_self_eq_norm_sq] at h1
    exact hq (by simpa using h1)
  refine inner_eq_mul_of_ker hq (fun v hv => ?_) w
  have h1 := hsplit (fderiv ℝ e.symm (e p) v)
  rw [fderiv_comp_symm hc.mem hd hds, hv] at h1
  have h2 : inner ℝ p (fderiv ℝ e.symm (e p) v) / ‖p‖ ^ 2 = 0 :=
    (mul_eq_zero.1 h1.symm).resolve_right hnz
  rcases div_eq_zero_iff.1 h2 with h | h
  · exact h
  · exact absurd h hr2.ne'

end MathlibExt.Analysis.Scattering.CapChartTangency3D
