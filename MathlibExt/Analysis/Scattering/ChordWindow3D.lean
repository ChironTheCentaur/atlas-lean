/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordKernelReg3D

/-!
# The window of a chord around a launch (`BR-13c-V2`)

Bounds that place the chart part of a global chord inside the chord and the support of the
pulled field inside the chart part.

## Main results

* `norm_vel_le`, `dist_le`: a unit chord moves at Euclidean speed at most `1 / √c₀`.
* `exitT_ge`: on small launches at points of norm at most `R - d`, `exitT ≥ d √c₀`
  (from `LaunchChordsOn`).
* `window_ge`: a point of norm at most `R - d` is at least `d √c₀` from both ends of its chord.
* `chordTransform_eq_window`: the transform is an integral over `(-τ, τ)` around `t₀` when the
  field vanishes on the chord at times `|t - t₀| ≥ τ`.
* `CollarMetricBounds.mono`: the collar bounds pass to thinner shells.
* `pullField_chord_eq_zero`: by `chord_noReentry`, the pulled field vanishes on the chord far
  from `t₀`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ChordNoReentry3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordWindow3D

variable {G : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3} {r_in R T c₀ : ℝ}

/-- A unit chord has Euclidean speed at most `1 / √c₀`. -/
lemma norm_vel_le (hc₀ : 0 < c₀)
    (hlow : ∀ x ∈ outerShell3D r_in R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ G x w w)
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r_in R T) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ‖γ' t‖ ≤ (√c₀)⁻¹ := by
  have h1 := hlow _ (hγ.in_shell t ht) (γ' t)
  rw [hγ.unit t ht] at h1
  have hs : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have h2 : (√c₀ * ‖γ' t‖) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hc₀.le]; linarith
  have h3 : √c₀ * ‖γ' t‖ ≤ 1 :=
    (pow_le_one_iff_of_nonneg (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h2
  rw [inv_eq_one_div, le_div_iff₀ hs]
  linarith

/-- Along a unit chord, positions move at most `|t - s| / √c₀`. -/
lemma dist_le (hc₀ : 0 < c₀)
    (hlow : ∀ x ∈ outerShell3D r_in R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ G x w w)
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r_in R T) {s t : ℝ} (hs : s ∈ Icc (-T) T)
    (ht : t ∈ Icc (-T) T) : ‖γ t - γ s‖ ≤ (√c₀)⁻¹ * |t - s| := by
  have := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := γ) (f' := γ') (C := (√c₀)⁻¹) (fun u hu => hγ.hasDeriv_γ u hu)
    (fun u hu => norm_vel_le hc₀ hlow hγ hu) hs ht
  rwa [Real.norm_eq_abs] at this

/-- **Exit times are bounded below away from the outer sphere.** Every small launch at a point of
norm at most `R - d` reaches `S_R` no sooner than `d √c₀`. -/
lemma exitT_ge (hc₀ : 0 < c₀)
    (hlow : ∀ x ∈ outerShell3D r_in R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ G x w w)
    {exitT : E3 → E3 → ℝ} {U : Set E3} {σ d : ℝ}
    (hL : LaunchChordsOn G Dg r_in R exitT U σ) {q : E3 × E3} (hq : q ∈ smallLaunches G U σ)
    (hd : ‖q.1‖ ≤ R - d) : d * √c₀ ≤ exitT q.1 q.2 := by
  obtain ⟨γ, γ', γ'', T, t₀, hγ, -, hT, ht₀, h0, -, hex⟩ := hL q.1 hq.1 q.2 hq.2.1 hq.2.2
  have hTT : T ∈ Icc (-T) T := ⟨by linarith [hγ.hτ], le_rfl⟩
  have h1 := dist_le hc₀ hlow hγ ht₀ hTT
  have h2 : ‖γ T‖ - ‖γ t₀‖ ≤ ‖γ T - γ t₀‖ := norm_sub_norm_le _ _
  rw [hT, h0, abs_of_nonneg (by linarith [ht₀.2])] at *
  rw [hex]
  have hs : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have h3 : d ≤ (√c₀)⁻¹ * (T - t₀) := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hs.le
  rw [mul_comm (√c₀)⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one] at h4
  exact h4

/-- **The transform over a chord is an integral over a window around `t₀`** when the field
vanishes on the chord at times `|t - t₀| ≥ τ`. -/
lemma chordTransform_eq_window (DΦ₂ : Weight) (F : E3 → E3) {t₀ τ : ℝ}
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r_in R T)
    (hw₁ : -T ≤ t₀ - τ) (hw₂ : t₀ + τ ≤ T)
    (hNR : ∀ t ∈ Icc (-T) T, τ ≤ |t - t₀| → F (γ t) = 0) :
    chordTransform G DΦ₂ F γ γ' T =
      ∫ u in Ioo (-τ) τ, DΦ₂ (γ (t₀ + u), γ' (t₀ + u)) (T - t₀ - u)
        (0, projP G (γ (t₀ + u)) (γ' (t₀ + u)) (F (γ (t₀ + u)))) := by
  set H : ℝ → E3 × E3 := fun t => DΦ₂ (γ t, γ' t) (T - t) (0, projP G (γ t) (γ' t) (F (γ t)))
  have hT := hγ.hτ
  have h1 : chordTransform G DΦ₂ F γ γ' T = ∫ u in (-T - t₀)..(T - t₀), H (t₀ + u) := by
    have h0 : chordTransform G DΦ₂ F γ γ' T = ∫ s in (0 : ℝ)..2 * T, H (s - T) := by
      rw [chordTransform]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      simp only [H, show T - (s - T) = 2 * T - s by ring]
    have := intervalIntegral.integral_comp_add_right (fun s => H (s - T)) (T + t₀)
      (a := -T - t₀) (b := T - t₀)
    simp only [show -T - t₀ + (T + t₀) = 0 by ring, show T - t₀ + (T + t₀) = 2 * T by ring]
      at this
    rw [h0, ← this]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [show u + (T + t₀) - T = t₀ + u by ring]
  rw [h1, intervalIntegral.integral_of_le (by linarith)]
  have h2 : ∫ u in Ioc (-T - t₀) (T - t₀), H (t₀ + u) =
      ∫ u in Ioc (-T - t₀) (T - t₀), (Ioo (-τ) τ).indicator (fun u => H (t₀ + u)) u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    by_cases hin : u ∈ Ioo (-τ) τ
    · rw [indicator_of_mem hin]
    · rw [indicator_of_notMem hin]
      have hm : t₀ + u ∈ Icc (-T) T := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hab : τ ≤ |t₀ + u - t₀| := by
        rw [show t₀ + u - t₀ = u by ring]
        by_contra hlt
        exact hin (abs_lt.1 (not_le.1 hlt))
      simp only [H, hNR _ hm hab, projP]
      simp only [map_zero, smul_zero, _root_.zero_apply, mul_zero, zero_smul,
        sub_zero, Prod.mk_zero_zero]
  rw [h2, setIntegral_indicator measurableSet_Ioo]
  have hset : Ioc (-T - t₀) (T - t₀) ∩ Ioo (-τ) τ = Ioo (-τ) τ := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  rw [hset]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  simp only [H, show T - (t₀ + u) = T - t₀ - u by ring]

/-- **Both exits are far from a point well inside.** If `‖γ t₀‖ ≤ R - d` on a unit chord with
both ends on `S_R`, then `t₀` is at least `d √c₀` from both ends. -/
lemma window_ge (hc₀ : 0 < c₀)
    (hlow : ∀ x ∈ outerShell3D r_in R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ G x w w)
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r_in R T) (e₁ : ‖γ (-T)‖ = R) (e₂ : ‖γ T‖ = R)
    {t₀ d : ℝ} (ht₀ : t₀ ∈ Icc (-T) T) (hd : ‖γ t₀‖ ≤ R - d) :
    d * √c₀ ≤ T - t₀ ∧ d * √c₀ ≤ T + t₀ := by
  have hT := hγ.hτ
  have hs : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have key : ∀ t ∈ Icc (-T) T, ‖γ t‖ = R → d * √c₀ ≤ |t - t₀| := fun t ht hR => by
    have h1 := dist_le hc₀ hlow hγ ht₀ ht
    have h2 : ‖γ t‖ - ‖γ t₀‖ ≤ ‖γ t - γ t₀‖ := norm_sub_norm_le _ _
    have h3 : d ≤ (√c₀)⁻¹ * |t - t₀| := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hs.le
    rwa [mul_comm (√c₀)⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one] at h4
  have k1 := key T ⟨by linarith, le_rfl⟩ e₂
  have k2 := key (-T) ⟨le_rfl, by linarith⟩ e₁
  rw [abs_of_nonneg (by linarith [ht₀.2])] at k1
  rw [abs_of_nonpos (by linarith [ht₀.1])] at k2
  constructor <;> linarith

/-- The collar bounds on a shell give them on every thinner shell with the same outer sphere. -/
lemma CollarMetricBounds.mono {r₀ r₁ C M : ℝ}
    (hg : CollarMetricBounds G Dg r₀ R c₀ C M) (h : r₀ ≤ r₁) :
    CollarMetricBounds G Dg r₁ R c₀ C M where
  symm := hg.symm
  cont := hg.cont
  deriv := hg.deriv
  lower x hx := hg.lower x ⟨h.trans hx.1, hx.2⟩
  upper x hx := hg.upper x ⟨h.trans hx.1, hx.2⟩
  deriv_bd x hx := hg.deriv_bd x ⟨h.trans hx.1, hx.2⟩

/-- **The pulled field vanishes on the chord far from `t₀`.** If `F ∘ e` is supported, on the
source, in the `ε`-ball around `p ∈ S_r`, and the chord passes within `ε` of `p` at `t₀` with
radial velocity at most `s`, then `pullField e F` vanishes on the chord at times
`|t - t₀| ≥ τ` for every `τ` above the no-re-entry bound. -/
lemma pullField_chord_eq_zero {C M : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds G Dg r_in R c₀ C M)
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r_in R T) {e : OpenPartialHomeomorph E3 E3}
    {F : E3 → E3} {p : E3} {r ε s t₀ τ : ℝ} (hp : ‖p‖ = r) (hε : 0 ≤ ε) (hεr : ε ≤ r)
    (hA : ∀ y ∈ e.source, F (e y) ≠ 0 → ‖y - p‖ ≤ ε) (ht₀ : t₀ ∈ Icc (-T) T)
    (h₀ : ‖γ t₀ - p‖ ≤ ε) (hs : |inner ℝ (γ t₀) (γ' t₀)| ≤ s)
    (hτ : 2 * s / convexConst c₀ C M R + 2 * √(r * ε / convexConst c₀ C M R) < τ) :
    ∀ t ∈ Icc (-T) T, τ ≤ |t - t₀| → pullField e F (γ t) = 0 := by
  intro t ht htτ
  classical
  by_cases hsrc : γ t ∈ e.source
  · simp only [pullField, hsrc, ite_true]
    by_contra hF
    have h1 := hA _ hsrc hF
    have := chord_noReentry hc₀ hC hM hconv hg hγ hp hε hεr ht₀ ht h₀ h1 hs
    linarith
  · simp only [pullField, hsrc, ite_false]

end MathlibExt.Analysis.Scattering.ChordWindow3D
