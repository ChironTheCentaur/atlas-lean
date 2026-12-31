/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
public import MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D

/-!
# The vector lens-cap estimate for the flat metric and the free flow (BR-13c V0b)

`VecLensCapCarlemanInjectivity3D` (#1600) reduces gradient-field injectivity of the `DΦ₂`-weighted
vector transform on a lens cap to one estimate, `VecLensCapCoercivity`, which it leaves as a
hypothesis. This file proves that hypothesis for the flat metric `euclid3D` with the free-flow
weight `(euclidChordFlow r₀ R).DΦ₂` of #1579, on every cap whose lower face lies above the core.

## Main results

* `vecLensCapCoercivity_euclidFlow` (headline): `VecLensCapCoercivity euclid3D 0
  (euclidChordFlow r₀ R).DΦ₂ r₀ R x₀ d r η` whenever `r₀ < r - η`. The launch weights are
  `vecW ψ x₀ d = capWeight ψ • P_w ∘ snd`; the constant is a third of the scalar one.
* `vecChordTransform_euclid_snd`: through `z` in the open ball, in a unit direction whose line
  clears the core, every chord of `IsVecChordTransform` is the segment of the line between its
  exits, so the velocity part of the chosen transform is `P_w ∫ F(z + t w) dt`, whatever the
  choice. The flow weight is `DΦ₂(p, τ)(0, b) = (τ b, b)`.
* `vecCapForm_euclid_eq`: #1600's `vecCapForm` with the weights `vecW` is `Σᵢ capForm(Fᵢ)`, exactly
  (for `F` bounded, measurable and supported in the cap). `P_w` is an involution for unit `w`; the
  integrals split because every integrand is bounded, measurable and supported in the ball.
* `lensCapCoercivity_euclid_capWeight`: #1589's `lensCapCoercivity_euclid` with the weight
  `capWeight ψ` named instead of hidden behind `∃`, so that it is known to be measurable. Same
  proof.

## Scope

* FLAT ONLY: Euclidean metric, free flow, straight chords. No curved metric, no comparison.
* `collarGradInjectivity_euclidFlow`: end to end, #1600's glue plus the glue form give
  `CollarGradInjectivity` for the flat metric and the free flow with no open hypothesis.
* `vecLensCapCoercivity_euclidFlow_glue`: the headline at inner radius `r_c - 2η`, the form the
  glue of #1600 (BR-FIX-1) consumes, for the free-flow weight of a package built on any shell
  (the weight does not depend on the shell). The test twin applies it.
* #1592's `vecCapForm` (defined there as `Σᵢ capForm`) is not used: the identity it leaves
  open ("the identity of the integrals is NOT formalized") is `vecCapForm_euclid_eq` here.

## References

No mathematical novelty is claimed.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped ContDiff InnerProductSpace
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapSymbol3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D
  (sq_sum_three_le h1_component_le exists_test_pos)

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D

variable {r₀ R r d η h m : ℝ} {x₀ z : E3}

/-! ## The Euclidean scalar bound with the weight named -/

/-- `lensCapCoercivity_euclid` with the launch weight `capWeight ψ` named, so that it is known to be
measurable. Same proof. -/
theorem lensCapCoercivity_euclid_capWeight (hR : 0 < R) (hrR : r ≤ R) (hx : ‖x₀‖ = r)
    (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hη : r₀ < r - η) :
    ∃ (S h₀ c : ℝ) (k : ℕ) (ψ : ℝ → ℝ), 0 < h₀ ∧ 0 < c ∧ Continuous ψ ∧
      (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧ (∀ l, S ≤ |l| → ψ l = 0) ∧
      (∀ h ∈ Ioo 0 h₀, (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) ∧
      ∀ h ∈ Ioo 0 h₀, ∀ F : E3 → ℝ, Measurable F → (∃ m, ∀ z, |F z| ≤ m) →
        (∀ z ∉ lensCap x₀ d r η, F z = 0) → ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2 ≤
            ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
              capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F := by
  obtain ⟨S, c, ε, ψ, g₁, g₂, g₃, hS1, hc, hψ, he, hψb, hψ0, H, hsym⟩ := exists_cutoff_symbol
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  have hρ : 0 ≤ (1 + d) * r - η := by nlinarith
  set gap := ((1 + d) * r - η) ^ 2 - (r₀ + d * r) ^ 2 with hgap
  have hgap0 : 0 < gap := sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  obtain ⟨κ, hκ, hker⟩ := kernel_coercive H he hψ (fun l => (hψb l).1) hc hsym ((1 + d) * r + 1)
    (by nlinarith)
  have hcl' : ∀ h ∈ Ioo 0 (min 1 (gap / (2 * S) ^ 2)),
      (r₀ + d * r) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + d) * r - η) ^ 2 := fun h hh => by
    have h2 := hh.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  refine ⟨2 * S, min 1 (gap / (2 * S) ^ 2), κ, 3, ψ, by positivity, hκ, hψ, hψb, hψ0, hcl',
    fun h hh F hFm ⟨m, hm⟩ hF φ hφ hφc => ?_⟩
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hcl := hcl' h hh
  rw [capForm_eq_kernel hR hrR hx hd hr₀ hρ hcl hh0 hψ (fun l => (hψb l).1) (fun l => (hψb l).2)
    hψ0 hF hFm hm]
  have huz : ∀ p, (1 + d) * r + 1 < ‖p‖ → capU x₀ d ((1 + d) * r - η) h F p = 0 := fun p hp => by
    rw [capU, hF _ fun hc => ?_, mul_zero]
    have h3 := norm_add_le (p - d • x₀) (d • x₀)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hd, hx] at h3
    linarith [hc.1]
  have key := hker h hh0 hh1 (capU x₀ d ((1 + d) * r - η) h F)
    (by unfold capU; fun_prop)
    ⟨Real.exp ((((1 + d) * r + 1) ^ 2 - ((1 + d) * r - η) ^ 2) / 2 / h) * m, fun p => by
      by_cases hp : (1 + d) * r + 1 < ‖p‖
      · rw [huz p hp, abs_zero]
        have := (abs_nonneg _).trans (hm 0); positivity
      · rw [capU, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h4 := pow_le_pow_left₀ (norm_nonneg p) (not_lt.1 hp) 2
        gcongr
        exact hm _⟩ huz
    (fun p => φ (p - d • x₀)) (hφ.comp (contDiff_id.sub contDiff_const))
    (hφc.comp_homeomorph (Homeomorph.subRight (d • x₀)))
  have hd1 : ∀ p, fderiv ℝ (fun p => φ (p - d • x₀)) p = fderiv ℝ φ (p - d • x₀) :=
    fun p => fderiv_comp_sub _
  simp only [hd1, capU] at key
  rw [integral_sub_right_eq_self (fun p => φ p ^ 2) (d • x₀),
    integral_sub_right_eq_self (fun p => ‖fderiv ℝ φ p‖ ^ 2) (d • x₀)] at key
  have hI : ∫ p : E3, Real.exp ((‖p‖ ^ 2 - ((1 + d) * r - η) ^ 2) / 2 / h) * F (p - d • x₀) *
      φ (p - d • x₀) = ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z := by
    rw [← integral_sub_right_eq_self
      (fun z => Real.exp (capDepth x₀ d r η z / h) * F z * φ z) (d • x₀)]
    simp only [sub_add_cancel, capDepth]
  rw [hI] at key
  have h5 := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hh0.le)
  calc _ = h⁻¹ * (κ * h ^ 4 * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2) := by
        field_simp
    _ ≤ _ := h5
    _ = _ := by simp only [capU]; ring

/-! ## The weight `P_v` of the flat metric, as a linear map -/

/-- `P_v u = ⟪v, v⟫ u − 2 ⟪u, v⟫ v`, as a continuous linear map of `u`. -/
def reflL (v : E3) : E3 →L[ℝ] E3 :=
  (inner ℝ v v) • ContinuousLinearMap.id ℝ E3 - (2 : ℝ) • (innerSL ℝ v).smulRight v

theorem reflL_apply (v u : E3) : reflL v u = inner ℝ v v • u - (2 * inner ℝ u v) • v := by
  simp only [reflL, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_comm u v, smul_smul]

theorem projP_euclid (x v u : E3) : projP euclid3D x v u = reflL v u := by
  rw [reflL_apply]; rfl

/-- For a unit `v`, `P_v` is an involution. -/
theorem reflL_reflL {v : E3} (hv : ‖v‖ = 1) (u : E3) : reflL v (reflL v u) = u := by
  have h1 : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  simp only [reflL_apply, h1, one_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm v u]
  module

theorem norm_reflL_le {v : E3} (hv : ‖v‖ = 1) : ‖reflL v‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  have h1 : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [reflL_apply, h1, one_smul]
  calc ‖u - (2 * inner ℝ u v) • v‖ ≤ ‖u‖ + ‖(2 * inner ℝ u v) • v‖ := norm_sub_le _ _
    _ = ‖u‖ + 2 * |inner ℝ u v| := by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
    _ ≤ ‖u‖ + 2 * ‖u‖ := by
        gcongr
        exact (abs_real_inner_le_norm u v).trans (by rw [hv, mul_one])
    _ = 3 * ‖u‖ := by ring

/-! ## Flat chords are segments of lines -/

section Chord

variable {F : E3 → E3} {w : E3}

theorem euclidFlow_DΦ₂_apply (p : E3 × E3) (τ : ℝ) (b : E3) :
    (euclidChordFlow r₀ R).DΦ₂ p τ (0, b) = (τ • b, b) := by
  simp [euclidChordFlow]

/-- Outside the two exits a line is outside the ball. -/
theorem lt_norm_of_notMem (hw : ‖w‖ = 1) {a b u : ℝ} (hab : a < b) (ha : ‖z + a • w‖ = R)
    (hb : ‖z + b • w‖ = R) (hu : u ∉ Icc a b) : R < ‖z + u • w‖ := by
  have hR : 0 ≤ R := ha ▸ norm_nonneg _
  have ea := norm_add_smul_sq z hw a
  have eb := norm_add_smul_sq z hw b
  have eu := norm_add_smul_sq z hw u
  rw [ha] at ea; rw [hb] at eb
  have hs : a + b + 2 * inner ℝ z w = 0 := by
    have : (a - b) * (a + b + 2 * inner ℝ z w) = 0 := by linear_combination eb - ea
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
  have hpos : 0 < (u - a) * (u - b) := by
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with h | h
    · nlinarith
    · nlinarith
  have e : ‖z + u • w‖ ^ 2 - R ^ 2 = (u - a) * (u - b) := by
    linear_combination eu - eb + (u - b) * hs
  have : R ^ 2 < ‖z + u • w‖ ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

theorem integrable_line (hR : 0 ≤ R) (hFm : Measurable F) (hFb : ∀ x, ‖F x‖ ≤ m)
    (hFR : ∀ x : E3, R < ‖x‖ → F x = 0) (z w : E3) (hw : ‖w‖ = 1) :
    Integrable fun t : ℝ => F (z + t • w) := by
  have hm : Measurable fun t : ℝ => F (z + t • w) := hFm.comp (by fun_prop)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-(‖z‖ + R)) (‖z‖ + R))
    (Measure.integrableOn_of_bounded (M := m) measure_Icc_lt_top.ne hm.aestronglyMeasurable
      (Eventually.of_forall fun t => hFb _)) fun t ht => hFR _ ?_
  have hz := norm_nonneg z
  have ht' : ‖z‖ + R < |t| := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have h3 := norm_sub_norm_le (t • w) (-z)
  rw [norm_smul, hw, mul_one, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at h3
  linarith

/-- **The flat vector transform is the line integral.** Through a point `z` of the open ball, in a
unit direction `w` whose line clears the core, every chord of #1600's `IsVecChordTransform` is the
segment of the line between its two exits, and the velocity part of its transform is
`P_w ∫ F(z + t w) dt`. In particular the choice in `vecChordTransform` does not matter here. -/
theorem vecChordTransform_euclid_snd (hR : 0 < R) (hz : ‖z‖ < R) (hw : ‖w‖ = 1)
    (hcl : ∀ t : ℝ, r₀ ≤ ‖z + t • w‖) (hFm : Measurable F) (hFb : ∀ x, ‖F x‖ ≤ m)
    (hFR : ∀ x : E3, R < ‖x‖ → F x = 0) :
    (vecChordTransform euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂ r₀ R F z w).2 =
      reflL w (∫ t : ℝ, F (z + t • w)) := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hFb 0)
  -- every chord gives the line integral
  have hall : ∀ I, IsVecChordTransform euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂
      r₀ R F z w I → I.2 = reflL w (∫ t : ℝ, F (z + t • w)) := by
    rintro I ⟨γ, γ', γ'', T, t₀, hγ, ht₀, hz0, hv0, hm1, hp1, rfl⟩
    have hT := hγ.hτ
    have aff := euclid_geodesic_affine hγ
    have hv : γ' (-T) = w := by rw [← hv0, (aff t₀ ht₀).1]
    have hline : ∀ t ∈ Icc (-T) T, γ t = z + (t - t₀) • w ∧ γ' t = w := fun t ht => by
      refine ⟨?_, (aff t ht).1.trans hv⟩
      rw [(aff t ht).2, hv, ← hz0, (aff t₀ ht₀).2, hv]
      module
    set φ : ℝ → E3 := fun s => F (z + (s - (T + t₀)) • w) with hφ
    have hcongr : EqOn (fun s => (euclidChordFlow r₀ R).DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP euclid3D (γ (s - T)) (γ' (s - T)) (F (γ (s - T)))))
        (fun s => ((2 * T - s) • reflL w (φ s), reflL w (φ s))) (uIcc 0 (2 * T)) := by
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      have hs' : s - T ∈ Icc (-T) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨e1, e2⟩ := hline _ hs'
      have e3 : s - T - t₀ = s - (T + t₀) := by ring
      simp only [e1, e2, e3, projP_euclid, euclidFlow_DΦ₂_apply, φ]
    have hφm : Measurable φ := hFm.comp (by fun_prop)
    have hφi : IntegrableOn φ (Ioc 0 (2 * T)) :=
      Measure.integrableOn_of_bounded (M := m) measure_Ioc_lt_top.ne hφm.aestronglyMeasurable
        (Eventually.of_forall fun s => hFb _)
    have hRi : IntegrableOn (fun s => reflL w (φ s)) (Ioc 0 (2 * T)) :=
      (reflL w).integrable_comp hφi
    have hLi : IntegrableOn (fun s => (2 * T - s) • reflL w (φ s)) (Ioc 0 (2 * T)) := by
      refine Measure.integrableOn_of_bounded (M := 2 * T * (3 * m)) measure_Ioc_lt_top.ne
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      refine mul_le_mul (by linarith [hs.1]) ?_ (norm_nonneg _) (by linarith)
      exact ((reflL w).le_opNorm _).trans (mul_le_mul (norm_reflL_le hw) (hFb _) (norm_nonneg _)
        (by norm_num))
    rw [chordTransform, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_of_le (by linarith), integral_pair hLi hRi,
      (reflL w).integral_comp_comm hφi]
    change reflL w (∫ s in Ioc 0 (2 * T), φ s) = _
    congr 1
    rw [← intervalIntegral.integral_of_le (by linarith), hφ,
      intervalIntegral.integral_comp_sub_right (fun u => F (z + u • w)),
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    have ha : ‖z + (0 - (T + t₀)) • w‖ = R := by
      rw [show (0 : ℝ) - (T + t₀) = -T - t₀ by ring, ← (hline (-T) ⟨le_rfl, by linarith⟩).1]
      exact hm1
    have hb : ‖z + (2 * T - (T + t₀)) • w‖ = R := by
      rw [show 2 * T - (T + t₀) = T - t₀ by ring, ← (hline T ⟨by linarith, le_rfl⟩).1]
      exact hp1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu =>
      hFR _ (lt_norm_of_notMem hw (by linarith) ha hb hu)
  -- one chord exists: the segment of the line between its exits
  set s := inner ℝ z w
  have hq0 : 0 ≤ s ^ 2 + R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set q := √(s ^ 2 + R ^ 2 - ‖z‖ ^ 2)
  have hq2 : q ^ 2 = s ^ 2 + R ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt hq0
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : |s| < q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg z])
  have hsl := neg_abs_le s
  have hsr := le_abs_self s
  have key : ∀ t : ℝ, ‖z + (t - s) • w‖ ^ 2 = R ^ 2 + (t ^ 2 - q ^ 2) := fun t => by
    rw [norm_add_smul_sq _ hw, hq2]; ring
  have hgeo : IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) (fun t => z + (t - s) • w)
      (fun _ => w) (fun _ => 0) r₀ R q :=
    { hτ := by linarith [abs_nonneg s]
      in_shell := fun t ht => by
        refine ⟨hcl _, ?_⟩
        have h1 : t ^ 2 ≤ q ^ 2 := by nlinarith [ht.1, ht.2]
        have := key t
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 (by nlinarith)
      hasDeriv_γ := fun t _ => by
        simpa using (((hasDerivAt_id t).sub_const s).smul_const w).const_add z |>.hasDerivWithinAt
      hasDeriv_γ' := fun t _ => hasDerivWithinAt_const _ _ _
      ode := fun t _ v => by simp [euclid3D, koszulForm]
      unit := fun t _ => by
        change inner ℝ w w = 1
        rw [real_inner_self_eq_norm_sq, hw, one_pow] }
  have hnorm : ∀ t : ℝ, t ^ 2 = q ^ 2 → ‖z + (t - s) • w‖ = R := fun t ht => by
    have := key t; rw [ht, sub_self, add_zero] at this
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 this
  have hex : ∃ I, IsVecChordTransform euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂
      r₀ R F z w I :=
    ⟨_, _, _, _, q, s, hgeo, ⟨by linarith, by linarith⟩, by simp, rfl,
      hnorm _ (by ring), hnorm _ rfl, rfl⟩
  rw [vecChordTransform, dite_eq_left hex]
  exact hall _ hex.choose_spec

end Chord

/-! ## The vector form is the sum of the scalar forms -/

section Form

variable {ψ : ℝ → ℝ} {F : E3 → E3} {S : ℝ}

/-- The launch weights: `capWeight ψ` times `P_w` applied to the velocity part. -/
def vecW (ψ : ℝ → ℝ) (x₀ : E3) (d : ℝ) (h : ℝ) (z : E3) (w : Dir) : (E3 × E3) →L[ℝ] E3 :=
  capWeight ψ x₀ d h z w • (reflL (w : E3)).comp (ContinuousLinearMap.snd ℝ E3 E3)

theorem launch_euclid3D (z : E3) (w : Dir) : launch euclid3D z w = w :=
  launch_euclid z (mem_sphere_zero_iff_norm.1 w.2)

/-- The line integral of one component is bounded on the closed ball. -/
theorem abs_line_le (hR : 0 ≤ R) (hFb : ∀ x, ‖F x‖ ≤ m)
    (hFR : ∀ x : E3, R < ‖x‖ → F x = 0) {z : E3} (hz : ‖z‖ ≤ R) {w : E3} (hw : ‖w‖ = 1)
    (i : Fin 3) : |∫ t : ℝ, F (z + t • w) i| ≤ m * (4 * R) := by
  have hzero : ∀ t ∉ Icc (-(2 * R)) (2 * R), F (z + t • w) i = 0 := fun t ht => by
    have ht' : 2 * R < |t| := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h3 := norm_sub_norm_le (t • w) (-z)
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at h3
    rw [hFR _ (by linarith)]; rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t _ =>
    (PiLp.norm_apply_le (F (z + t • w)) i).trans (hFb _)).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]; ring

theorem measurable_line (hFm : Measurable F) (i : Fin 3) :
    Measurable fun p : E3 × Dir => ∫ t : ℝ, F (p.1 + t • (p.2 : E3)) i := by
  have h : Measurable fun q : (E3 × Dir) × ℝ => F (q.1.1 + q.2 • (q.1.2 : E3)) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp
      (hFm.comp (by fun_prop))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_capWeight (hψ : Continuous ψ) (h : ℝ) :
    Measurable fun p : E3 × Dir => capWeight ψ x₀ d h p.1 p.2 := by
  unfold capWeight
  exact (measurable_gaussCut hψ).comp (by fun_prop)

/-- On the cap the depth is at most `((1 + d) r)² / 2`. -/
theorem capDepth_le (hx : ‖x₀‖ = r) (hd : 0 ≤ d) {z : E3} (hz : z ∈ lensCap x₀ d r η) :
    capDepth x₀ d r η z ≤ ((1 + d) * r) ^ 2 / 2 := by
  have hn : ‖z + d • x₀‖ ≤ (1 + d) * r := by
    calc ‖z + d • x₀‖ ≤ ‖z‖ + ‖d • x₀‖ := norm_add_le _ _
      _ = ‖z‖ + d * r := by rw [norm_smul, Real.norm_of_nonneg hd, hx]
      _ ≤ (1 + d) * r := by linarith [hz.1]
  unfold capDepth
  have : ‖z + d • x₀‖ ^ 2 ≤ ((1 + d) * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg ((1 + d) * r - η)]

/-- **The vector form of #1600, for the flat metric, the free flow and the weights `vecW`, is the
sum of the scalar forms of the components.** The pointwise identity is `P_w P_w = 1` and
`vecChordTransform_euclid_snd`; splitting the integrals uses that all integrands are bounded,
measurable and supported in the ball. -/
theorem vecCapForm_euclid_eq (hR : 0 < R) (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) (hh : 0 < h)
    (hψ : Continuous ψ) (hψb : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) (hS : ∀ l, S ≤ |l| → ψ l = 0)
    (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) (hFm : Measurable F) (hFb : ∀ x, ‖F x‖ ≤ m) :
    vecCapForm euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂ r₀ R x₀ d r η
        (vecW ψ x₀ d) h F =
      ∑ i, capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h
        (fun z => F z i) := by
  have hW : ∀ z ∈ lensCap x₀ d r η, ∀ w, capWeight ψ x₀ d h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch euclidG z w) ^ 2 ≤ S ^ 2 * h :=
    fun z _ w hw => capWeight_support hh hS hw
  have hFi : ∀ i : Fin 3, ∀ z ∉ lensCap x₀ d r η, F z i = 0 := fun i z hz => by
    rw [hF z hz]; rfl
  rw [Finset.sum_congr rfl fun i _ => capForm_euclid_of_le hR hrR hx hd hr₀ hρ hcl hW (hFi i)]
  have hFR : ∀ x : E3, R < ‖x‖ → F x = 0 := fun x hx' => hF x fun hm => by
    linarith [hm.1]
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hFb 0)
  have hWb : ∀ z (w : Dir), |capWeight ψ x₀ d h z w| ≤ 1 :=
    fun z w => abs_gaussCut_le (fun l => (hψb l).1) (fun l => (hψb l).2) _
  set ν : Measure Dir := (volume : Measure E3).toSphere
  set J : Fin 3 → E3 → Dir → ℝ := fun i z w => ∫ t : ℝ, F (z + t • (w : E3)) i with hJ
  set G : Fin 3 → E3 × Dir → ℝ := fun i p => capWeight ψ x₀ d h p.1 p.2 * J i p.1 p.2 with hG
  have hGm : ∀ i, Measurable (G i) := fun i =>
    (measurable_capWeight hψ h).mul (measurable_line hFm i)
  have hGb : ∀ i (z : E3) (w : Dir), ‖z‖ ≤ R → |G i (z, w)| ≤ m * (4 * R) := by
    intro i z w hz
    rw [hG, abs_mul]
    calc |capWeight ψ x₀ d h z w| * |J i z w| ≤ 1 * (m * (4 * R)) :=
          mul_le_mul (hWb z w) (abs_line_le hR.le hFb hFR hz (mem_sphere_zero_iff_norm.1 w.2) i)
            (abs_nonneg _) zero_le_one
      _ = m * (4 * R) := one_mul _
  -- integrability in the direction
  have hint_w : ∀ (z : E3), ‖z‖ ≤ R → ∀ i, Integrable (fun w : Dir => F z i * G i (z, w)) ν := by
    intro z hz i
    refine Integrable.of_bound (C := m * (m * (4 * R))) ?_ (Eventually.of_forall fun w => ?_)
    · exact (measurable_const.mul ((hGm i).comp (measurable_const.prodMk measurable_id)))
        |>.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul ((PiLp.norm_apply_le (F z) i).trans (hFb z)) (hGb i z w hz)
        (abs_nonneg _) hm0
  -- the pointwise identity
  have hpt : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < R → ∀ w : Dir,
      inner ℝ (F z) (vecW ψ x₀ d h z w (vecChordTransform euclid3D (fun _ _ _ => 0)
        (euclidChordFlow r₀ R).DΦ₂ r₀ R F z (launch euclid3D z w))) =
        ∑ i, F z i * G i (z, w) := by
    intro z hz hzR w
    have hw := mem_sphere_zero_iff_norm.1 w.2
    by_cases h0 : capWeight ψ x₀ d h z w = 0
    · simp [vecW, hG, h0]
    · have hs := hW z hz w h0
      rw [launch_euclid z hw] at hs
      have hcl' := le_norm_add_smul hx hd hr₀ hρ hcl hz hw hs
      have hc : ∀ i, (∫ t : ℝ, F (z + t • (w : E3))) i = J i z w := fun i =>
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).integral_comp_comm
          (integrable_line hR.le hFm hFb hFR z w hw)).symm
      rw [launch_euclid3D, vecW, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', vecChordTransform_euclid_snd hR hzR hw hcl' hFm hFb hFR,
        reflL_reflL hw, real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, hc, hG]
      ring
  -- integrability in the point
  set E : ℝ := Real.exp (((1 + d) * r) ^ 2 / h)
  set B : ℝ := E * m * (m * (4 * R) * ν.real univ)
  have hint_z : ∀ i, Integrable (fun z => Real.exp (2 * capDepth x₀ d r η z / h) * F z i *
      ∫ w, G i (z, w) ∂ν) := by
    intro i
    have hIm : StronglyMeasurable fun z => ∫ w, G i (z, w) ∂ν :=
      (hGm i).stronglyMeasurable.integral_prod_right'
    have hce : Continuous fun z => Real.exp (2 * capDepth x₀ d r η z / h) := by
      unfold capDepth; fun_prop
    have hFim : Measurable fun z => F z i :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp hFm
    have hB0 : 0 ≤ B := by positivity
    refine Integrable.mono' (g := (Metric.closedBall (0 : E3) R).indicator fun _ => B)
      ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (measure_closedBall_lt_top (x := (0 : E3)) (r := R)).ne))
      ((hce.measurable.mul hFim).aestronglyMeasurable.mul hIm.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ lensCap x₀ d r η
    · have hzR : ‖z‖ ≤ R := hz.1.trans hrR
      rw [indicator_of_mem (by simpa using hzR), norm_mul, norm_mul, Real.norm_of_nonneg
        (Real.exp_pos _).le]
      refine mul_le_mul (mul_le_mul ?_ ((PiLp.norm_apply_le (F z) i).trans (hFb z))
        (norm_nonneg _) (by positivity)) ?_ (norm_nonneg _) (by positivity)
      · refine Real.exp_le_exp.2 ?_
        have := capDepth_le hx hd hz
        rw [div_le_div_iff_of_pos_right hh]; linarith
      · refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs]; exact hGb i z w hzR
    · rw [hFi i z hz]
      simp only [mul_zero, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ => hB0) _
  -- assemble
  rw [vecCapForm, ← integral_finsetSum _ fun i _ => hint_z i]
  have hsph : ∀ᵐ z : E3, z ∉ Metric.sphere (0 : E3) R :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 R)
  refine integral_congr_ae ?_
  filter_upwards [hsph] with z hzs
  by_cases hz : z ∈ lensCap x₀ d r η
  · have hzR : ‖z‖ < R := lt_of_le_of_ne (hz.1.trans hrR) fun hc => hzs (by simpa using hc)
    rw [integral_congr_ae (Eventually.of_forall (hpt z hz hzR)),
      integral_finsetSum _ fun i _ => hint_w z hzR.le i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    simp only [hG]
    ring
  · simp [hF z hz]

end Form

/-! ## The headline -/

/-- **#1600's `VecLensCapCoercivity` for the flat metric and the free flow**, on every lens cap
whose lower face lies above the core, `r₀ < r - η`. The launch weights are `vecW`: `capWeight ψ`
times `P_w` of the velocity part. The constant is a third of the scalar one. -/
theorem vecLensCapCoercivity_euclidFlow {R r r₀ d η : ℝ} {x₀ : E3} (hR : 0 < R) (hrR : r ≤ R)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hη : r₀ < r - η) :
    VecLensCapCoercivity euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂ r₀ R x₀ d r η := by
  obtain ⟨S, h₀, c, k, ψ, hh₀, hc, hψ, hψb, hψ0, hcl, hcoer⟩ :=
    lensCapCoercivity_euclid_capWeight hR hrR hx hd hr₀ hη
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hρ : 0 ≤ (1 + d) * r - η := by nlinarith
  refine ⟨S, 3, h₀, c / 3, k, vecW ψ x₀ d, hh₀, by positivity, fun h z w => ?_,
    fun h hh z _ w hw => ?_, fun h hh F hFm ⟨m, hm⟩ hF φ hφ hφc => ?_⟩
  · -- the weights are bounded
    have hw := mem_sphere_zero_iff_norm.1 w.2
    rw [vecW, norm_smul, Real.norm_eq_abs]
    calc |capWeight ψ x₀ d h z w| * ‖(reflL (w : E3)).comp (ContinuousLinearMap.snd ℝ E3 E3)‖
        ≤ 1 * (3 * 1) := by
          refine mul_le_mul (abs_gaussCut_le (fun l => (hψb l).1) (fun l => (hψb l).2) _)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_reflL_le hw)
              (ContinuousLinearMap.norm_snd_le ℝ E3 E3) (norm_nonneg _) (by norm_num)))
            (norm_nonneg _) zero_le_one
      _ = 3 := by norm_num
  · -- the weights live on small slopes
    have h0 : capWeight ψ x₀ d h z w ≠ 0 := fun h0 => hw (by
      rw [vecW, h0]; refine ContinuousLinearMap.ext fun p => ?_
      rw [zero_apply]; exact zero_smul ℝ _)
    exact capWeight_support hh.1 hψ0 h0
  · -- the bound
    have hh0 : 0 < h := hh.1
    rw [vecCapForm_euclid_eq hR hrR hx hd hr₀ hρ (hcl h hh) hh0 hψ hψb hψ0 hF hFm hm]
    have hFm' : ∀ i : Fin 3, Measurable fun z => F z i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp hFm
    have hFb : ∀ i : Fin 3, ∃ m, ∀ z, |F z i| ≤ m := fun i =>
      ⟨m, fun z => by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (F z) i).trans (hm z)⟩
    have hFs : ∀ i : Fin 3, ∀ z ∉ lensCap x₀ d r η, F z i = 0 := fun i z hz => by
      rw [hF z hz]; rfl
    have hpc : ∀ i : Fin 3, ContDiff ℝ ∞ fun z => φ z i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp hφ
    have hpcc : ∀ i : Fin 3, HasCompactSupport fun z => φ z i := fun i =>
      hφc.comp_left (g := fun v : E3 => v i) (by simp)
    set Q : Fin 3 → ℝ := fun i =>
      capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h fun z => F z i
    -- each scalar form is nonnegative
    obtain ⟨φ₀, hφ₀, hφ₀c, hN₀⟩ := exists_test_pos
    have hQ : ∀ i : Fin 3, 0 ≤ Q i := by
      intro i
      have h1 := hcoer h hh _ (hFm' i) (hFb i) (hFs i) φ₀ hφ₀ hφ₀c
      have h2 : 0 ≤ c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z i * φ₀ z) ^ 2 := by
        positivity
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_pos_of_neg hN₀ hneg]
    -- the pairing splits over the components
    have hint : ∀ i : Fin 3, Integrable fun z =>
        Real.exp (capDepth x₀ d r η z / h) * F z i * φ z i := by
      intro i
      have hφi : Integrable fun z => φ z i :=
        (hpc i).continuous.integrable_of_hasCompactSupport (hpcc i)
      obtain ⟨mi, hmi⟩ := hFb i
      refine hφi.bdd_mul (c := Real.exp ((((1 + d) * r) ^ 2) / 2 / h) * mi) ?_
        (Filter.Eventually.of_forall fun z => ?_)
      · have hce : Continuous fun z => Real.exp (capDepth x₀ d r η z / h) := by
          unfold capDepth; fun_prop
        exact (hce.measurable.mul (hFm' i)).aestronglyMeasurable
      · by_cases hz : z ∈ lensCap x₀ d r η
        · have hcd : capDepth x₀ d r η z / h ≤ (((1 + d) * r) ^ 2) / 2 / h :=
            div_le_div_of_nonneg_right (capDepth_le hx hd hz) hh0.le
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
          exact mul_le_mul (Real.exp_le_exp.2 hcd) (hmi z) (abs_nonneg _) (by positivity)
        · rw [hFs i z hz]
          have : 0 ≤ mi := (abs_nonneg (F z i)).trans (hmi z)
          simpa using (by positivity : 0 ≤ Real.exp ((((1 + d) * r) ^ 2) / 2 / h) * mi)
    have hpair : (∫ z, Real.exp (capDepth x₀ d r η z / h) * ⟪F z, φ z⟫_ℝ) =
        ∑ i, ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z i * φ z i := by
      rw [← integral_finsetSum _ fun i _ => hint i]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    set N : ℝ := (∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2
    have hbound : ∀ i : Fin 3, c * h ^ k *
        (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z i * φ z i) ^ 2 ≤ N * Q i := fun i =>
      (hcoer h hh _ (hFm' i) (hFb i) (hFs i) _ (hpc i) (hpcc i)).trans
        (mul_le_mul_of_nonneg_right (h1_component_le hφ hφc i) (hQ i))
    rw [hpair, Finset.mul_sum]
    have hsq := sq_sum_three_le fun i =>
      ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z i * φ z i
    calc c / 3 * h ^ k * (∑ i, ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z i * φ z i) ^ 2
        ≤ c / 3 * h ^ k * (3 * ∑ i, (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z i *
            φ z i) ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ∑ i, c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z i * φ z i) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hbound i

/-- The free-flow weight does not depend on the shell the flow package was built for. -/
theorem euclidChordFlow_DΦ₂_eq (a b a' b' : ℝ) :
    (euclidChordFlow a b).DΦ₂ = (euclidChordFlow a' b').DΦ₂ := rfl

/-- **The form the glue of #1600 (BR-FIX-1) consumes**: the estimate on the shell
`‖x‖ ≥ r_c - 2η`, for the free-flow weight of a flow package built on any shell. -/
theorem vecLensCapCoercivity_euclidFlow_glue {r₀ R r_c d η : ℝ} {p : E3} (hR : 0 < R)
    (hrR : r_c ≤ R) (hp : ‖p‖ = r_c) (hd : 0 ≤ d) (hη : 0 < η) (h2 : 2 * η ≤ r_c) :
    VecLensCapCoercivity euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂ (r_c - 2 * η) R p d
      r_c η := by
  rw [euclidChordFlow_DΦ₂_eq r₀ R (r_c - 2 * η) R]
  exact vecLensCapCoercivity_euclidFlow hR hrR hp hd (by linarith) (by linarith)

/-- **End to end: #1600's reduction with no open hypothesis.** For the flat metric and the free
flow, `CollarGradInjectivity` (the named hypothesis of #1579) follows from #1600's glue and the cap
estimate above, with `d = 0` and `η = (r_c - r₀) / 4` at every level. -/
theorem collarGradInjectivity_euclidFlow {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) :
    CollarGradInjectivity euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂ r₀ R :=
  collarGradInjectivity_of_vecLensCapCoercivity_flow (euclidChordFlow r₀ R) hr₀ one_pos one_pos
    le_rfl (collarMetricBounds_euclid r₀ R) fun r_c hr_c p hp =>
    ⟨0, (r_c - r₀) / 4, le_rfl, by linarith [hr_c.1], by linarith [hr_c.1], by norm_num,
      vecLensCapCoercivity_euclidFlow_glue (by linarith) hr_c.2 hp le_rfl (by linarith [hr_c.1])
        (by linarith [hr_c.1])⟩

end MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D
