/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
public import MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

/-!
# Injectivity on one cap for matrix weights (`BR-13n`, piece `WA7Measurable`)

`ThinCapTransferCover3D.a7_measurable` with values in `ℝᴺ` and a matrix weight. The weighted
chord integrals are normalised at the launch by `W(z, v)⁻¹`; a ball weight and its inverse are
bounded on the states of the cap's chords (`IsBallWeight.bounded`), so the weighted chord
integrals are bounded, vanish on the cone, and the weighted form costs `O(1)` on the lower face as
in the scalar case. Each component of `F` is then tested against `e^{-D/h} ψ` times a coordinate
vector.

## Main results

* `wa7_measurable : WA7MeasurableStatement`.
* `abs_wCapForm_le`: the weighted form of a function with vanishing cone data is bounded
  independently of `h`.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707-1750.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff Interval
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapAttA7

section Chords

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ z v : E3}
  {r₀ R r c₀ C M d η : ℝ} {N : ℕ} {W : MWeight N} {F : E3 → Vec N}

/-- Unit velocities over the collar have norms in `[C^{-1/2}, c₀^{-1/2}]`. -/
lemma norm_mem_of_unit (hc₀ : 0 < c₀) (hC : 0 < C) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    {x u : E3} (hx : x ∈ outerShell3D r₀ R) (hu : g x u u = 1) :
    1 / √C ≤ ‖u‖ ∧ ‖u‖ ≤ 1 / √c₀ := by
  have hl := hg.lower x hx u
  have hU := hg.upper x hx u
  rw [hu] at hl hU
  constructor
  · rw [div_le_iff₀ (Real.sqrt_pos.2 hC)]
    refine (one_le_sq_iff₀ (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hC.le]; linarith
  · rw [le_div_iff₀ (Real.sqrt_pos.2 hc₀)]
    refine (sq_le_one_iff₀ (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hc₀.le]; linarith

/-- For a unit `A`, `A (A.inverse x) = x`. -/
lemma apply_inverse_apply {A : Vec N →L[ℝ] Vec N} (hA : IsUnit A) (x : Vec N) :
    A (A.inverse x) = x := by
  have h := Ring.mul_inverse_cancel A hA
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at h
  exact congrArg (fun L : Vec N →L[ℝ] Vec N => L x) h

/-- Vanishing weighted data on the cone make the normalised weighted chord integrals vanish
there. -/
lemma wChordIntegral_eq_zero {κ : ℝ} (hz : z ∈ lensCap x₀ d r η)
    (hcone : InCapCone x₀ d r η κ z v) (hU : v ≠ 0 → IsUnit (W z v))
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η κ (γ s) (γ' s) → ∫ t in a..b, W (γ t) (γ' t) (F (γ t)) = 0) :
    wChordIntegral g Dg r₀ R W F z v = 0 := by
  rw [wChordIntegral]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h1, h2, h3, h4⟩ := h.choose_spec
    rw [h4]
    have hv : v ≠ 0 := by
      intro hv0
      have := hγ.unit 0 ⟨ha.le, hb.le⟩
      rw [h1, hv0] at this
      simp at this
    have hA := hU hv
    have hzero := hI γ γ' γ'' a b 0 (ha.trans hb) hγ h2 h3 ⟨ha.le, hb.le⟩ (by rwa [h0])
      (by rwa [h0, h1])
    set f := fun t => W (γ t) (γ' t) (F (γ t))
    set L := (W z v).inverse
    by_cases hf : IntervalIntegrable f volume a b
    · rw [ContinuousLinearMap.intervalIntegral_comp_comm L hf]
      change L (∫ t in a..b, f t) = 0
      rw [hzero, map_zero]
    · refine intervalIntegral.integral_undef fun hLf => hf ?_
      have e : (fun t => W z v (L (f t))) = f := funext fun t => apply_inverse_apply hA (f t)
      rw [← e]
      exact ⟨(W z v).integrable_comp hLf.1, (W z v).integrable_comp hLf.2⟩
  · rfl

/-- The normalised weighted chord integrals are bounded, when the weight and its inverse are
bounded by `B` on the unit states over a set `K` that contains the launch and the support of
`F`. -/
lemma norm_wChordIntegral_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {B m : ℝ} (hB : 0 ≤ B) {K : Set E3}
    (hWB : ∀ y ∈ K, ∀ u : E3, 1 / √C ≤ ‖u‖ → ‖u‖ ≤ 1 / √c₀ →
      ‖W y u‖ ≤ B ∧ ‖(W y u).inverse‖ ≤ B)
    (hm : ∀ y, ‖F y‖ ≤ m) (hFK : ∀ y, F y ≠ 0 → y ∈ K) (hz : z ∈ K) :
    ‖wChordIntegral g Dg r₀ R W F z v‖ ≤
      B * (B * m) * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R)))) := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  rw [wChordIntegral]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h1, h2, h3, h4⟩ := h.choose_spec
    rw [h4]
    have hvb := norm_mem_of_unit hc₀ hC hg (hγ.in_shell 0 ⟨ha.le, hb.le⟩) (hγ.unit 0 ⟨ha.le, hb.le⟩)
    rw [h1] at hvb
    have hL := (hWB z hz v hvb.1 hvb.2).2
    have hpt : ∀ t ∈ Ι a b, ‖(W z v).inverse (W (γ t) (γ' t) (F (γ t)))‖ ≤ B * (B * m) := by
      intro t ht
      rw [uIoc_of_le (ha.trans hb).le] at ht
      have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      by_cases hF0 : F (γ t) = 0
      · rw [hF0, map_zero, map_zero, norm_zero]; positivity
      have hub := norm_mem_of_unit hc₀ hC hg (hγ.in_shell t htI) (hγ.unit t htI)
      have hW := (hWB (γ t) (hFK _ hF0) (γ' t) hub.1 hub.2).1
      calc ‖(W z v).inverse (W (γ t) (γ' t) (F (γ t)))‖
          ≤ ‖(W z v).inverse‖ * ‖W (γ t) (γ' t) (F (γ t))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ B * (‖W (γ t) (γ' t)‖ * ‖F (γ t)‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ B * (B * m) := by gcongr; exact hm _
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left
      (chord_length_le hc₀ hC hM hd hx hrR hconv hg hγ (by linarith)) (by positivity)
  · rw [norm_zero]
    have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
    positivity

end Chords

section Layer

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ : E3} {r₀ R r c₀ C M d η : ℝ}
  {N : ℕ} {W : MWeight N} {F : E3 → Vec N}

/-- **The lower face costs `O(1)`**, for matrix weights: with vanishing weighted data on the cone,
the weighted form is bounded by a constant that does not depend on `h`. -/
theorem abs_wCapForm_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {Wh : ℝ → E3 → Dir → ℝ} {S Bh h m B : ℝ}
    (hh : 0 < h) (hW : ∀ h z w, |Wh h z w| ≤ Bh)
    (hWs : ∀ z ∈ lensCap x₀ d r η, ∀ w, Wh h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    (hB : 0 ≤ B) (hWB : ∀ y ∈ lensCap x₀ d r η, ∀ u : E3, 1 / √C ≤ ‖u‖ → ‖u‖ ≤ 1 / √c₀ →
      ‖W y u‖ ≤ B ∧ ‖(W y u).inverse‖ ≤ B)
    (hU : ∀ y ∈ lensCap x₀ d r η, ∀ u : E3, u ≠ 0 → IsUnit (W y u))
    (hm : ∀ z, ‖F z‖ ≤ m) (hF0 : ∀ z ∉ lensCap x₀ d r η, F z = 0)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s) →
      ∫ t in a..b, W (γ t) (γ' t) (F (γ t)) = 0) :
    |wCapForm g Dg r₀ R W x₀ d r η Wh h F| ≤
      ∫ z, (Metric.closedBall (0 : E3) r).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) * m *
          (Bh * (B * (B * m) * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))) *
            ((volume : Measure E3).toSphere.real univ))) z := by
  set κ := convexConst c₀ C M ((1 + d) * R) with hκdef
  have hκ : 0 < κ := div_pos (by linarith) hC
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hBh : 0 ≤ Bh := (abs_nonneg _).trans (hW 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  have hFK : ∀ y, F y ≠ 0 → y ∈ lensCap x₀ d r η := fun y hy => by
    by_contra h0; exact hy (hF0 y h0)
  rw [wCapForm, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ lensCap x₀ d r η
  swap
  · rw [hF0 z hz, inner_zero_left, mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  rw [indicator_of_mem (show z ∈ Metric.closedBall (0 : E3) r by simpa using hz.1)]
  rcases lt_or_ge (S ^ 2 * h) (2 * κ * capDepth x₀ d r η z) with h1 | h1
  · -- above the layer the data vanish
    have h2 : ∀ w : Dir, Wh h z w • wChordIntegral g Dg r₀ R W F z (launch g z w) = 0 :=
      fun w => by
        by_cases hw : Wh h z w = 0
        · rw [hw, zero_smul]
        · rw [wChordIntegral_eq_zero hz (lt_of_le_of_lt (hWs z hz w hw) h1) (hU z hz _) hI,
            smul_zero]
    simp only [h2, integral_zero, inner_zero_right, mul_zero, norm_zero]
    positivity
  · -- in the layer the weight is bounded
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : 2 * capDepth x₀ d r η z / h ≤ S ^ 2 / κ := by
      rw [div_le_div_iff₀ hh hκ]; linarith
    have h3 : ‖∫ w : Dir, Wh h z w • wChordIntegral g Dg r₀ R W F z (launch g z w)
        ∂(volume : Measure E3).toSphere‖ ≤
        Bh * (B * (B * m) * (2 * ((1 + d) * R / √κ))) *
          (volume : Measure E3).toSphere.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hW h z w)
        (norm_wChordIntegral_le hc₀ hC hM hd hx hrR hconv hg hB hWB hm hFK hz) (norm_nonneg _) hBh
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul (Real.exp_le_exp.2 h2) (hm z) (norm_nonneg _)
      (Real.exp_pos _).le) h3 (norm_nonneg _) (by positivity)

end Layer

/-- **`WA7`, first step**: coercivity of the weighted form on the cap and vanishing weighted
integrals over the cone chords give `F = 0` a.e. above the lower face. -/
theorem wa7_measurable : WA7MeasurableStatement := by
  intro N g ρ x₁ c₀ C M K d η W ρW hgm hρW hWb hd0 hd1 hη0 hη hcap hco F hF hI
  obtain ⟨hFme, ⟨m₀, hm₀⟩, hF0⟩ := hF
  have hc₀ := hgm.c₀_pos
  have hC := hgm.C_pos
  have hM := hgm.M_nonneg
  have hρ := hgm.ρ_pos
  have hx := hgm.norm_x₁
  have hg := hgm.bounds
  have hd : 0 ≤ d := hd0.le
  have hrR : ρ ≤ 2 * ρ := by linarith
  have hconv : 3 / (2 * c₀) * M * ((1 + d) * (2 * ρ)) < 1 := by
    have h1 : (1 + d) * (2 * ρ) ≤ 4 * ρ := by nlinarith
    have h2 : 0 ≤ 3 / (2 * c₀) * M := by positivity
    calc 3 / (2 * c₀) * M * ((1 + d) * (2 * ρ)) ≤ 3 / (2 * c₀) * M * (4 * ρ) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ < 1 := hgm.convex
  obtain ⟨S, Bh, h₀, c, k, Wh, hh₀, hc, hWh, hWs, hco⟩ := hco
  -- the weight on the states of the cap's chords
  obtain ⟨B, hB, hWB⟩ := IsBallWeight.bounded hWb (κ₁ := 1 / √C) (κ₂ := 1 / √c₀) (by positivity)
  have hWB' : ∀ y ∈ lensCap x₁ d ρ η, ∀ u : E3, 1 / √C ≤ ‖u‖ → ‖u‖ ≤ 1 / √c₀ →
      ‖W y u‖ ≤ B ∧ ‖(W y u).inverse‖ ≤ B := fun y hy =>
    hWB y (ball_subset_closedBall (hcap hy))
  obtain ⟨U, -, hUm, -, hunit⟩ := hWb.exists_open
  have hU : ∀ y ∈ lensCap x₁ d ρ η, ∀ u : E3, u ≠ 0 → IsUnit (W y u) := fun y hy u hu =>
    hunit _ (hUm y (ball_subset_closedBall (hcap hy)) u hu)
  have hFm : ∀ z, ‖F z‖ ≤ max m₀ 0 := fun z => (hm₀ z).trans (le_max_left _ _)
  have hbd := fun h (hh : h ∈ Ioo 0 h₀) =>
    abs_wCapForm_le (F := F) hc₀ hC hM hd hx hrR hconv hg hh.1 hWh (hWs h hh) hB hWB' hU hFm hF0
      hI
  set Q := ∫ z, (Metric.closedBall (0 : E3) ρ).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * (2 * ρ))) * max m₀ 0 *
          (Bh * (B * (B * max m₀ 0) * (2 * ((1 + d) * (2 * ρ) /
            √(convexConst c₀ C M ((1 + d) * (2 * ρ)))))) *
            ((volume : Measure E3).toSphere.real univ))) z
  set Uo : Set E3 := {z | 0 < capDepth x₁ d ρ η z}
  have hUo : IsOpen Uo := isOpen_lt continuous_const contDiff_capDepth.continuous
  have hcomp : ∀ i : Fin N, ∀ᵐ z, z ∈ Uo → F z i = 0 := by
    intro i
    have hFim : Measurable fun z => F z i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hFme
    have hFib : ∀ z, |F z i| ≤ max m₀ 0 := fun z => by
      have := PiLp.norm_apply_le (F z) i
      rw [Real.norm_eq_abs] at this
      exact this.trans (hFm z)
    have hFi : Integrable fun z => F z i := by
      refine ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (C := max m₀ 0)
          (isCompact_closedBall (0 : E3) ρ).measure_lt_top.ne)).mono'
        hFim.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ lensCap x₁ d ρ η
      · rw [indicator_of_mem (show z ∈ Metric.closedBall (0 : E3) ρ by simpa using hz.1),
          Real.norm_eq_abs]
        exact hFib z
      · rw [hF0 z hz]
        simp only [PiLp.zero_apply, norm_zero]
        exact indicator_nonneg (fun _ _ => le_max_right _ _) _
    have htest : ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Uo →
        ∫ z, ψ z • F z i = 0 := by
      intro ψ hψ hψs hψU
      obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ ∀ z ∈ tsupport ψ, δ ≤ capDepth x₁ d ρ η z := by
        rcases (tsupport ψ).eq_empty_or_nonempty with h | h
        · exact ⟨1, one_pos, by simp [h]⟩
        · obtain ⟨z, hz, hz'⟩ := hψs.isCompact.exists_isMinOn h
            contDiff_capDepth.continuous.continuousOn
          exact ⟨_, hψU hz, fun y hy => hz' hy⟩
      have h1 := nonpos_of_forall_le_exp (X := (∫ z, ψ z • F z i) ^ 2) (Q := Q)
        (A₁ := (∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2))
        (A₂ := 2 * (∫ z, (ψ z * ‖z + d • x₁‖) ^ 2)) k hc hδ hh₀ fun h hh => by
          have hu : ContDiff ℝ ∞ fun z => Real.exp (-capDepth x₁ d ρ η z / h) * ψ z :=
            (contDiff_capDepth.neg.div_const h).exp.mul hψ
          set e : Vec N := EuclideanSpace.single i 1 with he
          have h2 := hco h hh F ⟨hFme, ⟨_, hFm⟩, hF0⟩
            (fun z => (Real.exp (-capDepth x₁ d ρ η z / h) * ψ z) • e)
            (hu.smul contDiff_const) (hψs.mul_left.smul_right)
          have h3 : ∀ z, Real.exp (capDepth x₁ d ρ η z / h) *
              inner ℝ (F z) ((Real.exp (-capDepth x₁ d ρ η z / h) * ψ z) • e) =
                ψ z • F z i := fun z => by
            have : Real.exp (capDepth x₁ d ρ η z / h) *
                Real.exp (-capDepth x₁ d ρ η z / h) = 1 := by
              rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
            rw [inner_smul_right, he, EuclideanSpace.inner_single_right, smul_eq_mul]
            simp only [one_mul, RCLike.conj_to_real]
            linear_combination (F z i * ψ z) * this
          have h4 : ∀ z, ‖(Real.exp (-capDepth x₁ d ρ η z / h) * ψ z) • e‖ ^ 2 =
              (Real.exp (-capDepth x₁ d ρ η z / h) * ψ z) ^ 2 := fun z => by
            simp [norm_smul, he, mul_pow]
          have h5 : ∀ z, ‖fderiv ℝ (fun z => (Real.exp (-capDepth x₁ d ρ η z / h) * ψ z) • e) z‖ ^ 2
              = ‖fderiv ℝ (fun z => Real.exp (-capDepth x₁ d ρ η z / h) * ψ z) z‖ ^ 2 :=
            fun z => by
              rw [fderiv_smul_const ((hu.differentiable (by simp)) z),
                ContinuousLinearMap.norm_smulRight_apply]
              simp [he]
          simp only [h3, h4, h5] at h2
          have hN := sobolev_damped_le hψ hψs hh.1 hδ'
          refine h2.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd h hh)) ?_).trans
            (mul_le_mul_of_nonneg_right hN ?_))
          · exact add_nonneg (integral_nonneg fun _ => by positivity)
              (integral_nonneg fun _ => by positivity)
          · exact (abs_nonneg _).trans (hbd h hh)
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
    exact hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun z => F z i) (μ := volume)
      (hFi.locallyIntegrable.locallyIntegrableOn Uo) htest
  filter_upwards [ae_all_iff.2 hcomp] with z hz hzU
  ext i
  exact hz i hzU

end MathlibExt.Analysis.Scattering.ThinCapAttA7
