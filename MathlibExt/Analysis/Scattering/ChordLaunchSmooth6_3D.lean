/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D

/-!
# The full chord weight at the exit time is `C²` and invertible

For `Φ = conformalChordFlowOfMetric …` with `g₁, f ∈ C⁴` and an exit radius `Rx > ‖x₁‖ + ρ`,
the map `p ↦ Φ.DΦ₂ p (exitTime Rx p.1 p.2)` is `C²` and takes invertible values on an open set
containing `closedBall x₁ ρ ×ˢ sphere 0 1`. This is the body of BR-12j's `LaunchSmooth6`, spelled
out.

The exit time here is the Euclidean straight-line exit from `closedBall 0 Rx` (#1612). The
statement holds for any `C⁴` metric `g₁`, but `p ↦ DΦ₂ p (exitTime Rx p)` is the chord weight
only for `g₁ = euclid3D`, where the `g₁`-chords are straight lines. The curved route needs the exit
time of the `g₁`-geodesic through `S_R′`, which this file does not provide.

Invertibility holds at every time `τ ≥ 0`, focal points included: the backward flow undoes the
forward flow, so its derivative at `Φ₂ p τ` is a two-sided inverse of `DΦ₂ p τ`.

## Main results

* `fwdFlow_reverse`: the flow of `-X` for time `τ` undoes the flow of `X` for time `τ`.
* `isUnit_fderiv_fwdFlow`: the flow derivative is invertible at every `τ ≥ 0`.
* `isUnit_chord_DΦ₂`: the same for the package's `DΦ₂` (only the `C²` extension is needed).
* `chord_launchSmooth6`: the `LaunchSmooth6` body for the package, with `g₁, f ∈ C⁴`.

No novelty is claimed: standard ODE theory.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D
open MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X Z : E → E} {K K' : ℝ≥0}

/-- The flow of `Z = -X` for time `τ` undoes the flow of `X` for time `τ`. -/
theorem fwdFlow_reverse (hX : LipschitzWith K X) (hZ : LipschitzWith K' Z)
    (hXZ : ∀ p, Z p = -X p) (q : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    fwdFlow hZ (fwdFlow hX q τ) τ = q := by
  set α : ℝ → E := fun s => fwdFlow hX q (τ - s)
  have hα0 : α 0 = fwdFlow hX q τ := by simp [α]
  have hα : ∀ s ∈ Icc 0 τ, HasDerivWithinAt α (Z (α s)) (Icc 0 τ) s := by
    intro s hs
    have h := hasDerivWithinAt_fwdFlow hX q τ (τ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hm : MapsTo (fun s : ℝ => τ - s) (Icc 0 τ) (Icc 0 τ) := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 := h.scomp s ((hasDerivWithinAt_const s (Icc 0 τ) τ).sub
      (hasDerivWithinAt_id s (Icc 0 τ))) hm
    rw [hXZ]
    convert h2 using 1
    · rfl
    · rw [zero_sub, neg_one_smul]
  rw [fwdFlow_eq_of_solution hZ hα0 hα ⟨hτ, le_rfl⟩]
  simp [α, fwdFlow_zero]

/-- **The flow derivative is invertible** at every time `τ ≥ 0`. -/
theorem isUnit_fderiv_fwdFlow [ProperSpace E] (hX : LipschitzWith K X)
    (hY : LipschitzWith K' fun p => -X p) (hX1 : ContDiff ℝ 1 X) (q : E) {τ : ℝ}
    (hτ : 0 ≤ τ) : IsUnit (fderiv ℝ (fun q => fwdFlow hX q τ) q) := by
  have hY1 : ContDiff ℝ 1 (fun p => -X p) := hX1.neg
  set Φ := fun q => fwdFlow hX q τ
  set Ψ := fun q => fwdFlow hY q τ
  have hΨΦ : Ψ ∘ Φ = id := funext fun q => fwdFlow_reverse hX hY (fun _ => rfl) q hτ
  have hΦΨ : Φ ∘ Ψ = id := funext fun q =>
    fwdFlow_reverse hY hX (fun p => (neg_neg (X p)).symm) q hτ
  have dΦ : ∀ x, DifferentiableAt ℝ Φ x := fun x => differentiableAt_fwdFlow hX hX1 x hτ
  have dΨ : ∀ x, DifferentiableAt ℝ Ψ x := fun x => differentiableAt_fwdFlow hY hY1 x hτ
  have h1 : (fderiv ℝ Ψ (Φ q)).comp (fderiv ℝ Φ q) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp q (dΨ _) (dΦ q), hΨΦ]; exact fderiv_id
  have h2 : (fderiv ℝ Φ q).comp (fderiv ℝ Ψ (Φ q)) = ContinuousLinearMap.id ℝ E := by
    have hq : Ψ (Φ q) = q := congrFun hΨΦ q
    have := fderiv_comp (Φ q) (dΦ (Ψ (Φ q))) (dΨ (Φ q))
    rw [hΦΨ, fderiv_id, hq] at this
    exact this.symm
  exact ⟨⟨fderiv ℝ Φ q, fderiv ℝ Ψ (Φ q), h2, h1⟩, rfl⟩

end Generic

section Chord

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {f : E3 → ℝ} {g₁ : Form3D} {c₀ : ℝ}
  {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R C M c₀' C' M' : ℝ}

/-- **`DΦ₂ p τ` is invertible** for every launch point and every `τ ≥ 0`. -/
theorem isUnit_chord_DΦ₂ (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (p : E3 × E3) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsUnit ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p τ) :=
  isUnit_fderiv_fwdFlow (exists_lipschitz_geoField_cutAccel (R := R) (V := chordV c₀ c₀')
    hE.contDiff₂ (hE.coercive₂ hc₀)).choose_spec (lipschitzWith_neg
      (exists_lipschitz_geoField_cutAccel (R := R) (V := chordV c₀ c₀')
        hE.contDiff₂ (hE.coercive₂ hc₀)).choose_spec)
    (contDiff_geoField_cutAccel hE.contDiff₂ (hE.coercive₂ hc₀)) p hτ

/-- The Euclidean exit time from `closedBall 0 Rx` along the line `y + t ω`, as in #1612. -/
noncomputable def exitTimeOf (Rx : ℝ) (y ω : E3) : ℝ :=
  -⟪y, ω⟫ + Real.sqrt (⟪y, ω⟫ ^ 2 + Rx ^ 2 - ‖y‖ ^ 2)

lemma exitTimeOf_nonneg {Rx : ℝ} {y : E3} (hy : ‖y‖ < Rx) (ω : E3) : 0 ≤ exitTimeOf Rx y ω := by
  have hy0 := norm_nonneg y
  have h : |⟪y, ω⟫| ≤ Real.sqrt (⟪y, ω⟫ ^ 2 + Rx ^ 2 - ‖y‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have := le_abs_self ⟪y, ω⟫
  unfold exitTimeOf
  linarith

lemma contDiffOn_exitTimeOf (Rx : ℝ) :
    ContDiffOn ℝ 2 (fun p : E3 × E3 => exitTimeOf Rx p.1 p.2) (ball (0 : E3) Rx ×ˢ univ) := by
  have hin : ContDiff ℝ 2 (fun p : E3 × E3 => ⟪p.1, p.2⟫) := contDiff_fst.inner ℝ contDiff_snd
  have hn : ContDiff ℝ 2 (fun p : E3 × E3 => ‖p.1‖ ^ 2) := contDiff_norm_sq ℝ |>.comp contDiff_fst
  refine hin.neg.contDiffOn.add (ContDiffOn.sqrt
    (((hin.pow 2).add contDiff_const).sub hn).contDiffOn fun p hp => ?_)
  have hp1 : ‖p.1‖ < Rx := by simpa using hp.1
  have := norm_nonneg p.1
  have := sq_nonneg ⟪p.1, p.2⟫
  nlinarith

/-- **The `LaunchSmooth6` body** for the package: on an open set containing
`closedBall x₁ ρ ×ˢ sphere 0 1`, the full chord weight at the exit time is `C²` and invertible. -/
theorem chord_launchSmooth6 (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (hg₄ : ContDiff ℝ 4 g₁) (hf₄ : ContDiff ℝ 4 f)
    {x₁ : E3} {ρ Rx : ℝ} (hRx : ‖x₁‖ + ρ < Rx) :
    ∃ U : Set (E3 × E3), IsOpen U ∧ closedBall x₁ ρ ×ˢ sphere (0 : E3) 1 ⊆ U ∧
      ContDiffOn ℝ 2 (fun p : E3 × E3 => (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂
        (p.1, p.2) (-⟪p.1, p.2⟫ + Real.sqrt (⟪p.1, p.2⟫ ^ 2 + Rx ^ 2 - ‖p.1‖ ^ 2))) U ∧
      ∀ p ∈ U, IsUnit ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂
        (p.1, p.2) (-⟪p.1, p.2⟫ + Real.sqrt (⟪p.1, p.2⟫ ^ 2 + Rx ^ 2 - ‖p.1‖ ^ 2))) := by
  refine ⟨ball (0 : E3) Rx ×ˢ univ, isOpen_ball.prod isOpen_univ, ?_, ?_, ?_⟩
  · rintro ⟨y, ω⟩ ⟨hy, -⟩
    refine ⟨?_, mem_univ _⟩
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - x₁) + x₁‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x₁‖ + ‖x₁‖ := norm_add_le _ _
      _ < Rx := by linarith
  · have hg₂₄ : ContDiff ℝ (3 + 1) (conformalChange f g₁) :=
      ((contDiff_const.mul hf₄).exp).smul hg₄
    set hX := (exists_lipschitz_geoField_cutAccel (R := R) (V := chordV c₀ c₀')
      hE.contDiff₂ (hE.coercive₂ hc₀)).choose_spec
    have hY := lipschitzWith_neg hX
    have hT := contDiff_twoD hX hY (contDiff_geoField_cutAccel_of hg₂₄ (hE.coercive₂ hc₀))
    have hcomp := hT.comp_contDiffOn
      ((contDiff_id.contDiffOn (s := ball (0 : E3) Rx ×ˢ univ)).prodMk (contDiffOn_exitTimeOf Rx))
    refine hcomp.congr fun p hp => ?_
    have hp1 : ‖p.1‖ < Rx := by simpa using hp.1
    exact (twoD_of_nonneg hX hY (exitTimeOf_nonneg hp1 p.2) p).symm
  · rintro ⟨y, ω⟩ ⟨hy, -⟩
    rw [mem_ball_zero_iff] at hy
    exact isUnit_chord_DΦ₂ hR hc₀ hc₀' hg₁ hg₂ hE _ (exitTimeOf_nonneg hy ω)

end Chord

end MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D
