/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQPair3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D

/-!
# The q-part of the CGO source on good frames (Theorem A, A1 wiring, layer 2a)

The `q`-part `srcQ P a (θ w)` of the localized CGO source is `conj (qPair g₀ g a (θ w))`. When the
data vanish off `closedBall 0 r` and `θ = 1`, `a = b` on `ball 0 R` (`r < R`), the test `θ w` may be
replaced by `w` and the CGO amplitude `a` by a cut-off amplitude `b` of Lemma aq (support in the
unit ball). So the averaged Lemma aq (`habAqGood`) bounds `srcQ` on every good frame, for every CGO
amplitude at once. No named input.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D

open MeasureTheory Set
open scoped ENNReal ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D

/-- **The test only matters near the data.** If `θ = 1` on `ball 0 R` and the data vanish off
`closedBall 0 r` with `r < R`, then `qPair g0 g b (θ w) = qPair g0 g b w`. -/
theorem qPair_congr_test_ball {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (b : R3 → ℂ) {θ : 𝓢(R3, ℂ)}
    {r R : ℝ} (hrR : r < R) (hθ : ∀ x ∈ Metric.ball (0 : R3) R, θ x = 1)
    (hg0 : ∀ x, r < ‖x‖ → g0 x = 0) (hg : ∀ j x, r < ‖x‖ → g j x = 0) (w : 𝓢(R3, ℂ)) :
    qPair g0 g b (schwartzMul θ w) = qPair g0 g b w := by
  have hin : ∀ x : R3, ‖x‖ ≤ r → x ∈ Metric.ball (0 : R3) R := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  unfold qPair
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rcases le_or_gt ‖x‖ r with hx | hx
    · simp only [schwartzMul_apply, hθ x (hin x hx), one_mul]
    · simp only [hg0 x hx, zero_mul]
  · refine Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rcases le_or_gt ‖x‖ r with hx | hx
    · have hev : (fun y => b y * conj (schwartzMul θ w y)) =ᶠ[nhds x]
          fun y => b y * conj (w y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (hin x hx)] with y hy
        rw [schwartzMul_apply, hθ y hy, one_mul]
      simp only [pd, hev.fderiv_eq]
    · simp only [hg j x hx, zero_mul]

/-- **Layer 2a: the q-part on good frames.** For `0 < t ≤ 1` there are `C ≠ ⊤`, `c > 0`, `T₀` such
that for every frame `F`, coefficients `P` whose `q`-data `(g₀, g)` are Lemma aq data in
`closedBall 0 ρ` (`ρ ≤ 1`) vanishing off `closedBall 0 r`, `r < R`, `θ = 1` on `ball 0 R`, every
block `[T, 2T]` (`T₀ ≤ T`) and `η ≠ 0`, a measurable bad set of mass `≤ T · C T^{-c} D / η` has:
off it, for every CGO amplitude `a` and every Lemma aq amplitude `b` with `a = b` on `ball 0 R`,
`‖srcQ P a (θ w)‖ ≤ (C τ^{-c} D + η) · ampNorm τ b · X(w)^{1/2}` on the frame `F.map (rotU U)`. -/
theorem habSrcQ_good {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (F : HabFrame) {P : MagPot}, MagIntCoeff P → ∀ {ρ : ℝ}, ρ ≤ 1 →
      HabAqData ρ P.g0 P.g → ∀ {r R : ℝ}, r < R → (∀ x, r < ‖x‖ → P.g0 x = 0) →
      (∀ j x, r < ‖x‖ → P.g j x = 0) → ∀ {θ : 𝓢(R3, ℂ)},
      (∀ x ∈ Metric.ball (0 : R3) R, θ x = 1) → ∀ {T : ℝ}, T₀ ≤ T → ∀ {η : ℝ≥0∞}, η ≠ 0 →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c)) * dataNorm t P.g0 P.g) / η ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ),
          HabAqAmp ρ b → (∀ x ∈ Metric.ball (0 : R3) R, a x = b x) → ∀ w : 𝓢(R3, ℂ),
          ‖srcQ P a (schwartzMul θ w)‖ₑ ≤
            (C * ENNReal.ofReal (τ ^ (-c)) * dataNorm t P.g0 P.g + η) * ampNorm τ b *
              habX τ (F.map (rotU U)) (1 / 2) w ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, c, hc, T₀, hT₀, hgood⟩ := habAqGood ht0 ht1
  refine ⟨C, hC, c, hc, T₀, hT₀, fun F P hP ρ hρ hd r R hrR hg0 hg θ hθ T hT η hη => ?_⟩
  obtain ⟨Bad, hBm, hBμ, hB⟩ := hgood F hρ hd hT hη
  refine ⟨Bad, hBm, hBμ, fun τ hτ U hU a b hb hab w => ?_⟩
  rw [eNorm_srcQ_eq hP, qPair_congr_test_ball (⇑a) hrR hθ hg0 hg w,
    qPair_congr_amp_ball hrR hab hg0 hg w]
  exact hB τ hτ U hU b hb w

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
