/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarBoxDeviation3D

/-!
# The local error bound for one polar box (tensor rigidity 4f, C2-OPENS (i))

`PolarBoxDeviation3D.PolarBoxData.h1LocErr` (stated in that namespace, so `D.h1LocErr` works)
is `GaugeCoeffToBox3D.h1_locErr_le_box` for the polar cap chart: the cut deviations of
`PolarBoxDeviation3D` (frame `cutE`, zeroth order `cutC`, connection `cutΓ`, bend frozen at the
box centre) feed the one-box `H¹` local-error bound that `starSolBoundOn_of_boxes` sums.

The constants are those of `PolarBoxData.gaugeCoeff`: `e₀ = e_δ = 10 x_j L`,
`c₀ = c_δ = (3/2)|q| x_j`, `γ₀ = γ_δ = gammaδ`, `e₁ = 6 x_j + G_φ e_δ`,
`c₁ = (3/2)|q| x_j² + G_φ c_δ`, `γ₁ = gamma1 + G_φ γ_δ`, cut-off constants `M = 1`, `G = G_φ`.
So `K₀ = δ = √2 (e_δ + c_δ + γ_δ)`, `K₁ = √2 (e₁ + c₁ + γ₁)` and `B = dFr F κ_max + δ`. The bend
bounds `κ_min ≤ bendForm ≤ κ_max` of the centre bend are a hypothesis (from the chart class).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarBoxDeviation3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc chr pullMetric polarCapChart Form3D
  s₀)
open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D (dsCoef betaOf h1_locErr_le_box)
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (dFr locErr)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (CutOff h1Const)
open MathlibExt.Analysis.Scattering.GaugeOpLocal3D (gaugeA)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)
open MeasureTheory Real

variable {r d η : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ r d η}
  {hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G}

namespace PolarBoxData

variable {c : E3} {L q σ X0 X1 Gφ Gψ : ℝ} {s φ ψ : E3 → ℝ}
  (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ)
include D

/-- The outer cut-off of a polar box is a `CutOff φ 1 G_φ`. -/
lemma cutOff : CutOff φ 1 Gφ :=
  ⟨D.φ_C1.differentiable one_ne_zero, D.φ_le, D.φ_grad⟩

/-- **C2-OPENS (i)**: the one-box local-error bound of `h1_locErr_le_box` for the polar cap chart,
with the deviation constants of `PolarBoxData.gaugeCoeff`. -/
theorem h1LocErr (F : ℝ) (hF : 1 ≤ F) {κ_min κ_max : ℝ} (hκ : 0 < κ_min)
    (hbend : ∀ θ : ℝ,
      κ_min ≤ bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) (Real.cos θ) (Real.sin θ) ∧
      bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (u : Fin 6 → Lp (α := E3) ℂ 2 (volume : Measure E3)) :
    let g := pullMetric O r d η G
    let a₁ := a1C r d η g c
    let a₂ := a2C r d η g c
    let b := bC r d η g c
    let dE := cutE r d η O η₂ G hs hG ψ c
    let dc := cutC r d η O η₂ G hs hG F s ψ c
    let dΓ := cutΓ r d η O η₂ G hs hG ψ c
    let t := xc r d η c
    let eδ := 10 * t * L
    let cδ := 3 / 2 * |q| * t
    let γδ := gammaδ (ρc r d η c) t L X0 X1
    let δ := √2 * (eδ + cδ + γδ)
    let K₁ := √2 * ((6 * t + Gφ * eδ) + (3 / 2 * |q| * t ^ 2 + Gφ * cδ) +
        (gamma1 (ρc r d η c) t X0 X1 + Gφ * γδ))
    (∀ i, WInt (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ
      (locErr (one_pos.trans_le hF) a₁ a₂ b D.cutOff (dsCoef dE dc dΓ) (betaOf (dsCoef dE dc dΓ))
        u i))) ∧
    ∑ i, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ
      (locErr (one_pos.trans_le hF) a₁ a₂ b D.cutOff (dsCoef dE dc dΓ) (betaOf (dsCoef dE dc dΓ))
        u i)) ≤
      3 * (36 * h1Const (F / 4) (2 * Gφ * gaugeA F κ_max) * ∑ j, ‖u j‖ ^ 2 +
        6 * ((48 * (dFr F κ_max + δ) * ∑ j, ‖u j‖) ^ 2 *
          (δ ^ 2 + 3 * (δ + K₁ * (1 / F)) ^ 2 / 4)) +
        6 * ((48 * δ * ∑ j, ‖u j‖) ^ 2 * ((1 * dFr F κ_max) ^ 2 +
          3 * (1 * dFr F κ_max + Gφ * dFr F κ_max * (1 / F)) ^ 2 / 4))) := by
  intro g a₁ a₂ b dE dc dΓ t eδ cδ γδ
  obtain ⟨hE, hC, hΓ⟩ := D.cut_C1 (hs := hs) (hG := hG) (η₂ := η₂) F
  have hF0 : (0 : ℝ) ≤ F := zero_le_one.trans hF
  have hb := D.box
  have ht := hb.t_pos; have hp := hb.p_pos; have hL := hb.L_nonneg
  have hX0n : 0 ≤ X0 := (abs_nonneg _).trans (D.chr0 0 (zero_mem_boxSet hL) 0 0 0)
  have hX1n : 0 ≤ X1 := (norm_nonneg _).trans (D.chr1 0 (zero_mem_boxSet hL) 0 0 0)
  -- the `φ`-cut is the `φ`-cut of the uncut explicit deviation
  have fE := fun i m => cut_bounds (isClosed_boxSet L) D.φ_C1 (contDiff_devEx (ρc r d η c) t i m)
    D.φ_le D.φ_grad D.φ_supp (fun Z hZ => hb.abs_devEx_le hZ i m)
    (fun Z hZ => hb.norm_fderiv_devEx_le hZ i m) (by positivity) (by positivity)
  have fC := fun i => cut_bounds (isClosed_boxSet L) D.φ_C1 (contDiff_devCx q (ρc r d η c) t i)
    D.φ_le D.φ_grad D.φ_supp (fun Z hZ => hb.abs_devCx_le q hZ i)
    (fun Z hZ => hb.norm_fderiv_devCx_le q hZ i) (by positivity) (by positivity)
  have fΓ := fun k i j => cut_bounds (isClosed_boxSet L) D.φ_C1
    (contDiff_devΓA_polar (hs := hs) (hG := hG) (η₂ := η₂) c a₁ a₂ b k i j) D.φ_le D.φ_grad
    D.φ_supp (fun Z hZ => abs_devΓA_polar hb D.chr0 D.chr1 hZ k i j)
    (fun Z hZ => norm_fderiv_devΓA_polar hb D.chr0 D.chr1 _ _ _ hZ k i j)
    (by unfold gammaδ; positivity) (by unfold gamma1; positivity)
  have eE : ∀ i m, (fun Z => φ Z * dE Z i m) =
      fun Z => φ Z * devEx (ρc r d η c) t Z i m := fun i m => funext fun Z => by
    simp only [dE]; rw [D.cutE_eq, D.φ_mul_cut]
  have eC : ∀ i, (fun Z => φ Z * dc Z i) = fun Z => φ Z * devCx q (ρc r d η c) t Z i :=
    fun i => funext fun Z => by simp only [dc]; rw [D.cutC_eq, D.φ_mul_cut]
  have eΓ : ∀ k i j, (fun Z => φ Z * dΓ Z k i j) = fun Z => φ Z *
      devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ t c a₁ a₂ b Z k i j :=
    fun k i j => funext fun Z => by simp only [dΓ, cutΓ]; rw [D.φ_mul_cut]
  refine h1_locErr_le_box hF hκ hbend D.cutOff
    (fun i m => (hE i m).1.continuous.measurable) (fun i => (hC i).1.continuous.measurable)
    (fun k i j => (hΓ k i j).1.continuous.measurable)
    (fun Z i m => (hE i m).2.1 Z) (fun Z i => (hC i).2.1 Z) (fun Z k i j => (hΓ k i j).2.1 Z)
    (fun Z i m => ?_) (fun Z i => ?_) (fun Z k i j => ?_)
    (fun i m => ?_) (fun i => ?_) (fun k i j => ?_)
    (fun Z i m => ?_) (fun Z i => ?_) (fun Z k i j => ?_) u
  · rw [show φ Z * dE Z i m = φ Z * devEx (ρc r d η c) t Z i m from congrFun (eE i m) Z]
    exact (fE i m).2.1 Z
  · rw [show φ Z * dc Z i = φ Z * devCx q (ρc r d η c) t Z i from congrFun (eC i) Z]
    exact (fC i).2.1 Z
  · rw [show φ Z * dΓ Z k i j = φ Z * devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ t c
      a₁ a₂ b Z k i j from congrFun (eΓ k i j) Z]
    exact (fΓ k i j).2.1 Z
  · rw [eE]; exact (D.φ_C1.mul (contDiff_devEx _ _ i m)).differentiable one_ne_zero
  · rw [eC]; exact (D.φ_C1.mul (contDiff_devCx _ _ _ i)).differentiable one_ne_zero
  · rw [eΓ]; exact (D.φ_C1.mul (contDiff_devΓA_polar c _ _ _ k i j)).differentiable one_ne_zero
  · rw [eE]; exact (fE i m).2.2 Z
  · rw [eC]; exact (fC i).2.2 Z
  · rw [eΓ]; exact (fΓ k i j).2.2 Z

end PolarBoxData

end MathlibExt.Analysis.Scattering.PolarBoxDeviation3D
