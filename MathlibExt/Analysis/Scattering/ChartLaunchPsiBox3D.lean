/-
Copyright (c) 2027 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D

/-!
# The launch-map facts at a box point, for every chart of the class (tensor rigidity, 1b, part 4)

`LaunchPsiFacts3D.LaunchPsiFacts ψ c Z Δ a t M₂ M₃` (#1793) asks, at the box point
`z = boxMapA a t c Z` and for the segment direction `D = diagLin (boxScaleA a t) Δ`, for the
`BoxHyp` fields `ψ(z, z) = 0`, `∂_yψ(z, z) = id`, `‖D²ψ(z, z)‖ ≤ M₂`, `ψ` `C³` with
`‖D³ψ‖ ≤ M₃` on the segment `(z, z) + r (0, D)`, `r ∈ [0, 1]`, and for `hG0`, `hG1`.

`capBoxFacts` gives all seven, for the launch map of EVERY chart `(O, r, d, η)` of the class
ranges, at EVERY point `‖z‖ ≤ ρ` and EVERY direction `‖D‖ ≤ ρψ`, with the constants of
`ChartLaunchPsiCap3D.exists_capLaunchPsi`. The `LaunchPsiFacts` instance is then the anonymous
constructor with `D := diagLin (boxScaleA a t) Δ` (wiring, on #1793's stack), once `‖z‖ ≤ ρ` (the box
centres lie in the base ball) and `‖diagLin (boxScaleA a t) Δ‖ ≤ ρψ` (`t ‖Δ‖ ≤ ρψ` suffices when
`a t ≤ 1`: one more entry in `t₀`).
-/

@[expose] public section

open Set Metric
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.ChartLaunchPsi3D
open MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D

namespace MathlibExt.Analysis.Scattering.ChartLaunchPsiBox3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **The seven facts of a launch map at a point and along a segment**, from the package clauses.
Pure bookkeeping: the diagonal identities at `x = z` and the uniform clause at `(z, z + rD)`. -/
theorem boxFacts_of_package {ψ : E3 × E3 → E3} {ρ ρψ M₂ M₃ : ℝ}
    (hdiag : ∀ x : E3, ‖x‖ < ρ + 1 → ψ (x, x) = 0 ∧
      (∀ v : E3, fderiv ℝ ψ (x, x) ((0 : E3), v) = v) ∧
      (∀ k : E3, fderiv ℝ ψ (x, x) (k, k) = 0) ∧
      (∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (x, x) (k, k) ((0 : E3), v) = 0))
    (hunif : ∀ x y : E3, ‖x‖ ≤ ρ → ‖y - x‖ ≤ ρψ → ContDiffAt ℝ 3 ψ (x, y) ∧
      ‖iteratedFDeriv ℝ 2 ψ (x, y)‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ψ (x, y)‖ ≤ M₃)
    (hρψ : 0 ≤ ρψ) {z D : E3} (hz : ‖z‖ ≤ ρ) (hD : ‖D‖ ≤ ρψ) :
    ψ (z, z) = 0 ∧ (∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v) ∧
    ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂ ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), D))) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), D))‖ ≤ M₃) ∧
    (∀ k : E3, fderiv ℝ ψ (z, z) (k, k) = 0) ∧
    (∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (z, z) (k, k) ((0 : E3), v) = 0) := by
  obtain ⟨h0, h1, hG0, hG1⟩ := hdiag z (by linarith)
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (z, z) + r • ((0 : E3), D) = (z, z + r • D) ∧
      ‖(z + r • D) - z‖ ≤ ρψ := fun r hr => by
    refine ⟨by ext <;> simp, ?_⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1]
    calc r * ‖D‖ ≤ 1 * ‖D‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
      _ ≤ ρψ := by rw [one_mul]; exact hD
  refine ⟨h0, h1, ?_, fun r hr => ?_, fun r hr => ?_, hG0, hG1⟩
  · simpa using (hunif z z hz (by simpa using hρψ)).2.1
  · obtain ⟨e, hn⟩ := hseg r hr
    rw [e]; exact (hunif z _ hz hn).1
  · obtain ⟨e, hn⟩ := hseg r hr
    rw [e]; exact (hunif z _ hz hn).2.2

/-- **The box facts for every chart of the class ranges**, with ONE `ρψ, M₂, M₃`: for the class
metric `G` (`C⁴`, coercive), `0 < rlo`, `0 ≤ dlo`, `η₁ < (1 + dlo) rlo` and `ρ ≥ 0`, there are
geodesic families `φ` and constants such that, for every rotation `O`, `r ∈ [rlo, rhi]`,
`d ∈ [dlo, dhi]`, `η ∈ [0, η₁]`, the chart's launch map
`ψ = launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁` (`exp⁻¹` of the chart metric in
the chart's own coordinates) has all seven facts at every `‖z‖ ≤ ρ` along every `‖D‖ ≤ ρψ`. -/
theorem capBoxFacts {G : Form3D} (hG4 : ContDiff ℝ 4 G) (hGc : ∀ z, IsCoercive (G z))
    {rlo rhi dlo dhi η₁ ρ : ℝ} (hr : 0 < rlo) (hd : 0 ≤ dlo) (hη₁ : η₁ < (1 + dlo) * rlo)
    (hρ : 0 ≤ ρ) :
    ∃ (φ : CapParam → E3 × E3 → ℝ → E3 × E3) (ε₁ ρψ M₂ M₃ : ℝ),
      0 < ε₁ ∧ 0 < ρψ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ), r ∈ Icc rlo rhi → d ∈ Icc dlo dhi → η ∈ Icc 0 η₁ →
      ∀ z D : E3, ‖z‖ ≤ ρ → ‖D‖ ≤ ρψ →
      let ψ := launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁
      ψ (z, z) = 0 ∧ (∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v) ∧
      ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂ ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), D))) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), D))‖ ≤ M₃) ∧
      (∀ k : E3, fderiv ℝ ψ (z, z) (k, k) = 0) ∧
      (∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (z, z) (k, k) ((0 : E3), v) = 0) := by
  obtain ⟨φ, ε, ε₁, ρψ, M₂, M₃, h1, -, h3, h4, h5, h⟩ := exists_capLaunchPsi hG4 hGc hr hd hη₁ hρ
  refine ⟨φ, ε₁, ρψ, M₂, M₃, h1, h3, h4, h5, fun O r d η hr' hd' hη' z D hz hD => ?_⟩
  obtain ⟨-, hdiag, hunif, -⟩ := h O r d η hr' hd' hη'
  exact boxFacts_of_package hdiag (fun x y hx hy => by
    obtain ⟨a1, a2, a3, -⟩ := hunif x y hx hy; exact ⟨a1, a2, a3⟩) h3.le hz hD

end MathlibExt.Analysis.Scattering.ChartLaunchPsiBox3D
