/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
public import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# A metric known near the shell extends to a `SmoothMetric` on all of `E3` (JOIN_AUDIT E4)

The chart class (`TensorChartClass3D`, `Mem.metric`) and #1728's `shellChart` need
`ThinCapDefs3D.SmoothMetric G` on ALL of `E3` (`C³`, symmetric, coercive), while the data of the
problem is a metric on a neighbourhood of the closed shell. #1721's `exists_blend_extension`
blends `g` with the Euclidean metric by a smooth cutoff `χ` that is `1` near the shell; this file
checks the blend is a `SmoothMetric` and agrees with `g` near every point of the shell.

## Main results

* `smoothMetric_blendMetric`
* `exists_smoothMetric_extension`
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellMetricExtension3D

open Set
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
  (MetricNearShell blendMetric exists_blend_extension)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The blend of a symmetric `g` with the Euclidean metric is symmetric. -/
theorem blendMetric_symm {χ : E3 → ℝ} {g : Form3D} (hsym : ∀ x u w, g x u w = g x w u)
    (x u w : E3) : blendMetric χ g x u w = blendMetric χ g x w u := by
  simp only [blendMetric, euclid3D, add_apply, smul_apply, hsym x u w]
  rw [show innerSL ℝ u w = innerSL ℝ w u from by
    simp only [innerSL_apply_apply]; exact real_inner_comm _ _]

/-- **The blend is a `SmoothMetric`**: `C³`, symmetric, and coercive with constant `min c 1`. -/
theorem smoothMetric_blendMetric {χ : E3 → ℝ} {g : Form3D} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ x u w, g x u w = g x w u) (hsm : ContDiff ℝ 3 (blendMetric χ g))
    (hlow : ∀ x w, min c 1 * ‖w‖ ^ 2 ≤ blendMetric χ g x w w) :
    ThinCapDefs3D.SmoothMetric (blendMetric χ g) where
  smooth := hsm
  symm := blendMetric_symm hsym
  coercive x := ⟨min c 1, lt_min hc one_pos, fun u => by
    have := hlow x u
    nlinarith [norm_nonneg u]⟩

/-- **E4.** A symmetric metric that is `C³` with lower bound `c > 0` on a neighbourhood of the
closed shell `r₀ ≤ ‖z‖ ≤ R` extends to a `SmoothMetric` on all of `E3`, equal to `g` near every
point of the shell. -/
theorem exists_smoothMetric_extension {g : Form3D} {r₀ R c : ℝ} (hc : 0 < c)
    (hsym : ∀ x u w, g x u w = g x w u) (h : MetricNearShell g r₀ R c 3) :
    ∃ G : Form3D, ThinCapDefs3D.SmoothMetric G ∧
      ∀ x ∈ outerShell3D r₀ R, G =ᶠ[nhds x] g := by
  obtain ⟨χ, -, -, hsm, hlow, heq⟩ := exists_blend_extension (n := 3) h
  exact ⟨blendMetric χ g, smoothMetric_blendMetric hc hsym hsm hlow, heq⟩

end MathlibExt.Analysis.Scattering.ShellMetricExtension3D
