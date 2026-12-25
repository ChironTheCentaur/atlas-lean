/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D

/-!
# Ball geometry of the positive-curvature cap metric `e^{-2ε|x|²}δ` (TENSOR-TOMO-POS-3D, R3g)

The cap conformal factor `μ(x) = −ε‖x‖²` gives the metric `e^{-2ε|x|²}δ`, whose sectional
curvature at the origin is `4ε > 0` (rung R1, `CurvedPestovPositiveCurvature3D`). This file proves
the two geometric hypotheses of the AH104 stability theorem
(`CurvedPestovStability3D.exists_tensor_stability`) for the cap on the ball
`Ω = ball 0 ρ = {ballDefining ρ < 0}`, `0 < ρ ≤ R`, `h = |x|² − ρ²`:

* `convexFoliation_cap`: the spheres are a convex foliation of the cut-off flow;
* `strictlyConvexOver_cap`: `h` is strictly convex along the cut-off flow over `closedBall 0 ρ`;

both for `0 ≤ ε` with `ε (R + 1)² < 1/2` (so e.g. `ε (R + 1)² ≤ 1/100` suffices), and the
smoothness `contDiff_capFactor`. Templates: `convexFoliation_tilt`, `strictlyConvexOver_tilt`.

## The computation
`dμ(x)·w = −2ε⟨x, w⟩`, so on the band over `closedBall 0 ρ` (where the cut-off is `1`)

  `(h ∘ γ)'' = 2(|v|²(1 + dμ(x)·x) − 2 dμ(x)·v ⟨x, v⟩) = 2(|v|²(1 − 2ε|x|²) + 4ε⟨x, v⟩²)`,

which is `> 0` because `|v| > 0` on the band and `2ε|x|² < 1`. The foliation condition needs only
`1 + dμ(x)·x = 1 − 2ε|x|² > 0` on `ball 0 (R + 1)` (`convexFoliation_ball`).

`capFactor` is restated here with the same body as on the R1 branch
(`CurvedPestovPositiveCurvature3D.capFactor`), so the two agree by `rfl` once both are imported.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D

open Real Metric Set
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation ballDefining
  convexFoliation_ball)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D (StrictlyConvexOver accel_ball)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-- The cap conformal factor `μ(x) = −ε ‖x‖²` (`K = 4ε > 0` at the origin for `ε > 0`). -/
def capFactor (ε : ℝ) : E3 → ℝ := fun x => -ε * ‖x‖ ^ 2

lemma contDiff_capFactor (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (capFactor ε) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

lemma fderiv_capFactor (ε : ℝ) (x w : E3) :
    fderiv ℝ (capFactor ε) x w = -2 * ε * inner ℝ x w := by
  have h : HasFDerivAt (capFactor ε) ((-ε) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-ε)
  rw [h.fderiv]
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

variable {R : ℝ} (hR : 0 < R)

/-- **Convex foliation for the cap**: for `0 ≤ ε`, `ε (R + 1)² < 1/2`, the spheres `|x| = const`
are a convex foliation of the cut-off flow of `e^{-2ε|x|²}δ`. -/
theorem convexFoliation_cap {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ^ 2 < 1 / 2) (ρ : ℝ) :
    ConvexFoliation (capFactor ε) hR (ballDefining ρ) := by
  refine convexFoliation_ball (contDiff_capFactor ε) hR ρ fun x hx => ?_
  rw [fderiv_capFactor, real_inner_self_eq_norm_sq]
  have hx2 : ‖x‖ ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
  have : ε * ‖x‖ ^ 2 ≤ ε * (R + 1) ^ 2 := mul_le_mul_of_nonneg_left hx2 hε
  nlinarith

/-- **Strict convexity for the cap**: for `0 ≤ ε`, `ε (R + 1)² < 1/2` and `ρ ≤ R`,
`h = |x|² − ρ²` is strictly convex along the cut-off flow of `e^{-2ε|x|²}δ` over
`closedBall 0 ρ`: `(h ∘ γ)'' = 2(|v|²(1 − 2ε|x|²) + 4ε⟨x, v⟩²) > 0` on the band. -/
theorem strictlyConvexOver_cap {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ^ 2 < 1 / 2) {ρ : ℝ}
    (hρR : ρ ≤ R) :
    StrictlyConvexOver (capFactor ε) hR (ballDefining ρ) (closedBall 0 ρ) := by
  intro q hq hE
  rw [accel_ball (contDiff_capFactor ε) hR hρR q hq hE]
  simp only [fderiv_capFactor, real_inner_self_eq_norm_sq]
  have hx : ‖q.1‖ ≤ ρ := by simpa using hq
  have hx2 : ‖q.1‖ ^ 2 ≤ (R + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have h1 : ε * ‖q.1‖ ^ 2 ≤ ε * (R + 1) ^ 2 := mul_le_mul_of_nonneg_left hx2 hε
  have hv : 0 < ‖q.2‖ ^ 2 := by
    have h34 : 3 / 4 ≤ Real.exp (2 * capFactor ε q.1) * ‖q.2‖ ^ 2 := hE.1
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2 * capFactor ε q.1)).le hc
    linarith
  have hpos : 0 < ‖q.2‖ ^ 2 * (1 - 2 * (ε * ‖q.1‖ ^ 2)) :=
    mul_pos hv (by linarith)
  have hsq : 0 ≤ ε * inner ℝ q.1 q.2 ^ 2 := mul_nonneg hε (sq_nonneg _)
  nlinarith

end

end MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D
