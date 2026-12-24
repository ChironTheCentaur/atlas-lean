/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.UniformLinearization
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

open Set Filter Topology Metric MathlibExt.Analysis.ODE.UniformLinearization

namespace MathlibExtTest.Analysis.ODE.UniformLinearization

/-- The constant family `Φ(λ, ξ) = ξ` has a uniform Lipschitz constant on the unit tube
around any continuous curve. -/
example (Y : ℝ → ℝ) (T : ℝ) (hY : ContinuousOn Y (Icc 0 T)) :
    ∃ K, ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (fun ξ => (fun p : ℝ × ℝ => p.2) (lam, ξ)) (closedBall (Y t) 1) :=
  exists_lipschitzOnWith_tube contDiff_snd hY

/-- The unit tube around a continuous curve on a compact interval is compact. -/
example (Y : ℝ → ℝ) (T : ℝ) (hY : ContinuousOn Y (Icc 0 T)) :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ cthickening 1 (Y '' Icc 0 T)) :=
  isCompact_tubeSet hY

end MathlibExtTest.Analysis.ODE.UniformLinearization
