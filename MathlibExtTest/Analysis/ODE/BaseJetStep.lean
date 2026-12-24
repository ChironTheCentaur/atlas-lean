/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.BaseJetStep

@[expose] public section

open Set Filter Topology MathlibExt.Analysis.ODE.RescaledSecondOrder
  MathlibExt.Analysis.ODE.RescaledJetStep MathlibExt.Analysis.ODE.BaseJetStep

namespace MathlibExtTest.Analysis.ODE.BaseJetStep

/-- The base case on a one-dimensional boundary (`V = ℝ`), with the constant curvature `κ = 1`. -/
example {A B : ℝ → ℝ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {y w : ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hB : ContDiff ℝ 1 (unc4 B)) (hQ : ContDiff ℝ 1 (unc4 Q))
    {X Xh : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ} {τ : ℝ → ℝ}
    (hX : ∀ᶠ lam in 𝓝[>] (0 : ℝ), X lam 0 = (y, w, 0, 1) ∧ ∀ t ∈ Icc 0 3,
      HasDerivAt (X lam) (rescaledField A (fun _ _ _ _ => -1) lam (X lam t)) t)
    (hXh : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Xh lam 0 = (y, w, 0, 1) ∧ ∀ t ∈ Icc 0 3,
      HasDerivAt (Xh lam) (rescaledField (fun a x b v => A a x b v + B a x b v)
        (fun a x b v => (fun _ _ _ _ => (-1 : ℝ)) a x b v + Q a x b v) lam (Xh lam t)) t)
    (hτ : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < τ lam ∧ (X lam (τ lam)).2.2.1 = 0 ∧
      (Xh lam (τ lam)).2.2.1 = 0 ∧ ∀ t ∈ Ioo 0 (τ lam), 0 < (X lam t).2.2.1) :
    Q y 0 w 0 = 0 :=
  jetCoeff_eq_zero_base hA contDiff_const hB hQ (by norm_num) (by norm_num) hX hXh hτ

end MathlibExtTest.Analysis.ODE.BaseJetStep
