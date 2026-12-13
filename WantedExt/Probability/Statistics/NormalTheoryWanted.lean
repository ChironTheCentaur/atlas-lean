/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Statistics.UStatistic
public import MathlibExt.Probability.Statistics.UStatisticCLT
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Normal-theory sampling laws and the U-statistic central limit theorem

All statements previously requested here are now proved:

* Hoeffding's central limit theorem `√n (U - θ) ⇒ N(0, m² σ₁²)` for U-statistics is proved in
  `MathlibExt/Probability/Statistics/UStatisticCLT.lean` and re-exported below.
* The independence inputs (`X̄ ⊥ S²`, joint independence in Cochran's theorem) are proved in
  `MathlibExt/Probability/Distributions/CochranIndependence.lean`.
* The Student `t` law is proved in `MathlibExt/Probability/Distributions/StudentT.lean`.
* The Snedecor `F` law is proved in `MathlibExt/Probability/Distributions/SnedecorF.lean`.
* The one-sample `t` law is proved in
  `MathlibExt/Probability/Statistics/LinearModel/Inference.lean`.

## References

* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury (2002), Theorem 5.3.1
  and Definition 5.3.4.
* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948), 293–325, §7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace ProbabilityTheory.NormalTheoryWanted

/-- **Hoeffding's central limit theorem** (1948, §7): for an i.i.d. sample from `μ` and a
symmetric square-integrable kernel `h` of degree `m`, `√n (U_n - θ)` converges in distribution
to `N(0, m² σ₁²)`, where `θ = E h` and `σ₁² = Var h₁`. -/
public theorem tendstoInDistribution_uStatistic {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} {h : (Fin m → α) → ℝ}
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) y, h (y ∘ σ) = h y)
    (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) =>
        √n * (uStatistic h x - ∫ y, h y ∂(Measure.pi fun _ => μ)))
      Filter.atTop id (fun n => Measure.pi fun _ : Fin n => μ)
      (gaussianReal 0
        ((m : ℝ) ^ 2 * Var[hoeffdingProj μ h 1; Measure.pi fun _ : Fin 1 => μ]).toNNReal) :=
  ProbabilityTheory.tendstoInDistribution_uStatistic μ hsymm hh

end ProbabilityTheory.NormalTheoryWanted
