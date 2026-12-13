/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The mediation formula for natural direct and indirect effects

Let `X` be an exposure, `M` a mediator and `Z` pre-exposure covariates, all with finitely many
values, and let `Y(x, m)` and `M(x)` be potential outcomes, with observed `M = M(X)` and
`Y = Y(X, M)`. The natural direct effect of changing `x₀` to `x₁` is
`NDE = E[Y(x₁, M(x₀))] - E[Y(x₀, M(x₀))]` and the natural indirect effect is
`NIE = E[Y(x₁, M(x₁))] - E[Y(x₁, M(x₀))]`, so the total effect is `NDE + NIE`.

Pearl's mediation formula identifies both from the observed law when, given `Z`, there is no
confounding of the exposure–outcome, exposure–mediator and mediator–outcome relations and the
mediator–outcome relation is not confounded by a consequence of the exposure:
`NDE = ∑_{z, m} (E[Y | x₁, m, z] - E[Y | x₀, m, z]) P(m | x₀, z) P(z)` and
`NIE = ∑_{z, m} E[Y | x₁, m, z] (P(m | x₁, z) - P(m | x₀, z)) P(z)`. Conditional independence
given `Z = z` is independence under the conditional measure `μ[|Z = z]`.

In the additive linear mediation model the natural indirect effect is the product of
coefficients; that case is already proved in
`CSLibExt.MachineLearning.GraphicalModels.LinearMediation` (`naturalIndirectEffect_eq`,
`totalEffect_eq_add`). For finite structural causal models the mediation formula is proved in
`CSLibExt.MachineLearning.GraphicalModels.MediationFormula`
(`FiniteSCM.nde_eq_mediationFormulaNDE`, `FiniteSCM.nie_eq_mediationFormulaNIE`) under the same
four no-confounding conditions and positivity; the statement here is for general potential
outcomes on an arbitrary probability space. The natural indirect effect here follows the
`TE - NDE` convention, `E[Y(x₁, M(x₁))] - E[Y(x₁, M(x₀))]`, whereas `FiniteSCM.nie` follows
Pearl (2001), `E[Y(x₀, M(x₁))] - E[Y(x₀, M(x₀))]`.

Sources: J. Pearl, "Direct and indirect effects", Proc. 17th Conf. Uncertainty in Artificial
Intelligence (2001) 411–420 (arXiv:1301.2300); T. J. VanderWeele and S. Vansteelandt,
"Conceptual issues concerning mediation, interventions and composition", Stat. Interface 2
(2009) 457–468.
-/
module

public import MathlibExt.Probability.Statistics.MediationFormula
