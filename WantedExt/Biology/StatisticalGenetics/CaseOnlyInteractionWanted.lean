/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The case-only design for gene–environment interaction

All definitions and theorems (`riskRatioInteraction`, `oddsRatioInteraction`, `caseOnlyOddsRatio`,
`oddsRatioInteraction_eq_caseOnly`, `riskRatioInteraction_eq_caseOnly`,
`tendsto_oddsRatioInteraction_rare`, and `exists_caseOnly_ne_one`) are now proved in
`Domains.Biology.StatisticalGenetics.AssociationTests.CaseOnlyInteraction`, which this module
re-exports.

Sources: W. W. Piegorsch, C. R. Weinberg and J. A. Taylor, "Non-hierarchical logistic models
and case-only designs for assessing susceptibility in population-based case-control studies",
Stat. Med. 13 (1994) 153–162; T. J. VanderWeele et al., "Case-only gene-environment
interaction studies: when does association imply mechanistic interaction?", Genet. Epidemiol.
34 (2010) 327–334, Table 1, Background and Appendix A.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.CaseOnlyInteraction
