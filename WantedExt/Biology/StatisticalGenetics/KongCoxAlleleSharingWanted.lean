/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kong–Cox allele-sharing LOD scores

All definitions and theorems (`sum_linearModel`, `linearModel_nonneg`, `linearModel_neg_of_gt`,
`likelihood_zero`, `likelihood_eq`, `hasDerivAt_sum_log_zero`, and `concaveOn_sum_log`) are now
proved in `Domains.Biology.StatisticalGenetics.AssociationTests.KongCoxAlleleSharing`, which this
module re-exports.

Sources: A. Kong and N. J. Cox, "Allele-sharing models: LOD scores and accurate linkage tests",
Am. J. Hum. Genet. 61 (1997) 1179–1188, model (1) and Appendix A.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.KongCoxAlleleSharing
