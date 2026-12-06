/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cole's paradox: an annual with `b + 1` offspring matches an immortal perennial with `b`

Both theorems (`perennial_hasSum_iff` and `log_annual_eq_log_perennial_iff`) are now proved in
`Domains.Biology.Ecology.ColeParadox`, which this module re-exports.

Sources: L. C. Cole, "The population consequences of life history phenomena", Q. Rev. Biol.
29 (1954) 103–137, pp. 117–119, eqs. (21), (23), (24).
-/
module

public import Domains.Biology.Ecology.ColeParadox
