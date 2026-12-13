/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Smith–Fretwell optimal offspring size

All definitions and theorems (`parentalFitness`, `deriv_eq_div_of_isMaxOn`, and `isMaxOn_iff_div`)
are now proved in `Domains.Biology.Ecology.SmithFretwell`, which this module re-exports.

Sources: C. C. Smith and S. D. Fretwell, "The optimal balance between size and number of
offspring", Am. Nat. 108 (1974) 499–506, doi:10.1086/282929.
-/
module

public import Domains.Biology.Ecology.SmithFretwell
