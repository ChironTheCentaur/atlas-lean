/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Henderson's rules for the inverse numerator relationship matrix

All definitions and theorems (`Pedigree.eq_ldl` and `Pedigree.inv_eq_sum`) are now proved in
`Domains.Biology.StatisticalGenetics.HendersonInverseInvEqSum`, which this module re-exports.

Sources: C. R. Henderson, "A simple method for computing the inverse of a numerator relationship
matrix used in prediction of breeding values", Biometrics 32 (1976) 69–83.
-/
module

public import Domains.Biology.StatisticalGenetics.HendersonInverseInvEqSum
