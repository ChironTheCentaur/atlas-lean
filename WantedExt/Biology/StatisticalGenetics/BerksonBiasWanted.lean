/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BerksonBias
public import Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequency

/-!
# Berkson's bias: selection into hospital creates spurious associations (proved)

Re-exports `diseaseSetProb`, `admissionProb`, `hospitalMass`, `hospitalFrequency`,
`hospitalFrequency_lt`, `hospitalFrequency_tables`, `hospitalFrequency_eq_of_rate_zero`, and
`hospitalFrequency_eq_of_equal_rates`, now proved in
`Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequency`.
-/
