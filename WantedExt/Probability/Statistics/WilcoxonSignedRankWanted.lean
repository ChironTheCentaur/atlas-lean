/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Wilcoxon signed-rank test: exact null law and moments

For paired differences `D_1, …, D_n`, rank the absolute values `|D_i|` from `1` to `n` and let
`W⁺` be the sum of the ranks of the positive differences. Wilcoxon's null hypothesis is that the
differences are normally distributed about zero. More generally, if the differences are
independent, each with a continuous law symmetric about `0`, then the signs are independent fair
coins independent of the absolute values, so `W⁺` has the law of `∑_{j = 1}^n j B_j` for
independent fair Bernoulli `B_j`: `P(W⁺ = t) = c_n(t) / 2ⁿ`, where `c_n(t)` is the number of subsets
of `{1, …, n}` with sum `t` (partitions of `t` into distinct parts at most `n`). The law does not
depend on the distribution of the differences, has mean `n(n + 1)/4` and variance
`n(n + 1)(2n + 1)/24`, and is symmetric about its mean. For `15` pairs,
`P(W⁺ ≤ 24) = 676 / 32768`, in Wilcoxon's tabulated range `[0.019, 0.054]`.

The continuous symmetric null generalizes Wilcoxon's normal null; ties and the unpaired test are
not treated.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945)
80–83.
-/
module

public import MathlibExt.Probability.Statistics.WilcoxonSignedRank
