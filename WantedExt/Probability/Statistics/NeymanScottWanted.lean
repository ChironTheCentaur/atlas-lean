/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Neyman–Scott incidental-parameter problem

Observe `n` pairs `y_{i1}, y_{i2}`, independent and Gaussian with mean `α_i` and common variance
`σ²`, where every pair has its own mean `α_i` (an incidental parameter). With
`d_i = y_{i1} - y_{i2}`, the joint maximum-likelihood estimate is `α̂_i = (y_{i1} + y_{i2}) / 2` and
`σ̂² = (1 / (4n)) ∑ d_i²` whenever some `d_i ≠ 0`; if every `d_i = 0` the likelihood is unbounded.
Since `E σ̂² = σ² / 2` and, by the strong law, `σ̂² → σ² / 2` almost surely, the maximum-likelihood
estimate of the structural parameter `σ²` is inconsistent. The differences `d_i ~ N(0, 2σ²)` do not
involve the `α_i`; their likelihood is maximized by `σ̃² = (1 / (2n)) ∑ d_i² = 2 σ̂²`, which is
consistent.

The expectation is stated in the lecture notes cited below for general `T`; the
maximum-likelihood characterization and the two limits are derived here for `T = 2`.

Sources: J. Neyman and E. L. Scott, "Consistent estimates based on partially consistent
observations", Econometrica 16 (1948) 1–32; R. Koenker, lecture notes "Incidental parameters and
dynamic bias in panel data".
-/
module

public import MathlibExt.Probability.Statistics.NeymanScott
