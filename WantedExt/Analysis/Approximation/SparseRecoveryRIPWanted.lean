/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.SparseRecoveryRIP

/-!
# Stable sparse recovery under the restricted isometry property: compatibility import

The noiseless `ℓ₁` and `ℓ₂` bounds and the noisy `ℓ₂` bound for `ℓ₁` minimization under
`δ_{2s} < √2 - 1` (E. J. Candès, *The restricted isometry property and its implications for
compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592, Theorems 1.2 and 1.3) are
now proved in `MathlibExt.Analysis.Approximation.SparseRecoveryRIP` and remain available through
this import.
-/
