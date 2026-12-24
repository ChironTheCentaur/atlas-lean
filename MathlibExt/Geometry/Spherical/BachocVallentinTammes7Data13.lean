/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data12

/-!
# Bachoc–Vallentin certificate data: `A(3, 21/100) ≤ 6` on `S²` (generated, data part 13 of 27)

GENERATED from an
exact rational certificate; do not edit by hand. The data is an SDP solution (Bachoc–Vallentin
three-point bound on `S²`, degree 12, every positive semidefinite block shifted by `10⁻⁸ I I`),
rounded to rationals with an exact correction of the residual; every identity and every
sign is re-checked here by kernel evaluation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 100000

namespace MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7

def Su_0K0 : List (List ℤ) := Su_0K0Num.map (·.map unzigZ)


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
