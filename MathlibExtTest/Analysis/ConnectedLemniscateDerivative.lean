/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import WantedExt.Analysis.ConnectedLemniscateDerivativeErdosProblem115Wanted

open Filter

example :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p : Polynomial ℂ, p.Monic → p.natDegree = n →
      IsConnected {z : ℂ | ‖p.eval z‖ ≤ 1} → ∀ z : ℂ, ‖p.eval z‖ ≤ 1 →
        ‖p.derivative.eval z‖ ≤ (1 / 2 + ε) * (n : ℝ) ^ 2 :=
  MathlibExt.Analysis.ConnectedLemniscateDerivativeErdosProblem115Wanted.connectedLemniscateDerivativeBound_holds

/--
info: 'MathlibExt.Analysis.ConnectedLemniscateDerivativeErdosProblem115Wanted.connectedLemniscateDerivativeBound_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.ConnectedLemniscateDerivativeErdosProblem115Wanted.connectedLemniscateDerivativeBound_holds
