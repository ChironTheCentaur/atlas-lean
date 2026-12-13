/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.OWFImpliesPNeNP

namespace MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNPTest

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP

example : ∀ f : (n : ℕ) → (Fin n → Bool) → List Bool, IsOneWayFunction f → P ≠ NP :=
  owf_implies_p_ne_np

end MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNPTest
