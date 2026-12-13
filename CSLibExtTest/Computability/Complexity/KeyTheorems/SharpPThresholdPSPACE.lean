/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.SharpPThresholdPSPACE

namespace MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACETest

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE

example : ∀ f ∈ SharpP, thresholdLang f ∈ PSPACE :=
  sharpP_threshold_pspace

end MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACETest
