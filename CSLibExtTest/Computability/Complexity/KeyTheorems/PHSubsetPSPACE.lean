/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.PHSubsetPSPACE

namespace MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACETest

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACE

example : PH ⊆ PSPACE :=
  ph_subset_pspace

end MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACETest
