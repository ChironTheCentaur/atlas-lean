/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CurrentFluctuationTheorem

/-!
# Tests for `Domains.Biology.Biophysics.CurrentFluctuationTheorem`
-/

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationTheorem

open WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

/--
info: 'WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted.Q_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Q_symm

end DomainsTest.Biology.Biophysics.CurrentFluctuationTheorem
