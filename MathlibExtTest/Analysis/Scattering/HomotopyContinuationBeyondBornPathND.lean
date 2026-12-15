/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND

/-!
# Verification & Standard-Axiom Audit for `HomotopyContinuationBeyondBornPathND`

Track A Central Spine **Step 31**: verifies that every flagship homotopy-continuation theorem —
uniform-norm-bound quadratic DBIM, beyond-Born tube transfer, Heine–Borel compact non-resonant
path DBIM tube, zero-error-accumulation noisy homotopy chaining, clean doubly-exponential homotopy
chaining, constructive vacuum-to-`B` homotopy witness (`∀ B > 0`), and beyond-Born asymptotic
trajectory tracking — depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.HomotopyContinuationBeyondBornPathND

open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND

/-- info: 'MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND.uniform_dbim_quadratic_and_noisy_of_norm_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniform_dbim_quadratic_and_noisy_of_norm_bounds

/-- info: 'MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND.exists_beyondBorn_dbim_tube_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_beyondBorn_dbim_tube_transfer

/-- info: 'MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND.exists_compact_nonResonant_path_dbim_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_compact_nonResonant_path_dbim_tube

/-- info: 'MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND.homotopyDbimChain_noisy_zero_accumulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms homotopyDbimChain_noisy_zero_accumulation

/-- info: 'MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND.homotopyDbimChain_clean_doubly_exponential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms homotopyDbimChain_clean_doubly_exponential

/-- info: 'MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND.exists_vacuum_to_beyondBorn_homotopy_witness_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_vacuum_to_beyondBorn_homotopy_witness_gt

/-- info: 'MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND.beyondBorn_trajectory_tracking_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beyondBorn_trajectory_tracking_of_tendsto

end MathlibExtTest.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
