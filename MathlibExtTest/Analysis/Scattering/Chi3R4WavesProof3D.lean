/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3R4WavesProof3D

/-! Twin of `Chi3R4WavesProof3D`: axiom guards, and the frozen statements of `Chi3R4Waves3D`
(sha 88ba26b7, unchanged) closed by the proofs. -/

namespace MathlibExtTest.Chi3R4WavesProof3D

open MathlibExt.Analysis.Scattering.Chi3R4Waves

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4Waves.wavesA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.Chi3R4Waves.wavesA

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4Waves.wavesB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.Chi3R4Waves.wavesB

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4Waves.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.Chi3R4Waves.cover

example : WavesAStmt := wavesA

example : WavesBStmt := wavesB

example : CoverStmt := cover

end MathlibExtTest.Chi3R4WavesProof3D
