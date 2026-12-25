/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.InnerProductSpace.HSRankBound

open MathlibExt.Analysis.InnerProductSpace.HSRankBound

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSRankBound.hasSum_norm_inner_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_norm_inner_sq

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSRankBound.besselBound_of_hilbertBasis_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_of_hilbertBasis_adjoint

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSRankBound.besselBound_of_hilbertBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_of_hilbertBasis

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSRankBound.finrank_le_of_besselBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_le_of_besselBound

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSRankBound.re_inner_adjoint_comp_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_adjoint_comp_self

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSRankBound.exists_spectral_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_spectral_split
