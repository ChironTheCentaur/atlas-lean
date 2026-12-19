/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure`

Axiom hygiene check: the true closure depends only on the standard axioms. Type sanity check:
its first clause is the whole version-4 closure, at the same configuration.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure

open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4
  (physical_diffraction_tomography_master_closure_v4)

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure.physical_diffraction_tomography_true_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_true_closure

/-- Clause 1 of the true closure is the whole version-4 closure. -/
example : type_of% @physical_diffraction_tomography_master_closure_v4 := by
  intro ν hν _ hk _ hX3 _ hR3 hX3sub _ hRL3 _ hd _ hXd _ hRd hXdsub _ hRLd _ _ _ _ _ hM hB hαs hc
    hδb _ hk2
  exact (physical_diffraction_tomography_true_closure.{0, 0} ν hν hk hX3 hR3 hX3sub hRL3 hd hXd
    hRd hXdsub hRLd hM hB hαs hc hδb hk2).1

end MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
