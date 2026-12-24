module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.Closed

public section

set_option autoImplicit false

open D4Packing.CasePairsData D4Packing.CasePairs D4Packing.PackingBounds

/-- The slice certificate has the type of the field `r1` of `Cert2624F2`. -/
example : StepCertF cls26 aSl (vSl (9/4 : ℝ)) (dSl G 0 (9/4 : ℝ)) :=
  D4Packing.CasePairs.T2f.S2115.Closed.cert

/-- info: 'D4Packing.CasePairs.T2f.S2115.Closed.triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms D4Packing.CasePairs.T2f.S2115.Closed.triples

/-- info: 'D4Packing.CasePairs.T2f.S2115.Closed.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms D4Packing.CasePairs.T2f.S2115.Closed.cert
