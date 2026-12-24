module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.Closed

public section

set_option autoImplicit false

open D4Packing.CasePairsData D4Packing.CasePairs D4Packing.PackingBounds

/-- The slice certificate has the type of the field `r2` of `Cert2624F2`. -/
example : BentCertF2 aSl (vSl (91/40 : ℝ)) (dSl G 0 (91/40 : ℝ)) 0 (224081/1000000 : ℝ) :=
  D4Packing.CasePairs.T2f.S2250.Closed.cert

/-- info: 'D4Packing.CasePairs.T2f.S2250.Closed.triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms D4Packing.CasePairs.T2f.S2250.Closed.triples

/-- info: 'D4Packing.CasePairs.T2f.S2250.Closed.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms D4Packing.CasePairs.T2f.S2250.Closed.cert
