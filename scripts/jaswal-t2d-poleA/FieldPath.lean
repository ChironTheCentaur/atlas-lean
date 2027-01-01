import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.CertA
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Pair2624Explicit
/-! The path from `TriplesA` to the `pA` field of `Cert2624F2` (the `c2624` row) compiles. -/
open D4Packing.CasePairsData D4Packing.CasePairs.T2d
example (h : TriplesA) (c : Cert2624F2) : Cert2624F2 := { c with pA := certAF_of h }
#print axioms certAF_of
#print axioms D4Packing.CasePairs.T2d.FA2_385_2_398.cert
#print axioms D4Packing.CasePairs.T2d.FA2_398_2_410.cert
#print axioms D4Packing.CasePairs.T2d.FA2_410_2_420.cert
