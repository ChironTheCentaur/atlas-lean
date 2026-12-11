/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingDensityFourDLOV
public import WantedExt.Geometry.SpherePackingDensityFourCert

/-!
# dLOV Theorem 1.4 (near-tangency shells): API checks

Consumers with the exact binders of the public statements, the end-to-end shell-free run of the
dLOV pipeline (it re-proves the CE2003 bound with no hypotheses), and an axiom audit of every
public theorem of `MathlibExt.Geometry.NearTangencyShells` and
`WantedExt.Geometry.SpherePackingDensityFourDLOV`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.NearTangencyShells

open MathlibExt.Geometry.NearTangencyShells WantedExt.Geometry.SpherePackingDensityFourDLOV
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open scoped InnerProductSpace

noncomputable section

/-- The spherical-code lemma at the first dLOV shell `ε = 0.008097`. -/
example {u v : Space} (hu1 : 1 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 1 * (1 + 8097 / 1000000))
    (hv1 : 1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 1 * (1 + 8097 / 1000000)) (huv : 1 ≤ ‖u - v‖) :
    ⟪u, v⟫_ℝ ≤ (1 - 1 / (2 * (1 + 8097 / 1000000) ^ 2)) * (‖u‖ * ‖v‖) :=
  inner_le_of_mem_shell one_pos (by norm_num) (by norm_num) hu1 hu2 hv1 hv2 huv

/-- The LP step: the dual weights bound the primal shell sum. -/
example (y A U : Fin 4 → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hA : ∀ j, ∑ k ∈ Finset.univ.filter (fun k => k ≤ j), A k ≤ U j) :
    ∑ k, (∑ j ∈ Finset.univ.filter (fun j => k ≤ j), y j) * A k ≤ ∑ j, y j * U j :=
  sum_eta_mul_le y A U hy hA

/-- The target statement, unfolded, from a certificate and the caps. -/
example {m : ℕ} (ε y : Fin m → ℝ) (U : Fin m → ℕ) (hy : ∀ i, 0 ≤ y i)
    (hcap : ∀ i, NearTangencyCap4 (ε i) (U i)) (hcert : DLOVCert4 ε y U (130587 / 1000000)) :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((130587 : ℝ) / 1000000)) :=
  upperBound_dLOV2014_of ε y U hy hcap hcert

/-- End to end with no shells: the dLOV pipeline re-proves `δ₄ ≤ 0.13126` with no hypotheses. -/
example : upperBound_CE2003_new :=
  upperBound_CE2003_new_via_dlov WantedExt.Geometry.SpherePackingDensityFourCert.cohnElkiesCert4

/-- The Wanted entry is still a `theorem_wanted`: this file does not close it. -/
example : upperBound_dLOV2014 = (spherePackingDensity4 ≤
    ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((130587 : ℝ) / 1000000))) := rfl

/-- info:
'MathlibExt.Geometry.NearTangencyShells.shell_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.shell_inequality

/-- info:
'MathlibExt.Geometry.NearTangencyShells.inner_le_of_mem_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.inner_le_of_mem_shell

/-- info:
'MathlibExt.Geometry.NearTangencyShells.shellCos_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.shellCos_lt_one

/-- info:
'MathlibExt.Geometry.NearTangencyShells.sum_eta_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.sum_eta_mul_eq

/-- info:
'MathlibExt.Geometry.NearTangencyShells.sum_eta_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.sum_eta_mul_le

/-- info:
'MathlibExt.Geometry.NearTangencyShells.shellBound_of_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.shellBound_of_eta

/-- info:
'MathlibExt.Geometry.NearTangencyShells.intPt_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.intPt_sub

/-- info:
'MathlibExt.Geometry.NearTangencyShells.intPt_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.intPt_injective

/-- info:
'MathlibExt.Geometry.NearTangencyShells.tsum_indicator_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.tsum_indicator_fiber

/-- info:
'MathlibExt.Geometry.NearTangencyShells.dlov_periodic_upperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.dlov_periodic_upperBound

/-- info:
'MathlibExt.Geometry.NearTangencyShells.two_radius_le_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.two_radius_le_dist

/-- info:
'MathlibExt.Geometry.NearTangencyShells.nearTangencyCap4_of_sphericalCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.nearTangencyCap4_of_sphericalCode

/-- info:
'MathlibExt.Geometry.NearTangencyShells.dlov_periodicPacking_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.dlov_periodicPacking_bound

/-- info:
'MathlibExt.Geometry.NearTangencyShells.upperDensity_le_of_dlov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.upperDensity_le_of_dlov

/-- info:
'WantedExt.Geometry.SpherePackingDensityFourDLOV.upperDensity_le_of_dlovCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.SpherePackingDensityFourDLOV.upperDensity_le_of_dlovCert

/-- info:
'WantedExt.Geometry.SpherePackingDensityFourDLOV.spherePackingDensity4_le_of_dlovCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.SpherePackingDensityFourDLOV.spherePackingDensity4_le_of_dlovCert

/-- info:
'WantedExt.Geometry.SpherePackingDensityFourDLOV.upperBound_dLOV2014_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.SpherePackingDensityFourDLOV.upperBound_dLOV2014_of

/-- info:
'WantedExt.Geometry.SpherePackingDensityFourDLOV.upperBound_dLOV2014_of_sphericalCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.SpherePackingDensityFourDLOV.upperBound_dLOV2014_of_sphericalCode

/-- info:
'WantedExt.Geometry.SpherePackingDensityFourDLOV.dlovCert4_of_cohnElkiesCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.SpherePackingDensityFourDLOV.dlovCert4_of_cohnElkiesCert

/-- info:
'WantedExt.Geometry.SpherePackingDensityFourDLOV.upperBound_CE2003_new_via_dlov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.SpherePackingDensityFourDLOV.upperBound_CE2003_new_via_dlov

end

end MathlibExtTest.Geometry.NearTangencyShells
