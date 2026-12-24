/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D
public import MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D

/-!
# AH91: concrete local AND full data for tiny-patch partial-data Calderón

`TinyPatchWedgeSphereLocalData3D` filled the local level of `AH91DataInterface` with `AH94`'s
weak `H¹` data on the notched cube (`withAH94Local`). This file also fills the full level, with
the weak DtN data on the glued domain `G` from `AH91-F` rung 2 (`GluedDomainAlessandrini3D`):
`fullData := gluedSchrodData`, `fullWP := GluedSchrodWP` (regular on `G` and the Dirichlet
problem for `Δ - r` well posed). The outer level (doubled notched box `D`) stays abstract.

For this instance step 4 of `AH91` (`FullDataStep`) is a THEOREM with no premise
(`fullDataStep_withAH94LocalFull`): `GluedSchrodWP` carries the regularity, so the rung-2 result
`fullDataStepReg_gluedWeakInterface` applies directly. Step 1 is still exactly `AH88N`'s
`NotchedTinyPatchCollarStep`. So of the four `AH91` pieces, two named hypotheses remain besides
step 1: `WedgeLiftStep` and `KelvinGlueStep` for this instance. `WedgeLiftStep` (transfer of
data from the notched cube with two wedge faces to the doubled box) is an OPEN hypothesis, not a
routine remaining step: an analysis (not a Lean result) found it as hard as the whole two-face
tiny-patch theorem.

## Results

* `withGluedFull I`, `withAH94LocalFull I`: the instances.
* `fullDataStep_withGluedFull`, `fullDataStep_withAH94LocalFull`: step 4, no premise.
* `tinyPatchCollarStep_withAH94LocalFull_iff`: step 1 ⇔ `NotchedTinyPatchCollarStep`.
* `tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull` (CONDITIONAL on
  `NotchedTinyPatchCollarStep`, `WedgeLiftStep`, `KelvinGlueStep`): the capstone with concrete
  local and full data; well-posedness on `G` of the two glued potentials is a premise.
* `tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull_nonneg` (same three conditions): for
  continuous, bounded, nonnegative `q₁, q₂`, the local and full well-posedness premises are
  discharged (`localWP_of_ae_ge`, `gluedSchrodWP_of_nonneg`); only `outerWP` stays.
* `tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull_fredholm`: for continuous bounded
  potentials, the full well-posedness premise is replaced by "`0` is not a Dirichlet eigenvalue
  on `G`", given the `AH94-WP` R4 Fredholm reduction (`DomFredholmReduction`, a hypothesis).
* `tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull_eigen`: the same with the Fredholm reduction
  discharged (`GluedDirichletFredholm3D.domFredholmReduction`, Rellich): for general-sign
  continuous bounded potentials, the only full-level premise is "`0` is not a Dirichlet
  eigenvalue on `G`".
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalFull3D

open MeasureTheory Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
open MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D
open MathlibExt.Analysis.Scattering.GluedDomainFullDataCalderon3D
open MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D
open MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D
open MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D

variable {L ρ : ℝ} {c : R3}

/-! ## Section 1: The instances -/

/-- `I` with its full level replaced by the weak DtN data on the glued domain `G`
(`AH91-F` rung 2): `fullData := gluedSchrodData`, `fullWP := GluedSchrodWP`. -/
noncomputable def withGluedFull (I : AH91DataInterface L ρ c) : AH91DataInterface L ρ c where
  LocalCarrier := I.LocalCarrier
  localData := I.localData
  OuterCarrier := I.OuterCarrier
  outerData := I.outerData
  FullCarrier := (gluedWeakInterface L ρ c).FullCarrier
  fullData := (gluedWeakInterface L ρ c).fullData
  localWP := I.localWP
  outerWP := I.outerWP
  fullWP := (gluedWeakInterface L ρ c).fullWP

/-- `I` with both the local level (`AH94` notched-cube data) and the full level (weak data on
`G`) concrete; only the outer level is taken from `I`. -/
noncomputable def withAH94LocalFull (I : AH91DataInterface L ρ c) : AH91DataInterface L ρ c :=
  withAH94Local (withGluedFull I)

@[simp] theorem withAH94LocalFull_fullWP (I : AH91DataInterface L ρ c) (r : R3 → ℝ) :
    (withAH94LocalFull I).fullWP r ↔ GluedSchrodWP (L := L) (ρ := ρ) (c := c) r := Iff.rfl

@[simp] theorem withAH94LocalFull_fullData (I : AH91DataInterface L ρ c) (r : R3 → ℝ) :
    (withAH94LocalFull I).fullData r = gluedSchrodData (L := L) (ρ := ρ) (c := c) r := rfl

@[simp] theorem withAH94LocalFull_localWP (I : AH91DataInterface L ρ c) (q : R3 → ℝ) :
    (withAH94LocalFull I).localWP q ↔ NotchedTinyPatchLocalData3D.localWP L ρ c q := Iff.rfl

@[simp] theorem withAH94LocalFull_outerWP (I : AH91DataInterface L ρ c) (p : R3 → ℝ) :
    (withAH94LocalFull I).outerWP p ↔ I.outerWP p := Iff.rfl

/-! ## Section 2: Step 4 holds, step 1 is `AH88N`'s statement -/

/-- **Step 4 for the glued full data, no premise.** -/
theorem fullDataStep_withGluedFull (hρ : 0 < ρ) (I : AH91DataInterface L ρ c) :
    FullDataStep (withGluedFull I) := fun r₁ r₂ w₁ w₂ hD =>
  fullDataStepReg_gluedWeakInterface hρ r₁ r₂ w₁.1 w₂.1 w₁ w₂ hD

/-- **Step 4 for the concrete local + full instance, no premise.** -/
theorem fullDataStep_withAH94LocalFull (hρ : 0 < ρ) (I : AH91DataInterface L ρ c) :
    FullDataStep (withAH94LocalFull I) :=
  fullDataStep_withGluedFull hρ I

/-- **Step 1 for the concrete local + full instance is `AH88N`'s statement.** -/
theorem tinyPatchCollarStep_withAH94LocalFull_iff (I : AH91DataInterface L ρ c) :
    TinyPatchCollarStep (withAH94LocalFull I) ↔ NotchedTinyPatchCollarStep L ρ c :=
  tinyPatchCollarStep_withAH94Local_iff (withGluedFull I)

/-! ## Section 3: Pointwise lemmas for the nonnegative case -/

/-- A nonnegative potential stays nonnegative after the wedge extension and the Kelvin glue. -/
theorem kelvinGlue_wedgeExtend_nonneg {q : R3 → ℝ} (hq : ∀ x, 0 ≤ q x) (x : R3) :
    0 ≤ kelvinGlue ρ c (wedgeExtend L q) x := by
  unfold kelvinGlue wedgeExtend
  split_ifs
  · exact hq _
  · exact mul_nonneg (by positivity) (hq _)

/-- A continuous, globally bounded potential lies in `L^∞` of the notched cube. -/
theorem memLp_notchedCubeDom_of_continuous {q : R3 → ℝ} (hq : Continuous q) {M : ℝ}
    (hM : ∀ x, |q x| ≤ M) : MemLp q ∞ (μDom (notchedCubeDom L ρ c)) :=
  memLp_top_of_bound hq.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

/-! ## Section 4: The capstones -/

/-- **AH91 with concrete local AND full data (CONDITIONAL on `NotchedTinyPatchCollarStep`,
`WedgeLiftStep`, `KelvinGlueStep`).** A known zero collar near the accessible boundary `A`, both
potentials well posed on `Ω`, the outer premise on `D`, the two glued potentials well posed on
`G` (`GluedSchrodWP`), and equal weak DtN pairings for `C²` sources vanishing near `∂Ω` outside
`A ∩ VD` and receivers vanishing near `∂Ω` outside `A ∩ VN` give `q₁ = q₂` on the notched cube.
Step 4 is discharged (`fullDataStep_withAH94LocalFull`). -/
theorem tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull (hL : 0 < L) (hρ : 0 < ρ)
    (I : AH91DataInterface L ρ c) (hstep : NotchedTinyPatchCollarStep L ρ c)
    (hwedge : WedgeLiftStep (withAH94LocalFull I))
    (hkelvin : KelvinGlueStep (withAH94LocalFull I))
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : NotchedTinyPatchLocalData3D.localWP L ρ c q₁)
    (hW₂ : NotchedTinyPatchLocalData3D.localWP L ρ c q₂)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hF₁ : GluedSchrodWP (L := L) (ρ := ρ) (c := c) (kelvinGlue ρ c (wedgeExtend L q₁)))
    (hF₂ : GluedSchrodWP (L := L) (ρ := ρ) (c := c) (kelvinGlue ρ c (wedgeExtend L q₂)))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x :=
  tiny_patch_wedge_sphere_calderon_3D_ah94Local hL (withGluedFull I) hstep hwedge hkelvin
    (fullDataStep_withAH94LocalFull hρ I) hcl hU hAU hcollar hW₁ hW₂ hO₁ hO₂ hF₁ hF₂
    hVD hVN hDne hNne hdata

/-- **AH91, nonnegative continuous potentials (CONDITIONAL on `NotchedTinyPatchCollarStep`,
`WedgeLiftStep`, `KelvinGlueStep`).** For continuous, globally bounded, nonnegative `q₁, q₂`
the well-posedness premises on `Ω` and on `G` are proved; only the outer premise on `D` stays. -/
theorem tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull_nonneg (hL : 0 < L) (hρ : 0 < ρ)
    (I : AH91DataInterface L ρ c) (hstep : NotchedTinyPatchCollarStep L ρ c)
    (hwedge : WedgeLiftStep (withAH94LocalFull I))
    (hkelvin : KelvinGlueStep (withAH94LocalFull I))
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂) {M : ℝ}
    (hM₁ : ∀ x, |q₁ x| ≤ M) (hM₂ : ∀ x, |q₂ x| ≤ M)
    (hpos₁ : ∀ x, 0 ≤ q₁ x) (hpos₂ : ∀ x, 0 ≤ q₂ x)
    {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x :=
  tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull hL hρ I hstep hwedge hkelvin hcl hU hAU
    hcollar
    (localWP_of_ae_ge hL (memLp_notchedCubeDom_of_continuous hq₁ hM₁) le_rfl (by simp)
      (Eventually.of_forall fun x => by simpa using hpos₁ x))
    (localWP_of_ae_ge hL (memLp_notchedCubeDom_of_continuous hq₂ hM₂) le_rfl (by simp)
      (Eventually.of_forall fun x => by simpa using hpos₂ x))
    hO₁ hO₂
    (gluedSchrodWP_of_nonneg hρ (gluedRegular_kelvinGlue_wedgeExtend hρ hq₁ hM₁)
      fun x _ => kelvinGlue_wedgeExtend_nonneg hpos₁ x)
    (gluedSchrodWP_of_nonneg hρ (gluedRegular_kelvinGlue_wedgeExtend hρ hq₂ hM₂)
      fun x _ => kelvinGlue_wedgeExtend_nonneg hpos₂ x)
    hVD hVN hDne hNne hdata

/-- **AH91, general-sign continuous potentials, eigenvalue form (CONDITIONAL on
`NotchedTinyPatchCollarStep`, `WedgeLiftStep`, `KelvinGlueStep` and the `AH94-WP` R4 Fredholm
reduction `DomFredholmReduction`).** Well-posedness on `G` of the glued potentials is replaced
by "`0` is not a Dirichlet eigenvalue of `-Δ + r` on `G`". -/
theorem tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull_fredholm (hF : DomFredholmReduction)
    (hL : 0 < L) (hρ : 0 < ρ)
    (I : AH91DataInterface L ρ c) (hstep : NotchedTinyPatchCollarStep L ρ c)
    (hwedge : WedgeLiftStep (withAH94LocalFull I))
    (hkelvin : KelvinGlueStep (withAH94LocalFull I))
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂) {M : ℝ}
    (hM₁ : ∀ x, |q₁ x| ≤ M) (hM₂ : ∀ x, |q₂ x| ≤ M)
    {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : NotchedTinyPatchLocalData3D.localWP L ρ c q₁)
    (hW₂ : NotchedTinyPatchLocalData3D.localWP L ρ c q₂)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hN₁ : GluedNoZeroDirichletEigen (gluedRegular_kelvinGlue_wedgeExtend (L := L) hρ (c := c)
      hq₁ hM₁))
    (hN₂ : GluedNoZeroDirichletEigen (gluedRegular_kelvinGlue_wedgeExtend (L := L) hρ (c := c)
      hq₂ hM₂))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x :=
  tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull hL hρ I hstep hwedge hkelvin hcl hU hAU
    hcollar hW₁ hW₂ hO₁ hO₂
    (gluedSchrodWP_of_noZeroDirichletEigen hF hρ _ hN₁)
    (gluedSchrodWP_of_noZeroDirichletEigen hF hρ _ hN₂)
    hVD hVN hDne hNne hdata

/-- **AH91, general-sign continuous potentials, eigenvalue form (CONDITIONAL on
`NotchedTinyPatchCollarStep`, `WedgeLiftStep`, `KelvinGlueStep`).** As
`tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull_fredholm` with the Fredholm reduction proved
(`domFredholmReduction`): well-posedness on `G` is replaced by "`0` is not a Dirichlet
eigenvalue of `-Δ + r` on `G`" with no further hypothesis. -/
theorem tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull_eigen
    (hL : 0 < L) (hρ : 0 < ρ)
    (I : AH91DataInterface L ρ c) (hstep : NotchedTinyPatchCollarStep L ρ c)
    (hwedge : WedgeLiftStep (withAH94LocalFull I))
    (hkelvin : KelvinGlueStep (withAH94LocalFull I))
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂) {M : ℝ}
    (hM₁ : ∀ x, |q₁ x| ≤ M) (hM₂ : ∀ x, |q₂ x| ≤ M)
    {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : NotchedTinyPatchLocalData3D.localWP L ρ c q₁)
    (hW₂ : NotchedTinyPatchLocalData3D.localWP L ρ c q₂)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hN₁ : GluedNoZeroDirichletEigen (gluedRegular_kelvinGlue_wedgeExtend (L := L) hρ (c := c)
      hq₁ hM₁))
    (hN₂ : GluedNoZeroDirichletEigen (gluedRegular_kelvinGlue_wedgeExtend (L := L) hρ (c := c)
      hq₂ hM₂))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x :=
  tiny_patch_wedge_sphere_calderon_3D_ah94LocalFull_fredholm domFredholmReduction hL hρ I hstep
    hwedge hkelvin hcl hq₁ hq₂ hM₁ hM₂ hU hAU hcollar hW₁ hW₂ hO₁ hO₂ hN₁ hN₂ hVD hVN hDne hNne
    hdata

end MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalFull3D
