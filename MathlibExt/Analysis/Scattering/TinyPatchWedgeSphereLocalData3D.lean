/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
public import MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D

/-!
# AH91: the concrete local data interface for tiny-patch partial-data Calderón

`TinyPatchWedgeSphereCalderon3D` (`AH91`) states its capstone over an abstract
`AH91DataInterface`. This file fills the local level of that interface with `AH94`'s weak `H¹`
layer on the notched cube (`NotchedTinyPatchLocalData3D`): `localWP` is `SchrodWellPosedDom` and
`localData` is the set of weak DtN pairings `(g, h, ⟨Λ_q g, h⟩)` over `C²` sources `g` and
receivers `h` vanishing near `∂Ω` outside the patches. The outer and full levels stay as they
are in the interface one starts from (`withAH94Local`).

## Results

* `notchedCubeDom_eq_notchedCube`, `accessibleBdryN_eq`, `openFrontFaceN_eq`,
  `notchClearN_iff`: `AH94`'s notched cube and the copied geometry agree with `AH91`'s (`rfl`).
* `tinyPatchCollarStep_withAH94Local_iff`: `AH91`'s step 1 for this instance is exactly
  `NotchedTinyPatchCollarStep` (the statement `AH88N` proves), for every choice of the outer and
  full levels. So `AH88N` plugs in by name.
* `localWP_of_ae_ge`: coercive potentials (`q ≥ -κ` a.e., `κ L²/12 < 1`) are well posed; in
  particular `localWP_zero`, so the instance is not vacuous.
* `tiny_patch_wedge_sphere_calderon_3D_ah94Local` (CONDITIONAL on steps 2-4 and on
  `NotchedTinyPatchCollarStep`): the `AH91` capstone with concrete local data: equal pairings
  for sources near `A ∩ VD` and receivers near `A ∩ VN` give `q₁ = q₂` on the notched cube.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D

open MeasureTheory Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
open MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D

variable {L ρ : ℝ} {c : R3}

/-! ## Section 1: The two notched cubes and the copied geometry agree -/

theorem notchedCubeDom_eq_notchedCube (L ρ : ℝ) (c : R3) :
    notchedCubeDom L ρ c = notchedCube L ρ c := rfl

theorem accessibleBdryN_eq (L ρ : ℝ) (c : R3) :
    accessibleBdryN L ρ c = accessibleBdry L ρ c := rfl

theorem openFrontFaceN_eq (L : ℝ) : openFrontFaceN L = openFrontFace L := rfl

theorem notchClearN_iff (L ρ : ℝ) (c : R3) : NotchClearN L ρ c ↔ NotchClear3D L ρ c :=
  Iff.rfl

/-! ## Section 2: The instance -/

/-- `I` with its local level replaced by `AH94`'s concrete notched-cube data: well-posedness
`localWP` (`SchrodWellPosedDom`) and the weak DtN pairing set `localData`. -/
noncomputable def withAH94Local (I : AH91DataInterface L ρ c) : AH91DataInterface L ρ c where
  LocalCarrier := (R3 → ℝ) × (R3 → ℝ) × ℝ
  localData q ΓD ΓN := NotchedTinyPatchLocalData3D.localData L ρ c q ΓD ΓN
  OuterCarrier := I.OuterCarrier
  outerData := I.outerData
  FullCarrier := I.FullCarrier
  fullData := I.fullData
  localWP := NotchedTinyPatchLocalData3D.localWP L ρ c
  outerWP := I.outerWP
  fullWP := I.fullWP

@[simp] theorem withAH94Local_localWP (I : AH91DataInterface L ρ c) (q : R3 → ℝ) :
    (withAH94Local I).localWP q ↔ NotchedTinyPatchLocalData3D.localWP L ρ c q := Iff.rfl

/-- **Step 1 for the concrete instance is `AH88N`'s statement.** For any outer and full levels,
`AH91`'s `TinyPatchCollarStep` on `withAH94Local I` holds iff `NotchedTinyPatchCollarStep`. -/
theorem tinyPatchCollarStep_withAH94Local_iff (I : AH91DataInterface L ρ c) :
    TinyPatchCollarStep (withAH94Local I) ↔ NotchedTinyPatchCollarStep L ρ c := by
  constructor
  · intro H hcl q₁ q₂ U VD VN hU hAU hcol hW₁ hW₂ hVD hVN hD hN hP
    exact localData_eq_iff.1
      (H hcl q₁ q₂ U VD VN hU hAU hcol hW₁ hW₂ hVD hVN hD hN (localData_eq_iff.2 hP))
  · intro H hcl q₁ q₂ U VD VN hU hAU hcol hW₁ hW₂ hVD hVN hD hN hE
    exact localData_eq_iff.2
      (H hcl q₁ q₂ U VD VN hU hAU hcol hW₁ hW₂ hVD hVN hD hN (localData_eq_iff.1 hE))

/-! ## Section 3: The instance is not vacuous -/

/-- **Coercive potentials are well posed** on the notched cube: `q ∈ L∞`, `q ≥ -κ` a.e. with
`0 ≤ κ`, `κ L²/12 < 1`. -/
theorem localWP_of_ae_ge (hL : 0 < L) {q : R3 → ℝ}
    (hq : MemLp q ∞ (μDom (notchedCubeDom L ρ c))) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * (L ^ 2 / 12) < 1) (hge : ∀ᵐ x ∂(μDom (notchedCubeDom L ρ c)), -κ ≤ q x) :
    NotchedTinyPatchLocalData3D.localWP L ρ c q := by
  refine ⟨hq, SchrodCoerciveDom.wellPosed ?_⟩
  refine isDomCoerciveForm_schrod _ hL (notchedCubeDom_subset_openCube3 L ρ c) _ hκ0 hκ ?_
  filter_upwards [hq.coeFn_toLp, hge] with x hx hx' using hx ▸ hx'

/-- The zero potential is well posed on the notched cube. -/
theorem localWP_zero (hL : 0 < L) :
    NotchedTinyPatchLocalData3D.localWP L ρ c (fun _ => 0) :=
  localWP_of_ae_ge hL (memLp_top_const 0) le_rfl (by simp)
    (Eventually.of_forall fun _ => by norm_num)

/-! ## Section 4: The capstone with concrete local data -/

/-- **AH91 with `AH94` local data (CONDITIONAL on `NotchedTinyPatchCollarStep` and steps 2-4).**
A known zero collar near the accessible boundary `A`, both potentials well posed on `Ω`, `D` and
`G`, and equal weak DtN pairings for `C²` sources vanishing near `∂Ω` outside `A ∩ VD` and `C²`
receivers vanishing near `∂Ω` outside `A ∩ VN` (`VD, VN` open, each meeting the open front
face) give `q₁ = q₂` on the notched cube. -/
theorem tiny_patch_wedge_sphere_calderon_3D_ah94Local (hL : 0 < L)
    (I : AH91DataInterface L ρ c) (hstep : NotchedTinyPatchCollarStep L ρ c)
    (hwedge : WedgeLiftStep (withAH94Local I)) (hkelvin : KelvinGlueStep (withAH94Local I))
    (hfull : FullDataStep (withAH94Local I))
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : NotchedTinyPatchLocalData3D.localWP L ρ c q₁)
    (hW₂ : NotchedTinyPatchLocalData3D.localWP L ρ c q₂)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hF₁ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₁)))
    (hF₂ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₂)))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x :=
  tiny_patch_wedge_sphere_calderon_3D_conditional hL (withAH94Local I)
    ⟨(tinyPatchCollarStep_withAH94Local_iff I).2 hstep, hwedge, hkelvin, hfull⟩
    hcl hU hAU hcollar hW₁ hW₂ hO₁ hO₂ hF₁ hF₂ hVD hVN hDne hNne (localData_eq_iff.2 hdata)

end MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D
