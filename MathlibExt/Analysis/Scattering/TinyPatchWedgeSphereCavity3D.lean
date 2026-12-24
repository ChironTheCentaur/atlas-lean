/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D

/-!
# AH91 re-scoped: one sphere step on a cavity domain replaces Kelvin glue + full data

**Status: CONDITIONAL.** This file states the sphere part of the `AH91` tiny-patch assembly as
ONE named step, `SpherePartialDataStep`, and rewires the assembly onto it. The step is an OPEN
hypothesis (see below); nothing here proves it.

## Why the old steps 3 + 4 were replaced

`AH91`'s step 3 (`KelvinGlueStep`: equal outer data on the doubled notched box `D` give equal
full data on the Kelvin-glued domain `G`) is not a gluing lemma. Every solution on `G` of the
Kelvin-symmetric glued equation splits into a Kelvin-odd and a Kelvin-even part. The odd parts
restricted to `D` are the solutions with zero Dirichlet data on the sphere `∂B_ρ(c)` (the outer
data). The even parts restricted to `D` satisfy the Robin condition `∂_r u = -u / (2ρ)` on the
sphere (differentiate `u(x) = (ρ/|x - c|) u(Kx)` at `|x - c| = ρ`). So full data on `G` is
Dirichlet-sphere data plus Robin-sphere data on `D`, and step 3 says the first determines the
second. That holds iff the Dirichlet-sphere data already determine the potential on `D`. Given
the proved step 4 (`TinyPatchWedgeSphereLocalFull3D.fullDataStep_withAH94LocalFull`), step 3 is
therefore equivalent to the uniqueness statement below, so this file states that statement
directly and drops the detour through `G`.

## The step, and why it is OPEN (analysis, not a Lean result)

`SpherePartialDataStep E c ρ`: on the cavity domain `Ω_E = E \ B̄_ρ(c)` (`E` bounded open,
`B̄_ρ(c) ⊆ E`), equal weak DtN pairings for `C²` sources and receivers that vanish near the
whole sphere (arbitrary on `∂E`) give `q₁ = q₂` a.e. on `Ω_E`. The conclusion is a.e.:
pointwise equality is false for `L∞` potentials.

It is stated for an arbitrary outer domain `E` so that it serves both wedge targets:
* two inaccessible wedge faces: `E = doubledBox L` (`Ω_E = doubledNotchedBox`, proved below);
* one inaccessible face: `E` = the box reflected across that face (geometry not in the repo yet).
In both, reflecting a quarter or half sphere notch centred on the reflecting faces gives the
WHOLE sphere, with `Ω_E` outside the ball.

That cavity configuration is not Isakov 2007. In the form quoted by Kenig–Salo
(arXiv:1302.4218, Thm 2.4) the sphere case needs `Ω` strictly inside a ball `B` with the
inaccessible part in `∂B`; arXiv:1211.1054 §3.4–3.6 quotes the same. Neither paper states the
cavity case. Isakov's odd-CGO argument needs a limiting Carleman weight with `φ ∘ K = φ` for the
Kelvin reflection `K` (the cross terms carry `exp((φ - φ ∘ K)/h)`). Conjugating by an inversion
centred on the sphere turns `K` into a plane reflection, and reflection-invariant limiting
weights are singular at a point of the plane or at `∞`, i.e. at a point of the sphere. In a
cavity the whole sphere lies in `closure Ω_E`, so no admissible weight is regular there. This is
an obstruction to one method, not a non-uniqueness proof; the step is expected true but has no
known proof.

## Results

* `cavityDom`, `cavityWP`, `cavityPairing`, `cavityData`, `cavityData_eq_iff`: the outer level
  on `Ω_E`, the same shapes as `NotchedTinyPatchLocalData3D`'s `localWP`, `localPairing`,
  `localData`.
* `SpherePartialDataStep`: the named step (OPEN).
* `doubledBox`, `doubledNotchedBox_eq_cavityDom`, `closedBall_subset_doubledBox`: the two-face
  instance.
* `withCavityOuter`, `withAH94LocalCavity`: `AH91DataInterface` with concrete local (`AH94`
  notched cube) AND outer (`AH94` cavity) levels; only the unused full level is left abstract.
* `tiny_patch_wedge_sphere_calderon_3D_cavity` (CONDITIONAL on `NotchedTinyPatchCollarStep`,
  `WedgeLiftStep`, `SpherePartialDataStep`): the capstone without steps 3 and 4, a.e. form.
* `tiny_patch_wedge_sphere_calderon_3D_cavity_continuous`: the pointwise form for potentials
  continuous on the notched cube.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCavity3D

open MeasureTheory Filter Topology Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
open MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D

/-! ## Section 1: The cavity level on `Ω_E = E \ B̄_ρ(c)` -/

/-- The cavity domain `Ω_E = E \ B̄_ρ(c)`. -/
def cavityDom (E : Set R3) (c : R3) (ρ : ℝ) : Set R3 := E \ closedBall c ρ

theorem measurableSet_cavityDom {E : Set R3} (hE : MeasurableSet E) (c : R3) (ρ : ℝ) :
    MeasurableSet (cavityDom E c ρ) :=
  hE.diff measurableSet_closedBall

theorem isBounded_cavityDom {E : Set R3} (hE : Bornology.IsBounded E) (c : R3) (ρ : ℝ) :
    Bornology.IsBounded (cavityDom E c ρ) :=
  hE.subset Set.sdiff_subset

/-- `q ∈ L∞(Ω_E)` and the Dirichlet problem for `-Δ + q` on `Ω_E` is well posed. -/
def cavityWP {E : Set R3} (hE : MeasurableSet E) (c : R3) (ρ : ℝ) (q : R3 → ℝ) : Prop :=
  ∃ hq : MemLp q ∞ (μDom (cavityDom E c ρ)),
    SchrodWellPosedDom (measurableSet_cavityDom hE c ρ) (hq.toLp q)

open Classical in
/-- The weak DtN pairing `⟨Λ_q g, h⟩` of `-Δ + q` on `Ω_E` (`0` off its domain). -/
noncomputable def cavityPairing {E : Set R3} (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (c : R3) (ρ : ℝ) (q g h : R3 → ℝ) : ℝ :=
  if H : cavityWP hE c ρ q ∧ ContDiff ℝ 1 g ∧ ContDiff ℝ 1 h then
    weakDtNPairingDom H.1.choose_spec
      (embH1Dom g H.2.1 (memLp_jet4_of_isBounded (isBounded_cavityDom hEb c ρ) H.2.1))
      (embH1Dom h H.2.2 (memLp_jet4_of_isBounded (isBounded_cavityDom hEb c ρ) H.2.2))
  else 0

/-- **Outer data on the cavity domain**: triples `(g, h, ⟨Λ_q g, h⟩)` with `g, h` `C²` and
vanishing near every boundary point of `Ω_E` off `∂E`, i.e. near the whole sphere. -/
def cavityData {E : Set R3} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (c : R3)
    (ρ : ℝ) (q : R3 → ℝ) : Set ((R3 → ℝ) × (R3 → ℝ) × ℝ) :=
  {p | VanishesNearBdryOutside (cavityDom E c ρ) (frontier E) p.1 ∧
    VanishesNearBdryOutside (cavityDom E c ρ) (frontier E) p.2.1 ∧
    p.2.2 = cavityPairing hE hEb c ρ q p.1 p.2.1}

/-- Equal cavity data sets are exactly equal pairings on the test class. -/
theorem cavityData_eq_iff {E : Set R3} {hE : MeasurableSet E} {hEb : Bornology.IsBounded E}
    {c : R3} {ρ : ℝ} {q₁ q₂ : R3 → ℝ} :
    cavityData hE hEb c ρ q₁ = cavityData hE hEb c ρ q₂ ↔
      ∀ g h : R3 → ℝ, VanishesNearBdryOutside (cavityDom E c ρ) (frontier E) g →
        VanishesNearBdryOutside (cavityDom E c ρ) (frontier E) h →
        cavityPairing hE hEb c ρ q₁ g h = cavityPairing hE hEb c ρ q₂ g h := by
  constructor
  · intro hD g h hg hh
    have hmem : (g, h, cavityPairing hE hEb c ρ q₁ g h) ∈ cavityData hE hEb c ρ q₂ := by
      rw [← hD]; exact ⟨hg, hh, rfl⟩
    exact hmem.2.2
  · intro hP
    ext ⟨g, h, t⟩
    simp only [cavityData, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hg, hh, ht⟩; exact ⟨hg, hh, ht.trans (hP g h hg hh)⟩
    · rintro ⟨hg, hh, ht⟩; exact ⟨hg, hh, ht.trans (hP g h hg hh).symm⟩

/-- **The sphere partial-data step (OPEN, named hypothesis).** On a cavity domain
`Ω_E = E \ B̄_ρ(c)` with `E` bounded open and `B̄_ρ(c) ⊆ E`: two well-posed `L∞` potentials with
equal weak DtN pairings for all `C²` sources and receivers that vanish near the sphere
`∂B_ρ(c)` (arbitrary on `∂E`) agree a.e. on `Ω_E`. Not covered by Isakov 2007 (which needs the
domain inside the ball); see the module docstring. -/
def SpherePartialDataStep {E : Set R3} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E)
    (c : R3) (ρ : ℝ) : Prop :=
  IsOpen E → 0 < ρ → closedBall c ρ ⊆ E →
  ∀ q₁ q₂ : R3 → ℝ, cavityWP hE c ρ q₁ → cavityWP hE c ρ q₂ →
    (∀ g h : R3 → ℝ, VanishesNearBdryOutside (cavityDom E c ρ) (frontier E) g →
      VanishesNearBdryOutside (cavityDom E c ρ) (frontier E) h →
      cavityPairing hE hEb c ρ q₁ g h = cavityPairing hE hEb c ρ q₂ g h) →
    q₁ =ᵐ[μDom (cavityDom E c ρ)] q₂

/-! ## Section 2: The two-face instance, `E` = the doubled box -/

/-- The open doubled box `(-L/2, L/2) × (-3L/2, L/2)²` (the notched cube reflected across both
wedge faces, before removing the ball). -/
def doubledBox (L : ℝ) : Set R3 :=
  {x | (-L / 2 < x 0 ∧ x 0 < L / 2) ∧ (-3 * L / 2 < x 1 ∧ x 1 < L / 2) ∧
    (-3 * L / 2 < x 2 ∧ x 2 < L / 2)}

theorem isOpen_doubledBox (L : ℝ) : IsOpen (doubledBox L) := by
  have h0 : Continuous fun x : R3 => x 0 := by fun_prop
  have h1 : Continuous fun x : R3 => x 1 := by fun_prop
  have h2 : Continuous fun x : R3 => x 2 := by fun_prop
  exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
    (((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))

theorem measurableSet_doubledBox (L : ℝ) : MeasurableSet (doubledBox L) :=
  (isOpen_doubledBox L).measurableSet

theorem isBounded_doubledBox (L : ℝ) : Bornology.IsBounded (doubledBox L) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨3 * (3 * |L| / 2), fun x hx => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := hx
  have hM : 0 ≤ 3 * |L| / 2 := by positivity
  have hb : ∀ t : ℝ, -3 * L / 2 < t → t < L / 2 → t ^ 2 ≤ (3 * |L| / 2) ^ 2 := by
    intro t ht1 ht2
    have : |t| ≤ 3 * |L| / 2 := by
      rw [abs_le]; constructor <;> cases abs_cases L <;> linarith
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) this 2
  have h0 := hb (x 0) (by cases abs_cases L <;> linarith) b0
  have h1 := hb (x 1) a1 b1
  have h2 := hb (x 2) a2 b2
  have hsq := norm_sq_eq_sum x
  have hn := norm_nonneg x
  nlinarith

/-- The doubled notched box is the cavity domain of the doubled box. -/
theorem doubledNotchedBox_eq_cavityDom (L ρ : ℝ) (c : R3) :
    doubledNotchedBox L ρ c = cavityDom (doubledBox L) c ρ := by
  ext x
  simp only [doubledNotchedBox, cavityDom, doubledBox, Set.mem_sdiff, mem_closedBall, dist_eq_norm,
    not_le, Set.mem_ofPred_eq, and_assoc]

/-- The notch ball lies inside the doubled box when the notch is clear (`c` on the wedge edge,
`|c 0| + ρ < L/2`, `ρ < L`). -/
theorem closedBall_subset_doubledBox {L ρ : ℝ} {c : R3} (hcl : NotchClear3D L ρ c) :
    closedBall c ρ ⊆ doubledBox L := by
  obtain ⟨⟨hc1, hc2⟩, _, hc0, hρL⟩ := hcl
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  have hi : ∀ i : Fin 3, |x i - c i| ≤ ρ := fun i => by
    have := PiLp.norm_apply_le (x - c) i
    simpa [Real.norm_eq_abs] using this.trans hx
  have h0 := abs_le.1 (hi 0)
  have h1 := abs_le.1 (hi 1)
  have h2 := abs_le.1 (hi 2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    cases abs_cases (c 0) <;> linarith

/-! ## Section 3: The interface instance with concrete local and outer levels -/

variable {L ρ : ℝ} {c : R3}

/-- `I` with its outer level replaced by the cavity data on `doubledNotchedBox`
(`= cavityDom (doubledBox L) c ρ`). -/
noncomputable def withCavityOuter (I : AH91DataInterface L ρ c) : AH91DataInterface L ρ c where
  LocalCarrier := I.LocalCarrier
  localData := I.localData
  OuterCarrier := (R3 → ℝ) × (R3 → ℝ) × ℝ
  outerData := cavityData (measurableSet_doubledBox L) (isBounded_doubledBox L) c ρ
  FullCarrier := I.FullCarrier
  fullData := I.fullData
  localWP := I.localWP
  outerWP := cavityWP (measurableSet_doubledBox L) c ρ
  fullWP := I.fullWP

/-- Concrete local (`AH94` notched cube) and outer (`AH94` cavity) levels. The full level is
not used by the re-scoped assembly. -/
noncomputable def withAH94LocalCavity (I : AH91DataInterface L ρ c) : AH91DataInterface L ρ c :=
  withAH94Local (withCavityOuter I)

@[simp] theorem withAH94LocalCavity_outerWP (I : AH91DataInterface L ρ c) (p : R3 → ℝ) :
    (withAH94LocalCavity I).outerWP p ↔ cavityWP (measurableSet_doubledBox L) c ρ p := Iff.rfl

@[simp] theorem withAH94LocalCavity_outerData (I : AH91DataInterface L ρ c) (p : R3 → ℝ) :
    (withAH94LocalCavity I).outerData p =
      cavityData (measurableSet_doubledBox L) (isBounded_doubledBox L) c ρ p := rfl

/-- Step 1 for this instance is still exactly `AH88N`'s statement. -/
theorem tinyPatchCollarStep_withAH94LocalCavity_iff (I : AH91DataInterface L ρ c) :
    TinyPatchCollarStep (withAH94LocalCavity I) ↔ NotchedTinyPatchCollarStep L ρ c :=
  tinyPatchCollarStep_withAH94Local_iff (withCavityOuter I)

/-! ## Section 4: The re-scoped capstone -/

/-- **AH91 re-scoped (CONDITIONAL on `NotchedTinyPatchCollarStep`, `WedgeLiftStep` for the
concrete instance, and the OPEN `SpherePartialDataStep` on the doubled box).** A known zero
collar near the accessible boundary `A`, both potentials well posed on `Ω` and (even-extended)
on `D`, and equal weak DtN pairings for `C²` sources vanishing near `∂Ω` outside `A ∩ VD` and
receivers vanishing near `∂Ω` outside `A ∩ VN` give `q₁ = q₂` a.e. on the notched cube. No
Kelvin glue and no full-data step. -/
theorem tiny_patch_wedge_sphere_calderon_3D_cavity (hL : 0 < L)
    (I : AH91DataInterface L ρ c) (hstep : NotchedTinyPatchCollarStep L ρ c)
    (hwedge : WedgeLiftStep (withAH94LocalCavity I))
    (hsphere : SpherePartialDataStep (measurableSet_doubledBox L) (isBounded_doubledBox L) c ρ)
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : NotchedTinyPatchLocalData3D.localWP L ρ c q₁)
    (hW₂ : NotchedTinyPatchLocalData3D.localWP L ρ c q₂)
    (hO₁ : cavityWP (measurableSet_doubledBox L) c ρ (wedgeExtend L q₁))
    (hO₂ : cavityWP (measurableSet_doubledBox L) c ρ (wedgeExtend L q₂))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    q₁ =ᵐ[μDom (notchedCube L ρ c)] q₂ := by
  have h1 := ((tinyPatchCollarStep_withAH94LocalCavity_iff I).2 hstep) hcl q₁ q₂ U VD VN hU hAU
    hcollar hW₁ hW₂ hVD hVN hDne hNne (localData_eq_iff.2 hdata)
  have h2 := hwedge q₁ q₂ hW₁ hW₂ hO₁ hO₂ h1
  have h3 := hsphere (isOpen_doubledBox L) hcl.2.1 (closedBall_subset_doubledBox hcl)
    _ _ hO₁ hO₂ (cavityData_eq_iff.1 h2)
  have hsub : notchedCube L ρ c ⊆ cavityDom (doubledBox L) c ρ := by
    rw [← doubledNotchedBox_eq_cavityDom]; exact notchedCube_subset_doubledNotchedBox hL c
  have h4 : wedgeExtend L q₁ =ᵐ[μDom (notchedCube L ρ c)] wedgeExtend L q₂ :=
    ae_restrict_of_ae_restrict_of_subset hsub h3
  have hmeas : MeasurableSet (notchedCube L ρ c) := measurableSet_notchedCubeDom L ρ c
  filter_upwards [h4, ae_restrict_mem hmeas] with x hx hxΩ
  rwa [wedgeExtend_eq_of_mem _ hxΩ, wedgeExtend_eq_of_mem _ hxΩ] at hx

/-- **Pointwise form** of the re-scoped capstone for potentials continuous on the notched cube
(same three conditions). -/
theorem tiny_patch_wedge_sphere_calderon_3D_cavity_continuous (hL : 0 < L)
    (I : AH91DataInterface L ρ c) (hstep : NotchedTinyPatchCollarStep L ρ c)
    (hwedge : WedgeLiftStep (withAH94LocalCavity I))
    (hsphere : SpherePartialDataStep (measurableSet_doubledBox L) (isBounded_doubledBox L) c ρ)
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} (hc₁ : ContinuousOn q₁ (notchedCube L ρ c))
    (hc₂ : ContinuousOn q₂ (notchedCube L ρ c)) {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : NotchedTinyPatchLocalData3D.localWP L ρ c q₁)
    (hW₂ : NotchedTinyPatchLocalData3D.localWP L ρ c q₂)
    (hO₁ : cavityWP (measurableSet_doubledBox L) c ρ (wedgeExtend L q₁))
    (hO₂ : cavityWP (measurableSet_doubledBox L) c ρ (wedgeExtend L q₂))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x :=
  Measure.eqOn_open_of_ae_eq
    (tiny_patch_wedge_sphere_calderon_3D_cavity hL I hstep hwedge hsphere hcl hU hAU hcollar
      hW₁ hW₂ hO₁ hO₂ hVD hVN hDne hNne hdata)
    (isOpen_notchedCubeDom L ρ c) hc₁ hc₂

end MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCavity3D
