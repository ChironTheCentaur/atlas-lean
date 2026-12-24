/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D

/-!
# The doubly-odd wedge lift (`AH91` step 2, the part reflection can prove)

`AH91`'s `WedgeLiftStep` asks that equal `(A, A)` data on the notched cube `Ω` give equal
**full** outer data on the doubled notched box `D` for the even extensions `wedgeExtend L q`.
That is not a reflection lemma. The local data use sources that vanish near both wedge faces,
so after reflection they reach only the parity class that is **odd across both wedge faces**.
The other three parity classes carry a Neumann condition on a wedge face, and no local
measurement sees them. So the full-data form of step 2 is not a consequence of the local data
by reflection; it would follow only from the two-face tiny-patch theorem itself, which is open
(Kenig–Salo survey arXiv:1302.4218 §8 for local data in `n ≥ 3`; no source we found treats two
perpendicular inaccessible planes). The same parity count applies at the sphere: after the
wedge reflections `D` lies outside the ball with the whole sphere inaccessible (a cavity), which
is not Isakov's configuration (domain inside the ball) either.

This file states the part that reflection can prove, and wires it:

* `doubledBoxDom`, `outerWP`, `outerPairing`: the weak `H¹` Schrödinger layer (`AH94`) on `D`.
* `OuterOddTest L ρ c g`: `g` is `C²`, vanishes near `∂D` outside the outer faces, is odd under
  both wedge reflections, and vanishes near both wedge planes.
* `outerOddData`: the triples `(g, h, ⟨Λ_p g, h⟩_D)` on that class.
* `outerOddTest_vanishesNear`: (**proved**) the restriction of an outer odd test to `Ω` is in
  the local `(A, A)` class.
* `WedgeOddPairingIdentity L ρ c`: (**rung 2 target, not yet proved**) for odd tests,
  `⟨Λ_{wedgeExtend q} g, h⟩_D = 4 ⟨Λ_q g, h⟩_Ω`.
* `WedgeLiftStepOdd L ρ c`: the doubly-odd lift. `wedgeLiftStepOdd_of_pairingIdentity`
  (**proved**) derives it from the pairing identity.
* `WedgeTwoFaceOddCore L ρ c`: **OPEN.** Equal doubly-odd outer data on `D` determine the even
  extension on `D`. This is where the two-face difficulty now sits; the Isakov reflection
  argument fails for it (the CGO real direction would have to be fixed by both reflections, so
  along `e₀`, which only reaches Fourier frequencies with `ξ₀ = 0`). It is a named hypothesis,
  not a claim.
* `tiny_patch_wedge_calderon_3D_oddCore`: (**proved**) the capstone from step 1 on the
  concrete instance, the pairing identity and the open core.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.WedgeLiftOdd3D

open MeasureTheory Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D
open MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D

/-! ## Section 1: The doubled notched box as a domain -/

/-- The doubled notched box `D` (same body as `doubledNotchedBox`). -/
def doubledBoxDom (L ρ : ℝ) (c : R3) : Set R3 := doubledNotchedBox L ρ c

theorem isOpen_doubledBoxDom (L ρ : ℝ) (c : R3) : IsOpen (doubledBoxDom L ρ c) := by
  have hc : ∀ i : Fin 3, Continuous fun x : R3 => x i := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous
  have : doubledBoxDom L ρ c = ({x : R3 | -L / 2 < x 0} ∩ {x | x 0 < L / 2}) ∩
      (({x : R3 | -3 * L / 2 < x 1} ∩ {x | x 1 < L / 2}) ∩
      (({x : R3 | -3 * L / 2 < x 2} ∩ {x | x 2 < L / 2}) ∩ {x | ρ < ‖x - c‖})) := by
    ext x; simp only [doubledBoxDom, doubledNotchedBox, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [this]
  exact ((isOpen_lt continuous_const (hc 0)).inter (isOpen_lt (hc 0) continuous_const)).inter
    (((isOpen_lt continuous_const (hc 1)).inter (isOpen_lt (hc 1) continuous_const)).inter
    (((isOpen_lt continuous_const (hc 2)).inter (isOpen_lt (hc 2) continuous_const)).inter
    (isOpen_lt continuous_const (by fun_prop))))

theorem measurableSet_doubledBoxDom (L ρ : ℝ) (c : R3) :
    MeasurableSet (doubledBoxDom L ρ c) :=
  (isOpen_doubledBoxDom L ρ c).measurableSet

theorem isBounded_doubledBoxDom (L ρ : ℝ) (c : R3) :
    Bornology.IsBounded (doubledBoxDom L ρ c) := by
  refine (isBounded_openCube3 (3 * |L|)).subset fun x hx => ?_
  obtain ⟨h0, h1, h2, -⟩ := hx
  intro i
  fin_cases i
  · change -(3 * |L|) / 2 < x 0 ∧ x 0 < 3 * |L| / 2
    constructor <;> cases abs_cases L <;> linarith
  · change -(3 * |L|) / 2 < x 1 ∧ x 1 < 3 * |L| / 2
    constructor <;> cases abs_cases L <;> linarith
  · change -(3 * |L|) / 2 < x 2 ∧ x 2 < 3 * |L| / 2
    constructor <;> cases abs_cases L <;> linarith

/-! ## Section 2: Outer well-posedness, pairing and the odd test class -/

/-- `p ∈ L∞(D)` and the Dirichlet problem for `-Δ + p` on `D` is well posed. -/
def outerWP (L ρ : ℝ) (c : R3) (p : R3 → ℝ) : Prop :=
  ∃ hp : MemLp p ∞ (μDom (doubledBoxDom L ρ c)),
    SchrodWellPosedDom (measurableSet_doubledBoxDom L ρ c) (hp.toLp p)

open Classical in
/-- The weak DtN pairing `⟨Λ_p g, h⟩_D` on the doubled box (`0` off its domain). -/
def outerPairing (L ρ : ℝ) (c : R3) (p g h : R3 → ℝ) : ℝ :=
  if H : outerWP L ρ c p ∧ ContDiff ℝ 1 g ∧ ContDiff ℝ 1 h then
    weakDtNPairingDom H.1.choose_spec
      (embH1Dom g H.2.1 (memLp_jet4_of_isBounded (isBounded_doubledBoxDom L ρ c) H.2.1))
      (embH1Dom h H.2.2 (memLp_jet4_of_isBounded (isBounded_doubledBoxDom L ρ c) H.2.2))
  else 0

/-- The outer faces of `D`: boundary points off the notch sphere (the four reflected copies of
the accessible faces). -/
def outerFaces (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | x ∈ frontier (doubledBoxDom L ρ c) ∧ ρ < ‖x - c‖}

/-- `g` is odd under both wedge reflections. -/
def IsWedgeOdd (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, g (wedgeRefl L 1 x) = -g x ∧ g (wedgeRefl L 2 x) = -g x

/-- `g` vanishes near both wedge planes `{x₁ = -L/2}` and `{x₂ = -L/2}`. -/
def VanishesNearWedgePlanes (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 1 = -L / 2 ∨ x 2 = -L / 2) → g =ᶠ[𝓝 x] 0

/-- The outer doubly-odd test class on `D`. -/
def OuterOddTest (L ρ : ℝ) (c : R3) (g : R3 → ℝ) : Prop :=
  VanishesNearBdryOutside (doubledBoxDom L ρ c) (outerFaces L ρ c) g ∧ IsWedgeOdd L g ∧
    VanishesNearWedgePlanes L g

/-- **Doubly-odd outer data** on `D`: triples `(g, h, ⟨Λ_p g, h⟩_D)` with `g, h` outer odd tests. -/
def outerOddData (L ρ : ℝ) (c : R3) (p : R3 → ℝ) : Set ((R3 → ℝ) × (R3 → ℝ) × ℝ) :=
  {t | OuterOddTest L ρ c t.1 ∧ OuterOddTest L ρ c t.2.1 ∧ t.2.2 = outerPairing L ρ c p t.1 t.2.1}

theorem outerOddData_eq_iff {L ρ : ℝ} {c : R3} {p₁ p₂ : R3 → ℝ} :
    outerOddData L ρ c p₁ = outerOddData L ρ c p₂ ↔
      ∀ g h : R3 → ℝ, OuterOddTest L ρ c g → OuterOddTest L ρ c h →
        outerPairing L ρ c p₁ g h = outerPairing L ρ c p₂ g h := by
  constructor
  · intro hE g h hg hh
    have hmem : (g, h, outerPairing L ρ c p₁ g h) ∈ outerOddData L ρ c p₂ := by
      rw [← hE]; exact ⟨hg, hh, rfl⟩
    exact hmem.2.2
  · intro hP
    ext ⟨g, h, t⟩
    simp only [outerOddData, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hg, hh, ht⟩; exact ⟨hg, hh, ht.trans (hP g h hg hh)⟩
    · rintro ⟨hg, hh, ht⟩; exact ⟨hg, hh, ht.trans (hP g h hg hh).symm⟩

/-! ## Section 3: Restriction of an outer odd test is a local `(A, A)` test (proved) -/

lemma closure_notchedCubeDom_subset (L ρ : ℝ) (c : R3) :
    closure (notchedCubeDom L ρ c) ⊆
      {x : R3 | (∀ i : Fin 3, -L / 2 ≤ x i ∧ x i ≤ L / 2) ∧ ρ ≤ ‖x - c‖} := by
  refine closure_minimal (fun x hx => ⟨fun i => ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩, hx.2.le⟩) ?_
  have hc : ∀ i : Fin 3, Continuous fun x : R3 => x i := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous
  have : {x : R3 | (∀ i : Fin 3, -L / 2 ≤ x i ∧ x i ≤ L / 2) ∧ ρ ≤ ‖x - c‖} =
      (⋂ i : Fin 3, ({x : R3 | -L / 2 ≤ x i} ∩ {x | x i ≤ L / 2})) ∩ {x | ρ ≤ ‖x - c‖} := by
    ext x; simp [Set.mem_iInter, forall_and]
  rw [this]
  exact (isClosed_iInter fun i => (isClosed_le continuous_const (hc i)).inter
    (isClosed_le (hc i) continuous_const)).inter (isClosed_le continuous_const (by fun_prop))

/-- **Restriction lemma.** An outer odd test on `D` is, on `Ω`, a source vanishing near `∂Ω`
outside the accessible boundary `A`: near the wedge faces by `VanishesNearWedgePlanes`, near the
notch sphere because those points lie on `∂D` off the outer faces. -/
theorem outerOddTest_vanishesNear {L ρ : ℝ} (hL : 0 < L) {c : R3} {g : R3 → ℝ}
    (hg : OuterOddTest L ρ c g) :
    VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c) g := by
  refine ⟨hg.1.1, fun x hx hxA => ?_⟩
  have hcl := closure_notchedCubeDom_subset L ρ c (frontier_subset_closure hx)
  by_cases hw : x 1 = -L / 2 ∨ x 2 = -L / 2
  · exact hg.2.2 x hw
  push Not at hw
  rcases hcl.2.lt_or_eq with hr | hr
  · -- `x` would be an interior point of `Ω`.
    exfalso
    have hin : x ∈ notchedCubeDom L ρ c := by
      refine ⟨fun i => ?_, hr⟩
      have hi := hcl.1 i
      fin_cases i
      · refine ⟨lt_of_le_of_ne hi.1 fun h => hxA ⟨hcl.1, Or.inr (Or.inl h.symm), hr⟩,
          lt_of_le_of_ne hi.2 fun h => hxA ⟨hcl.1, Or.inl h, hr⟩⟩
      · exact ⟨lt_of_le_of_ne hi.1 fun h => hw.1 h.symm,
          lt_of_le_of_ne hi.2 fun h => hxA ⟨hcl.1, Or.inr (Or.inr (Or.inl h)), hr⟩⟩
      · exact ⟨lt_of_le_of_ne hi.1 fun h => hw.2 h.symm,
          lt_of_le_of_ne hi.2 fun h => hxA ⟨hcl.1, Or.inr (Or.inr (Or.inr h)), hr⟩⟩
    have := hx.2
    rw [(isOpen_notchedCubeDom L ρ c).interior_eq] at this
    exact this hin
  · -- `x` is on the notch sphere, so on `∂D` but not on an outer face.
    have hsub : notchedCubeDom L ρ c ⊆ doubledBoxDom L ρ c :=
      notchedCube_subset_doubledNotchedBox hL c
    have hfD : x ∈ frontier (doubledBoxDom L ρ c) := by
      refine ⟨closure_mono hsub (frontier_subset_closure hx), ?_⟩
      rw [(isOpen_doubledBoxDom L ρ c).interior_eq]
      intro hD; exact (lt_irrefl ρ) (hr ▸ hD.2.2.2)
    exact hg.1.2 x hfD fun h => (lt_irrefl ρ) (hr ▸ h.2)

/-! ## Section 4: The pairing identity (rung 2 target) and the doubly-odd lift -/

/-- **Rung 2 target (not yet proved).** For an outer odd source and receiver, the doubled-box
pairing of the even extension is four times the notched-cube pairing. Route: the `D`-lift of an
odd source is odd (uniqueness + reflection invariance of `D` and of `wedgeExtend L q`); an odd
`H¹₀(D)` function restricts into `H¹₀(Ω)` (`AH88N`'s `embH1Dom_mem_H10Dom_notched` after
antisymmetrising the approximants); so the restriction is the `Ω`-lift, and the even integrand
of the form splits over the four reflected copies of `Ω`. -/
def WedgeOddPairingIdentity (L ρ : ℝ) (c : R3) : Prop :=
  ∀ q : R3 → ℝ, localWP L ρ c q → outerWP L ρ c (wedgeExtend L q) →
    ∀ g h : R3 → ℝ, OuterOddTest L ρ c g → OuterOddTest L ρ c h →
      outerPairing L ρ c (wedgeExtend L q) g h = 4 * localPairing L ρ c q g h

/-- **The doubly-odd wedge lift.** Equal `(A, A)` data on `Ω` give equal doubly-odd outer data
on `D` for the even extensions. -/
def WedgeLiftStepOdd (L ρ : ℝ) (c : R3) : Prop :=
  ∀ q₁ q₂ : R3 → ℝ, localWP L ρ c q₁ → localWP L ρ c q₂ →
    outerWP L ρ c (wedgeExtend L q₁) → outerWP L ρ c (wedgeExtend L q₂) →
    localData L ρ c q₁ (accessibleBdryN L ρ c) (accessibleBdryN L ρ c) =
      localData L ρ c q₂ (accessibleBdryN L ρ c) (accessibleBdryN L ρ c) →
    outerOddData L ρ c (wedgeExtend L q₁) = outerOddData L ρ c (wedgeExtend L q₂)

theorem wedgeLiftStepOdd_of_pairingIdentity {L ρ : ℝ} (hL : 0 < L) {c : R3}
    (hP : WedgeOddPairingIdentity L ρ c) : WedgeLiftStepOdd L ρ c := by
  intro q₁ q₂ hq₁ hq₂ hp₁ hp₂ hE
  rw [localData_eq_iff] at hE
  rw [outerOddData_eq_iff]
  intro g h hg hh
  rw [hP q₁ hq₁ hp₁ g h hg hh, hP q₂ hq₂ hp₂ g h hg hh,
    hE g h (outerOddTest_vanishesNear hL hg) (outerOddTest_vanishesNear hL hh)]

/-! ## Section 5: The open two-face core and the capstone -/

/-- **OPEN (named hypothesis, not a claim).** Equal doubly-odd outer data on the doubled notched
box determine a wedge-even potential on `D`. With only the odd class, the Isakov product
argument needs the CGO real direction fixed by both wedge reflections, hence along `e₀`, which
reaches only frequencies with `ξ₀ = 0`; no source we found proves this. -/
def WedgeTwoFaceOddCore (L ρ : ℝ) (c : R3) : Prop :=
  ∀ q₁ q₂ : R3 → ℝ, outerWP L ρ c (wedgeExtend L q₁) → outerWP L ρ c (wedgeExtend L q₂) →
    outerOddData L ρ c (wedgeExtend L q₁) = outerOddData L ρ c (wedgeExtend L q₂) →
    ∀ x ∈ doubledNotchedBox L ρ c, wedgeExtend L q₁ x = wedgeExtend L q₂ x

/-- **Capstone from the open core.** Step 1 on the concrete instance (`AH88N`), the pairing
identity (rung 2) and the open two-face core give tiny-patch uniqueness on the notched cube:
a known zero collar near `A` and equal pairings on open patches meeting the front face
determine `q` on `Ω`. -/
theorem tiny_patch_wedge_calderon_3D_oddCore {L ρ : ℝ} (hL : 0 < L) {c : R3}
    (hcl : NotchClearN L ρ c)
    (h1 : NotchedTinyPatchCollarStep L ρ c) (hP : WedgeOddPairingIdentity L ρ c)
    (hcore : WedgeTwoFaceOddCore L ρ c)
    (q₁ q₂ : R3 → ℝ) (U VD VN : Set R3) (hU : IsOpen U) (hAU : accessibleBdryN L ρ c ⊆ U)
    (hzero : ∀ x ∈ notchedCubeDom L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hq₁ : localWP L ρ c q₁) (hq₂ : localWP L ρ c q₂)
    (hp₁ : outerWP L ρ c (wedgeExtend L q₁)) (hp₂ : outerWP L ρ c (wedgeExtend L q₂))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hD : (VD ∩ openFrontFaceN L).Nonempty) (hN : (VN ∩ openFrontFaceN L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x := by
  have hAA := h1 hcl q₁ q₂ U VD VN hU hAU hzero hq₁ hq₂ hVD hVN hD hN hdata
  have hE : localData L ρ c q₁ (accessibleBdryN L ρ c) (accessibleBdryN L ρ c) =
      localData L ρ c q₂ (accessibleBdryN L ρ c) (accessibleBdryN L ρ c) :=
    localData_eq_iff.2 hAA
  have hO := wedgeLiftStepOdd_of_pairingIdentity hL hP q₁ q₂ hq₁ hq₂ hp₁ hp₂ hE
  exact eq_on_notchedCube_of_wedgeExtend_eq hL (hcore q₁ q₂ hp₁ hp₂ hO)

end MathlibExt.Analysis.Scattering.WedgeLiftOdd3D
