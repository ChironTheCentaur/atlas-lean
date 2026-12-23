/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D

/-!
# Concrete localized weak `H¹` data on the notched cube (`AH91` step 1 instance)

`AH91` (`TinyPatchWedgeSphereCalderon3D`) keeps its localized data set `localData` and its
well-posedness predicate `localWP` abstract. This file fixes them concretely on the notched cube
`Ω = (-L/2, L/2)³ \ B̄_ρ(c)` with `AH94`'s weak `H¹` layer (`DomainSobolevH1DtN3D`), and states
`AH91`'s step 1 for that instance, unfolded, as `NotchedTinyPatchCollarStep` (the statement
`AH88N` proves). It imports only `AH94`, so the `AH88N` branch can use it without `AH91`; the
`AH91` side (`TinyPatchWedgeSphereLocalData3D`) proves that `AH91`'s step 1 for this instance
is exactly `NotchedTinyPatchCollarStep`.

## Definitions

* `VanishesNearBdryOutside Ω Γ g`: `g` is `C²` and vanishes on a neighbourhood of every point of
  `frontier Ω` outside `Γ` ("near", not "on": then a cutoff of `g` away from `Γ` has compact
  support in `Ω`, and no trace theory on the sphere is needed).
* `localWP L ρ c q`: `q ∈ L∞(Ω)` and `0` is not a Dirichlet eigenvalue of `-Δ + q` on `Ω`
  (`SchrodWellPosedDom`).
* `localPairing L ρ c q g h`: the weak DtN pairing `⟨Λ_q g, h⟩ = S_q(u_g, u_h)` of the
  Schrödinger form on `Ω` (`weakDtNPairingDom`), and `0` when `localWP` fails or `g, h` are not
  `C¹` (a junk default; every use carries `localWP` and `C²`).
* `localData L ρ c q ΓD ΓN`: the triples `(g, h, ⟨Λ_q g, h⟩)` with `g` in the `ΓD` class and `h`
  in the `ΓN` class. The class does not depend on `q`, so two data sets are equal iff the
  pairings agree on the class (`localData_eq_iff`).
* `accessibleBdryN`, `openFrontFaceN`, `NotchClearN`: copies of `AH91`'s `accessibleBdry`,
  `openFrontFace`, `NotchClear3D` (same bodies, equal by `rfl` there).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D

open MeasureTheory Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D

/-! ## Section 1: Geometry copies -/

/-- The accessible boundary `A` of the notched cube (same body as `AH91`'s `accessibleBdry`). -/
def accessibleBdryN (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | (∀ i : Fin 3, -L / 2 ≤ x i ∧ x i ≤ L / 2) ∧
    (x 0 = L / 2 ∨ x 0 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = L / 2) ∧ ρ < ‖x - c‖}

/-- The open front face (same body as `AH91`'s `openFrontFace`). -/
def openFrontFaceN (L : ℝ) : Set R3 :=
  {x | x 0 = L / 2 ∧ -L / 2 < x 1 ∧ x 1 < L / 2 ∧ -L / 2 < x 2 ∧ x 2 < L / 2}

/-- Notch placement (same body as `AH91`'s `NotchClear3D`, with `OnWedgeEdge` unfolded). -/
def NotchClearN (L ρ : ℝ) (c : R3) : Prop :=
  (c 1 = -L / 2 ∧ c 2 = -L / 2) ∧ 0 < ρ ∧ |c 0| + ρ < L / 2 ∧ ρ < L

theorem isBounded_notchedCubeDom (L ρ : ℝ) (c : R3) :
    Bornology.IsBounded (notchedCubeDom L ρ c) :=
  (isBounded_openCube3 L).subset (notchedCubeDom_subset_openCube3 L ρ c)

/-! ## Section 2: The test class, well-posedness, the pairing and the data set -/

/-- `g` is `C²` and vanishes near every boundary point of `Ω` outside `Γ`. -/
def VanishesNearBdryOutside (Ω Γ : Set R3) (g : R3 → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ ∀ x ∈ frontier Ω, x ∉ Γ → g =ᶠ[𝓝 x] 0

theorem VanishesNearBdryOutside.mono {Ω Γ Γ' : Set R3} {g : R3 → ℝ}
    (h : VanishesNearBdryOutside Ω Γ g) (hΓ : Γ ⊆ Γ') : VanishesNearBdryOutside Ω Γ' g :=
  ⟨h.1, fun x hx hxΓ => h.2 x hx (fun h' => hxΓ (hΓ h'))⟩

/-- `q ∈ L∞(Ω)` and the Dirichlet problem for `-Δ + q` on the notched cube is well posed. -/
def localWP (L ρ : ℝ) (c : R3) (q : R3 → ℝ) : Prop :=
  ∃ hq : MemLp q ∞ (μDom (notchedCubeDom L ρ c)),
    SchrodWellPosedDom (measurableSet_notchedCubeDom L ρ c) (hq.toLp q)

open Classical in
/-- The weak DtN pairing `⟨Λ_q g, h⟩` of `-Δ + q` on the notched cube (`0` off its domain). -/
noncomputable def localPairing (L ρ : ℝ) (c : R3) (q g h : R3 → ℝ) : ℝ :=
  if H : localWP L ρ c q ∧ ContDiff ℝ 1 g ∧ ContDiff ℝ 1 h then
    weakDtNPairingDom H.1.choose_spec
      (embH1Dom g H.2.1 (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) H.2.1))
      (embH1Dom h H.2.2 (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) H.2.2))
  else 0

/-- On its domain, `localPairing` is `AH94`'s `weakDtNPairingDom` for any choice of the
`L∞` and well-posedness proofs. -/
theorem localPairing_eq {L ρ : ℝ} {c : R3} {q g h : R3 → ℝ}
    (hq : MemLp q ∞ (μDom (notchedCubeDom L ρ c)))
    (hB : SchrodWellPosedDom (measurableSet_notchedCubeDom L ρ c) (hq.toLp q))
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
    localPairing L ρ c q g h =
      weakDtNPairingDom hB
        (embH1Dom g hg (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hg))
        (embH1Dom h hh (memLp_jet4_of_isBounded (isBounded_notchedCubeDom L ρ c) hh)) := by
  rw [localPairing, dite_eq_left ⟨⟨hq, hB⟩, hg, hh⟩]

/-- **Symmetry** of the localized pairing: `⟨Λ_q g, h⟩ = ⟨Λ_q h, g⟩`. -/
theorem localPairing_symm (L ρ : ℝ) (c : R3) (q g h : R3 → ℝ) :
    localPairing L ρ c q g h = localPairing L ρ c q h g := by
  by_cases H : localWP L ρ c q ∧ ContDiff ℝ 1 g ∧ ContDiff ℝ 1 h
  · obtain ⟨⟨hq, hB⟩, hg, hh⟩ := H
    rw [localPairing_eq hq hB hg hh, localPairing_eq hq hB hh hg]
    exact weakDtNPairingDom_symm (B := schrodFormDom _ _) hB _ _
  · have H' : ¬ (localWP L ρ c q ∧ ContDiff ℝ 1 h ∧ ContDiff ℝ 1 g) :=
      fun ⟨a, b, d⟩ => H ⟨a, d, b⟩
    rw [localPairing, dite_eq_right H, localPairing, dite_eq_right H']

/-- **Localized data** on the notched cube: the triples `(g, h, ⟨Λ_q g, h⟩)` with `g` vanishing
near `∂Ω` outside `ΓD` and `h` vanishing near `∂Ω` outside `ΓN`. -/
def localData (L ρ : ℝ) (c : R3) (q : R3 → ℝ) (ΓD ΓN : Set R3) :
    Set ((R3 → ℝ) × (R3 → ℝ) × ℝ) :=
  {p | VanishesNearBdryOutside (notchedCubeDom L ρ c) ΓD p.1 ∧
    VanishesNearBdryOutside (notchedCubeDom L ρ c) ΓN p.2.1 ∧
    p.2.2 = localPairing L ρ c q p.1 p.2.1}

/-- Equal data sets are exactly equal pairings on the test classes. -/
theorem localData_eq_iff {L ρ : ℝ} {c : R3} {q₁ q₂ : R3 → ℝ} {ΓD ΓN : Set R3} :
    localData L ρ c q₁ ΓD ΓN = localData L ρ c q₂ ΓD ΓN ↔
      ∀ g h : R3 → ℝ, VanishesNearBdryOutside (notchedCubeDom L ρ c) ΓD g →
        VanishesNearBdryOutside (notchedCubeDom L ρ c) ΓN h →
        localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h := by
  constructor
  · intro hE g h hg hh
    have hmem : (g, h, localPairing L ρ c q₁ g h) ∈ localData L ρ c q₂ ΓD ΓN := by
      rw [← hE]; exact ⟨hg, hh, rfl⟩
    exact hmem.2.2
  · intro hP
    ext ⟨g, h, t⟩
    simp only [localData, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hg, hh, ht⟩; exact ⟨hg, hh, ht.trans (hP g h hg hh)⟩
    · rintro ⟨hg, hh, ht⟩; exact ⟨hg, hh, ht.trans (hP g h hg hh).symm⟩

/-! ## Section 3: Step 1 for this instance (the statement `AH88N` proves) -/

/-- **`AH91` step 1 on the concrete notched-cube instance, unfolded.** A known zero collar on the
accessible boundary `A` (`q₁ = q₂ = 0` on `Ω ∩ U`, `U` open, `A ⊆ U`), both potentials
well posed, and equal pairings for sources vanishing near `∂Ω` outside `A ∩ VD` and receivers
vanishing near `∂Ω` outside `A ∩ VN` (`VD, VN` open, each meeting the open front face) give
equal pairings for all sources and receivers vanishing near `∂Ω` outside `A` (that is, near the
two wedge faces and the notch sphere). -/
def NotchedTinyPatchCollarStep (L ρ : ℝ) (c : R3) : Prop :=
  NotchClearN L ρ c →
  ∀ (q₁ q₂ : R3 → ℝ) (U VD VN : Set R3), IsOpen U → accessibleBdryN L ρ c ⊆ U →
    (∀ x ∈ notchedCubeDom L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0) →
    localWP L ρ c q₁ → localWP L ρ c q₂ → IsOpen VD → IsOpen VN →
    (VD ∩ openFrontFaceN L).Nonempty → (VN ∩ openFrontFaceN L).Nonempty →
    (∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) →
    ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c) g →
      VanishesNearBdryOutside (notchedCubeDom L ρ c) (accessibleBdryN L ρ c) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h

end MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D
