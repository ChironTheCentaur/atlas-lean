/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D

/-!
# AH91 (CONDITIONAL): tiny-patch, zero-collar wedge + sphere partial-data 3D Calderón

**Status: CONDITIONAL.** Every analytic step is a named hypothesis below, to be supplied by
the job that builds it. Only the glue between the steps is proved here. Each hypothesis is
replaced by its proof when its piece lands.

## The theorem this wiring is aiming at

Let `Ω = Q_L \ B̄_ρ(c)` be the notched cube of `WedgeSphereNotchGeometry3D`, with `c` on the
wedge edge `{x 1 = x 2 = -L/2}`. Its boundary splits into the **inaccessible** part (the two
wedge faces and the quarter-sphere `∂B_ρ(c) ∩ Q̄_L`) and the **accessible** part `A`.

Claim. Let `q₁, q₂` be potentials on `Ω` that vanish near `A` only (a known zero collar on the
accessible boundary, as in `AH65`/`AH88`; **no** collar at the wedge faces or the sphere). An
unknown common collar would need unique continuation for `Δ - q`, not in Lean yet.
Let `Γ_D = A ∩ V_D`, `Γ_N = A ∩ V_N` with `V_D, V_N` open, each meeting the open front face
(`AH88N`'s first version; other faces later), possibly tiny and possibly disjoint. The notch is
clear of the accessible faces (`NotchClear3D`).
If the localized Cauchy data (Dirichlet data supported in `Γ_D`, zero on the rest of `∂Ω`,
Neumann data read on `Γ_N`) of `q₁` and `q₂` agree, then `q₁ = q₂` on `Ω`.

## Why this is the honest fusion (and not "tiny patch, nothing known")

* Data on an arbitrary small open set with nothing known near the rest of `∂Ω` is **open** in
  dimension `≥ 3` (Kenig–Salo, arXiv:1302.4218, §8). `AH65` and `AH70` both assume a known
  collar. So the tiny patch can only be bought with a collar near `A`.
* With that zero collar, harmonic unique continuation in the collar moves localized data on
  `(Γ_D, Γ_N)` (disjoint is allowed) to full local data on `A` (Ammari–Uhlmann 2004 style).
  That is the `AH88` + `AH90` step.
* The wedge faces and the sphere then carry **zero** collar. Kenig–Salo (arXiv:1211.1054, §3.6)
  and Isakov 2007 treat an inaccessible part inside **one** plane or **one** sphere; neither
  states a union of two planes and a sphere. The union is reached here by reflection: with `c`
  on the edge, the two wedge reflections and the Kelvin inversion commute
  (`wedgeRefl_kelvin`), so reflecting twice (`AH75`/`AH77`) and then Kelvin-reflecting (`AH80`)
  turns the problem into full data on a glued domain.
* The `AH80` Kelvin-linear weight cannot be made wedge-symmetric
  (`no_wedge_symmetric_tangent`), so the reflection route is used rather than one shared weight.

## The chain

1. `AH88` + `AH90` (`TinyPatchCollarStep`): collar on `A` + equal `(Γ_D, Γ_N)` data ⟹ equal
   `(A, A)` data on `Ω`.
2. `AH75`/`AH77` (`WedgeLiftStep`): equal `(A, A)` data on `Ω` ⟹ equal outer data on the doubled
   notched box `D` for the even extensions `wedgeExtend L qₖ`.
3. `AH80` (`KelvinGlueStep`): equal outer data on `D` (zero Dirichlet on `∂B_ρ(c)`) ⟹ equal full
   data on the glued domain `G = D ∪ ∂B_ρ(c) ∪ K(D)` for the glued potentials `kelvinGlue`.
4. Full-data uniqueness on `G` (`FullDataStep`), off the sphere.

The data sets are kept abstract (`AH91DataInterface`) until `AH90` fixes the localized weak
`H¹` DtN predicate; their exact types are to be agreed with the piece threads.

## Proved glue here

* `kelvinGlue`, `kelvinGlue_of_lt`, `kelvinGlue_of_mem_doubled`, `kelvinGlue_inside`: the glued
  potential `p` outside the ball, `(ρ/‖x - c‖)⁴ · p ∘ K` inside (the `AH80` covariance
  `schrodinger_kelvin` factor).
* `kelvinGlue_wedgeExtend_wedgeRefl`: the glued, even-extended potential is still symmetric
  under both wedge reflections.
* `mem_gluedDomain_of_mem_doubled`, `kelvin_mem_gluedDomain`: the glued domain contains `D`
  and its Kelvin image.
* `tiny_patch_wedge_sphere_calderon_3D_conditional`: the capstone, from the four steps.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D

open Real
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
open MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D

/-! ## Section 1 — The Kelvin-glued potential and domain -/

/-- The Kelvin-glued potential: `p` outside `B̄_ρ(c)` (and on the sphere), and the
`AH80`-transformed potential `(ρ / ‖x - c‖)⁴ · p (K x)` inside. -/
def kelvinGlue (ρ : ℝ) (c : R3) (p : R3 → ℝ) (x : R3) : ℝ :=
  if ρ ≤ ‖x - c‖ then p x else (ρ / ‖x - c‖) ^ 4 * p (kelvin c ρ x)

lemma kelvinGlue_of_le {ρ : ℝ} {c : R3} (p : R3 → ℝ) {x : R3} (hx : ρ ≤ ‖x - c‖) :
    kelvinGlue ρ c p x = p x := by simp [kelvinGlue, hx]

lemma kelvinGlue_of_lt {ρ : ℝ} {c : R3} (p : R3 → ℝ) {x : R3} (hx : ‖x - c‖ < ρ) :
    kelvinGlue ρ c p x = (ρ / ‖x - c‖) ^ 4 * p (kelvin c ρ x) := by
  simp [kelvinGlue, not_le.2 hx]

lemma kelvinGlue_of_mem_doubled {L ρ : ℝ} {c : R3} (p : R3 → ℝ) {x : R3}
    (hx : x ∈ doubledNotchedBox L ρ c) : kelvinGlue ρ c p x = p x :=
  kelvinGlue_of_le p hx.2.2.2.le

/-- Inside the ball, the glued potential at `K y` is the transformed potential of `p` at `y`
for every `y` of `D`. -/
theorem kelvinGlue_inside {L ρ : ℝ} (hρ : 0 < ρ) {c : R3} (p : R3 → ℝ) {y : R3}
    (hy : y ∈ doubledNotchedBox L ρ c) :
    kelvinGlue ρ c p (kelvin c ρ y) = (‖y - c‖ / ρ) ^ 4 * p y := by
  have hr := hy.2.2.2
  have hne : y ≠ c := by intro h; rw [h, sub_self, norm_zero] at hr; linarith
  rw [kelvinGlue_of_lt p (norm_kelvin_sub_lt_of_mem hρ hy), kelvin_kelvin hρ.ne' hne,
    norm_kelvin_sub hne]
  congr 1
  have : 0 < ‖y - c‖ := by linarith
  field_simp

/-- **Symmetry glue.** The glued, even-extended potential is invariant under both wedge
reflections, so the glued problem keeps the full `(ℤ/2)³` symmetry. -/
theorem kelvinGlue_wedgeExtend_wedgeRefl {L ρ : ℝ} {c : R3} (hc : OnWedgeEdge L c)
    (q : R3 → ℝ) {j : Fin 3} (hj : j = 1 ∨ j = 2) (x : R3) :
    kelvinGlue ρ c (wedgeExtend L q) (wedgeRefl L j x) =
      kelvinGlue ρ c (wedgeExtend L q) x := by
  have hcj : c j = -L / 2 := by rcases hj with rfl | rfl; exacts [hc.1, hc.2]
  have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
  unfold kelvinGlue
  rw [norm_wedgeRefl_sub hcj, ← wedgeRefl_kelvin hcj, wedgeExtend_wedgeRefl L q hj0,
    wedgeExtend_wedgeRefl L q hj0]

/-- The glued domain `G = D ∪ ∂B_ρ(c) ∪ K(D)`. -/
def gluedDomain (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | x ∈ doubledNotchedBox L ρ c ∨ ‖x - c‖ = ρ ∨
    (x ≠ c ∧ kelvin c ρ x ∈ doubledNotchedBox L ρ c)}

lemma mem_gluedDomain_of_mem_doubled {L ρ : ℝ} {c x : R3}
    (hx : x ∈ doubledNotchedBox L ρ c) : x ∈ gluedDomain L ρ c := Or.inl hx

theorem kelvin_mem_gluedDomain {L ρ : ℝ} (hρ : 0 < ρ) {c y : R3}
    (hy : y ∈ doubledNotchedBox L ρ c) : kelvin c ρ y ∈ gluedDomain L ρ c := by
  have hr := hy.2.2.2
  have hne : y ≠ c := by intro h; rw [h, sub_self, norm_zero] at hr; linarith
  refine Or.inr (Or.inr ⟨kelvin_ne hρ.ne' hne, ?_⟩)
  rwa [kelvin_kelvin hρ.ne' hne]

/-! ## Section 2 — The data interface and the four steps (named hypotheses) -/

/-- The data sets the four steps talk about. `AH90` fixes `localData` (localized weak `H¹`
Cauchy data on `Ω`: Dirichlet data supported in `ΓD`, zero on the rest of `∂Ω`, Neumann data on
`ΓN`). `outerData` is full data on `∂D` with zero Dirichlet data on `∂B_ρ(c)` (`AH75`/`AH77`
side), and `fullData` is full data on `∂G` (`AH80` side). Kept abstract until the pieces
agree on the exact types. -/
structure AH91DataInterface (L ρ : ℝ) (c : R3) where
  /-- Carrier type of a localized data set on `Ω`. -/
  LocalCarrier : Type
  /-- Localized Cauchy data of a potential on `Ω`, sources in `ΓD`, receivers on `ΓN`. -/
  localData : (R3 → ℝ) → Set R3 → Set R3 → Set LocalCarrier
  /-- Carrier type of outer data on the doubled notched box. -/
  OuterCarrier : Type
  /-- Full data on `∂D`, zero Dirichlet data on the sphere `∂B_ρ(c)`. -/
  outerData : (R3 → ℝ) → Set OuterCarrier
  /-- Carrier type of full data on the glued domain. -/
  FullCarrier : Type
  /-- Full Cauchy data on `∂G`. -/
  fullData : (R3 → ℝ) → Set FullCarrier
  /-- Well-posedness of the Dirichlet problem for a potential on `Ω` (`0` not a Dirichlet
  eigenvalue); `AH94`'s `SchrodWellPosedDom` on `notchedCubeDom`. -/
  localWP : (R3 → ℝ) → Prop
  /-- Well-posedness on the doubled notched box `D` (Dirichlet on `∂D`, including the sphere). -/
  outerWP : (R3 → ℝ) → Prop
  /-- Well-posedness on the glued domain `G`. Well-posedness does not pass from `Ω` to `D`
  for free: `D`'s spectrum also holds the Neumann-on-wedge-face parity classes, so each level
  keeps its own premise. -/
  fullWP : (R3 → ℝ) → Prop

variable {L ρ : ℝ} {c : R3}

/-- **Step 1 (`AH88` + `AH90`), named hypothesis.** A known zero collar on the accessible
boundary `A` only (`q₁ = q₂ = 0` on `Ω ∩ U`, `U` open, `A ⊆ U`; for conductivities this is
`γ = 1` near `A`, as in `AH65`/`AH88`, so harmonic unique continuation suffices) and equal
localized data on patches `A ∩ VD`, `A ∩ VN` (`VD, VN` open, each meeting the open front face,
possibly disjoint) give equal `(A, A)` data. Patches must be relatively open: with bare
non-empty subsets a single point would qualify and the step would be false. -/
def TinyPatchCollarStep (I : AH91DataInterface L ρ c) : Prop :=
  NotchClear3D L ρ c →
  ∀ (q₁ q₂ : R3 → ℝ) (U VD VN : Set R3), IsOpen U → accessibleBdry L ρ c ⊆ U →
    (∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0) →
    I.localWP q₁ → I.localWP q₂ → IsOpen VD → IsOpen VN →
    (VD ∩ openFrontFace L).Nonempty → (VN ∩ openFrontFace L).Nonempty →
    I.localData q₁ (accessibleBdry L ρ c ∩ VD) (accessibleBdry L ρ c ∩ VN) =
      I.localData q₂ (accessibleBdry L ρ c ∩ VD) (accessibleBdry L ρ c ∩ VN) →
    I.localData q₁ (accessibleBdry L ρ c) (accessibleBdry L ρ c) =
      I.localData q₂ (accessibleBdry L ρ c) (accessibleBdry L ρ c)

/-- **Step 2 (`AH75` doubled-box lift / `AH77`), named hypothesis.** Equal `(A, A)` data on
`Ω` (zero Dirichlet on the wedge faces) give equal outer data on `D` for the even extensions
across both wedge faces. -/
def WedgeLiftStep (I : AH91DataInterface L ρ c) : Prop :=
  ∀ q₁ q₂ : R3 → ℝ, I.localWP q₁ → I.localWP q₂ →
    I.outerWP (wedgeExtend L q₁) → I.outerWP (wedgeExtend L q₂) →
    I.localData q₁ (accessibleBdry L ρ c) (accessibleBdry L ρ c) =
      I.localData q₂ (accessibleBdry L ρ c) (accessibleBdry L ρ c) →
    I.outerData (wedgeExtend L q₁) = I.outerData (wedgeExtend L q₂)

/-- **Step 3 (`AH80` Kelvin reflection), named hypothesis.** Equal outer data on `D` give equal
full data on the glued domain `G` for the Kelvin-glued potentials. -/
def KelvinGlueStep (I : AH91DataInterface L ρ c) : Prop :=
  ∀ p₁ p₂ : R3 → ℝ, I.outerWP p₁ → I.outerWP p₂ →
    I.fullWP (kelvinGlue ρ c p₁) → I.fullWP (kelvinGlue ρ c p₂) →
    I.outerData p₁ = I.outerData p₂ →
    I.fullData (kelvinGlue ρ c p₁) = I.fullData (kelvinGlue ρ c p₂)

/-- **Step 4 (full-data uniqueness on `G`), named hypothesis.** Equal full data determine the
potential on `G` off the sphere (the glued potential may jump across `∂B_ρ(c)`). -/
def FullDataStep (I : AH91DataInterface L ρ c) : Prop :=
  ∀ r₁ r₂ : R3 → ℝ, I.fullWP r₁ → I.fullWP r₂ → I.fullData r₁ = I.fullData r₂ →
    ∀ x ∈ gluedDomain L ρ c, ‖x - c‖ ≠ ρ → r₁ x = r₂ x

/-- The four pieces `AH91` waits on, bundled. -/
structure AH91Pieces (I : AH91DataInterface L ρ c) : Prop where
  tinyPatch : TinyPatchCollarStep I
  wedgeLift : WedgeLiftStep I
  kelvinGlue : KelvinGlueStep I
  fullData : FullDataStep I

/-- **Consistency of the hypotheses.** The four steps are jointly satisfiable (here by the
interface whose data set is the potential itself), so `AH91Pieces` hides no contradiction and
the capstone is not vacuously true. The mathematical content lies in the real interface that
`AH90` will fix. -/
theorem ah91Pieces_consistent (L ρ : ℝ) (c : R3) :
    ∃ I : AH91DataInterface L ρ c, AH91Pieces I := by
  refine ⟨⟨R3 → ℝ, fun q _ _ => {q}, R3 → ℝ, fun p => {p}, R3 → ℝ, fun r => {r},
    fun _ => True, fun _ => True, fun _ => True⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro _ q₁ q₂ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h
  · intro q₁ q₂ _ _ _ _ h
    have : q₁ = q₂ := Set.singleton_eq_singleton_iff.1 h
    simp [this]
  · intro p₁ p₂ _ _ _ _ h
    have : p₁ = p₂ := Set.singleton_eq_singleton_iff.1 h
    simp [this]
  · intro r₁ r₂ _ _ h x _ _
    have : r₁ = r₂ := Set.singleton_eq_singleton_iff.1 h
    rw [this]

/-! ## Section 3 — The conditional capstone -/

/-- **AH91 (CONDITIONAL).** Under the four named steps: a collar on the accessible boundary
only, and equal localized data on open patches `A ∩ VD`, `A ∩ VN` meeting the front face,
determine
the potential on the whole notched cube, with no collar at the wedge faces or the sphere. -/
theorem tiny_patch_wedge_sphere_calderon_3D_conditional (hL : 0 < L)
    (I : AH91DataInterface L ρ c) (P : AH91Pieces I)
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : I.localWP q₁) (hW₂ : I.localWP q₂)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hF₁ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₁)))
    (hF₂ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₂)))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : I.localData q₁ (accessibleBdry L ρ c ∩ VD) (accessibleBdry L ρ c ∩ VN) =
      I.localData q₂ (accessibleBdry L ρ c ∩ VD) (accessibleBdry L ρ c ∩ VN)) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x := by
  have h1 := P.tinyPatch hcl q₁ q₂ U VD VN hU hAU hcollar hW₁ hW₂ hVD hVN hDne hNne hdata
  have h2 := P.wedgeLift q₁ q₂ hW₁ hW₂ hO₁ hO₂ h1
  have h3 := P.kelvinGlue _ _ hO₁ hO₂ hF₁ hF₂ h2
  have h4 := P.fullData _ _ hF₁ hF₂ h3
  refine eq_on_notchedCube_of_wedgeExtend_eq hL (fun x hx => ?_)
  have hx' := h4 x (mem_gluedDomain_of_mem_doubled hx) (ne_of_gt hx.2.2.2)
  rwa [kelvinGlue_of_mem_doubled _ hx, kelvinGlue_of_mem_doubled _ hx] at hx'

/-- The capstone also gives the glued potentials' equality on the Kelvin image `K(D)`, i.e.
the transformed potentials `(‖y - c‖/ρ)⁴ qₖ` agree there: a consistency check on step 3. -/
theorem kelvin_image_eq_conditional (hρ : 0 < ρ) (I : AH91DataInterface L ρ c)
    (P : AH91Pieces I) {p₁ p₂ : R3 → ℝ} (hO₁ : I.outerWP p₁) (hO₂ : I.outerWP p₂)
    (hF₁ : I.fullWP (kelvinGlue ρ c p₁)) (hF₂ : I.fullWP (kelvinGlue ρ c p₂))
    (h : I.outerData p₁ = I.outerData p₂) {y : R3} (hy : y ∈ doubledNotchedBox L ρ c) :
    (‖y - c‖ / ρ) ^ 4 * p₁ y = (‖y - c‖ / ρ) ^ 4 * p₂ y := by
  have hK := P.fullData _ _ hF₁ hF₂ (P.kelvinGlue p₁ p₂ hO₁ hO₂ hF₁ hF₂ h) (kelvin c ρ y)
    (kelvin_mem_gluedDomain hρ hy) (ne_of_lt (norm_kelvin_sub_lt_of_mem hρ hy))
  rwa [kelvinGlue_inside hρ _ hy, kelvinGlue_inside hρ _ hy] at hK

/-! ## Section 4 — The `AH80` `C²` gluing, mirrored to the outer side

`AH80`'s `contDiffAt_kelvinOddGlue` keeps `u` on the closed ball and puts the odd Kelvin
reflection outside. In `AH91` the original domain `D` lies **outside** the notch ball, so the
glue is mirrored: odd Kelvin reflection inside, `u` outside. Since the odd Kelvin reflection is
an involution off the centre, the mirrored glue is `AH80`'s glue applied to `oddKelvin c R u`.
This is the regularity half of `KelvinGlueStep`. -/

lemma oddKelvin_oddKelvin {c : R3} {R : ℝ} (hR : 0 < R) (u : R3 → ℝ) {y : R3} (hy : y ≠ c) :
    oddKelvin c R (oddKelvin c R u) y = u y := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hKy : kelvin c R y ≠ c := kelvin_ne hR.ne' hy
  simp only [oddKelvin, kAmp]
  rw [kelvin_kelvin hR.ne' hy, norm_kelvin_sub hy]
  field_simp

/-- The mirrored glue: odd Kelvin reflection of `u` inside the ball, `u` outside. -/
def kelvinOddGlueOut (c : R3) (R : ℝ) (u : R3 → ℝ) : R3 → ℝ :=
  sphGlue c R (oddKelvin c R u) u

lemma kelvinOddGlueOut_eq {c : R3} {R : ℝ} (hR : 0 < R) (u : R3 → ℝ) {y : R3} (hy : y ≠ c) :
    kelvinOddGlueOut c R u y = kelvinOddGlue c R (oddKelvin c R u) y := by
  unfold kelvinOddGlueOut kelvinOddGlue sphGlue
  split_ifs
  · rfl
  · exact (oddKelvin_oddKelvin hR u hy).symm

/-- **Mirrored `C²` gluing (from `AH80`).** If `u` is `C²` off the centre, vanishes on the
sphere and solves `Δu = q u` on it, then the glue of `u` outside with its odd Kelvin reflection
inside is `C²` off the centre. -/
theorem contDiffAt_kelvinOddGlueOut {c : R3} {R : ℝ} (hR : 0 < R) {u q : R3 → ℝ}
    (hu : ∀ y, y ≠ c → ContDiffAt ℝ 2 u y) (h0 : ∀ y, ‖y - c‖ = R → u y = 0)
    (hpde : ∀ y, ‖y - c‖ = R → Laplacian.laplacian u y = q y * u y) :
    ∀ x, x ≠ c → ContDiffAt ℝ 2 (kelvinOddGlueOut c R u) x := by
  have hv : ∀ y, y ≠ c → ContDiffAt ℝ 2 (oddKelvin c R u) y := fun y hy =>
    contDiffAt_oddKelvin R hy (hu _ (kelvin_ne hR.ne' hy))
  have hKfix : ∀ y, ‖y - c‖ = R → kelvin c R y = y := fun y hy =>
    kelvin_eq_self_of_norm_eq hR hy
  have hv0 : ∀ y, ‖y - c‖ = R → oddKelvin c R u y = 0 := by
    intro y hy; simp [oddKelvin, hKfix y hy, h0 y hy]
  have hvpde : ∀ y, ‖y - c‖ = R →
      Laplacian.laplacian (oddKelvin c R u) y = (0 : R3 → ℝ) y * oddKelvin c R u y := by
    intro y hy
    have hyc : y ≠ c := by intro h; rw [h, sub_self, norm_zero] at hy; linarith
    have hK : ContDiffAt ℝ 2 u (kelvin c R y) := hu _ (kelvin_ne hR.ne' hyc)
    have hA : ContDiffAt ℝ 2 (fun z => kAmp c z * u (kelvin c R z)) y :=
      (contDiffAt_kAmp hyc).mul (hK.comp y (contDiffAt_kelvin R hyc))
    have hsm : (oddKelvin c R u) = (-R) • (fun z => kAmp c z * u (kelvin c R z)) := by
      funext z; simp [oddKelvin, smul_eq_mul]
    rw [hsm, InnerProductSpace.laplacian_smul (-R) hA, laplacian_kelvin R hyc hK, hKfix y hy,
      hpde y hy, h0 y hy]
    simp
  intro x hx
  have hglue := contDiffAt_kelvinOddGlue hR hv hv0 hvpde x hx
  refine hglue.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact kelvinOddGlueOut_eq hR u hy

/-- The mirrored glue equals `u` on the doubled notched box. -/
lemma kelvinOddGlueOut_of_mem_doubled {L ρ : ℝ} {c : R3} (u : R3 → ℝ) {x : R3}
    (hx : x ∈ doubledNotchedBox L ρ c) : kelvinOddGlueOut c ρ u x = u x := by
  simp [kelvinOddGlueOut, sphGlue, not_le.2 hx.2.2.2]

end MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
