/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D

/-!
# Geometry glue for the AH91 fusion: wedge reflections and an edge-centred spherical notch

This Mathlib-only file is the geometric glue for the `AH91` fusion (tiny patch + zero-collar
two-face wedge + spherical Kelvin reflection). It fixes the domain on which the three
reflections can be combined, and proves how they fit together.

## The domain

`Q_L = (-L/2, L/2)³` is the open cube. The **wedge faces** are `{x 1 = -L/2}` and
`{x 2 = -L/2}` (the two faces of `AH75`/`AH77`), and they meet along the **wedge edge**
`{x 1 = x 2 = -L/2}`. Fix a centre `c` on that edge and a radius `ρ > 0`. The
**notched cube** is `Ω = Q_L \ B̄_ρ(c)`: the cube with a quarter-ball bitten out of the wedge
edge. Its inaccessible boundary is the two wedge faces together with the quarter-sphere
`∂B_ρ(c) ∩ Q̄_L`; the rest of `∂Ω` is accessible.

## Why the centre must lie on the edge

The two flat reflections `wedgeRefl L 1`, `wedgeRefl L 2` commute with each other. The Kelvin
inversion `kelvin c ρ` of `AH80` commutes with a flat reflection exactly when that reflection
fixes `c`, so with `c` on the edge all three commute (`wedgeRefl_kelvin`) and generate a
finite group `(ℤ/2)³`. Reflecting `Ω` across both wedge faces gives the **doubled notched box**
`D = (-L/2, L/2) × (-3L/2, L/2)² \ B̄_ρ(c)` (`doubledNotchedBox`), whose only inaccessible
boundary is the full sphere `∂B_ρ(c)`, which the Kelvin inversion then reflects.

## A mismatch this file records

The `AH80` limiting Carleman weight `ψ(x) = ⟨x - p, e⟩ / ‖x - p‖²` needs a pole `p` on the
sphere and a tangent direction `e ≠ 0` at `p`. `no_wedge_symmetric_tangent` proves that when the
pole lies on the wedge edge, no nonzero tangent direction is fixed by both wedge reflections.
So the spherical weight can never be invariant under the wedge group, and the fusion must use
the reflection route (or antisymmetrised CGOs with explicit cross terms), not one shared
symmetric weight.

## Main statements

* `wedgeRefl_wedgeRefl`, `wedgeRefl_comm`, `wedgeRefl_eq_self_iff`: the flat reflections.
* `norm_wedgeRefl_sub`, `wedgeRefl_kelvin`: they preserve distance to an edge centre and
  commute with the Kelvin inversion about it.
* `wedgeRefl_mem_doubledNotchedBox`, `notchedCube_subset_doubledNotchedBox`: the doubled box is
  invariant and contains `Ω`.
* `wedgeFold`, `wedgeFold_wedgeRefl`, `wedgeFold_of_mem`, `wedgeFold_mem_notchedCube`: the fold
  map onto the fundamental domain.
* `wedgeExtend`, `wedgeExtend_wedgeRefl`, `eq_on_notchedCube_of_wedgeExtend_eq`: even extension
  of a potential and restriction back to `Ω`.
* `norm_kelvin_sub_lt_of_mem`: Kelvin inversion maps `D` into the open ball.
* `no_wedge_symmetric_tangent`: the obstruction above.
* `notchedCube_nonempty`: non-vacuity.

## Honest scope

Pure geometry. Nothing here is a Calderón theorem. The analytic pieces (`AH77`, `AH80`, `AH88`,
`AH90`) are wired in `TinyPatchWedgeSphereCalderon3D.lean` as named hypotheses.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D

open Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D

/-! ## Section 1 — Coordinate reflections -/

/-- The `j`-th standard basis vector of `ℝ³`. -/
def bvec (j : Fin 3) : R3 := EuclideanSpace.single j 1

/-- The linear reflection `v ↦ v - 2 v_j e_j` flipping the `j`-th coordinate. -/
def flipCoord (j : Fin 3) (v : R3) : R3 := v - (2 * v j) • bvec j

/-- The affine reflection across the face plane `{x j = -L/2}`. -/
def wedgeRefl (L : ℝ) (j : Fin 3) (x : R3) : R3 := x - (2 * (x j + L / 2)) • bvec j

@[simp] lemma bvec_apply (j i : Fin 3) : bvec j i = if i = j then 1 else 0 := by
  simp [bvec, PiLp.single_apply]

@[simp] lemma flipCoord_apply (j i : Fin 3) (v : R3) :
    flipCoord j v i = if i = j then -v i else v i := by
  simp only [flipCoord, PiLp.sub_apply, PiLp.smul_apply, bvec_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

@[simp] lemma wedgeRefl_apply (L : ℝ) (j i : Fin 3) (x : R3) :
    wedgeRefl L j x i = if i = j then -L - x i else x i := by
  simp only [wedgeRefl, PiLp.sub_apply, PiLp.smul_apply, bvec_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

lemma wedgeRefl_wedgeRefl (L : ℝ) (j : Fin 3) (x : R3) :
    wedgeRefl L j (wedgeRefl L j x) = x := by
  ext i; simp only [wedgeRefl_apply]; split_ifs <;> ring

lemma wedgeRefl_comm (L : ℝ) (j k : Fin 3) (x : R3) :
    wedgeRefl L j (wedgeRefl L k x) = wedgeRefl L k (wedgeRefl L j x) := by
  ext i; simp only [wedgeRefl_apply]
  split_ifs <;> ring

lemma wedgeRefl_eq_self_iff (L : ℝ) (j : Fin 3) (x : R3) :
    wedgeRefl L j x = x ↔ x j = -L / 2 := by
  constructor
  · intro h
    have := congrArg (fun y : R3 => y j) h
    simp only [wedgeRefl_apply, ↓reduceIte] at this
    linarith
  · intro h; ext i; simp only [wedgeRefl_apply]
    split_ifs with hi
    · subst hi; linarith
    · rfl

lemma flipCoord_smul (j : Fin 3) (t : ℝ) (v : R3) : flipCoord j (t • v) = t • flipCoord j v := by
  ext i; simp only [flipCoord_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma norm_sq_eq_sum (v : R3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_flipCoord (j : Fin 3) (v : R3) : ‖flipCoord j v‖ = ‖v‖ := by
  have h : ‖flipCoord j v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    simp only [flipCoord_apply]
    fin_cases j <;> simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- A point on the wedge edge `{x 1 = x 2 = -L/2}`. -/
def OnWedgeEdge (L : ℝ) (c : R3) : Prop := c 1 = -L / 2 ∧ c 2 = -L / 2

lemma wedgeRefl_sub_eq_flip {L : ℝ} {j : Fin 3} {c : R3} (hc : c j = -L / 2) (x : R3) :
    wedgeRefl L j x - c = flipCoord j (x - c) := by
  ext i; simp only [PiLp.sub_apply, wedgeRefl_apply, flipCoord_apply]
  split_ifs with hi
  · subst hi; linarith
  · rfl

lemma norm_wedgeRefl_sub {L : ℝ} {j : Fin 3} {c : R3} (hc : c j = -L / 2) (x : R3) :
    ‖wedgeRefl L j x - c‖ = ‖x - c‖ := by
  rw [wedgeRefl_sub_eq_flip hc, norm_flipCoord]

/-- Each wedge reflection is an isometry of `ℝ³`. -/
lemma dist_wedgeRefl (L : ℝ) (j : Fin 3) (x y : R3) :
    dist (wedgeRefl L j x) (wedgeRefl L j y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← norm_flipCoord j (x - y)]
  congr 1; ext i; simp only [PiLp.sub_apply, wedgeRefl_apply, flipCoord_apply]
  split_ifs <;> ring

/-- **The flat reflection commutes with the Kelvin inversion** about a centre on its plane. -/
theorem wedgeRefl_kelvin {L ρ : ℝ} {j : Fin 3} {c : R3} (hc : c j = -L / 2) (x : R3) :
    wedgeRefl L j (kelvin c ρ x) = kelvin c ρ (wedgeRefl L j x) := by
  have h1 : wedgeRefl L j (kelvin c ρ x) = c + flipCoord j (kelvin c ρ x - c) := by
    rw [← wedgeRefl_sub_eq_flip hc]; abel
  rw [h1, kelvin_sub, flipCoord_smul, kelvin, norm_wedgeRefl_sub hc, wedgeRefl_sub_eq_flip hc]

/-- Both wedge reflections commute with the Kelvin inversion about an edge centre. -/
theorem wedgeRefl_kelvin_of_onEdge {L ρ : ℝ} {c : R3} (hc : OnWedgeEdge L c) (x : R3) :
    wedgeRefl L 1 (kelvin c ρ x) = kelvin c ρ (wedgeRefl L 1 x) ∧
      wedgeRefl L 2 (kelvin c ρ x) = kelvin c ρ (wedgeRefl L 2 x) :=
  ⟨wedgeRefl_kelvin hc.1 x, wedgeRefl_kelvin hc.2 x⟩

/-! ## Section 2 — The notched cube and the doubled notched box -/

/-- The notched cube `Ω = (-L/2, L/2)³ \ B̄_ρ(c)`. -/
def notchedCube (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | (∀ i : Fin 3, -L / 2 < x i ∧ x i < L / 2) ∧ ρ < ‖x - c‖}

/-- The doubled notched box `D = (-L/2, L/2) × (-3L/2, L/2)² \ B̄_ρ(c)`. -/
def doubledNotchedBox (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | (-L / 2 < x 0 ∧ x 0 < L / 2) ∧ (-3 * L / 2 < x 1 ∧ x 1 < L / 2) ∧
    (-3 * L / 2 < x 2 ∧ x 2 < L / 2) ∧ ρ < ‖x - c‖}

/-- The two wedge faces of `Ω` (inaccessible, flat). -/
def wedgeFaces (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | (∀ i : Fin 3, -L / 2 ≤ x i ∧ x i ≤ L / 2) ∧ (x 1 = -L / 2 ∨ x 2 = -L / 2) ∧
    ρ ≤ ‖x - c‖}

/-- The notch sphere piece `∂B_ρ(c) ∩ Q̄_L` (inaccessible, spherical). -/
def notchSphere (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | (∀ i : Fin 3, -L / 2 ≤ x i ∧ x i ≤ L / 2) ∧ ‖x - c‖ = ρ}

/-- The accessible boundary of `Ω`: the four faces `{x 0 = ±L/2}`, `{x 1 = L/2}`,
`{x 2 = L/2}` outside the notch. -/
def accessibleBdry (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | (∀ i : Fin 3, -L / 2 ≤ x i ∧ x i ≤ L / 2) ∧
    (x 0 = L / 2 ∨ x 0 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = L / 2) ∧ ρ < ‖x - c‖}

/-- The open front face `{x 0 = L/2} × (-L/2, L/2)²` (the face `AH88W` patches must meet). -/
def openFrontFace (L : ℝ) : Set R3 :=
  {x | x 0 = L / 2 ∧ -L / 2 < x 1 ∧ x 1 < L / 2 ∧ -L / 2 < x 2 ∧ x 2 < L / 2}

/-- **Notch placement** (agreed with `AH88N`): with `c` on the wedge edge, the closed notch ball
misses the four closed accessible faces. `OnWedgeEdge` is part of it: with a free centre the
radius bounds alone do not keep the ball off `{x 1 = L/2}` and `{x 2 = L/2}`. -/
def NotchClear3D (L ρ : ℝ) (c : R3) : Prop :=
  OnWedgeEdge L c ∧ 0 < ρ ∧ |c 0| + ρ < L / 2 ∧ ρ < L

/-- A front-face point is outside the notch ball when the notch is clear. -/
lemma lt_norm_sub_of_mem_openFrontFace {L ρ : ℝ} {c x : R3} (hcl : NotchClear3D L ρ c)
    (hx : x ∈ openFrontFace L) : ρ < ‖x - c‖ := by
  have h0 : |(x - c) 0| ≤ ‖x - c‖ := by
    simpa using PiLp.norm_apply_le (p := 2) (x - c) 0
  have hx0 : (x - c) 0 = L / 2 - c 0 := by simp [hx.1]
  rw [hx0] at h0
  have := le_abs_self (c 0)
  have : L / 2 - c 0 ≤ |L / 2 - c 0| := le_abs_self _
  linarith [hcl.2.2.1]

lemma notchedCube_subset_doubledNotchedBox {L ρ : ℝ} (hL : 0 < L) (c : R3) :
    notchedCube L ρ c ⊆ doubledNotchedBox L ρ c := by
  rintro x ⟨hx, hr⟩
  refine ⟨hx 0, ⟨by linarith [(hx 1).1], (hx 1).2⟩, ⟨by linarith [(hx 2).1], (hx 2).2⟩, hr⟩

theorem wedgeRefl_mem_doubledNotchedBox {L ρ : ℝ} {c : R3} (hc : OnWedgeEdge L c)
    {j : Fin 3} (hj : j = 1 ∨ j = 2) {x : R3} (hx : x ∈ doubledNotchedBox L ρ c) :
    wedgeRefl L j x ∈ doubledNotchedBox L ρ c := by
  obtain ⟨h0, h1, h2, hr⟩ := hx
  rcases hj with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h0
    · simp only [wedgeRefl_apply, ↓reduceIte]; constructor <;> linarith [h1.1, h1.2]
    · simpa using h2
    · rwa [norm_wedgeRefl_sub hc.1]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h0
    · simpa using h1
    · simp only [wedgeRefl_apply, ↓reduceIte]; constructor <;> linarith [h2.1, h2.2]
    · rwa [norm_wedgeRefl_sub hc.2]

/-! ## Section 3 — Folding onto `Ω` and even extension of potentials -/

/-- The fold `x ↦ (x 0, -L/2 + |x 1 + L/2|, -L/2 + |x 2 + L/2|)` onto `{x 1, x 2 ≥ -L/2}`. -/
def wedgeFold (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then x i else -L / 2 + |x i + L / 2|)

@[simp] lemma wedgeFold_apply (L : ℝ) (x : R3) (i : Fin 3) :
    wedgeFold L x i = if i = 0 then x i else -L / 2 + |x i + L / 2| := rfl

theorem wedgeFold_wedgeRefl (L : ℝ) {j : Fin 3} (hj : j ≠ 0) (x : R3) :
    wedgeFold L (wedgeRefl L j x) = wedgeFold L x := by
  ext i; simp only [wedgeFold_apply, wedgeRefl_apply]
  by_cases hi0 : i = 0
  · subst hi0; simp [Ne.symm hj]
  · simp only [hi0, ↓reduceIte]
    split_ifs with hij
    · congr 1; rw [show -L - x i + L / 2 = -(x i + L / 2) by ring, abs_neg]
    · rfl

theorem wedgeFold_of_mem {L ρ : ℝ} {c : R3} {x : R3} (hx : x ∈ notchedCube L ρ c) :
    wedgeFold L x = x := by
  ext i; simp only [wedgeFold_apply]
  split_ifs
  · rfl
  · rw [abs_of_pos (by linarith [(hx.1 i).1])]; ring

lemma norm_wedgeFold_sub {L : ℝ} {c : R3} (hc : OnWedgeEdge L c) (x : R3) :
    ‖wedgeFold L x - c‖ = ‖x - c‖ := by
  have h : ‖wedgeFold L x - c‖ ^ 2 = ‖x - c‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    simp only [PiLp.sub_apply, wedgeFold_apply, hc.1, hc.2]
    simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    have e1 : (-L / 2 + |x 1 + L / 2| - -L / 2) ^ 2 = (x 1 - -L / 2) ^ 2 := by
      rw [show -L / 2 + |x 1 + L / 2| - -L / 2 = |x 1 + L / 2| by ring, sq_abs]; ring
    have e2 : (-L / 2 + |x 2 + L / 2| - -L / 2) ^ 2 = (x 2 - -L / 2) ^ 2 := by
      rw [show -L / 2 + |x 2 + L / 2| - -L / 2 = |x 2 + L / 2| by ring, sq_abs]; ring
    rw [e1, e2]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- Off the two wedge planes, the fold maps `D` into `Ω`. -/
theorem wedgeFold_mem_notchedCube {L ρ : ℝ} {c : R3} (hc : OnWedgeEdge L c) {x : R3}
    (hx : x ∈ doubledNotchedBox L ρ c) (h1 : x 1 ≠ -L / 2) (h2 : x 2 ≠ -L / 2) :
    wedgeFold L x ∈ notchedCube L ρ c := by
  obtain ⟨h0, hb1, hb2, hr⟩ := hx
  refine ⟨?_, by rwa [norm_wedgeFold_sub hc]⟩
  intro i
  fin_cases i
  · simpa using h0
  · simp only [Fin.mk_one, wedgeFold_apply, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    have : 0 < |x 1 + L / 2| := abs_pos.2 (by intro h; apply h1; linarith)
    constructor
    · linarith
    · rcases abs_cases (x 1 + L / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        linarith [hb1.1, hb1.2]
  · simp only [Fin.reduceFinMk, wedgeFold_apply, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    have : 0 < |x 2 + L / 2| := abs_pos.2 (by intro h; apply h2; linarith)
    constructor
    · linarith
    · rcases abs_cases (x 2 + L / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        linarith [hb2.1, hb2.2]

/-- Even extension of a potential across both wedge faces. -/
def wedgeExtend (L : ℝ) (q : R3 → ℝ) (x : R3) : ℝ := q (wedgeFold L x)

lemma wedgeExtend_eq_of_mem {L ρ : ℝ} {c : R3} (q : R3 → ℝ) {x : R3}
    (hx : x ∈ notchedCube L ρ c) : wedgeExtend L q x = q x := by
  rw [wedgeExtend, wedgeFold_of_mem hx]

lemma wedgeExtend_wedgeRefl (L : ℝ) (q : R3 → ℝ) {j : Fin 3} (hj : j ≠ 0) (x : R3) :
    wedgeExtend L q (wedgeRefl L j x) = wedgeExtend L q x := by
  rw [wedgeExtend, wedgeExtend, wedgeFold_wedgeRefl L hj]

/-- **Restriction glue.** Equality of the even extensions on `D` gives equality on `Ω`. -/
theorem eq_on_notchedCube_of_wedgeExtend_eq {L ρ : ℝ} (hL : 0 < L) {c : R3}
    {q₁ q₂ : R3 → ℝ}
    (h : ∀ x ∈ doubledNotchedBox L ρ c, wedgeExtend L q₁ x = wedgeExtend L q₂ x) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x := by
  intro x hx
  have := h x (notchedCube_subset_doubledNotchedBox hL c hx)
  rwa [wedgeExtend_eq_of_mem q₁ hx, wedgeExtend_eq_of_mem q₂ hx] at this

/-- **Extension glue.** Equality on `Ω` gives equality of the even extensions on `D` off the
two wedge planes (a null set). -/
theorem wedgeExtend_eq_of_eq_on_notchedCube {L ρ : ℝ} {c : R3} (hc : OnWedgeEdge L c)
    {q₁ q₂ : R3 → ℝ} (h : ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x) {x : R3}
    (hx : x ∈ doubledNotchedBox L ρ c) (h1 : x 1 ≠ -L / 2) (h2 : x 2 ≠ -L / 2) :
    wedgeExtend L q₁ x = wedgeExtend L q₂ x :=
  h _ (wedgeFold_mem_notchedCube hc hx h1 h2)

/-! ## Section 4 — Kelvin inversion of the doubled box -/

/-- Kelvin inversion about the notch sphere maps `D` into the open ball `B_ρ(c)`. -/
theorem norm_kelvin_sub_lt_of_mem {L ρ : ℝ} (hρ : 0 < ρ) {c x : R3}
    (hx : x ∈ doubledNotchedBox L ρ c) : ‖kelvin c ρ x - c‖ < ρ := by
  have hr := hx.2.2.2
  have hne : x ≠ c := by intro h; rw [h, sub_self, norm_zero] at hr; linarith
  rw [norm_kelvin_sub hne, div_lt_iff₀ (by linarith)]
  nlinarith

/-- Kelvin inversion fixes the notch sphere pointwise. -/
theorem kelvin_eq_self_of_norm_eq {ρ : ℝ} (hρ : 0 < ρ) {c x : R3} (hx : ‖x - c‖ = ρ) :
    kelvin c ρ x = x := by
  have hne : x ≠ c := by intro h; rw [h, sub_self, norm_zero] at hx; linarith
  exact (kelvin_eq_self_iff hρ hne).2 hx

/-! ## Section 5 — No wedge-symmetric spherical weight direction -/

/-- **Obstruction.** If the `AH80` pole `p` lies on the notch sphere and on the wedge edge, and
`e` is tangent to the sphere at `p` (`⟪p - c, e⟫ = 0`) and fixed by both linear wedge flips,
then `e = 0`. So the Kelvin-linear weight `kelvinLinWeight p e` cannot be wedge-symmetric. -/
theorem no_wedge_symmetric_tangent {L ρ : ℝ} (hρ : 0 < ρ) {c p e : R3}
    (hc : OnWedgeEdge L c) (hp : OnWedgeEdge L p) (hpc : ‖p - c‖ = ρ)
    (htan : ⟪p - c, e⟫ = 0) (h1 : flipCoord 1 e = e) (h2 : flipCoord 2 e = e) : e = 0 := by
  have e1 : e 1 = 0 := by
    have := congrArg (fun v : R3 => v 1) h1
    simp only [flipCoord_apply, ↓reduceIte] at this; linarith
  have e2 : e 2 = 0 := by
    have := congrArg (fun v : R3 => v 2) h2
    simp only [flipCoord_apply, ↓reduceIte] at this; linarith
  have d1 : (p - c) 1 = 0 := by simp [hp.1, hc.1]
  have d2 : (p - c) 2 = 0 := by simp [hp.2, hc.2]
  have hd0 : (p - c) 0 ≠ 0 := by
    intro h0
    have : ‖p - c‖ ^ 2 = 0 := by rw [norm_sq_eq_sum, h0, d1, d2]; ring
    rw [hpc] at this; nlinarith
  have hin : ⟪p - c, e⟫ = (p - c) 0 * e 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, e1, e2, mul_comm]
  have e0 : e 0 = 0 := by
    rw [hin] at htan
    exact (mul_eq_zero.1 htan).resolve_left hd0
  ext i; fin_cases i <;> simp [e0, e1, e2]

/-! ## Section 6 — Non-vacuity -/

/-- For `0 < ρ < L/2` and the edge centre `(0, -L/2, -L/2)`, the point `(0, L/4, L/4)` lies in
the notched cube. -/
theorem notchedCube_nonempty {L ρ : ℝ} (hL : 0 < L) (hρL : ρ < L / 2) :
    (WithLp.toLp 2 ![0, L / 4, L / 4] : R3) ∈
      notchedCube L ρ (WithLp.toLp 2 ![0, -L / 2, -L / 2]) := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · have h : ‖(WithLp.toLp 2 ![0, L / 4, L / 4] : R3) - WithLp.toLp 2 ![0, -L / 2, -L / 2]‖ ^ 2
        = 9 * L ^ 2 / 8 := by
      rw [norm_sq_eq_sum]; simp; ring
    have hρ' : ρ ^ 2 < 9 * L ^ 2 / 8 ∨ ρ < 0 := by
      by_cases h0 : ρ < 0
      · exact Or.inr h0
      · left; nlinarith
    rcases hρ' with h' | h'
    · by_contra hn; push Not at hn
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![0, L / 4, L / 4] : R3) -
        WithLp.toLp 2 ![0, -L / 2, -L / 2])]
    · exact lt_of_lt_of_le h' (norm_nonneg _)

lemma onWedgeEdge_edgeCentre (L : ℝ) :
    OnWedgeEdge L (WithLp.toLp 2 ![0, -L / 2, -L / 2] : R3) := by
  constructor <;> simp

end MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D
