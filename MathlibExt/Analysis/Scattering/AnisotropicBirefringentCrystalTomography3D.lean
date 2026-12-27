/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-!
# Anisotropic Birefringent Crystal Tomography in 3D

Plane-wave optics of a non-magnetic, lossless, anisotropic dielectric with a real permittivity
tensor `ε` (units `c = μ = ω = 1`), and the inverse problem of recovering `ε` — for uniaxial
crystals the ordinary and extraordinary indices `(n_o, n_e)` and the optic axis — from the
refractive indices measured along every propagation direction.

A plane wave `(E, H) e^{i(n s·x − t)}` with unit direction `s` and index `n` solves the
source-free Maxwell system iff `n s × E = H` and `n s × H = −ε E`.

## Main results

1. **Fresnel / Christoffel operator.** `maxwell_iff`: a plane-wave solution with electric
   amplitude `E` exists iff `(ε − n²(I − s sᵀ)) E = 0` (`fresnel`); `maxwell_transverse`: `H` and
   `D = εE` are transverse to `s`; `index_iff`: an index `n` is admissible iff
   `det (fresnel ε (n²) s) = 0`.
2. **Biaxial dispersion determinant identity.** `fresnel_det`: for every `3 × 3` matrix `A` and
   unit `s`, `det (A − t(I − ssᵀ)) = det A − t (tr adj A − sᵀ adj A s) + t² sᵀ A s`;
   `fresnel_det_diagonal` is the classical Fresnel equation in the principal frame.
3. **Uniaxial closed forms.** For `ε = n_o² I + (n_e² − n_o²) a aᵀ` (`Uniaxial.eps`):
   `uniaxial_fresnel_det` factors the Fresnel determinant;
   `uniaxial_modeSet`: the squared indices along `s` are exactly `{n_o², n_e(s)²}`;
   `inv_extra`: `1 / n_e(s)² = cos²θ / n_o² + sin²θ / n_e²` with `cos θ = s·a`;
   `ordinary_mode`: `s × a` is an ordinary polarization.
4. **Obstruction.** `eps_flip`: the optic axis is only determined up to sign (`a ↦ −a` leaves
   `ε` and therefore every datum unchanged).
5. **Biaxial tensor inversion.** `biaxial_recovery`: for symmetric positive-determinant `ε`, the
   normalized Fresnel polynomials over all unit directions (equivalently the squared index pair
   with multiplicity) determine `ε` completely; only the product of the roots is used.
6. **Isotropic + deviatoric inversion.** `recDelta`, `recNo2`, `recNe2`, `recAxisProj`:
   closed-form maps `ε ↦ n_e² − n_o² = 3 tr(dev³)/tr(dev²)`, `n_o²`, `n_e²`, `a aᵀ`, proved exact
   on uniaxial tensors (`recover_uniaxial`); `axis_of_proj`: `a aᵀ` fixes `a` up to sign.
7. **Capstones.** `birefringent_crystal_tomography` (Fresnel-polynomial data) and
   `uniaxial_modeSet_tomography` (unlabelled index sets `{n_o², n_e(s)²}`): data equality over all
   unit directions ⇔ `n_o, n_e` equal and the axes equal up to sign (when `n_o ≠ n_e`);
   `pointwise_tomography` applies this voxel by voxel to a crystal field `x ↦ ε(x)`.

## Scope (NOT ATTACKED)

Data are local plane-wave indices (a homogeneous crystal, or a crystal field probed voxel by
voxel). Ray/travel-time tomography of a heterogeneous crystal, Born scattering, absorbing or
magnetic media, gyrotropy, and stability/noise bounds for the inversion are not attacked.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D

open Matrix

/-! ## Section 1: Maxwell plane waves and the Fresnel operator -/

/-- Real 3-vectors. -/
abbrev V3 := Fin 3 → ℝ

/-- Real `3 × 3` matrices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The projector `I − s sᵀ` onto the plane transverse to `s` (for unit `s`). -/
def transProj (s : V3) : Mat3 := 1 - vecMulVec s s

/-- The Fresnel (Christoffel) operator `ε − t (I − s sᵀ)`; `t` plays the role of `n²`. -/
def fresnel (ε : Mat3) (t : ℝ) (s : V3) : Mat3 := ε - t • transProj s

/-- Plane-wave Maxwell equations (`c = μ = ω = 1`, wave vector `n s`):
Faraday `n s × E = H` and Ampère `n s × H = −ε E`. -/
def IsMaxwellPlaneWave (ε : Mat3) (n : ℝ) (s E H : V3) : Prop :=
  n • (s ⨯₃ E) = H ∧ n • (s ⨯₃ H) = -(ε *ᵥ E)

/-- The quadratic form `sᵀ A s`. -/
def quadForm (A : Mat3) (s : V3) : ℝ := s ⬝ᵥ (A *ᵥ s)

/-- Middle Fresnel coefficient `tr adj A − sᵀ (adj A) s`. -/
def fresnelMid (A : Mat3) (s : V3) : ℝ := A.adjugate.trace - quadForm A.adjugate s

/-- The set of admissible squared indices `t = n²` along `s`. -/
def modeSet (ε : Mat3) (s : V3) : Set ℝ := {t | ∃ E : V3, E ≠ 0 ∧ fresnel ε t s *ᵥ E = 0}

theorem vecMulVec_mulVec (x y z : V3) : vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec, of_apply, Fin.sum_univ_three, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem transProj_mulVec (s E : V3) : transProj s *ᵥ E = E - (s ⬝ᵥ E) • s := by
  rw [transProj, sub_mulVec, one_mulVec, vecMulVec_mulVec]

theorem cross_cross_self (s E : V3) : s ⨯₃ (s ⨯₃ E) = (s ⬝ᵥ E) • s - (s ⬝ᵥ s) • E := by
  rw [cross_cross_eq_smul_sub_smul']

theorem fresnel_mulVec (ε : Mat3) (t : ℝ) (s E : V3) :
    fresnel ε t s *ᵥ E = ε *ᵥ E - t • (E - (s ⬝ᵥ E) • s) := by
  rw [fresnel, sub_mulVec, smul_mulVec, transProj_mulVec]

/-- Eliminating `H`: a plane-wave Maxwell solution with electric amplitude `E` exists iff `E`
lies in the kernel of the Fresnel operator at `t = n²`. -/
theorem maxwell_iff (ε : Mat3) (n : ℝ) {s : V3} (hs : s ⬝ᵥ s = 1) (E : V3) :
    (∃ H, IsMaxwellPlaneWave ε n s E H) ↔ fresnel ε (n ^ 2) s *ᵥ E = 0 := by
  have key : n • (s ⨯₃ (n • (s ⨯₃ E))) = (n ^ 2) • ((s ⬝ᵥ E) • s - E) := by
    rw [map_smul, cross_cross_self, hs, one_smul, smul_smul, sq]
  constructor
  · rintro ⟨H, hF, hA⟩
    rw [← hF, key] at hA
    rw [fresnel_mulVec, show E - (s ⬝ᵥ E) • s = -((s ⬝ᵥ E) • s - E) by abel, smul_neg, hA,
      neg_neg, sub_self]
  · intro h
    refine ⟨n • (s ⨯₃ E), rfl, ?_⟩
    rw [key]
    rw [fresnel_mulVec, sub_eq_zero] at h
    rw [h, ← smul_neg, neg_sub]

/-- Transversality: `s · H = 0` and `s · (ε E) = 0` (the displacement `D = εE` is transverse). -/
theorem maxwell_transverse {ε : Mat3} {n : ℝ} {s E H : V3} (h : IsMaxwellPlaneWave ε n s E H) :
    s ⬝ᵥ H = 0 ∧ s ⬝ᵥ (ε *ᵥ E) = 0 := by
  obtain ⟨hF, hA⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hF, dotProduct_smul, dot_self_cross, smul_zero]
  · have : s ⬝ᵥ (n • (s ⨯₃ H)) = 0 := by rw [dotProduct_smul, dot_self_cross, smul_zero]
    rw [hA, dotProduct_neg, neg_eq_zero] at this
    exact this

theorem mem_modeSet_iff (ε : Mat3) (s : V3) (t : ℝ) :
    t ∈ modeSet ε s ↔ (fresnel ε t s).det = 0 :=
  exists_mulVec_eq_zero_iff

/-- An index `n` carries a nonzero plane wave along the unit direction `s` iff `n² ∈ modeSet`,
iff the Fresnel determinant vanishes. -/
theorem index_iff (ε : Mat3) (n : ℝ) {s : V3} (hs : s ⬝ᵥ s = 1) :
    (∃ E : V3, E ≠ 0 ∧ ∃ H, IsMaxwellPlaneWave ε n s E H) ↔ (fresnel ε (n ^ 2) s).det = 0 := by
  rw [← mem_modeSet_iff]
  exact exists_congr fun E => and_congr_right fun _ => maxwell_iff ε n hs E

/-! ## Section 2: the biaxial dispersion determinant identity -/

/-- Fresnel's dispersion determinant for an arbitrary `3 × 3` matrix and a unit direction. -/
theorem fresnel_det (A : Mat3) {s : V3} (hs : s ⬝ᵥ s = 1) (t : ℝ) :
    (fresnel A t s).det = A.det - t * fresnelMid A s + t ^ 2 * quadForm A s := by
  have hs' : s 0 * s 0 + s 1 * s 1 + s 2 * s 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hs
  simp only [fresnel, transProj, fresnelMid, quadForm, det_fin_three, adjugate_fin_three,
    trace_fin_three, mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, vecMulVec, of_apply, smul_eq_mul]
  simp
  linear_combination (t ^ 2 * (t - A 0 0 - A 1 1 - A 2 2)) * hs'

/-- The classical Fresnel equation in the principal frame `ε = diag(ε₁, ε₂, ε₃)`. -/
theorem fresnel_det_diagonal (e : V3) {s : V3} (hs : s ⬝ᵥ s = 1) (t : ℝ) :
    (fresnel (diagonal e) t s).det =
      e 0 * e 1 * e 2
        - t * (e 1 * e 2 * (1 - s 0 ^ 2) + e 0 * e 2 * (1 - s 1 ^ 2) + e 0 * e 1 * (1 - s 2 ^ 2))
        + t ^ 2 * (e 0 * s 0 ^ 2 + e 1 * s 1 ^ 2 + e 2 * s 2 ^ 2) := by
  rw [fresnel_det _ hs]
  simp [fresnelMid, quadForm, det_fin_three, adjugate_fin_three, trace_fin_three, mulVec,
    dotProduct, Fin.sum_univ_three, diagonal]
  ring

theorem fresnel_zero (A : Mat3) (s : V3) : fresnel A 0 s = A := by
  simp [fresnel]

/-! ## Section 3: uniaxial crystals -/

/-- A uniaxial crystal: ordinary index `no`, extraordinary index `ne`, unit optic axis. -/
structure Uniaxial where
  /-- ordinary refractive index -/
  no : ℝ
  /-- extraordinary refractive index -/
  ne : ℝ
  /-- optic axis -/
  axis : V3
  no_pos : 0 < no
  ne_pos : 0 < ne
  axis_unit : axis ⬝ᵥ axis = 1

namespace Uniaxial

variable (u : Uniaxial)

/-- The uniaxial permittivity `ε = n_o² I + (n_e² − n_o²) a aᵀ`. -/
def eps : Mat3 := (u.no ^ 2) • (1 : Mat3) + (u.ne ^ 2 - u.no ^ 2) • vecMulVec u.axis u.axis

/-- Squared extraordinary index along `s`: `n_o² n_e² / (n_o² + (n_e² − n_o²)(s·a)²)`. -/
def extra (s : V3) : ℝ :=
  u.no ^ 2 * u.ne ^ 2 / (u.no ^ 2 + (u.ne ^ 2 - u.no ^ 2) * (s ⬝ᵥ u.axis) ^ 2)

/-- The crystal with reversed optic axis. -/
def flip : Uniaxial := { u with axis := -u.axis, axis_unit := by simpa using u.axis_unit }

theorem eps_mulVec (E : V3) :
    u.eps *ᵥ E = (u.no ^ 2) • E + ((u.ne ^ 2 - u.no ^ 2) * (u.axis ⬝ᵥ E)) • u.axis := by
  rw [eps, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, smul_smul]

/-- The optic axis is determined only up to sign: `a ↦ −a` leaves `ε` unchanged. -/
theorem eps_flip : u.flip.eps = u.eps := by
  simp [eps, flip]

theorem eps_isSymm : u.eps.IsSymm := by
  rw [IsSymm, eps, transpose_add, transpose_smul, transpose_smul, transpose_one,
    transpose_vecMulVec]

/-- Cauchy–Schwarz for unit vectors in the form needed here. -/
theorem sq_dot_le_one {s a : V3} (hs : s ⬝ᵥ s = 1) (ha : a ⬝ᵥ a = 1) : (s ⬝ᵥ a) ^ 2 ≤ 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at hs ha ⊢
  nlinarith [sq_nonneg (s 0 * a 1 - s 1 * a 0), sq_nonneg (s 0 * a 2 - s 2 * a 0),
    sq_nonneg (s 1 * a 2 - s 2 * a 1)]

theorem denom_pos {s : V3} (hs : s ⬝ᵥ s = 1) :
    0 < u.no ^ 2 + (u.ne ^ 2 - u.no ^ 2) * (s ⬝ᵥ u.axis) ^ 2 := by
  have h1 := sq_dot_le_one hs u.axis_unit
  have h0 := sq_nonneg (s ⬝ᵥ u.axis)
  have hno := pow_pos u.no_pos 2
  have hne := pow_pos u.ne_pos 2
  rcases lt_or_eq_of_le h1 with h | h
  · nlinarith
  · rw [h]; linarith

theorem quadForm_eps {s : V3} (hs : s ⬝ᵥ s = 1) :
    quadForm u.eps s = u.no ^ 2 + (u.ne ^ 2 - u.no ^ 2) * (s ⬝ᵥ u.axis) ^ 2 := by
  rw [quadForm, eps_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, hs,
    dotProduct_comm s u.axis, smul_eq_mul, smul_eq_mul]
  ring

/-- Factorization of the uniaxial Fresnel determinant into ordinary × extraordinary. -/
theorem uniaxial_fresnel_det {s : V3} (hs : s ⬝ᵥ s = 1) (t : ℝ) :
    (fresnel u.eps t s).det =
      (u.no ^ 2 - t) * (u.no ^ 2 * u.ne ^ 2
        - t * (u.no ^ 2 + (u.ne ^ 2 - u.no ^ 2) * (s ⬝ᵥ u.axis) ^ 2)) := by
  have hs' : s 0 * s 0 + s 1 * s 1 + s 2 * s 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hs
  have ha' : u.axis 0 * u.axis 0 + u.axis 1 * u.axis 1 + u.axis 2 * u.axis 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using u.axis_unit
  simp only [fresnel, transProj, eps, det_fin_three, dotProduct, Fin.sum_univ_three,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec, of_apply,
    smul_eq_mul, Fin.isValue]
  simp only [Fin.reduceEq, ite_true, ite_false]
  set a0 := u.axis 0
  set a1 := u.axis 1
  set a2 := u.axis 2
  set eo := u.no ^ 2
  set ee := u.ne ^ 2
  linear_combination (t * (t - eo) * (-a0 ^ 2 * ee + a0 ^ 2 * eo - a1 ^ 2 * ee + a1 ^ 2 * eo
      - a2 ^ 2 * ee + a2 ^ 2 * eo - eo + t)) * hs' + (-eo * (ee - eo) * (t - eo)) * ha'

/-- The squared indices along a unit direction are exactly `{n_o², n_e(s)²}`. -/
theorem uniaxial_modeSet {s : V3} (hs : s ⬝ᵥ s = 1) :
    modeSet u.eps s = {u.no ^ 2, u.extra s} := by
  ext t
  have hd := u.denom_pos hs
  rw [mem_modeSet_iff, uniaxial_fresnel_det u hs, mul_eq_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff, extra, sub_eq_zero, sub_eq_zero, eq_div_iff hd.ne']
  constructor <;> rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr h.symm
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- The classical extraordinary-index law `1/n_e(s)² = cos²θ/n_o² + sin²θ/n_e²`. -/
theorem inv_extra (s : V3) :
    (u.extra s)⁻¹ = (s ⬝ᵥ u.axis) ^ 2 / u.no ^ 2 + (1 - (s ⬝ᵥ u.axis) ^ 2) / u.ne ^ 2 := by
  have hno := u.no_pos.ne'
  have hne := u.ne_pos.ne'
  rw [extra, inv_div]
  field_simp
  ring

theorem extra_eq_quadForm {s : V3} (hs : s ⬝ᵥ s = 1) :
    u.extra s = u.no ^ 2 * u.ne ^ 2 / quadForm u.eps s := by
  rw [quadForm_eps u hs, extra]

/-- Along the optic axis both indices coincide with `n_o`. -/
theorem extra_axis : u.extra u.axis = u.no ^ 2 := by
  have hno := (pow_pos u.no_pos 2).ne'
  have hne := (pow_pos u.ne_pos 2).ne'
  rw [extra, u.axis_unit, one_pow, mul_one, add_sub_cancel, mul_div_assoc, div_self hne, mul_one]

/-- Perpendicular to the optic axis the extraordinary index is `n_e`. -/
theorem extra_of_perp {s : V3} (h : s ⬝ᵥ u.axis = 0) : u.extra s = u.ne ^ 2 := by
  have hno := u.no_pos.ne'
  rw [extra, h]
  field_simp
  ring

/-- The optic axis is the direction of vanishing birefringence: the two squared indices coincide
iff the crystal is isotropic or `s = ±a`. -/
theorem extra_eq_no_iff {s : V3} (hs : s ⬝ᵥ s = 1) :
    u.extra s = u.no ^ 2 ↔ u.no = u.ne ∨ (s ⬝ᵥ u.axis) ^ 2 = 1 := by
  have hd := u.denom_pos hs
  have hno := pow_pos u.no_pos 2
  rw [extra, div_eq_iff hd.ne']
  constructor
  · intro h
    have h' : u.no ^ 2 * ((u.ne ^ 2 - u.no ^ 2) * (1 - (s ⬝ᵥ u.axis) ^ 2)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd h0 hno.ne'
    rcases mul_eq_zero.1 h0 with h1 | h1
    · left
      have := u.no_pos; have := u.ne_pos
      nlinarith [sq_nonneg (u.no - u.ne)]
    · right; linarith
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

/-- `s × a` is an ordinary polarization (it is nonzero unless `s ∥ a`). -/
theorem ordinary_mode (s : V3) : fresnel u.eps (u.no ^ 2) s *ᵥ (s ⨯₃ u.axis) = 0 := by
  rw [fresnel_mulVec, eps_mulVec, dot_self_cross]
  have : u.axis ⬝ᵥ (s ⨯₃ u.axis) = 0 := by
    rw [triple_product_permutation, cross_self, dotProduct_zero]
  rw [this, mul_zero, zero_smul, add_zero, zero_smul, sub_zero, sub_self]

end Uniaxial

/-! ## Section 4: tensor inversion from quadratic-form data -/

theorem quadForm_smul (A : Mat3) (c : ℝ) (v : V3) : quadForm A (c • v) = c ^ 2 * quadForm A v := by
  simp only [quadForm]
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem quadForm_smul_left (A : Mat3) (c : ℝ) (v : V3) : quadForm (c • A) v = c * quadForm A v := by
  simp only [quadForm]
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- A symmetric matrix is determined by its quadratic form on the unit sphere. -/
theorem quadForm_ext {A B : Mat3} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ s : V3, s ⬝ᵥ s = 1 → quadForm A s = quadForm B s) : A = B := by
  have hall : ∀ v : V3, quadForm A v = quadForm B v := by
    intro v
    by_cases hv : v ⬝ᵥ v = 0
    · have : v = 0 := by
        have h' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hv
        ext i; fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1),
          mul_self_nonneg (v 2)]
      simp [this, quadForm]
    · have hpos : 0 < v ⬝ᵥ v := by
        have : 0 ≤ v ⬝ᵥ v := by
          simp only [dotProduct, Fin.sum_univ_three]
          nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
        exact lt_of_le_of_ne this (Ne.symm hv)
      set r := Real.sqrt (v ⬝ᵥ v)
      have hr : 0 < r := Real.sqrt_pos.2 hpos
      have hr2 : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hpos.le
      have hunit : (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hr2]
        field_simp
      have := h _ hunit
      rw [quadForm_smul, quadForm_smul] at this
      have hne : (r⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hr.ne')
      exact mul_left_cancel₀ hne this
  have hsA : ∀ i j, A i j = A j i := fun i j => (hA.apply i j).symm
  have hsB : ∀ i j, B i j = B j i := fun i j => (hB.apply i j).symm
  have e := fun v => hall v
  have e1 := e ![1, 0, 0]
  have e2 := e ![0, 1, 0]
  have e3 := e ![0, 0, 1]
  have e12 := e ![1, 1, 0]
  have e13 := e ![1, 0, 1]
  have e23 := e ![0, 1, 1]
  simp only [quadForm, mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, head_cons, tail_cons, Fin.isValue,
    mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add] at e1 e2 e3 e12 e13 e23
  have a01 := hsA 0 1; have a02 := hsA 0 2; have a12 := hsA 1 2
  have b01 := hsB 0 1; have b02 := hsB 0 2; have b12 := hsB 1 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **Biaxial tensor inversion.** For symmetric permittivities with positive determinant, equal
normalized Fresnel polynomials along every unit direction (i.e. the same squared index pair with
multiplicity) force equal tensors. Only the constant term (the product of the roots) is used. -/
theorem biaxial_recovery {A B : Mat3} (hA : A.IsSymm) (hB : B.IsSymm) (hdA : 0 < A.det)
    (hdB : 0 < B.det)
    (hdata : ∀ s : V3, s ⬝ᵥ s = 1 → ∀ t : ℝ,
      (fresnel A t s).det * quadForm B s = (fresnel B t s).det * quadForm A s) : A = B := by
  have h0 : ∀ s : V3, s ⬝ᵥ s = 1 → quadForm (A.det • B) s = quadForm (B.det • A) s := by
    intro s hs
    have := hdata s hs 0
    rw [fresnel_zero, fresnel_zero] at this
    rw [quadForm_smul_left, quadForm_smul_left, this]
  have hsym : ∀ (c : ℝ) (M : Mat3), M.IsSymm → (c • M).IsSymm := fun c M hM => by
    rw [IsSymm, transpose_smul, hM.eq]
  have heq := quadForm_ext (hsym _ _ hB) (hsym _ _ hA) h0
  have hdet := congrArg det heq
  rw [det_smul, det_smul, Fintype.card_fin] at hdet
  have hD : A.det = B.det := by
    have h3 : A.det * B.det * (A.det - B.det) * (A.det + B.det) = 0 := by
      linear_combination hdet
    rcases mul_eq_zero.1 h3 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (mul_pos hdA hdB).ne'
      · exact sub_eq_zero.1 h
    · exact absurd h (by linarith)
  rw [hD] at heq
  exact (smul_right_injective _ hdB.ne' heq).symm

/-! ## Section 5: isotropic + deviatoric closed-form inversion -/

/-- Isotropic part `tr ε / 3`. -/
def iso (A : Mat3) : ℝ := A.trace / 3

/-- Deviatoric part `ε − (tr ε / 3) I`. -/
def dev (A : Mat3) : Mat3 := A - iso A • (1 : Mat3)

/-- Recovered birefringence `n_e² − n_o² = 3 tr(dev³) / tr(dev²)`. -/
def recDelta (A : Mat3) : ℝ := 3 * (dev A * dev A * dev A).trace / (dev A * dev A).trace

/-- Recovered `n_o²`. -/
def recNo2 (A : Mat3) : ℝ := iso A - recDelta A / 3

/-- Recovered `n_e²`. -/
def recNe2 (A : Mat3) : ℝ := iso A + 2 * recDelta A / 3

/-- Recovered axis projector `a aᵀ = dev / Δ + I / 3`. -/
def recAxisProj (A : Mat3) : Mat3 := (recDelta A)⁻¹ • dev A + (1 / 3 : ℝ) • (1 : Mat3)

namespace Uniaxial

variable (u : Uniaxial)

theorem iso_eps : iso u.eps = (2 * u.no ^ 2 + u.ne ^ 2) / 3 := by
  have ha' : u.axis 0 * u.axis 0 + u.axis 1 * u.axis 1 + u.axis 2 * u.axis 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using u.axis_unit
  simp only [iso, eps, trace_fin_three, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    vecMulVec, of_apply, smul_eq_mul, ite_true]
  linear_combination ((u.ne ^ 2 - u.no ^ 2) / 3) * ha'

theorem dev_eps :
    dev u.eps = (u.ne ^ 2 - u.no ^ 2) • (vecMulVec u.axis u.axis - (1 / 3 : ℝ) • (1 : Mat3)) := by
  rw [dev, iso_eps, eps]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec,
    of_apply, smul_eq_mul]
  split_ifs <;> ring

theorem trace_dev_sq : (dev u.eps * dev u.eps).trace = 2 / 3 * (u.ne ^ 2 - u.no ^ 2) ^ 2 := by
  have ha' : u.axis 0 * u.axis 0 + u.axis 1 * u.axis 1 + u.axis 2 * u.axis 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using u.axis_unit
  rw [dev_eps]
  simp only [trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, vecMulVec, of_apply, smul_eq_mul, Fin.isValue]
  simp only [Fin.reduceEq, ite_true, ite_false]
  linear_combination ((u.ne ^ 2 - u.no ^ 2) ^ 2 *
    (3 * (u.axis 0 * u.axis 0 + u.axis 1 * u.axis 1 + u.axis 2 * u.axis 2) + 1) / 3) * ha'

theorem trace_dev_cube :
    (dev u.eps * dev u.eps * dev u.eps).trace = 2 / 9 * (u.ne ^ 2 - u.no ^ 2) ^ 3 := by
  have ha' : u.axis 0 * u.axis 0 + u.axis 1 * u.axis 1 + u.axis 2 * u.axis 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using u.axis_unit
  rw [dev_eps]
  simp only [trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, vecMulVec, of_apply, smul_eq_mul, Fin.isValue]
  simp only [Fin.reduceEq, ite_true, ite_false]
  linear_combination ((u.ne ^ 2 - u.no ^ 2) ^ 3 *
    (3 * (u.axis 0 * u.axis 0 + u.axis 1 * u.axis 1 + u.axis 2 * u.axis 2) ^ 2 + 1) / 3) * ha'

theorem recDelta_eps : recDelta u.eps = u.ne ^ 2 - u.no ^ 2 := by
  rw [recDelta, trace_dev_sq, trace_dev_cube]
  by_cases h : u.ne ^ 2 - u.no ^ 2 = 0
  · rw [h]; simp
  · field_simp
    ring

theorem no_sq_ne_ne_sq (h : u.no ≠ u.ne) : u.ne ^ 2 - u.no ^ 2 ≠ 0 := by
  intro h0
  apply h
  have := u.no_pos; have := u.ne_pos
  nlinarith [sq_nonneg (u.no - u.ne)]

/-- **Isotropic + deviatoric inversion**: the closed-form maps recover `n_o²`, `n_e²` and (for a
birefringent crystal) the axis projector `a aᵀ` exactly. -/
theorem recover_uniaxial :
    recNo2 u.eps = u.no ^ 2 ∧ recNe2 u.eps = u.ne ^ 2 ∧
      (u.no ≠ u.ne → recAxisProj u.eps = vecMulVec u.axis u.axis) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [recNo2, iso_eps, recDelta_eps]; ring
  · rw [recNe2, iso_eps, recDelta_eps]; ring
  · rw [recAxisProj, recDelta_eps, dev_eps, smul_smul, inv_mul_cancel₀ (u.no_sq_ne_ne_sq h),
      one_smul, sub_add_cancel]

/-- A calcite-like witness: `n_o = 1`, `n_e = 2`, axis `e₃`. -/
def witness : Uniaxial where
  no := 1
  ne := 2
  axis := ![0, 0, 1]
  no_pos := one_pos
  ne_pos := two_pos
  axis_unit := by simp [dotProduct, Fin.sum_univ_three]

/-- Non-vacuity: the witness is genuinely birefringent, with two distinct squared indices
`{1, 4}` perpendicular to the axis. -/
theorem witness_modeSet : modeSet witness.eps ![1, 0, 0] = {1, 4} := by
  have hs : (![1, 0, 0] : V3) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have hp : (![1, 0, 0] : V3) ⬝ᵥ witness.axis = 0 := by
    simp [witness, dotProduct, Fin.sum_univ_three]
  rw [witness.uniaxial_modeSet hs, witness.extra_of_perp hp]
  norm_num [witness]

end Uniaxial

theorem trace_vecMulVec (x : V3) : (vecMulVec x x).trace = x ⬝ᵥ x := by
  simp [trace_fin_three, vecMulVec, dotProduct, Fin.sum_univ_three]

/-- The projector `a aᵀ` of a unit vector determines `a` up to sign. -/
theorem axis_of_proj {a b : V3} (ha : a ⬝ᵥ a = 1) (h : vecMulVec b b = vecMulVec a a) :
    b = a ∨ b = -a := by
  have hb : b ⬝ᵥ b = 1 := by rw [← trace_vecMulVec, h, trace_vecMulVec, ha]
  have h1 : a = (b ⬝ᵥ a) • b := by
    have := congrArg (· *ᵥ a) h
    simp only [vecMulVec_mulVec, ha, one_smul] at this
    exact this.symm
  have hc : (b ⬝ᵥ a) ^ 2 = 1 := by
    have := congrArg (fun v => v ⬝ᵥ v) h1
    simp only [smul_dotProduct, dotProduct_smul, hb, ha, smul_eq_mul, mul_one] at this
    rw [sq]; exact this.symm
  set c := b ⬝ᵥ a with hcdef
  have hb' : b = c • a := by rw [h1, smul_smul, ← sq, hc, one_smul]
  have hc' : (c - 1) * (c + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.1 hc' with h | h
  · left; rw [hb', sub_eq_zero.1 h, one_smul]
  · right; rw [hb', eq_neg_of_add_eq_zero_left h, neg_one_smul]

/-! ## Section 6: capstones -/

/-- **Birefringent crystal tomography (Fresnel-polynomial data).** Two uniaxial crystals with
the same normalized Fresnel polynomial along every unit direction have the same `n_o`, `n_e`, and
— when birefringent — the same optic axis up to sign. -/
theorem birefringent_crystal_tomography (u v : Uniaxial)
    (hdata : ∀ s : V3, s ⬝ᵥ s = 1 → ∀ t : ℝ,
      (fresnel u.eps t s).det * quadForm v.eps s = (fresnel v.eps t s).det * quadForm u.eps s) :
    u.no = v.no ∧ u.ne = v.ne ∧ (u.no ≠ u.ne → v.axis = u.axis ∨ v.axis = -u.axis) := by
  have hdu : 0 < u.eps.det := by
    have := u.uniaxial_fresnel_det u.axis_unit 0
    rw [fresnel_zero] at this
    rw [this, sub_zero, zero_mul, sub_zero]; have := u.no_pos; have := u.ne_pos; positivity
  have hdv : 0 < v.eps.det := by
    have := v.uniaxial_fresnel_det v.axis_unit 0
    rw [fresnel_zero] at this
    rw [this, sub_zero, zero_mul, sub_zero]; have := v.no_pos; have := v.ne_pos; positivity
  have he := biaxial_recovery u.eps_isSymm v.eps_isSymm hdu hdv hdata
  obtain ⟨u1, u2, u3⟩ := u.recover_uniaxial
  obtain ⟨v1, v2, v3⟩ := v.recover_uniaxial
  have hno : u.no ^ 2 = v.no ^ 2 := by rw [← u1, ← v1, he]
  have hne : u.ne ^ 2 = v.ne ^ 2 := by rw [← u2, ← v2, he]
  have hno' : u.no = v.no := by
    have := u.no_pos; have := v.no_pos; nlinarith [sq_nonneg (u.no - v.no)]
  have hne' : u.ne = v.ne := by
    have := u.ne_pos; have := v.ne_pos; nlinarith [sq_nonneg (u.ne - v.ne)]
  refine ⟨hno', hne', fun h => axis_of_proj u.axis_unit ?_⟩
  rw [← u3 h, ← v3 (hno' ▸ hne' ▸ h), he]

/-- The data are invariant under reversing the optic axis (so the sign is not recoverable). -/
theorem fresnelData_flip (u : Uniaxial) (s : V3) (t : ℝ) :
    (fresnel u.flip.eps t s).det = (fresnel u.eps t s).det ∧
      modeSet u.flip.eps s = modeSet u.eps s := by
  rw [u.eps_flip]; exact ⟨rfl, rfl⟩

/-- **Birefringent crystal tomography (unlabelled index sets).** If the sets of squared indices
`{n_o², n_e(s)²}` agree along every unit direction, then `n_o`, `n_e` agree and — when
birefringent — the axes agree up to sign. -/
theorem uniaxial_modeSet_tomography (u v : Uniaxial)
    (hdata : ∀ s : V3, s ⬝ᵥ s = 1 → modeSet u.eps s = modeSet v.eps s) :
    u.no = v.no ∧ u.ne = v.ne ∧ (u.no ≠ u.ne → v.axis = u.axis ∨ v.axis = -u.axis) := by
  have hset : ∀ s : V3, s ⬝ᵥ s = 1 →
      ({u.no ^ 2, u.extra s} : Set ℝ) = {v.no ^ 2, v.extra s} := fun s hs => by
    rw [← u.uniaxial_modeSet hs, ← v.uniaxial_modeSet hs]; exact hdata s hs
  -- ordinary indices: along `u`'s axis `u` has the single value `n_o(u)²`
  have hno2 : v.no ^ 2 = u.no ^ 2 := by
    have := hset u.axis u.axis_unit
    rw [u.extra_axis, Set.pair_eq_singleton] at this
    have hm : v.no ^ 2 ∈ ({u.no ^ 2} : Set ℝ) := by rw [this]; exact Set.mem_insert _ _
    exact hm
  -- extraordinary indices agree pointwise
  have hex : ∀ s : V3, s ⬝ᵥ s = 1 → u.extra s = v.extra s := by
    intro s hs
    have h := hset s hs
    rw [hno2] at h
    by_cases hc : u.extra s = u.no ^ 2
    · have hm : v.extra s ∈ ({u.no ^ 2, u.extra s} : Set ℝ) := by
        rw [h]; exact Set.mem_insert_of_mem _ rfl
      rw [hc, Set.pair_eq_singleton] at hm
      rw [hc, hm]
    · have hm : u.extra s ∈ ({u.no ^ 2, v.extra s} : Set ℝ) := by
        rw [← h]; exact Set.mem_insert_of_mem _ rfl
      rcases hm with hm | hm
      · exact absurd hm hc
      · exact hm
  -- hence `n_e(u)² · ε_v` and `n_e(v)² · ε_u` share their quadratic form
  have hq : ∀ s : V3, s ⬝ᵥ s = 1 →
      quadForm (u.ne ^ 2 • v.eps) s = quadForm (v.ne ^ 2 • u.eps) s := by
    intro s hs
    have h := hex s hs
    rw [u.extra_eq_quadForm hs, v.extra_eq_quadForm hs] at h
    have hqu : 0 < quadForm u.eps s := by rw [u.quadForm_eps hs]; exact u.denom_pos hs
    have hqv : 0 < quadForm v.eps s := by rw [v.quadForm_eps hs]; exact v.denom_pos hs
    have hno := (pow_pos u.no_pos 2).ne'
    rw [div_eq_div_iff hqu.ne' hqv.ne', hno2] at h
    rw [quadForm_smul_left, quadForm_smul_left]
    have h' : u.no ^ 2 * (u.ne ^ 2 * quadForm v.eps s) = u.no ^ 2 * (v.ne ^ 2 * quadForm u.eps s)
      := by linear_combination h
    exact mul_left_cancel₀ hno h'
  have hsym : ∀ (c : ℝ) (M : Mat3), M.IsSymm → (c • M).IsSymm := fun c M hM => by
    rw [IsSymm, transpose_smul, hM.eq]
  have heq := quadForm_ext (hsym _ _ v.eps_isSymm) (hsym _ _ u.eps_isSymm) hq
  -- traces: `n_e(u)² (2 n_o² + n_e(v)²) = n_e(v)² (2 n_o² + n_e(u)²)`
  have htr := congrArg (fun M => iso M) heq
  simp only [iso, trace_smul, smul_eq_mul] at htr
  have hiu := u.iso_eps
  have hiv := v.iso_eps
  simp only [iso] at hiu hiv
  have hne2 : u.ne ^ 2 = v.ne ^ 2 := by
    have hno := (pow_pos u.no_pos 2).ne'
    have : u.no ^ 2 * (u.ne ^ 2 - v.ne ^ 2) = 0 := by
      have e1 : u.eps.trace = 2 * u.no ^ 2 + u.ne ^ 2 := by linarith
      have e2 : v.eps.trace = 2 * v.no ^ 2 + v.ne ^ 2 := by linarith
      rw [e1, e2, hno2] at htr
      linear_combination (3 / 2 : ℝ) * htr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hno
    · exact sub_eq_zero.1 h
  have he : u.eps = v.eps := by
    rw [hne2] at heq
    exact (smul_right_injective _ (pow_pos v.ne_pos 2).ne' heq).symm
  obtain ⟨-, -, u3⟩ := u.recover_uniaxial
  obtain ⟨-, -, v3⟩ := v.recover_uniaxial
  have hno' : u.no = v.no := by
    have := u.no_pos; have := v.no_pos; nlinarith [sq_nonneg (u.no - v.no)]
  have hne' : u.ne = v.ne := by
    have := u.ne_pos; have := v.ne_pos; nlinarith [sq_nonneg (u.ne - v.ne)]
  refine ⟨hno', hne', fun h => axis_of_proj u.axis_unit ?_⟩
  rw [← u3 h, ← v3 (hno' ▸ hne' ▸ h), he]

/-- **Voxel-wise tomography of a crystal field.** If a field of uniaxial crystals `x ↦ u x`
produces the same unlabelled index sets as `x ↦ v x` at every point and unit direction, the two
fields have the same indices everywhere and the same optic axes up to a pointwise sign. -/
theorem pointwise_tomography {X : Type*} (u v : X → Uniaxial)
    (hdata : ∀ x, ∀ s : V3, s ⬝ᵥ s = 1 → modeSet (u x).eps s = modeSet (v x).eps s) (x : X) :
    (u x).no = (v x).no ∧ (u x).ne = (v x).ne ∧
      ((u x).no ≠ (u x).ne → (v x).axis = (u x).axis ∨ (v x).axis = -(u x).axis) :=
  uniaxial_modeSet_tomography (u x) (v x) (hdata x)

end MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D
