/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CottonConformalComponents3D
public import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightSmooth3D

/-!
# Conformal invariance of the 3D Cotton tensor (AH83, rung N4)

For `g' = u g` with `u v = 1` (`Metric3.conformal`), over any differential `ℝ`-algebra with
commuting derivations and symmetric `g`:

* `cotton32_conformal`: `C(g') = C(g)` (Cotton tensor with lower indices);
* `cy64_conformal`: the densitized Cotton–York tensor scales by `u`;
* `det_cyAt_conformal`: `det CY(g') = u(p)³ det CY(g)` at every point;
* `cottonDetConformal`: the statement `CottonDetConformal` used by the necessity assembly;
* `nil_smooth_not_isLCW`: the Nil metric has no smooth limiting Carleman weight on `ℝ³`
  (unconditional; [AFGR] Thm 5.3).

The per-component computations are in `CottonConformalRicci3D` (Christoffel symbols, Ricci) and
`CurvatureDecomposition3D` (3D Weyl = 0, Schouten) and `CottonConformalComponents3D`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The Cotton tensor is antisymmetric in its first two indices. -/
theorem cotton32_antisym (M : Metric3 R) (i j k : Fin 3) :
    cotton32 M i j k = -cotton32 M j i k := by
  simp only [cotton32]; ring

/-- **Conformal invariance of the 3D Cotton tensor** (lower indices): for `g' = u g` with
`u v = 1`, `C(g') = C(g)`. -/
theorem cotton32_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (i j k : Fin 3) :
    cotton32 (M.conformal u v huv) i j k = cotton32 M i j k := by
  have h01 := cotton32_conformal_01 M hd hg u v huv k
  have h02 := cotton32_conformal_02 M hd hg u v huv k
  have h12 := cotton32_conformal_12 M hd hg u v huv k
  fin_cases i <;> fin_cases j
  · simp only [cotton32, sub_self]
  · exact h01
  · exact h02
  · rw [cotton32_antisym, cotton32_antisym M]; exact congrArg _ h01
  · simp only [cotton32, sub_self]
  · exact h12
  · rw [cotton32_antisym, cotton32_antisym M]; exact congrArg _ h02
  · rw [cotton32_antisym, cotton32_antisym M]; exact congrArg _ h12
  · simp only [cotton32, sub_self]

/-- The densitized Cotton–York tensor scales by `u` under `g ↦ u g`. -/
theorem cy64_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (i j : Fin 3) :
    cy64 (M.conformal u v huv) i j = u * cy64 M i j := by
  simp only [cy64, cotton32_conformal M hd hg u v huv, Metric3.conformal_g, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- `det CY(u g) = u(p)³ det CY(g)` at every point `p`. -/
theorem det_cyAt_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (ev : R →ₐ[ℝ] ℝ) :
    (cyAt (M.conformal u v huv) ev).det = ev u ^ 3 * (cyAt M ev).det := by
  have h : cyAt (M.conformal u v huv) ev = ev u • cyAt M ev := by
    ext i j
    simp only [cyAt, Matrix.of_apply, cy64_conformal M hd hg u v huv, map_mul, Matrix.smul_apply,
      smul_eq_mul]
  rw [h, Matrix.det_smul, Fintype.card_fin]

/-- `det CY = 0` at a point transfers from `u g` back to `g`. -/
theorem det_cyAt_eq_zero_of_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (u v : R) (huv : u * v = 1) (ev : R →ₐ[ℝ] ℝ)
    (h : (cyAt (M.conformal u v huv) ev).det = 0) : (cyAt M ev).det = 0 := by
  rw [det_cyAt_conformal M hd hg u v huv ev] at h
  have hu : ev u ≠ 0 := by
    intro h0
    have h1 := congrArg ev huv
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hu)

/-- **Rung N4 of the AH83 necessity proof**: the statement `CottonDetConformal` agreed with
`LimitingCarlemanWeightNecessity3D`, for every metric with commuting derivations and symmetric
`g`. -/
theorem cottonDetConformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) :
    CottonDetConformal M := by
  intro M' u v huv hdd hgg hgi ev h
  have hM : M' = M.conformal u v huv := by
    obtain ⟨d', g', gi', _⟩ := M'
    simp only at hdd hgg hgi
    subst hdd
    have e1 : g' = u • M.g := Matrix.ext fun i j => by rw [hgg]; rfl
    have e2 : gi' = v • M.ginv := Matrix.ext fun i j => by rw [hgi]; rfl
    subst e1 e2
    rfl
  subst hM
  exact det_cyAt_eq_zero_of_conformal M hd hg u v huv ev h

/-- **The Nil metric admits no smooth limiting Carleman weight on `ℝ³`**, unconditionally:
`nil_smooth_not_isLCW_of_cotton` with rung N4 discharged by `cottonDetConformal`. -/
theorem nil_smooth_not_isLCW (f : C3) : ¬ IsLCW (nilOn smoothCoord) f :=
  nil_smooth_not_isLCW_of_cotton
    (cottonDetConformal _ (fun i j x => dC_comm i j x) (nilOn_gSymm _)) f

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
