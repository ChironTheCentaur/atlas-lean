/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvatureDecomposition3D

/-!
# Conformal invariance of the 3D Cotton tensor (AH83, rung N4)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- `g^{ab} g_ab = 3`. -/
theorem trace_ginv_g (M : Metric3 R) (hg : M.GSymm) : ∑ a, ∑ b, M.ginv a b * M.g a b = 3 := by
  simp only [Fin.sum_univ_three]
  linear_combination rhoT_diag M 0 + rhoT_diag M 1 + rhoT_diag M 2 + M.ginv 0 1 * hg 0 1
    + M.ginv 0 2 * hg 0 2 + M.ginv 1 0 * hg 1 0 + M.ginv 1 2 * hg 1 2 + M.ginv 2 0 * hg 2 0
    + M.ginv 2 1 * hg 2 1

/-- **Scalar curvature of `u g`** (4-scaled): `v (scal4 - 4 v (2Δu) + 6 v² |du|²)`. -/
theorem scal4_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) :
    scal4 (M.conformal u v huv) = v * (scal4 M - 4 * v * lap2 M u + 6 * (v * v) * gradSq M u) := by
  have htr := trace_ginv_g M hg
  have hscal : scal4 M = ∑ a, ∑ b, M.ginv a b * ric4 M a b := rfl
  have hlap : lap2 M u = ∑ a, ∑ b, M.ginv a b * hess2 M u a b := rfl
  have hgrad : gradSq M u = ∑ a, ∑ b, M.ginv a b * M.d a u * M.d b u := rfl
  simp only [Fin.sum_univ_three] at htr hscal hlap hgrad
  simp only [scal4, Metric3.conformal_ginv, ric4_conformal M hd hg u v huv, Fin.sum_univ_three]
  linear_combination (-v) * hscal + (v * v) * hlap - 3 * (v * v * v) * hgrad -
    (v * (v * lap2 M u - v * v * gradSq M u)) * htr

/-- The change of the (16-scaled) Schouten tensor under `g ↦ u g`:
`-4 v (2∇²u) + 12 v² du⊗du - 2 v² |du|² g`. -/
def schA (M : Metric3 R) (u v : R) (j k : Fin 3) : R :=
  -4 * v * hess2 M u j k + 12 * (v * v) * (M.d j u * M.d k u) - 2 * (v * v) * gradSq M u * M.g j k

/-- **Schouten tensor of `u g`**: `S' = S + schA`. -/
theorem sch16_conformal (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (j k : Fin 3) :
    sch16 (M.conformal u v huv) j k = sch16 M j k + schA M u v j k := by
  simp only [sch16, schA, Metric3.conformal_g, ric4_conformal M hd hg u v huv,
    scal4_conformal M hd hg u v huv]
  linear_combination (-(scal4 M - 4 * v * lap2 M u + 6 * (v * v) * gradSq M u) * M.g j k) * huv

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
