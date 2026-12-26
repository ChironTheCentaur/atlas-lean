/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellAssembly3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellPolar3D

/-!
# Theorem K: log stability of the Kerr coefficient for Maxwell's equations on a cube

`∇×∇×E − k²E + q(x)|E|²E = 0` on `Q = (0,π)³`, `k² ∈ ℤ + ½`, `q ∈ 𝒦(a, M)` real, supported in
`[a, π − a]³`, data = tangential traces of `∇×E` for small `C⁴` Maxwell data (`KDataClose`):
`‖q − q′‖_{L²(Q)} ≤ C (log 1/δ)⁻⁴` with `C = √(1 + 36M²)(40π)⁴`.

The assembly (`kerrStabThmK_of_PK`, rung R5) takes Lemma P_K as `KerrPKInput`; that input is
`lemmaPK` (rungs R2 Part C and R3b). This file joins them.
-/

@[expose] public section

noncomputable section

open Real

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-- Lemma P_K in the form the assembly takes it. -/
theorem kerrPKInput_holds {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ} (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) : KerrPKInput a M k :=
  KerrMaxwellForward3D.lemmaPK ha ha2 M hk hk2

/-- **Theorem K.** The frozen statement `KerrStabThmK` (R0), with `C = √(1+36M²)(40π)⁴`. -/
theorem kerrStabThmK : KerrStabThmK :=
  kerrStabThmK_of_PK fun _ ha ha2 M _ _ hk hk2 => kerrPKInput_holds ha ha2 M hk hk2

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
