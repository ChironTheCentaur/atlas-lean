/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchFactorFeed3D

/-!
# The tensor entries from three `Cmp` pairs (K2B-4c, step 3, part q)

`LaunchFactorFeed3D.rel_tensor` asks for three `Rel` pairs with COMMON constants. The launch
coordinates come as `Cmp` pairs with their own constants (`LaunchCoordJoint3D.joint_coord_cmps`).
`rel_tensor_of_cmps` turns three `Cmp` pairs into the tensor entries directly, with the sums of
the three constant sets as the common constants (each `Rel.of_cmp`, then `Rel.mono`).
-/

@[expose] public section

noncomputable section

open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)
open MathlibExt.Analysis.Scattering.LaunchFactorFeed3D (rel_tensor)

namespace MathlibExt.Analysis.Scattering.LaunchTensorJoint3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Tensor entries from three `Cmp` pairs.** With `η = Σηᵢ`, `η′ = Ση′ᵢ`, `B = ΣBᵢ`, `L = ΣLᵢ`
and `G = B + η + 1`, every entry of `kernelTensorVec` is a `Rel` pair with envelope `2G²`,
error `2η`, derivative error `2(η(L + η′) + η′)` and derivative size `2(L + η′)`. -/
theorem rel_tensor_of_cmps {v₁ v₀ w₁ w₀ z₁ z₀ : X → ℝ} {v₁' v₀' w₁' w₀' z₁' z₀' : X →L[ℝ] ℝ}
    {p : X} {ηv ηv' Bv Lv ηw ηw' Bw Lw ηz ηz' Bz Lz : ℝ}
    (hv : Cmp v₁ v₀ v₁' v₀' p ηv ηv' Bv Lv) (hw : Cmp w₁ w₀ w₁' w₀' p ηw ηw' Bw Lw)
    (hz : Cmp z₁ z₀ z₁' z₀' p ηz ηz' Bz Lz) (i : Fin 6) :
    let η := ηv + ηw + ηz
    let η' := ηv' + ηw' + ηz'
    let G := (Bv + Bw + Bz) + η + 1
    let L := (Lv + Lw + Lz) + η'
    ∃ D₁ D₀ : X →L[ℝ] ℝ,
      Rel (fun y => kernelTensorVec (v₁ y) (w₁ y) (z₁ y) i)
        (fun y => kernelTensorVec (v₀ y) (w₀ y) (z₀ y) i) D₁ D₀ p
        (2 * (G * G)) (η + η) (η * L + η' + η * L + η') (L + L) := by
  intro η η' G L
  have a1 := hv.eta_nonneg; have a2 := hv.eta'_nonneg; have a3 := hv.B_nonneg
  have a4 := hv.L_nonneg
  have b1 := hw.eta_nonneg; have b2 := hw.eta'_nonneg; have b3 := hw.B_nonneg
  have b4 := hw.L_nonneg
  have c1 := hz.eta_nonneg; have c2 := hz.eta'_nonneg; have c3 := hz.B_nonneg
  have c4 := hz.L_nonneg
  have e0 : 0 ≤ η := by positivity
  have e0' : 0 ≤ η' := by positivity
  have l0 : 0 ≤ L := by positivity
  have rv := (Rel.of_cmp hv).mono (G₁ := G) (η₁ := η) (η₁' := η') (L₁ := L)
    (by simp only [G, η]; linarith) (by simp only [η]; linarith) (by simp only [η']; linarith)
    (by simp only [L, η']; linarith) e0 e0' l0
  have rw' := (Rel.of_cmp hw).mono (G₁ := G) (η₁ := η) (η₁' := η') (L₁ := L)
    (by simp only [G, η]; linarith) (by simp only [η]; linarith) (by simp only [η']; linarith)
    (by simp only [L, η']; linarith) e0 e0' l0
  have rz := (Rel.of_cmp hz).mono (G₁ := G) (η₁ := η) (η₁' := η') (L₁ := L)
    (by simp only [G, η]; linarith) (by simp only [η]; linarith) (by simp only [η']; linarith)
    (by simp only [L, η']; linarith) e0 e0' l0
  exact rel_tensor e0 e0' l0 rv rw' rz i

end MathlibExt.Analysis.Scattering.LaunchTensorJoint3D
