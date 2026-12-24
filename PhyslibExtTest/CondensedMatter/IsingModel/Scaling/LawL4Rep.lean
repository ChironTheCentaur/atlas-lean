/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawL4Rep
public import Mathlib

/-!
# Tests for `Scaling.LawL4Rep`

Non-vacuity: the bridge `exists_rep_offsetCoeff` applies on a concrete probability space (a Dirac
mass, the whole `L²` as `V`, the identity reflection), and `incl42` is a contraction there.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawL4Rep

open MeasureTheory StatMech.Ising.Scaling.LawL4 StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.OddOrder UniformSpace

local notation "μ₀" => (Measure.dirac (0 : ℕ))

instance factTop : Fact ((∀ x, (LinearIsometry.id : Lp ℂ 2 μ₀ →ₗᵢ[ℂ] Lp ℂ 2 μ₀)
    ((LinearIsometry.id : Lp ℂ 2 μ₀ →ₗᵢ[ℂ] Lp ℂ 2 μ₀) x) = x) ∧
    IsRP (LinearIsometry.id : Lp ℂ 2 μ₀ →ₗᵢ[ℂ] Lp ℂ 2 μ₀) ⊤) :=
  ⟨⟨fun _ => rfl, fun a _ => by
    simpa using (inner_self_nonneg (𝕜 := ℂ) (x := a))⟩⟩

/-- `incl42` is a contraction on a concrete probability space. -/
example (f : Lp ℂ 4 μ₀) : ‖incl42 f‖ ≤ ‖f‖ := by
  have := (incl42 (μ := μ₀)).le_opNorm f
  have h1 : ‖(incl42 : Lp ℂ 4 μ₀ →L[ℂ] Lp ℂ 2 μ₀)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  nlinarith [norm_nonneg f]

/-- Non-vacuity of the bridge: with the zero variable every hypothesis holds. -/
example (q : ℤ × ℤ) :
    ∃ Wq : OSVec (LinearIsometry.id : Lp ℂ 2 μ₀ →ₗᵢ[ℂ] Lp ℂ 2 μ₀) ⊤,
      (Wq : Completion (OSVec (LinearIsometry.id : Lp ℂ 2 μ₀ →ₗᵢ[ℂ] Lp ℂ 2 μ₀) ⊤)) =
        offsetCoeff (fun _ => 1) (fun _ _ => 0) q 0 ∧
      (Wq.vec : ℕ → ℂ) =ᵐ[μ₀] ((coeffE (fun _ => 1) (fun _ => (0 : Lp ℂ 4 μ₀)) q :
        Lp ℂ 4 μ₀) : ℕ → ℂ) ∧ MemLp (Wq.vec : ℕ → ℂ) 4 μ₀ ∧
      eLpNorm (Wq.vec : ℕ → ℂ) 4 μ₀ =
        ENNReal.ofReal ‖coeffE (fun _ => 1) (fun _ => (0 : Lp ℂ 4 μ₀)) q‖ :=
  exists_rep_offsetCoeff (R := LinearIsometry.id) (V := ⊤) (μ := μ₀)
    (by simp) (by simp; exact continuous_const) (fun _ _ => Submodule.mem_top)
    (fun _ _ _ => (Completion.coe_zero).symm.trans (congrArg _ (OSVec.ext' (by simp; rfl)))) q

/--
info: 'StatMech.Ising.Scaling.LawL4.norm_coeffE_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_coeffE_le

/--
info: 'StatMech.Ising.Scaling.LawL4.hasSum_coeffE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_coeffE

/--
info: 'StatMech.Ising.Scaling.LawL4.coeffE_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coeffE_map

/--
info: 'StatMech.Ising.Scaling.LawL4.eLpNorm_incl42' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_incl42

/--
info: 'StatMech.Ising.Scaling.LawL4.exists_rep_offsetCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_rep_offsetCoeff

/--
info: 'StatMech.Ising.Scaling.LawL4.hrep_of_derivs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hrep_of_derivs

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawL4Rep
