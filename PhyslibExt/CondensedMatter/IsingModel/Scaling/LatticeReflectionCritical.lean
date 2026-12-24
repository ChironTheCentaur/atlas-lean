/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeReflectionL2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.FreeFKMixingAndNoPercolation

/-!
# Reflection positivity of the critical free state at every integer site plane

At `β = β_c(d)`, `d ≥ 3`, `h = 0`, the free state is translation invariant as a measure
(`freeState_map_shift_at_betaC`, from the spin-product statement
`freeState_spinProd_shift_eq_at_betaC` and `probabilityMeasure_eq_of_integral_spinProd_eq`).
Conjugating a site reflection `R` (mirror `{ℓ = 0}` through the origin) by the translation by `a`
gives the reflection `θ_a x = θ(x - a) + a` in the mirror `{ℓ(x - a) = 0}`. For the coordinate and
face-diagonal reflections and `a = k e_i` these are all the integer site planes `x_i = k`,
`x_i - x_j = k`, `x_i + x_j = k` that Z. Qiu (arXiv:2612.26587, Proposition `prop:transfer`)
assumes: "stationary, cubic invariant, and reflection positive in all lattice site planes of the
indicated directions".

Main results (all at `β_c(d)`, `d ≥ 3`, zero field):
* `freeState_map_shift_at_betaC`, `measurePreserving_shift_at_betaC`;
* `SiteReflection.measurePreserving_actAt`: the free state is invariant under `θ_a`;
* `SiteReflection.freeState_reflAt_nonneg`: `0 ≤ 𝔼[F(θ_a ω) F(ω)]` for bounded continuous `F` of
  the spins in `{ℓ(x - a) ≥ 0}`;
* `SiteReflection.isRP_critical`: the same as `IsRP` in `L²`, ready for `ReflectionSpace`.
-/

@[expose] public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace StatMech

namespace Ising

namespace Scaling

namespace LatticeReflection

open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising.Scaling.ReflectionSemigroup

variable {d : ℕ}

/-- The critical free state `freeState d β_c 0` as a measure. -/
noncomputable abbrev critFree (d : ℕ) : Measure (ConfigSpace (Site d)) :=
  (freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))

/-- The critical free state is translation invariant. -/
theorem freeState_map_shift_at_betaC (hd : 2 < d) (g : Multiplicative (Site d)) :
    (critFree d).map (shift g) = critFree d := by
  have hm := measurable_shift (E := Site d) g
  refine probabilityMeasure_eq_of_integral_spinProd_eq _ _ (fun A => ?_)
  rw [integral_map hm.aemeasurable (continuous_spinProd A).aestronglyMeasurable]
  exact Criticality.freeState_spinProd_shift_eq_at_betaC hd g A

theorem measurePreserving_shift_at_betaC (hd : 2 < d) (g : Multiplicative (Site d)) :
    MeasurePreserving (shift g) (critFree d) (critFree d) :=
  ⟨measurable_shift g, freeState_map_shift_at_betaC hd g⟩

lemma continuous_shift (g : Multiplicative (Site d)) :
    Continuous (shift g : ConfigSpace (Site d) → ConfigSpace (Site d)) :=
  continuous_pi fun _ => continuous_apply _

lemma ofAdd_inv_smul (a x : Site d) : (Multiplicative.ofAdd a)⁻¹ • x = x - a := by
  funext i
  change Multiplicative.toAdd (Multiplicative.ofAdd a)⁻¹ i + x i = x i - a i
  rw [← ofAdd_neg, toAdd_ofAdd]; simp only [Pi.neg_apply]; ring

lemma ofAdd_smul (a x : Site d) : (Multiplicative.ofAdd a) • x = a + x := rfl

namespace SiteReflection

variable (R : SiteReflection d)

/-- The reflection in the translated mirror `{ℓ(x - a) = 0}`: `ω ↦ ω ∘ θ_a`,
`θ_a x = θ(x - a) + a`. -/
def actAt (a : Site d) (ω : ConfigSpace (Site d)) : ConfigSpace (Site d) :=
  fun x => ω (R.θ (x - a) + a)

lemma actAt_eq (a : Site d) (ω : ConfigSpace (Site d)) :
    R.actAt a ω =
      shift (Multiplicative.ofAdd a) (R.act (shift (Multiplicative.ofAdd a)⁻¹ ω)) := by
  funext x
  simp only [actAt, shift_apply, act_apply, ofAdd_inv_smul, inv_inv, ofAdd_smul, add_comm]

lemma actAt_shift (a : Site d) (ω : ConfigSpace (Site d)) :
    R.actAt a (shift (Multiplicative.ofAdd a) ω) = shift (Multiplicative.ofAdd a) (R.act ω) := by
  funext x
  simp only [actAt, shift_apply, ofAdd_inv_smul, act_apply, add_sub_cancel_right]

lemma continuous_actAt (a : Site d) : Continuous (R.actAt a) :=
  continuous_pi fun _ => continuous_apply _

lemma actAt_actAt (a : Site d) (ω : ConfigSpace (Site d)) : R.actAt a (R.actAt a ω) = ω := by
  funext x; simp [actAt, R.invol]

theorem measurePreserving_actAt (hd : 2 < d) (a : Site d) :
    MeasurePreserving (R.actAt a) (critFree d) (critFree d) := by
  have h1 := measurePreserving_shift_at_betaC hd (Multiplicative.ofAdd a)
  have h2 := measurePreserving_shift_at_betaC hd (Multiplicative.ofAdd a)⁻¹
  have h3 := R.measurePreserving_act (Ising.betaC d) 0
  have := h1.comp (h3.comp h2)
  convert this using 1
  funext ω; exact R.actAt_eq a ω

/-- **Reflection positivity of the critical free state** in the translated site plane
`{ℓ(x - a) = 0}`. -/
theorem freeState_reflAt_nonneg (hd : 2 < d) (a : Site d) (F : ConfigSpace (Site d) →ᵇ ℝ)
    (hF : DependsOn {x | 0 ≤ R.ℓ (x - a)} F) :
    0 ≤ ∫ ω, F (R.actAt a ω) * F ω ∂(critFree d) := by
  set g := Multiplicative.ofAdd a
  have hm := measurable_shift (E := Site d) g
  have hcont : Continuous (fun ω => F (R.actAt a ω) * F ω) :=
    (F.continuous.comp (R.continuous_actAt a)).mul F.continuous
  rw [← freeState_map_shift_at_betaC hd g, integral_map hm.aemeasurable
    hcont.aestronglyMeasurable]
  let G : ConfigSpace (Site d) →ᵇ ℝ := F.compContinuous ⟨shift g, continuous_shift g⟩
  have hG : R.DependsOnHalf G := by
    intro ω ω' hω
    change F (shift g ω) = F (shift g ω')
    refine hF _ _ (fun x hx => ?_)
    simp only [shift_apply, g, ofAdd_inv_smul]
    exact hω (x - a) hx
  have := R.freeState_refl_nonneg (Ising.betaC d) 0 G hG
  simp only [g, R.actAt_shift]
  exact this

/-- **Reflection positivity of the critical free state in `L²`** in the translated site plane
`{ℓ(x - a) = 0}`, ready for `ReflectionSpace.OSVec`. -/
theorem isRP_critical (hd : 2 < d) (a : Site d) :
    IsRP (reflL2 (R.actAt a) (R.measurePreserving_actAt hd a))
      (halfL2 (critFree d) {x | 0 ≤ R.ℓ (x - a)}) :=
  isRP_halfL2_of_real _ (R.continuous_actAt a) _ _
    (fun F hF => R.freeState_reflAt_nonneg hd a F hF)

theorem reflL2_actAt_involutive (hd : 2 < d) (a : Site d) (f : Lp ℂ 2 (critFree d)) :
    reflL2 (R.actAt a) (R.measurePreserving_actAt hd a)
      (reflL2 (R.actAt a) (R.measurePreserving_actAt hd a) f) = f :=
  reflL2_reflL2 _ _ (fun ω => R.actAt_actAt a ω) f

end SiteReflection

end LatticeReflection

end Scaling

end Ising

end StatMech
