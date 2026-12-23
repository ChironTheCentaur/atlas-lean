/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeReflection
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ReflectionSpace

/-!
# The free Ising state as a reflection-positive family in `L²`

Feeds lattice reflection positivity into the reflection space of `ReflectionSpace` (Z. Qiu,
arXiv:2612.26587, Section `sec:rp`). For a probability measure `μ` on configurations, a continuous
measure-preserving map `Θ` and a set of sites `S`, `halfL2 μ S` is the `L²(μ)` closure of the
bounded continuous complex functions of the spins in `S`. If `𝔼[F(Θω) F(ω)] ≥ 0` for every *real*
bounded continuous `F` of the spins in `S`, the reflection `A ↦ A ∘ Θ` of `L²(μ)` (`reflL2`) is
reflection positive (`IsRP`) on `halfL2 μ S` (`isRP_halfL2_of_real`).

For a site reflection `R` and the free state `freeState d β h` this gives `isRP_freeState`
(any `β`, `h`, the plane through the origin).

Main results:
* `halfBCF S`, `halfL2 μ S`;
* `isRP_halfL2_of_real`;
* `SiteReflection.isRP_freeState`.

The positive side `halfL2` contains every bounded continuous function of the closed-half spins;
whether it is all of `L²` of the closed-half σ-algebra is not proved here.
-/

@[expose] public section

open MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate

namespace StatMech

namespace Ising

namespace Scaling

namespace LatticeReflection

open StatMech.Lattice StatMech.Ising.Scaling.ReflectionSemigroup

variable {d : ℕ}

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Bounded continuous complex functions of the spins in `S`. -/
def halfBCF (S : Set (Site d)) : Submodule ℂ (ConfigSpace (Site d) →ᵇ ℂ) where
  carrier := {F | DependsOn S F}
  add_mem' {F G} hF hG ω ω' h := by
    simp only [FunLike.coe_add, Pi.add_apply, hF ω ω' h, hG ω ω' h]
  zero_mem' _ _ _ := rfl
  smul_mem' c F hF ω ω' h := by
    simp only [FunLike.coe_smul, Pi.smul_apply, hF ω ω' h]

/-- The `L²(μ)` closure of `halfBCF S`. -/
noncomputable def halfL2 (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    (S : Set (Site d)) : Submodule ℂ (Lp ℂ 2 μ) :=
  ((halfBCF S).map (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ).toLinearMap).topologicalClosure

/-- The real part of a bounded continuous complex function, as a bounded continuous function. -/
noncomputable def reBCF (F : ConfigSpace (Site d) →ᵇ ℂ) : ConfigSpace (Site d) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun ω => (F ω).re, Complex.continuous_re.comp F.continuous⟩

/-- The imaginary part of a bounded continuous complex function. -/
noncomputable def imBCF (F : ConfigSpace (Site d) →ᵇ ℂ) : ConfigSpace (Site d) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun ω => (F ω).im, Complex.continuous_im.comp F.continuous⟩

section General

variable (μ : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure μ]
  {Θ : ConfigSpace (Site d) → ConfigSpace (Site d)} (hΘc : Continuous Θ)
  (hΘ : MeasurePreserving Θ μ μ) (S : Set (Site d))

/-- The bounded continuous function `ω ↦ F (Θ ω) * F ω`. -/
noncomputable def pairing (F : ConfigSpace (Site d) →ᵇ ℝ) : ConfigSpace (Site d) →ᵇ ℝ :=
  F.compContinuous ⟨Θ, hΘc⟩ * F

include hΘc in
/-- Real reflection positivity gives complex reflection positivity for one function. -/
theorem re_integral_conj_nonneg_of_real
    (hreal : ∀ F : ConfigSpace (Site d) →ᵇ ℝ, DependsOn S F → 0 ≤ ∫ ω, F (Θ ω) * F ω ∂μ)
    (F : ConfigSpace (Site d) →ᵇ ℂ) (hF : DependsOn S F) :
    0 ≤ (∫ ω, conj (F (Θ ω)) * F ω ∂μ).re := by
  have hint : Integrable (fun ω => conj (F (Θ ω)) * F ω) μ := by
    refine (BoundedContinuousFunction.integrable μ
      (BoundedContinuousFunction.mkOfCompact ⟨fun ω => conj (F (Θ ω)) * F ω, ?_⟩))
    exact ((Complex.continuous_conj.comp (F.continuous.comp hΘc)).mul F.continuous)
  change 0 ≤ RCLike.re (∫ ω, conj (F (Θ ω)) * F ω ∂μ)
  rw [← integral_re hint]
  have hre : ∀ ω, (conj (F (Θ ω)) * F ω).re =
      pairing hΘc (reBCF F) ω + pairing hΘc (imBCF F) ω := by
    intro ω
    simp [pairing, reBCF, imBCF, Complex.mul_re]
  have hcongr : ∫ ω, RCLike.re (conj (F (Θ ω)) * F ω) ∂μ =
      ∫ ω, (pairing hΘc (reBCF F) ω + pairing hΘc (imBCF F) ω) ∂μ :=
    integral_congr_ae (ae_of_all _ (fun ω => hre ω))
  rw [hcongr]
  have hdre : DependsOn S (reBCF F) := fun ω ω' hω => by simp [reBCF, hF ω ω' hω]
  have hdim : DependsOn S (imBCF F) := fun ω ω' hω => by simp [imBCF, hF ω ω' hω]
  rw [integral_add ((pairing hΘc (reBCF F)).integrable μ) ((pairing hΘc (imBCF F)).integrable μ)]
  exact add_nonneg (hreal _ hdre) (hreal _ hdim)

include hΘc in
/-- **Reflection positivity in `L²`** from real reflection positivity on bounded continuous
functions of the spins in `S`. -/
theorem isRP_halfL2_of_real
    (hreal : ∀ F : ConfigSpace (Site d) →ᵇ ℝ, DependsOn S F → 0 ≤ ∫ ω, F (Θ ω) * F ω ∂μ) :
    IsRP (reflL2 Θ hΘ) (halfL2 μ S) := by
  have hclosed : IsClosed {a : Lp ℂ 2 μ | 0 ≤ (⟪reflL2 Θ hΘ a, a⟫).re} :=
    isClosed_le continuous_const
      (Complex.continuous_re.comp ((reflL2 Θ hΘ).continuous.inner continuous_id))
  intro a ha
  refine (closure_minimal (fun b hb => ?_) hclosed) ha
  obtain ⟨F, hF, rfl⟩ := hb
  change 0 ≤ (⟪reflL2 Θ hΘ (F.toLp 2 μ ℂ), F.toLp 2 μ ℂ⟫).re
  rw [inner_reflL2]
  have h1 := BoundedContinuousFunction.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) ℂ F
  have h2 := Lp.coeFn_compMeasurePreserving (F.toLp 2 μ ℂ) hΘ
  have h3 : (fun ω => conj ((reflL2 Θ hΘ (F.toLp 2 μ ℂ) : ConfigSpace (Site d) → ℂ) ω) *
      (F.toLp 2 μ ℂ : ConfigSpace (Site d) → ℂ) ω) =ᵐ[μ] fun ω => conj (F (Θ ω)) * F ω := by
    have h1' := hΘ.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h1, h2, h1'] with ω e1 e2 e3
    change conj ((Lp.compMeasurePreserving Θ hΘ (F.toLp 2 μ ℂ) : ConfigSpace (Site d) → ℂ) ω) *
      _ = _
    simp only [Function.comp_apply] at e3
    simp only [e2, Function.comp_apply, e3, e1]
  rw [integral_congr_ae h3]
  exact re_integral_conj_nonneg_of_real μ hΘc S hreal F hF

end General

namespace SiteReflection

variable (R : SiteReflection d)

/-- The reflection of `L²(freeState)`. -/
noncomputable def reflFree (β h : ℝ) :
    Lp ℂ 2 (freeState d β h : Measure (ConfigSpace (Site d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (freeState d β h : Measure (ConfigSpace (Site d))) :=
  reflL2 R.act (R.measurePreserving_act β h)

theorem reflFree_reflFree (β h : ℝ)
    (f : Lp ℂ 2 (freeState d β h : Measure (ConfigSpace (Site d)))) :
    R.reflFree β h (R.reflFree β h f) = f :=
  reflL2_reflL2 _ _ (fun ω => R.act_act ω) f

/-- **Reflection positivity of the free state in `L²`** across a site plane through the origin,
every `β`, `h`: `reflL2` of the site reflection is reflection positive on the `L²` closure of the
bounded continuous functions of the closed half `{ℓ ≥ 0}`. -/
theorem isRP_freeState (β h : ℝ) :
    IsRP (R.reflFree β h) (halfL2 (freeState d β h : Measure (ConfigSpace (Site d)))
      {x | 0 ≤ R.ℓ x}) :=
  isRP_halfL2_of_real _ R.continuous_act _ _
    (fun F hF => R.freeState_refl_nonneg β h F hF)

end SiteReflection

end LatticeReflection

end Scaling

end Ising

end StatMech
