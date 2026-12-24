/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepKernelRegular
public import Mathlib

/-!
# Tests for `Scaling.LawSepKernelRegular`

Axiom audit of the headlines (standard axioms only) and the pinned statement of the headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepKernelRegular

open Set StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_bump_sepBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_bump_sepBox

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_mul_of_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_mul_of_tsupport

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_cfg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_cfg

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.kerConv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kerConv_eq

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_kerConv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_kerConv

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.mem_of_kerConv_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mem_of_kerConv_ne

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_quadShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_quadShift

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.torusCoeff_bound_of_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms torusCoeff_bound_of_joint

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.outerKernelRegular_of_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms outerKernelRegular_of_translate

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.mem_sepBox_of_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mem_sepBox_of_block

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.outerKernelRegular_of_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms outerKernelRegular_of_block

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.IsSepDensity.eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsSepDensity.eqOn

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiffOn_of_isSepDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiffOn_of_isSepDensity

/-- Pinned statement of the headline: the hypotheses and conclusion, verbatim. -/
example {d k₁ k₂ k₃ : ℕ} {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 8 χ)
    {c : ℝ} (hc : c < 2) (hχs : ∀ A, χ A ≠ 0 → A ∈ Icc (-c) c ×ˢ Icc (-c) c)
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : ContDiffOn ℝ 8 S (sepSet d _))
    {δ R : ℝ} (hδ : 0 < δ)
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    (hG0m : ∀ i, Continuous (G0m i)) (hG0p : ∀ i, Continuous (G0p i))
    {τm τp : ℝ × ℝ → Fin d → ℝ} (hτm : ContDiff ℝ 8 τm) (hτp : ContDiff ℝ 8 τp)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    (hGm : ∀ A i y, Gm A i y = G0m i (y + τm A)) (hGp : ∀ A i y, Gp A i y = G0p i (y + τp A))
    {μ : (Fin k₂ → Fin d → ℝ) → ℂ}
    (hsep : ∀ A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → ∀ z, μ z ≠ 0 → ∀ x y,
      (∀ i, Gm A' i (x i) ≠ 0) → (∀ i, Gp A'' i (y i) ≠ 0) →
        Fin.append x (Fin.append z y) ∈ sepBox d _ δ R) :
    OuterKernelRegular χ (outerKernel S δ R Gm Gp) μ :=
  outerKernelRegular_of_translate hχ hc hχs hS hδ hG0m hG0p hτm hτp hGm hGp hsep

/-- Pinned statement: every separated density of the 3D limit is smooth on `sepSet`. -/
example [StatMech.Ising.Scaling.MomentScales 3]
    {k : ℕ} {S : (Fin k → Fin 3 → ℝ) → ℝ} (hS : IsSepDensity (by norm_num : 2 < 3) k S)
    {n : WithTop ℕ∞} : ContDiffOn ℝ n S (sepSet 3 k) :=
  contDiffOn_of_isSepDensity hS

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepKernelRegular
