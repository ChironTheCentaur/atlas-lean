/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSTangent
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.StripDerivative

/-!
# The Ising Derivative Law on Strip Vectors (rung M4c, part a)

The tangential group of the OS model (`tanU`, strongly continuous contractions by M4b) satisfies
the hypotheses of `StripData.derivPair_stripExt`, so the derivative law passes from the real
derivative data of a `lem:wide` continuation to the continuation itself.

* `derivPair_tanU_hvec`: chart test vectors with `C¹` tests give derivative pairs.
* `hasDerivAt_tanU_stripExt`, `hasDerivAt_isingU_stripExt`: the `hdm`/`hdp`
  inputs of `eq_one_of_tests` for continuations whose real data are derivative pairs.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset Filter Topology UniformSpace Set
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.WideStrip
open scoped NNReal

variable {d : ℕ} {R : SiteReflection d} {ρ : RealReflection R}
variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}
variable [Fact (IsPSDKernel (cKernel M ρ))]

/-- **Chart test vectors with `C¹` tests are derivative pairs** of the tangential group. -/
theorem derivPair_tanU_hvec (F : ShiftFrame ρ) (hd : 2 < d) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) {k B : ℕ}
    {f g : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, GoodT ρ B (f j)) (hg : ∀ j, GoodT ρ B (g j))
    (hfg : ∀ j z (s : ℝ), HasDerivAt (fun s : ℝ => f j (z + s • F.m)) (g j (z + s • F.m)) s) :
    DerivPair (tanU F M hd hφ hM) (hvec (CMono.of f (GoodT.tests hf)))
      (-∑ i, hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i))))) :=
  fun s => hasDerivAt_tanU_hvec (F := F) (M := M) hd hφ hM hf hg hfg s

/-- **The derivative law on strip vectors**: if the real derivative data `D x k`, `D' x k` of two
`lem:wide` continuations are derivative pairs of the tangential group, then at every point `z` of
the strip and every `y`, `d/dy U(y) V(z) = U(y) V'(z)`. -/
theorem hasDerivAt_tanU_stripExt (F : ShiftFrame ρ) (hd : 2 < d) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) {C C' r ρ₀ : ℝ}
    {D D' : ℝ → ℕ → KernelHilbert (cKernel M ρ)} (hD : StripData C ρ₀ r D)
    (hD' : StripData C' ρ₀ r D')
    (h : ∀ x, |x| < r → ∀ k, DerivPair (tanU F M hd hφ hM) (D x k) (D' x k)) {z : ℂ}
    (hz : |z.re| < r) (y : ℝ) :
    HasDerivAt (fun y => tanU F M hd hφ hM y (stripExt ρ₀ D z))
      (tanU F M hd hφ hM y (stripExt ρ₀ D' z)) y :=
  hD.hasDerivAt_stripExt (continuous_tanU_apply (F := F) (M := M) hd hφ hM)
    (norm_tanU_apply_le F M hd hφ hM) hD' h hz y

/-- The Ising form of `hasDerivAt_tanU_stripExt`. -/
theorem hasDerivAt_isingU_stripExt [MomentScales d] [hd : Fact (2 < d)] (F : ShiftFrame ρ)
    [Fact (IsPSDKernel (cKernel (isingMoment hd.out) ρ))] {C C' r ρ₀ : ℝ}
    {D D' : ℝ → ℕ → KernelHilbert (cKernel (isingMoment hd.out) ρ)} (hD : StripData C ρ₀ r D)
    (hD' : StripData C' ρ₀ r D') (h : ∀ x, |x| < r → ∀ k, DerivPair (isingU F) (D x k) (D' x k))
    {z : ℂ} (hz : |z.re| < r) (y : ℝ) :
    HasDerivAt (fun y => isingU F y (stripExt ρ₀ D z)) (isingU F y (stripExt ρ₀ D' z)) y :=
  hasDerivAt_tanU_stripExt F hd.out _ _ hD hD' h hz y

end StatMech.Ising.Scaling.Transfer
