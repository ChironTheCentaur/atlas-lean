/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Box norms and the statement of the solenoidal bound (rung 4f-D, statement half)

The tensor rigidity line (local theorem of Stefanov–Uhlmann–Vasy) measures the normal operator
`N = B_F* B_F` and the divergence `δ_F` box by box, in each box's linearised chart. Following
`herglotz-d1/t3-scat-4f/INTERFACE_4F.md` ruling 6.1, there is ONE pair of box norms:

  `‖u‖²_{H¹_box} = Σ_j ‖φ_j u‖²_{H¹_{F,j}}`,   `‖g‖²_{H⁻¹_box} = Σ_j ‖φ_j g‖²_{(H¹_{F,j})*}`,

with `H¹_{F,j}` the `F`-weighted `H¹` (`‖∇φ‖² + F²‖φ‖²`) of box `j`'s linearised chart. This file
fixes these norms as data (`BoxNorms`), so that the operator statements `StarSolBoundOn` (★sol′)
and `NormalUpperBoundOn` (4f-U) are stated once and every rung that consumes or proves them uses
the same definition. It imports only Mathlib.

The sums are `ℝ≥0∞`-valued on purpose: the Whitney cover is infinite near `x = 0`, and a real
`tsum` of a non-summable family is `0`, which would make an upper bound such as
`NormalUpperBoundOn` vacuous.

## Main definitions

* `BoxNorms`: cut-offs `φ_j ·` on fields and on divergences, and the per-box norms `h1 j`, `hm1 j`.
* `BoxNorms.h1Box`, `BoxNorms.hm1Box`: the two box norms.
* `StarSolBoundOn`: `‖u‖ ≤ C (‖N u‖_{H¹_box} + ‖δ_F u‖_{H⁻¹_box})` on an admissible class.
* `NormalUpperBoundOn`: `‖N u‖_{H¹_box} ≤ C_U ‖u‖`.
* `HZeroOn`: `‖g‖_{H⁻¹_box} ≤ (√Λ/F) ‖g‖` (H-zero with `c = 1`, plus bounded overlap).

As far as we know no mathematical novelty is claimed; the method is that of P. Stefanov,
G. Uhlmann, A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D

open scoped ENNReal

/-- **Box-norm data** (INTERFACE_4F ruling 6.1). `cut j` is `u ↦ φ_j u` on fields, `cutW j` is
`g ↦ φ_j g` on divergences, `h1 j` is the `F`-weighted `H¹` norm of box `j`'s linearised chart and
`hm1 j` its dual norm. -/
structure BoxNorms (ι V W : Type*) where
  /-- `u ↦ φ_j u` on fields. -/
  cut : ι → V → V
  /-- `g ↦ φ_j g` on divergences. -/
  cutW : ι → W → W
  /-- `‖·‖_{H¹_{F,j}}` in box `j`'s linearised chart. -/
  h1 : ι → V → ℝ
  /-- `‖·‖_{(H¹_{F,j})*}`, the dual norm. -/
  hm1 : ι → W → ℝ
  h1_nonneg : ∀ j v, 0 ≤ h1 j v
  hm1_nonneg : ∀ j w, 0 ≤ hm1 j w

namespace BoxNorms

variable {ι V W : Type*} (B : BoxNorms ι V W)

/-- `‖g‖²_{H¹_box} = Σ_j ‖φ_j g‖²_{H¹_{F,j}}`. -/
def h1BoxSq (g : V) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (B.h1 j (B.cut j g)) ^ 2

/-- `‖g‖²_{H⁻¹_box} = Σ_j ‖φ_j g‖²_{(H¹_{F,j})*}`. -/
def hm1BoxSq (g : W) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (B.hm1 j (B.cutW j g)) ^ 2

/-- `‖g‖_{H¹_box}`. -/
def h1Box (g : V) : ℝ≥0∞ := B.h1BoxSq g ^ (1 / 2 : ℝ)

/-- `‖g‖_{H⁻¹_box}`. -/
def hm1Box (g : W) : ℝ≥0∞ := B.hm1BoxSq g ^ (1 / 2 : ℝ)

lemma h1Box_sq (g : V) : B.h1Box g ^ (2 : ℝ) = B.h1BoxSq g := by
  rw [h1Box, ← ENNReal.rpow_mul]; norm_num

lemma hm1Box_sq (g : W) : B.hm1Box g ^ (2 : ℝ) = B.hm1BoxSq g := by
  rw [hm1Box, ← ENNReal.rpow_mul]; norm_num

end BoxNorms

/-- **(★sol′), operator form** (BRIEF_5D's `StarSolBound`, INTERFACE_4F ruling 6.1 norms): for every
`u` in the admissible class `adm δ₀` (in 5d: `u ∈ L2F` with `supp u ⊆ {x < δ₀} ∩ U`),
`‖u‖ ≤ C (‖N u‖_{H¹_box} + ‖δ_F u‖_{H⁻¹_box})`. -/
def StarSolBoundOn {ι V W : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (N : V → V) (δF : V → W)
    (adm : ℝ → Set V) (C δ₀ : ℝ) : Prop :=
  ∀ u ∈ adm δ₀, ENNReal.ofReal (nrm u) ≤ ENNReal.ofReal C * (B.h1Box (N u) + B.hm1Box (δF u))

/-- **4f-U, operator form** (BRIEF_5D's `NormalUpperBound`): `‖N u‖_{H¹_box} ≤ C_U ‖u‖`, in the same
box norm as `StarSolBoundOn`. -/
def NormalUpperBoundOn {ι V W : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (N : V → V)
    (CU : ℝ) : Prop :=
  ∀ u, B.h1Box (N u) ≤ ENNReal.ofReal CU * ENNReal.ofReal (nrm u)

/-- **H-zero on the box norm** (ruling 6.2: H-zero with `c = 1`, plus bounded overlap `Λ`):
`‖g‖_{H⁻¹_box} ≤ (√Λ / F) ‖g‖`, with `l2` the `L²` norm on divergences. `l2` is
`ℝ≥0∞`-valued because a divergence of an `L²` field need not be `L²`: such `g` get `l2 g = ∞`,
and the bound says nothing about them. -/
def HZeroOn {ι V W : Type*} (B : BoxNorms ι V W) (Λ F : ℝ) (l2 : W → ENNReal) : Prop :=
  ∀ g, B.hm1Box g ≤ ENNReal.ofReal (Real.sqrt Λ / F) * l2 g

end MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
