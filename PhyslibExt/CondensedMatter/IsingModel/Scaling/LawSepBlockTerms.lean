/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensity
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawMonoApprox

/-!
# The Block Terms as Integrals of the Separated Density

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: "expand the translated outer tests in the smooth topology and use the
separated density".

Rung SD2 of the separated-block identity (`SepBlockIdentity`, `LawQiuBlocks`). Every term of the
resummed real-axis limit is the form `triForm (a p) (c q) g` across the slab of two represented
offset coefficients (`OffsetCoeffRep`, #1193) and a middle factor `g`. Here it is written as a
double offset integral of integrals of the separated density `S` against the configuration tests.

The middle group is a general `MonoApprox` (any number `k₂` of middle tests), so the same lemma
serves the two-insertion identity of eq.(two) (`TwoSepIdentity`, #1192).

* `offsetTests Gm Gb Gp A' A''`: the configuration tests at outer offsets `A'`, `A''`, the left
  tests `Gm A'`, the middle tests `Gb`, the right tests `Gp A''`;
* `triForm_eq_sep`: for three approximated factors with separated limiting tests,
  `triForm f h g = ∫ S ∏ tests` (`MonoApprox.triForm_eq_isingMoment` + the representation of `S`);
* `triForm_coeff_eq_sep`: **the block term as an `S`-integral**,
  `triForm (a p) (c q) g = (1/16) ∫ e_{-p} χ (1/16) ∫ e_{-q} χ ∫ S ∏ offsetTests`.

The reflected / shifted reads of the outer factors (`MonoApprox` through `θ` and `σ`) are inputs:
`MonoApprox.reflect` gives the left one; the right one comes with the shift of the blocks.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Complex Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.LawL4 StatMech.Ising.Scaling.SepDensity
open scoped ENNReal Real

variable {d : ℕ} [MomentScales d] {T : TestFamily d} {hd : 2 < d} {θ σ : ℕ → ℕ}
  (hΘ : MeasurePreserving (lawRefl θ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))
  (hτ : MeasurePreserving (lawRefl σ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))

/-- The configuration tests at outer offsets `A'` (left) and `A''` (right). -/
noncomputable def offsetTests {k₁ k₂ k₃ : ℕ} (Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ)
    (Gb : Fin k₂ → (Fin d → ℝ) → ℝ) (Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ) (A' A'' : ℝ × ℝ) :
    Fin (k₁ + (k₂ + k₃)) → (Fin d → ℝ) → ℝ :=
  Fin.append (Gm A') (Fin.append Gb (Gp A''))

include hΘ hτ in
/-- **The form across the slab is an `S`-integral**: for three approximated factors whose limiting
tests are `δ`-separated, `triForm f h g = ∫ S ∏ (Gm ++ Gb ++ Gp)`. -/
theorem triForm_eq_sep {k₁ k₂ k₃ : ℕ}
    {f h : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))}
    {g : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))}
    {Gm : Fin k₁ → (Fin d → ℝ) → ℝ} {Gb : Fin k₂ → (Fin d → ℝ) → ℝ}
    {Gp : Fin k₃ → (Fin d → ℝ) → ℝ} {Rm : Fin k₁ → ℕ} {Rb : Fin k₂ → ℕ} {Rp : Fin k₃ → ℕ}
    (am : MonoApprox T hd θ f Gm Rm) (ab : MonoApprox T hd id g Gb Rb)
    (ap : MonoApprox T hd σ h Gp Rp)
    (hRm : ∀ i, 1 ≤ Rm i) (hRb : ∀ i, 1 ≤ Rb i) (hRp : ∀ i, 1 ≤ Rp i)
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd _ S) {δ : ℝ}
    (hδ : 0 < δ) (hsep : SepProdTest δ (Fin.append Gm (Fin.append Gb Gp))) :
    triForm (lawRefl θ) (lawRefl σ) hΘ hτ f h g =
      ((∫ x, S x * ∏ i, Fin.append Gm (Fin.append Gb Gp) i (x i) : ℝ) : ℂ) := by
  have hc : ∀ i, Continuous (Fin.append Gm (Fin.append Gb Gp) i) := hsep.1
  have hGm : ∀ i, Continuous (Gm i) := fun i => by
    simpa only [Fin.append_left] using hc (Fin.castAdd _ i)
  have hGb : ∀ i, Continuous (Gb i) := fun i => by
    simpa only [Fin.append_left, Fin.append_right] using hc (Fin.natAdd _ (Fin.castAdd _ i))
  have hGp : ∀ i, Continuous (Gp i) := fun i => by
    simpa only [Fin.append_right] using hc (Fin.natAdd _ (Fin.natAdd _ i))
  rw [MonoApprox.triForm_eq_isingMoment hΘ hτ am ab ap hGm hGb hGp hRm hRb hRp]
  congr 1
  refine hS.2 δ hδ _ ?_ _ hsep ?_
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simpa only [Fin.append_left] using hRm i
    · simpa only [Fin.append_right, Fin.append_left] using hRb i
    · simpa only [Fin.append_right] using hRp i
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simpa only [Fin.append_left] using am.supportedIn_G i
    · simpa only [Fin.append_right, Fin.append_left] using ab.supportedIn_G i
    · simpa only [Fin.append_right] using ap.supportedIn_G i

include hΘ hτ in
/-- **The block term as an integral of the separated density** (rung SD2): for represented offset
coefficients `a p`, `c q` (`OffsetCoeffRep`), whose pointwise variables are approximated through
`θ` (left) and `σ` (right) with limiting tests `Gm A'`, `Gp A''`, a middle factor `g` approximated
with tests `Gb`, and configurations `δ`-separated at every pair of offsets in the support of `χ`,
`triForm (a p) (c q) g = (1/16) ∫ e_{-p}(A') χ(A') (1/16) ∫ e_{-q}(A'') χ(A'')
  ∫ S ∏ offsetTests Gm Gb Gp A' A''`. -/
theorem triForm_coeff_eq_sep {χ : ℝ × ℝ → ℝ}
    {a c : ℤ × ℤ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))} {k₁ k₂ k₃ : ℕ}
    {Gm0 : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp0 : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {Rm0 : Fin k₁ → ℕ} {Rp0 : Fin k₃ → ℕ}
    (ra : OffsetCoeffRep T hd χ a Gm0 Rm0) (rc : OffsetCoeffRep T hd χ c Gp0 Rp0)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {Rm : Fin k₁ → ℕ} {Rp : Fin k₃ → ℕ}
    (am : ∀ A', χ A' ≠ 0 → MonoApprox T hd θ (ra.u A') (Gm A') Rm)
    (ap : ∀ A'', χ A'' ≠ 0 → MonoApprox T hd σ (rc.u A'') (Gp A'') Rp)
    {g : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))} {Gb : Fin k₂ → (Fin d → ℝ) → ℝ}
    {Rb : Fin k₂ → ℕ} (ab : MonoApprox T hd id g Gb Rb)
    (hRm : ∀ i, 1 ≤ Rm i) (hRb : ∀ i, 1 ≤ Rb i) (hRp : ∀ i, 1 ≤ Rp i)
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd _ S) {δ : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm Gb Gp A' A''))
    (p q : ℤ × ℤ) :
    triForm (lawRefl θ) (lawRefl σ) hΘ hτ (a p) (c q) g =
      ((1 : ℂ) / 16) * ∫ A' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
        Complex.exp (-(π * I / 2) * ((p.1 : ℂ) * A'.1 + (p.2 : ℂ) * A'.2)) * ((χ A' : ℂ) *
          (((1 : ℂ) / 16) * ∫ A'' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
            Complex.exp (-(π * I / 2) * ((q.1 : ℂ) * A''.1 + (q.2 : ℂ) * A''.2)) *
              ((χ A'' : ℂ) *
                ((∫ x, S x * ∏ i, offsetTests Gm Gb Gp A' A'' i (x i) : ℝ) : ℂ)))) := by
  rw [ra.triForm_coeff θ σ hΘ hτ rc g p q]
  have hin : ∀ A', χ A' ≠ 0 →
      (∫ A'' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
        Complex.exp (-(π * I / 2) * ((q.1 : ℂ) * A''.1 + (q.2 : ℂ) * A''.2)) *
          ((χ A'' : ℂ) * triForm (lawRefl θ) (lawRefl σ) hΘ hτ (ra.u A') (rc.u A'') g)) =
      ∫ A'' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
        Complex.exp (-(π * I / 2) * ((q.1 : ℂ) * A''.1 + (q.2 : ℂ) * A''.2)) *
          ((χ A'' : ℂ) * ((∫ x, S x * ∏ i, offsetTests Gm Gb Gp A' A'' i (x i) : ℝ) : ℂ)) := by
    intro A' h1
    refine integral_congr_ae (Eventually.of_forall fun A'' => ?_)
    by_cases h2 : χ A'' = 0
    · simp only [h2, Complex.ofReal_zero, zero_mul, mul_zero]
    simp only
    rw [triForm_eq_sep hΘ hτ (am A' h1) ab (ap A'' h2) hRm hRb hRp hS hδ (hsep A' A'' h1 h2)]
    rfl
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun A' => ?_)
  by_cases h1 : χ A' = 0
  · simp only [h1, Complex.ofReal_zero, zero_mul, mul_zero]
  simp only
  rw [hin A' h1]

end StatMech.Ising.Scaling.Law.SepBlock
