/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepBlockResum
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuBlocks
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepScaling

/-!
# Stationarity of the outer kernel (rung SD4a of `SepBlockIdentity`)

When the outer tests at offset `a` are translates of fixed tests by one vector `c a`,
`Gm a i y = G0m i (y - c a)` and `Gp a i y = G0p i (y - c a)`, the cut-off outer kernel on the
diagonal is the plain separated kernel of the fixed tests with the centre moved back by `c a`:
`K(a, a, z) = sepKernel S G0m G0p (z - c a)`. This is the translation invariance of the separated
density (`IsSepDensity.translate`): nothing about `S` beyond `IsSepDensity` is used.

* `append_add`, `outerKernel_diag_eq`: the kernel identity at one configuration, assuming the
  configurations seen by the integrand lie in the cut-off box.
* `outerKernel_diag_eq_of_sep`: the same with the box condition derived from the separation and
  supports of the full test list at that middle point.
* `integral_block_value_eq`: the resummed block value of `hasSum_triForm_block` with the
  translated kernel.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Complex Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.LawL4
open scoped ENNReal Real

variable {d : ℕ}

theorem append_add {m n : ℕ} (a : Fin m → Fin d → ℝ) (b : Fin n → Fin d → ℝ) (c : Fin d → ℝ) :
    (fun i => Fin.append a b i + c) = Fin.append (fun i => a i + c) (fun i => b i + c) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem mem_sepSet_add {k : ℕ} {x : Fin k → Fin d → ℝ} (hx : x ∈ sepSet d k) (c : Fin d → ℝ) :
    (fun i => x i + c) ∈ sepSet d k := by
  intro i j hij h
  exact hx hij (add_right_cancel h)

variable {hd : 2 < d}

/-- **The diagonal outer kernel of translated tests** (Qiu: the block configuration is moved by
one vector): if `Gm a = G0m (· - c a)`, `Gp a = G0p (· - c a)` and every configuration where the
outer tests do not vanish lies in the cut-off box, then
`K(a, a, z) = sepKernel S G0m G0p (z - c a)`. -/
theorem outerKernel_diag_eq [MomentScales d]
    {k₁ k₂ k₃ : ℕ} {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd _ S) {δ R : ℝ} (hδ : 0 < δ)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    {c : ℝ × ℝ → Fin d → ℝ} (hGm : ∀ a i y, Gm a i y = G0m i (y - c a))
    (hGp : ∀ a i y, Gp a i y = G0p i (y - c a)) (a : ℝ × ℝ) (z : Fin k₂ → Fin d → ℝ)
    (hbox : ∀ y : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ),
      (∏ i, Gm a i (y.1 i)) * (∏ i, Gp a i (y.2 i)) ≠ 0 →
        Fin.append y.1 (Fin.append z y.2) ∈ sepBox d _ δ R) :
    outerKernel S δ R Gm Gp a a z = sepKernel S G0m G0p (fun i => z i - c a) := by
  -- the translation of the outer coordinates by `c a`
  set v : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) := (fun _ => c a, fun _ => c a)
  unfold outerKernel sepKernel
  have : (volume : Measure ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ))).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure (Fin k₁ → Fin d → ℝ)))
      (ν := (volume : Measure (Fin k₃ → Fin d → ℝ)))
  rw [← integral_add_left_eq_self _ v]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [v, Prod.fst_add, Prod.snd_add, Pi.add_apply, hGm, hGp, add_sub_cancel_left]
  by_cases h0 : (∏ i, G0m i (y.1 i)) * (∏ i, G0p i (y.2 i)) = 0
  · rw [h0, mul_zero, mul_zero]
  congr 1
  have hne : (∏ i, Gm a i ((v + y).1 i)) * (∏ i, Gp a i ((v + y).2 i)) ≠ 0 := by
    simpa only [v, Prod.fst_add, Prod.snd_add, Pi.add_apply, hGm, hGp, add_sub_cancel_left]
      using h0
  have hb := hbox (v + y) hne
  simp only [v, Prod.fst_add, Prod.snd_add] at hb
  rw [cutS, indicator_of_mem hb]
  have hx := sepBox_subset_sepSet hδ R hb
  have e : Fin.append ((fun _ => c a) + y.1) (Fin.append z ((fun _ => c a) + y.2)) =
      fun i => Fin.append y.1 (Fin.append (fun i => z i - c a) y.2) i + c a := by
    rw [append_add, append_add]
    congr 1
    · funext i; simp [add_comm]
    · congr 1
      · funext i; simp
      · funext i; simp [add_comm]
  rw [e] at hx ⊢
  refine hS.translate (c a) ?_
  simpa using mem_sepSet_add hx (-c a)

/-- **The diagonal kernel identity from the separation of the full test list**: at a middle point
`z` where the middle tests do not vanish, the box condition of `outerKernel_diag_eq` follows
from the separation and supports of `offsetTests Gm Gb Gp a a`. -/
theorem outerKernel_diag_eq_of_sep [MomentScales d]
    {k₁ k₂ k₃ : ℕ} {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd _ S) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    {c : ℝ × ℝ → Fin d → ℝ} (hGm : ∀ a i y, Gm a i y = G0m i (y - c a))
    (hGp : ∀ a i y, Gp a i y = G0p i (y - c a)) {Gb : Fin k₂ → (Fin d → ℝ) → ℝ} {a : ℝ × ℝ}
    (ht : SepProdTest δ (offsetTests Gm Gb Gp a a))
    (hs : ∀ i, SupportedIn R (offsetTests Gm Gb Gp a a i)) {z : Fin k₂ → Fin d → ℝ}
    (hz : ∏ i, Gb i (z i) ≠ 0) :
    outerKernel S δ R Gm Gp a a z = sepKernel S G0m G0p (fun i => z i - c a) := by
  refine outerKernel_diag_eq hS hδ hGm hGp a z fun y hy => mem_sepBox_of_prod_ne hR ht hs ?_
  rw [offsetTests, prod_append3]
  intro h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact hy (by rw [h, zero_mul])
  rcases mul_eq_zero.1 h with h | h
  · exact hz h
  · exact hy (by rw [h, mul_zero])

/-- **The resummed block value with the translated kernel** (`hasSum_triForm_block`'s right
side): where the middle weight `μ` and the cut-off `χ(α z)` do not vanish, the diagonal kernel is
the fixed separated kernel at the centre moved back by `c (α z)`. -/
theorem integral_block_value_eq [MomentScales d] {χ : ℝ × ℝ → ℝ} {k₁ k₂ k₃ : ℕ}
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd _ S) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    {c : ℝ × ℝ → Fin d → ℝ} (hGm : ∀ a i y, Gm a i y = G0m i (y - c a))
    (hGp : ∀ a i y, Gp a i y = G0p i (y - c a)) {Gre Gim : Fin k₂ → (Fin d → ℝ) → ℝ}
    (hsre : ∀ a, χ a ≠ 0 → SepProdTest δ (offsetTests Gm Gre Gp a a))
    (hsim : ∀ a, χ a ≠ 0 → SepProdTest δ (offsetTests Gm Gim Gp a a))
    (hcm : ∀ a, χ a ≠ 0 → ∀ i, SupportedIn R (Gm a i))
    (hcp : ∀ a, χ a ≠ 0 → ∀ i, SupportedIn R (Gp a i))
    (hcb : ∀ i, SupportedIn R (Gre i) ∧ SupportedIn R (Gim i))
    {μ : (Fin k₂ → Fin d → ℝ) → ℂ} {α : (Fin k₂ → Fin d → ℝ) → ℝ × ℝ} {w : (Fin k₂ → Fin d → ℝ) → ℂ}
    (hμ : ∀ z, ((∏ i, Gre i (z i) : ℝ) : ℂ) + Complex.I * ((∏ i, Gim i (z i) : ℝ) : ℂ) =
      μ z * w z) (hw : ∀ z, w z ≠ 0) :
    ∫ z, μ z * ((χ (α z) : ℂ) * ((χ (α z) : ℂ) *
        (outerKernel S δ R Gm Gp (α z) (α z) z : ℂ))) =
      ∫ z, μ z * ((χ (α z) : ℂ) * ((χ (α z) : ℂ) *
        (sepKernel S G0m G0p (fun i => z i - c (α z)) : ℂ))) := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hμz : μ z = 0
  · simp only [hμz, zero_mul]
  by_cases hχ : χ (α z) = 0
  · simp only [hχ, Complex.ofReal_zero, zero_mul, mul_zero]
  have hor : ∏ i, Gre i (z i) ≠ 0 ∨ ∏ i, Gim i (z i) ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    have := hμ z
    rw [h.1, h.2, Complex.ofReal_zero, mul_zero, add_zero] at this
    exact hμz ((mul_eq_zero.1 this.symm).resolve_right (hw z))
  simp only
  rcases hor with h | h
  · rw [outerKernel_diag_eq_of_sep hS hδ hR hGm hGp (hsre _ hχ)
      (supportedIn_offsetTests (hcm _ hχ) (fun i => (hcb i).1) (hcp _ hχ)) h]
  · rw [outerKernel_diag_eq_of_sep hS hδ hR hGm hGp (hsim _ hχ)
      (supportedIn_offsetTests (hcm _ hχ) (fun i => (hcb i).2) (hcp _ hχ)) h]

/-! ## `SepBlockIdentity` from the resummed block terms -/

section Wire

open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality StatMech.Ising.Scaling
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.SlabInsertion
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.OddOrder

variable {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}
  (F : FamilyReflection T c.real)

/-- **`SepBlockIdentity` from a resummation of the block terms**: if the blocks use one right
reflection `σ` for every height (as `SlabBlockData.toContBlocks` does), the outer representatives
`A p`, `C q` and the blocks are a.e. the `L⁴`, `L²` classes `a p`, `cc q`, `g n`, and the block
terms `triForm (a p) (cc q) (g (p + q))` sum to `Q (α + x)`, then `SepBlockIdentity` holds. -/
theorem sepBlockIdentity_of_hasSum [MomentScales d]
    {Q : ℝ → ℂ} {α x : ℝ} (B : ContBlocks F) {σ : ℕ → ℕ}
    (hBσ : ∀ n, B.σ n = σ)
    (hτ : MeasurePreserving (lawRefl σ) (isingLaw T hd'.out : Measure (ℕ → ℝ))
      (isingLaw T hd'.out))
    (A C : ℤ × ℤ → OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
      (halfV (T := T) (posIdx T c.real) hd'.out))
    {a cc : ℤ × ℤ → Lp ℂ 4 (isingLaw T hd'.out : Measure (ℕ → ℝ))}
    {g : ℤ × ℤ → Lp ℂ 2 (isingLaw T hd'.out : Measure (ℕ → ℝ))}
    (ha : ∀ p, (a p : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))] (A p).vec)
    (hc : ∀ q, (cc q : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))] (C q).vec)
    (hg : ∀ n, (g n : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))]
      fun ω => B.blk n (restr (posIdx T c.real) ω))
    (hsum : HasSum (fun pq : (ℤ × ℤ) × (ℤ × ℤ) =>
        triForm (lawRefl F.θ) (lawRefl σ) (measurePreserving_lawRefl hd'.out F) hτ
          (a pq.1) (cc pq.2) (g (pq.1 + pq.2))) (Q (α + x))) :
    SepBlockIdentity F Q α x B A C := by
  unfold SepBlockIdentity
  rw [← hsum.tsum_eq]
  congr 1; funext pq
  rw [triForm_apply, hBσ]
  have h1 := (measurePreserving_lawRefl hd'.out F).quasiMeasurePreserving.ae_eq_comp (ha pq.1)
  have h3 := hτ.quasiMeasurePreserving.ae_eq_comp (hc pq.2)
  refine integral_congr_ae ?_
  filter_upwards [h1, h3, hg (pq.1 + pq.2)] with ω e1 e3 e2
  simp only [Function.comp_apply] at e1 e3
  rw [e1, e2, e3]

/-- **Qiu's separated block identity** (rung SD4, one middle insertion): the block terms of Qiu's
block at scale `h` (profile `blockAmp`, planar position `blockPos`) against outer tests that are
translates `G0m`, `G0p` by `blockShift` sum to the `h`-independent line value
`∫ w, ρ(L w, Y w) f(w) K(perp w)`, `K = sepKernel S G0m G0p`; so `SepBlockIdentity` holds for any
`Q` with that value at `α + x`. The named inputs are those of `hasSum_triForm_block`
(representations, approximations, separation, `OuterKernelRegular`) and the planar conditions on
`ρ`, `χ`, `f`. -/
theorem sepBlockIdentity_of_sep [MomentScales d]
    {Q : ℝ → ℂ} {α x : ℝ} (B : ContBlocks F) {σ : ℕ → ℕ}
    (hBσ : ∀ n, B.σ n = σ)
    (hτ : MeasurePreserving (lawRefl σ) (isingLaw T hd'.out : Measure (ℕ → ℝ))
      (isingLaw T hd'.out))
    (A C : ℤ × ℤ → OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
      (halfV (T := T) (posIdx T c.real) hd'.out))
    {a cc : ℤ × ℤ → Lp ℂ 4 (isingLaw T hd'.out : Measure (ℕ → ℝ))}
    {g gre gim : ℤ × ℤ → Lp ℂ 2 (isingLaw T hd'.out : Measure (ℕ → ℝ))}
    (ha : ∀ p, (a p : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))] (A p).vec)
    (hcC : ∀ q, (cc q : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))] (C q).vec)
    (hgB : ∀ n, (g n : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))]
      fun ω => B.blk n (restr (posIdx T c.real) ω))
    -- the planar frame and profile
    (P : PlanarFrame d) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {ρ : ℝ × ℝ → ℝ}
    {f : (Fin d → ℝ) → ℝ} (hρ : ∀ p, ρ p ≠ 0 → |p.1| < 1 ∧ |p.2| < 1)
    (hf : ∀ z, |P.L z| < 1 → |P.Y z| < 1 → f z = f (P.perp z))
    {χ : ℝ × ℝ → ℝ} (hχc : Continuous χ) {cχ : ℝ} (hcχ : cχ < 2)
    (hχs : ∀ A, χ A ≠ 0 → A ∈ Icc (-cχ) cχ ×ˢ Icc (-cχ) cχ) (hχ1 : ∀ p, ρ p ≠ 0 → χ p = 1)
    -- the outer representations and tests
    {k₁ k₃ : ℕ} {Gm0 : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp0 : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {Rm0 : Fin k₁ → ℕ} {Rp0 : Fin k₃ → ℕ}
    (ra : OffsetCoeffRep T hd'.out χ a Gm0 Rm0) (rc : OffsetCoeffRep T hd'.out χ cc Gp0 Rp0)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {Rm : Fin k₁ → ℕ} {Rp : Fin k₃ → ℕ}
    (am : ∀ A', χ A' ≠ 0 → MonoApprox T hd'.out F.θ (ra.u A') (Gm A') Rm)
    (ap : ∀ A'', χ A'' ≠ 0 → MonoApprox T hd'.out σ (rc.u A'') (Gp A'') Rp)
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    (hGm0 : ∀ a i y, Gm a i y = G0m i (y - blockShift P h a))
    (hGp0 : ∀ a i y, Gp a i y = G0p i (y - blockShift P h a))
    -- the middle tests
    (hg : ∀ n, g n = gre n + Complex.I • gim n)
    {Gre Gim : ℤ × ℤ → Fin 1 → (Fin d → ℝ) → ℝ} {Rb : Fin 1 → ℕ}
    (abre : ∀ n, MonoApprox T hd'.out id (gre n) (Gre n) Rb)
    (abim : ∀ n, MonoApprox T hd'.out id (gim n) (Gim n) Rb)
    (hRm : ∀ i, 1 ≤ Rm i) (hRb : ∀ i, 1 ≤ Rb i) (hRp : ∀ i, 1 ≤ Rp i)
    (hμ : ∀ n (z : Fin 1 → Fin d → ℝ), ((∏ i, Gre n i (z i) : ℝ) : ℂ) +
      Complex.I * ((∏ i, Gim n i (z i) : ℝ) : ℂ) =
        (blockAmp P h ρ f (z 0) : ℂ) * offsetChar n (blockPos P h (z 0)))
    (hμi : Integrable fun z : Fin 1 → Fin d → ℝ => (blockAmp P h ρ f (z 0) : ℂ))
    -- the separated density and the geometry
    {S : (Fin (k₁ + (1 + k₃)) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd'.out _ S) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (hsre : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gre n) Gp A' A''))
    (hsim : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gim n) Gp A' A''))
    (hcm : ∀ A', χ A' ≠ 0 → ∀ i, SupportedIn R (Gm A' i))
    (hcp : ∀ A'', χ A'' ≠ 0 → ∀ i, SupportedIn R (Gp A'' i))
    (hcb : ∀ n i, SupportedIn R (Gre n i) ∧ SupportedIn R (Gim n i)) {Bt : ℝ}
    (hBm : ∀ A', χ A' ≠ 0 → ∀ i y, |Gm A' i y| ≤ Bt)
    (hBp : ∀ A'', χ A'' ≠ 0 → ∀ i y, |Gp A'' i y| ≤ Bt)
    (hGm : ∀ i, Continuous fun p : (ℝ × ℝ) × (Fin d → ℝ) => Gm p.1 i p.2)
    (hGp : ∀ i, Continuous fun p : (ℝ × ℝ) × (Fin d → ℝ) => Gp p.1 i p.2)
    (hreg : OuterKernelRegular χ (outerKernel S δ R Gm Gp)
      fun z : Fin 1 → Fin d → ℝ => (blockAmp P h ρ f (z 0) : ℂ))
    (hQ : Q (α + x) = ∫ w, ((ρ (P.L w, P.Y w) * f w : ℝ) : ℂ) *
      (sepKernel S G0m G0p (fun _ => P.perp w) : ℂ)) :
    SepBlockIdentity F Q α x B A C := by
  have hPL : Continuous P.L := P.L.continuous_of_finiteDimensional
  have hPY : Continuous P.Y := P.Y.continuous_of_finiteDimensional
  have hαm : Measurable fun z : Fin 1 → Fin d → ℝ => blockPos P h (z 0) := by
    have : Continuous fun z : Fin 1 → Fin d → ℝ => blockPos P h (z 0) := by
      unfold blockPos; fun_prop
    exact this.measurable
  have hα : ∀ z : Fin 1 → Fin d → ℝ, (blockAmp P h ρ f (z 0) : ℂ) ≠ 0 →
      |(blockPos P h (z 0)).1| < 2 ∧ |(blockPos P h (z 0)).2| < 2 := by
    intro z hz
    have hρz : ρ (blockPos P h (z 0)) ≠ 0 := fun h0 => hz (by simp [blockAmp, h0])
    obtain ⟨h1, h2⟩ := hρ _ hρz
    exact ⟨by linarith, by linarith⟩
  have hsum := hasSum_triForm_block (measurePreserving_lawRefl hd'.out F) hτ hχc hcχ hχs ra rc
    am ap hg abre abim hRm hRb hRp hS hδ hR hsre hsim hcm hcp hcb hBm hBp hGm hGp hμi hαm hμ hα
    hreg
  refine sepBlockIdentity_of_hasSum F B hBσ hτ A C ha hcC hgB ?_
  convert hsum using 1
  rw [integral_block_value_eq hS hδ hR hGm0 hGp0 (Gre := Gre 0) (Gim := Gim 0)
    (fun a h => hsre 0 a a h h) (fun a h => hsim 0 a a h h) hcm hcp (hcb 0) (hμ 0)
    (fun z => by rw [← norm_ne_zero_iff, norm_offsetChar]; exact one_ne_zero), hQ]
  -- from `Fin 1 → ℝ^d` to `ℝ^d`, then the planar scaling
  have hfu := (volume_preserving_funUnique (Fin 1) (Fin d → ℝ)).integral_comp'
    (g := fun z0 : Fin d → ℝ => (blockAmp P h ρ f z0 : ℂ) * ((χ (blockPos P h z0) : ℂ) *
      ((χ (blockPos P h z0) : ℂ) *
        (sepKernel S G0m G0p (fun _ => z0 - blockShift P h (blockPos P h z0)) : ℂ))))
  simp only [MeasurableEquiv.funUnique_apply] at hfu
  have e : ∀ z : Fin 1 → Fin d → ℝ, (fun i => z i - blockShift P h (blockPos P h (z 0))) =
      fun _ => z default - blockShift P h (blockPos P h (z default)) := by
    intro z; funext i; rw [Subsingleton.elim i default]; rfl
  simp only [e]
  rw [show (0 : Fin 1) = default from rfl]
  refine (integral_block_planar P hh hh1 hρ hf hχ1
    (fun v => (sepKernel S G0m G0p (fun _ => v) : ℂ))).symm.trans ?_
  exact hfu.symm

end Wire

end StatMech.Ising.Scaling.Law.SepBlock
