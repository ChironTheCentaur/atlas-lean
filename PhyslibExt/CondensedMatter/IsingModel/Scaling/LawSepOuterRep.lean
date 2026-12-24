/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepOuter
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepKernelRegular

/-!
# The outer representations, approximations and regularity of `sepBlockIdentity_of_sep`

For base tests `G0` meeting the `OffsetBox` hypothesis of the moved vector `LawL4.offU`:

* `offRep`: **the outer coefficient representation** (`ra`, `rc`): `u = offU`, coefficients
  `coeffE χ offU`, tests the clamped offset tests, uniform bound `M + 1`;
* `offTest_f_box`: on the box `|A₁|, |A₂| ≤ 3/2` the clamped tests are the `IsOffsetTranslate`
  tests;
* `leftApprox` (`am`): through the reflection involution `F.θ` the tests are
  `G0L i (τ (y - blockShift P h A))`;
* `rightApprox` (`ap`): through the block map `orbitσ B (trG v)`, `realVec v = 4h e`, the tests
  are `G0R i (y - blockShift P h A)`, in the boxes `R i + N`;
* `exists_osvec_offRep` (`ha`, `hcC`): every coefficient `offsetCoeff χ W q z` of a vector family
  `W` that is the model offset vector `offW` on the square is the class of a half-space vector a.e.
  equal to `coeffE χ offU q`;
* `outerKernelRegular_of_blockShift` (`hreg`): `outerKernelRegular_of_block` for tests that are
  block-shift translates.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Set UniformSpace
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.RealAxisPairing
open scoped ENNReal ContDiff

variable {d : ℕ}

/-- A chart mirror is homogeneous. -/
theorem tau_smul (c : ChartMirror d) (t : ℝ) (z : Fin d → ℝ) :
    c.real.τ (t • z) = t • c.real.τ z := by
  have h0 : c.real.τ 0 = 0 := by
    have := c.tau_sub 0 0; rwa [sub_self, sub_self] at this
  cases c with
  | coord i =>
    funext k; simp only [ChartMirror.real, coordReal, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  | diag i j hij => funext k; simp [ChartMirror.real, diagReal]

variable [hd' : Fact (2 < d)] {T : TestFamily d} {c : ChartMirror d}

section Rep

variable {k : ℕ} {G0 : Fin k → (Fin d → ℝ) → ℝ} {e₀ a b : Fin d → ℝ} {R : Fin k → ℕ}

/-- **The outer coefficient representation of the moved vector**: `u = offU`,
`a p = coeffE χ offU p`, tests the clamped offset tests, uniform bound `M + 1`. -/
noncomputable def offRep [MomentScales d] (hT : IsSuppDense T c.real) (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox c.real G0 e₀ a b R) {M : ℝ} (hM : ∀ i z, |G0 i z| ≤ M)
    {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ) :
    OffsetCoeffRep T hd'.out χ (coeffE χ (offU (hd := hd'.out) hT hR hG hB))
      (fun A i => (offTest hG hB 0 0 i A).f) R where
  u := offU (hd := hd'.out) hT hR hG hB
  cont := (Complex.continuous_ofReal.comp hχ).smul (continuous_offU hT hR hG hGc hB)
  coeff _ := rfl
  approx A _ := (exists_monoApprox_smearedProd (hd := hd'.out) hT hR
    (fun i => (offTest hG hB 0 0 i A).cont) (fun i => (offTest hG hB 0 0 i A).half)
    (fun i => (offTest hG hB 0 0 i A).supp) (M := M) (fun i _ => hM i _)).choose
  Gcont A i := (offTest hG hB 0 0 i A).cont
  Mb := M + 1
  approx_Mb A _ := (exists_monoApprox_smearedProd (hd := hd'.out) hT hR
    (fun i => (offTest hG hB 0 0 i A).cont) (fun i => (offTest hG hB 0 0 i A).half)
    (fun i => (offTest hG hB 0 0 i A).supp) (M := M) (fun i _ => hM i _)).choose_spec.le

theorem offRep_u [MomentScales d] (hT : IsSuppDense T c.real) (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox c.real G0 e₀ a b R) {M : ℝ} (hM : ∀ i z, |G0 i z| ≤ M)
    {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ) :
    (offRep hT hR hG hGc hB hM hχ).u = offU (hd := hd'.out) hT hR hG hB := rfl

/-- **`ha` / `hcC`**: if `W` is the model offset vector on the square (where `χ ≠ 0`), every
coefficient `offsetCoeff χ W q z` is the class of a half-space vector a.e. equal to the `L⁴`
coefficient `coeffE χ offU q`. -/
theorem exists_osvec_offRep [MomentScales d]
    (F : FamilyReflection T c.real) (hT : IsSuppDense T c.real)
    (hR : ∀ i, 1 ≤ R i) (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox c.real G0 e₀ a b R) {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ)
    {W : ℝ × ℝ → ℂ → lawE F} {z : ℂ}
    (hW : ∀ A ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, χ A ≠ 0 → W A z = offW F hT hG hB A)
    (q : ℤ × ℤ) :
    ∃ Wq : OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
        (halfV (T := T) (posIdx T c.real) hd'.out),
      (Wq : lawE F) = offsetCoeff χ W q z ∧
      ((coeffE χ (offU (hd := hd'.out) hT hR hG hB) q : Lp ℂ 4 (isingLaw T hd'.out :
          Measure (ℕ → ℝ))) : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))] Wq.vec := by
  have hc : Continuous fun A => (χ A : ℂ) • offU (hd := hd'.out) hT hR hG hB A :=
    (Complex.continuous_ofReal.comp hχ).smul (continuous_offU hT hR hG hGc hB)
  have hV : IsClosed ((halfV (T := T) (posIdx T c.real) hd'.out :
      Submodule ℂ (Lp ℂ 2 (isingLaw T hd'.out : Measure (ℕ → ℝ)))) :
        Set (Lp ℂ 2 (isingLaw T hd'.out : Measure (ℕ → ℝ)))) :=
    Submodule.isClosed_topologicalClosure _
  obtain ⟨Wq, h1, h2, -, -⟩ := exists_rep_offsetCoeff
    (R := reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)) hV hc
    (fun A _ => mem_halfV_offU hT hR hG hB A) (W := W) (z := z)
    (fun A hA h => (hW A hA h).trans (offW_eq F hT hR hG hB A)) q
  exact ⟨Wq, h1, h2.symm⟩

end Rep

/-! ## On the box the clamped tests are the translate tests -/

omit hd' in
theorem offTest_f_box {Rs : LatticeReflection.SiteReflection d}
    {ρ : RealReflection Rs} {k : ℕ} {G0 : Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ}
    {Gs : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ} {h s : ℝ} {e u : Fin d → ℝ}
    (hTr : IsOffsetTranslate Gs G0 h s e u) (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
    (hB : OffsetBox ρ G0 ((2 * h) • e) ((h * s) • e) (-(h • u)) R) {A : ℝ × ℝ}
    (h1 : |A.1| ≤ 3 / 2) (h2 : |A.2| ≤ 3 / 2) (i : Fin k) (z : Fin d → ℝ) :
    (offTest hG hB 0 0 i A).f z = Gs A i z := by
  rw [offTest_f, clampBox_of_le h1 h2, iterD_zero_zero, ← offsetPt_translate, hTr]

/-! ## The outer approximations -/

section Approx

variable {k : ℕ} {G0 : Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ} (P : PlanarFrame d) {h : ℝ}

/-- **`am`**: through the reflection involution the left tests are the reflected base tests at the
block shift. -/
noncomputable def leftApprox [MomentScales d]
    (F : FamilyReflection T c.real) (hT : IsSuppDense T c.real)
    (hR : ∀ i, 1 ≤ R i) (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox c.real G0 ((2 * h) • P.e) ((h * 1) • P.e) (-(h • P.u)) R) {M : ℝ}
    (hM : ∀ i z, |G0 i z| ≤ M) {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ)
    (hχb : ∀ A, χ A ≠ 0 → |A.1| ≤ 3 / 2 ∧ |A.2| ≤ 3 / 2)
    (he : c.real.τ P.e = -P.e) (hu : c.real.τ P.u = P.u) (A : ℝ × ℝ) (hA : χ A ≠ 0) :
    MonoApprox T hd'.out F.θ ((offRep hT hR hG hGc hB hM hχ).u A)
      (fun i y => G0 i (c.real.τ (y - blockShift P h A))) R :=
  (((offRep hT hR hG hGc hB hM hχ).approx A hA).reflect F).congrG (by
    funext i y
    simp only [Function.comp_apply]
    rw [offTest_f_box (Gs := fun A i z => G0 i (z + h • ((2 + 1 * A.1) • P.e) - h • (A.2 • P.u)))
      (fun _ _ _ => rfl) hG hB (hχb A hA).1 (hχb A hA).2]
    exact left_translate_eq P (fun _ _ _ => rfl) c.tau_sub (tau_smul c) he hu A i y)

/-- **`ap`**: through the block map `orbitσ B (trG v)` with `realVec v = 4h e` the right tests are
the base tests at the block shift, in the boxes `R i + N`. -/
noncomputable def rightApprox [MomentScales d] {B : Type*} [Countable B] {base : B → SuppBase d}
    (hT : IsSuppDense (suppFamily base) c.real)
    (hR : ∀ i, 1 ≤ R i) (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox c.real G0 ((2 * h) • P.e) ((h * -1) • P.e) (-(h • P.u)) R) {M : ℝ}
    (hM : ∀ i z, |G0 i z| ≤ M) {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ)
    (hχb : ∀ A, χ A ≠ 0 → |A.1| ≤ 3 / 2 ∧ |A.2| ≤ 3 / 2)
    (v : Fin d → ℚ) (hv : realVec v = (4 * h) • P.e) {N : ℕ} (hN : ‖realVec v‖ ≤ N)
    (A : ℝ × ℝ) (hA : χ A ≠ 0) :
    MonoApprox (suppFamily base) hd'.out (orbitσ B (trG v)) ((offRep hT hR hG hGc hB hM hχ).u A)
      (fun i y => G0 i (y - blockShift P h A)) (fun i => R i + N) :=
  (MonoApproxT.translate base v hN ((offRep hT hR hG hGc hB hM hχ).approx A hA)).congrG (by
    funext i y
    rw [offTest_f_box (Gs := fun A i z => G0 i (z + h • ((2 + -1 * A.1) • P.e) - h • (A.2 • P.u)))
      (fun _ _ _ => rfl) hG hB (hχb A hA).1 (hχb A hA).2, hv]
    exact right_translate_eq P (fun _ _ _ => rfl) A i y)

end Approx

/-! ## The regularity input -/

omit hd' in
/-- **`hreg`** for block-shift translates: `outerKernelRegular_of_block` with
`τ A = -blockShift P h A`. -/
theorem outerKernelRegular_of_blockShift (P : PlanarFrame d) (h : ℝ) {k₁ k₂ k₃ : ℕ}
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 8 χ) {cχ : ℝ} (hc : cχ < 2)
    (hχs : ∀ A, χ A ≠ 0 → A ∈ Icc (-cχ) cχ ×ˢ Icc (-cχ) cχ)
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : ContDiffOn ℝ 8 S (sepSet d _))
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    (hG0m : ∀ i, Continuous (G0m i)) (hG0p : ∀ i, Continuous (G0p i))
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    (hGm0 : ∀ a i y, Gm a i y = G0m i (y - blockShift P h a))
    (hGp0 : ∀ a i y, Gp a i y = G0p i (y - blockShift P h a))
    {Gre Gim : ℤ × ℤ → Fin k₂ → (Fin d → ℝ) → ℝ}
    (hsre : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gre n) Gp A' A''))
    (hsim : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gim n) Gp A' A''))
    (hcm : ∀ A', χ A' ≠ 0 → ∀ i, SupportedIn R (Gm A' i))
    (hcp : ∀ A'', χ A'' ≠ 0 → ∀ i, SupportedIn R (Gp A'' i))
    (hcb : ∀ n i, SupportedIn R (Gre n i) ∧ SupportedIn R (Gim n i))
    {μ : (Fin k₂ → Fin d → ℝ) → ℂ} {α : (Fin k₂ → Fin d → ℝ) → ℝ × ℝ}
    (hμ : ∀ n z, ((∏ i, Gre n i (z i) : ℝ) : ℂ) + Complex.I * ((∏ i, Gim n i (z i) : ℝ) : ℂ) =
      μ z * offsetChar n (α z)) :
    OuterKernelRegular χ (outerKernel S δ R Gm Gp) μ := by
  have hτ : ContDiff ℝ 8 fun A : ℝ × ℝ => -blockShift P h A := by
    unfold blockShift; fun_prop
  refine outerKernelRegular_of_block hχ hc hχs hS hδ hR hG0m hG0p hτ hτ ?_ ?_ hsre hsim hcm hcp
    hcb hμ
  · intro A i y; rw [hGm0, sub_eq_add_neg]
  · intro A i y; rw [hGp0, sub_eq_add_neg]

end StatMech.Ising.Scaling.Law.SepBlock
