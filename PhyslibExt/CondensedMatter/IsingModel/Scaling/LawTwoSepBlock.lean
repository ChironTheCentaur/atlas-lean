/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepData
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepTransfer

/-!
# One Dyadic Block of the Two-Block Identity, with the Pairing Representation Proved

Rung TS3 of the two-block identity `TwoSepIdentity` (Z. Qiu, *Universal rotational invariance of
three-dimensional spin models*, arXiv:2612.26587, `angle.tex`, `sec:two`): the assembly.

* `SlabBlockData.signed`: the slab blocks with the normal phase index multiplied by a sign; Qiu's
  left blocks, read in the reflected coordinates of the positive half, carry the sign `-1`;
* `qiuPos`: the planar position of Qiu's block test, `(± t/h, y/h)` about the centre `2h e` of the
  slab, with section `y ↦ h(± y₁ e + y₂ u)`; `qiuShifted_phase`: **Qiu's block test is
  `ρ(pos) · h⁻² f · e^{iπ n·pos/2}`**, the `phase` input of `EdgeTests`;
* `offsetTranslate_slab`: the outer tests past the slab are planar translates of base tests;
* `EdgeTests.ofQiu`: the edge vectors of Qiu's blocks as `EdgeTests`, no open phase input;
* `pairFn_qiu_eq_integral`: **`hrep` for Qiu's kernel** with the transfer operators of the law;
* `blockFn_qiu_eq_integral`: `blockFn_eq_integral_of_edgeData` with `hrep` discharged and `hdiag`
  asked of the explicit kernel `pairKer`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.TruncatedEvenLawReal
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.TorusFourierDecay
open StatMech.Ising.Scaling.KernelDerivative StatMech.Ising.Scaling.KernelWiring
open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.KernelSum
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.TorusInversion
open scoped ENNReal Real

variable {d : ℕ}

/-! ## The planar position of Qiu's blocks -/

section Position

/-- The sign acting on the normal phase index. -/
def signIdx (s : ℤˣ) (n : ℤ × ℤ) : ℤ × ℤ := ((s : ℤ) * n.1, n.2)

/-- **The slab blocks with a sign on the normal phase index.** The left blocks of the pairing sit
beyond the mirror; in the reflected coordinates of the positive half their normal phase has the
opposite sign. -/
def _root_.StatMech.Ising.Scaling.Law.SlabBlockData.signed {B : Type*} {base : B → SuppBase d}
    {c : ChartMirror d} (D : SlabBlockData base c) (s : ℤˣ) : SlabBlockData base c where
  re n := D.re (signIdx s n)
  im n := D.im (signIdx s n)
  w := D.w
  v := D.v
  hw0 := D.hw0
  hw := D.hw
  slab_re _ := D.slab_re _
  slab_im _ := D.slab_im _

theorem unit_mul_self_real (s : ℤˣ) : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- **The planar position of Qiu's block test** in the frame `(e, u)`, about the centre `2h e` of
the slab, with the sign `s` on the normal coordinate. -/
noncomputable def qiuPos (Pl : PlanarFrame d) {h : ℝ} (hh : h ≠ 0) (s : ℤˣ) :
    PosMap (Fin d → ℝ) (Fin 2 → ℝ) where
  ℓ :=
    { toFun := fun z => ![(s : ℤ) * Pl.L z / h, Pl.Y z / h]
      map_add' := fun z z' => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a z => by ext i; fin_cases i <;> simp <;> ring }
  D :=
    { toFun := fun y => h • (((s : ℤ) * y 0) • Pl.e + y 1 • Pl.u)
      map_add' := fun y y' => by simp only [Pi.add_apply]; module
      map_smul' := fun a y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  c := ![-2 * (s : ℤ), 0]
  ℓ_D y := by
    have hs := unit_mul_self_real s
    have h1 : Pl.L (h • (((s : ℤ) * y 0) • Pl.e + y 1 • Pl.u)) = h * ((s : ℤ) * y 0) := by
      simp only [map_smul, map_add, Pl.L_e, Pl.L_u, smul_eq_mul]; ring
    have h2 : Pl.Y (h • (((s : ℤ) * y 0) • Pl.e + y 1 • Pl.u)) = h * y 1 := by
      simp only [map_smul, map_add, Pl.Y_e, Pl.Y_u, smul_eq_mul]; ring
    change ![(s : ℤ) * Pl.L (h • (((s : ℤ) * y 0) • Pl.e + y 1 • Pl.u)) / h,
      Pl.Y (h • (((s : ℤ) * y 0) • Pl.e + y 1 • Pl.u)) / h] = y
    rw [h1, h2]
    ext i
    fin_cases i
    · change (s : ℤ) * (h * ((s : ℤ) * y 0)) / h = y 0
      field_simp
      linear_combination (y 0) * hs
    · change h * y 1 / h = y 1
      field_simp

theorem qiuPos_D (Pl : PlanarFrame d) {h : ℝ} (hh : h ≠ 0) (s : ℤˣ) (y : Fin 2 → ℝ) :
    (qiuPos Pl hh s).D y = h • (((s : ℤ) * y 0) • Pl.e + y 1 • Pl.u) := rfl

theorem qiuPos_pos (Pl : PlanarFrame d) {h : ℝ} (hh : h ≠ 0) (s : ℤˣ) (z : Fin d → ℝ) :
    (qiuPos Pl hh s).pos z =
      ![(s : ℤ) * (Pl.L (z - (2 * h) • Pl.e) / h), Pl.Y (z - (2 * h) • Pl.e) / h] := by
  ext i
  fin_cases i
  · simp only [PosMap.pos, qiuPos, map_sub, map_smul, Pl.L_e, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero]
    field_simp
    ring
  · simp only [PosMap.pos, qiuPos, map_sub, map_smul, Pl.Y_e, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.add_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

/-- **The outer tests past the slab**: offset translates (`IsOffsetTranslate`, sign `-s`) moved by
the slab shift `4h e` are the base tests moved by `2h e` plus the section of the planar position,
the `hGm`, `hGp` shape of `pairKer_diag`. -/
theorem offsetTranslate_slab (Pl : PlanarFrame d) {h : ℝ} (hh : h ≠ 0) (s : ℤˣ) {k : ℕ}
    {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ} {G0 : Fin k → (Fin d → ℝ) → ℝ}
    (hG : IsOffsetTranslate G G0 h (-((s : ℤ) : ℝ)) Pl.e Pl.u) (y : Fin 2 → ℝ) (i : Fin k)
    (z : Fin d → ℝ) :
    G (toPair y) i (z - (4 * h) • Pl.e) = G0 i (z - (2 * h) • Pl.e - (qiuPos Pl hh s).D y) := by
  rw [hG, qiuPos_D]
  congr 1
  simp only [toPair]
  module

variable {c : ChartMirror d} (P : QiuProfile d) (E : QiuNormal c)

/-- The planar density of Qiu's block, with the sign on the normal coordinate. -/
noncomputable def qiuPlanar (s : ℤˣ) (y : Fin 2 → ℝ) : ℝ := P.ρ ((s : ℤ) * y 0, y 1)

/-- The transverse profile of Qiu's shifted block test: `h⁻² f(z - 2h e)`. -/
noncomputable def qiuTrans (z : Fin d → ℝ) : ℝ := (P.h ^ 2)⁻¹ * P.f (z - (2 * P.h) • E.e)

/-- **Qiu's block test in planar position**: the shifted complex test with the signed phase index
is `ρ(pos z) · h⁻² f(z - 2h e) · e^{iπ n · pos z / 2}`. -/
theorem qiuShifted_phase (Pl : PlanarFrame d) (hL : ∀ z, Pl.L z = c.real.L z)
    (hY : ∀ z, Pl.Y z = P.Y z) (he : Pl.e = E.e) (s : ℤˣ) (n : ℤ × ℤ) (z : Fin d → ℝ) :
    (qiuShifted P E true (signIdx s n) z : ℂ) +
        Complex.I * (qiuShifted P E false (signIdx s n) z : ℂ) =
      ((qiuPlanar P s ((qiuPos Pl P.h_pos.ne' s).pos z) * qiuTrans P E z : ℝ) : ℂ) *
        offsetChar n (toPair ((qiuPos Pl P.h_pos.ne' s).pos z)) := by
  have hs : ∀ a : ℝ, ((s : ℤ) : ℝ) * (((s : ℤ) : ℝ) * a) = a := fun a => by
    rw [← mul_assoc, unit_mul_self_real, one_mul]
  have h := qiuRe_add_I_qiuIm c P (signIdx s n) (z - (2 * P.h) • E.e)
  simp only [qiuShifted, ite_true, Bool.false_eq_true, ite_false]
  rw [h, qiuPos_pos]
  congr 1
  · rw [qiuAmp, qiuPlanar, qiuTrans]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hL, hY, he]
    rw [hs]
    push_cast; ring
  · simp only [offsetChar, toPair, signIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hL, hY, he]
    congr 1
    push_cast; ring

end Position

/-! ## The pairing representation for Qiu's kernel -/

section Block

variable [hd' : Fact (2 < d)] {B : Type*} [Countable B] {base : B → SuppBase d}
  {c : ChartMirror d} (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
  (Fr : ShiftFrame c.real)

variable [MomentScales d]

variable {Dm Dp : SlabBlockData base c} {χm χp : ℝ × ℝ → ℝ}
  {Wfm Wfp : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)} {x : ℝ}
  (Hm : EdgeData Dm.toTruncBlocks χm Wfm x) (Hp : EdgeData Dp.toTruncBlocks χp Wfp x)
  {k₁ k₂ : ℕ}
  (Em : EdgeTests (T := suppFamily (sumBase base)) (c := c) χm Hm.g k₁)
  (Ep : EdgeTests (T := suppFamily (sumBase base)) (c := c) χp Hp.g k₂)

/-- The relative translation of the two clusters at the offsets `x'`. -/
noncomputable def gapShift (h x v : ℝ) (x' : Fin 4 → ℝ) : Fin d → ℝ :=
  gap h x v x' • Fr.n + v • Fr.m

/-- **The pairing representation for Qiu's kernel** (`hrep` of `blockFn_eq_integral_of_edgeData`):
with the transfer operators `P(z) = lawP`, `U(v) = lawU` of the law, the pairing of the edge
functions across the kernel at offsets `x'` is the Fourier integral of `pairKer`. -/
theorem pairFn_qiu_eq_integral {S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd'.out _ S) {m₀ ϑ : (Fin 4 → ℝ) → ℝ} (hm : Integrable m₀)
    (hm1 : ∫ p, m₀ p = 1) (hϑ : ∀ y, pairAmp Em Ep y ≠ 0 → ϑ y = 1) (χ : (Fin 4 → ℝ) → ℂ)
    (η : ℝ → ℂ) (σ m h R v : ℝ) {x' : Fin 4 → ℝ}
    (hgap : cutoff χ η v h R x' ≠ 0 → 0 < gap h x v x')
    (hsep : cutoff χ η v h R x' ≠ 0 → χm (offL x') ≠ 0 → χp (offR x') ≠ 0 →
      ClusterSep Em Ep (gapShift Fr h x v x') x')
    (a b : Fin 2 → ℤ) :
    pairFn (lawPairRS (suppRefl (sumBase base) c)) (lawU (suppRefl (sumBase base) c) hT Fr v)
        (edgeFn Dm.toTruncBlocks χm Wfm x) (edgeFn Dp.toTruncBlocks χp Wfp x)
        (qiuKernelFn (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R (x : ℂ) v) a b x' =
      ∫ y, ((pairAmp Em Ep y : ℂ) * torusChar (-(Fin.append a b)) y) •
        pairKer S Em Ep m₀ ϑ (kerScal χ η σ m h R x v) (gapShift Fr h x v) x' y := by
  by_cases h0 : cutoff χ η v h R x' = 0
  · have h1 : ∀ y, pairKer S Em Ep m₀ ϑ (kerScal χ η σ m h R x v) (gapShift Fr h x v) x' y = 0 :=
      fun y => by simp [pairKer, kerScal, h0]
    have h2 : qiuKernelFn (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R (x : ℂ) v x' =
        0 := by
      rw [qiuKernelFn_real, kerScal, h0, zero_mul, zero_smul]
    simp only [h1, smul_zero, integral_zero]
    change lawPairRS _ (edgeFn Dm.toTruncBlocks χm Wfm x a (fstHalf x'))
      ((qiuKernelFn (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R (x : ℂ) v x')
        (lawU (suppRefl (sumBase base) c) hT Fr v
          (edgeFn Dp.toTruncBlocks χp Wfp x b (sndHalf x')))) = _
    rw [h2, zero_apply, map_zero]
  have hp := pairing_eq_integral_pairKer hS Em Ep hm hm1 hϑ
    (W := (qiuKernelFn (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R (x : ℂ) v x').comp
      (lawU (suppRefl (sumBase base) c) hT Fr v))
    (κ := kerScal χ η σ m h R x v) (w := gapShift Fr h x v) (x' := x')
    (fun _ _ => momentAct_qiuKernelFn (suppRefl (sumBase base) c) hT Fr χ η σ m h R x v
      x' hgap) (hsep h0) a b
  rw [← hp]
  change lawPairRS _ (edgeFn Dm.toTruncBlocks χm Wfm x a (fstHalf x'))
    (((qiuKernelFn (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R (x : ℂ) v x').comp
      (lawU (suppRefl (sumBase base) c) hT Fr v))
      (edgeFn Dp.toTruncBlocks χp Wfp x b (sndHalf x'))) = _
  rw [Hm.edgeFn_eq, Hp.edgeFn_eq]
  rfl

/-- **One dyadic block of Qiu's two-block identity**: `blockFn_eq_integral_of_edgeData` for the
kernel `qiuKernelU` with the transfer operators of the law, the pairing representation discharged.
What is left is the regularity of `pairKer` in the offsets, its diagonal values, and the
summability of the four-index sum. -/
theorem blockFn_qiu_eq_integral {Wm Wp : ℤ × ℤ → ℂ → lawRS (suppRefl (sumBase base) c)}
    (hWm : ∀ q, Wm q x = offsetCoeff χm Wfm q x) (hWp : ∀ q, Wp q x = offsetCoeff χp Wfp q x)
    (hsum_m : Summable fun q => ‖coeffE χm Hm.u q‖) (hsum_p : Summable fun q => ‖coeffE χp Hp.u q‖)
    {S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd'.out _ S)
    {m₀ ϑ : (Fin 4 → ℝ) → ℝ} (hm : Integrable m₀) (hm1 : ∫ p, m₀ p = 1)
    (hϑ : ∀ y, pairAmp Em Ep y ≠ 0 → ϑ y = 1) {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} {σ m h R : ℝ}
    (hR : 0 < R)
    (hF : ∀ v ∈ Icc (R / 4) (3 * R),
      Continuous (qiuKernelFn (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R (x : ℂ) v))
    {C : ℝ} (hC : C < 2) (hCm : Hm.c ≤ C) (hCp : Hp.c ≤ C) (hχ : Function.support χ ⊆ cBox 4 C)
    (hsum : ∀ v ∈ Icc (R / 4) (3 * R),
      Summable fun y : Idx => term (lawPairRS (suppRefl (sumBase base) c))
        (constEdge (edgeLim Dm.toTruncBlocks Wm x)) (constEdge (edgeLim Dp.toTruncBlocks Wp x))
        (TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R
          (lawU (suppRefl (sumBase base) c) hT Fr)) y x v)
    (hρ : Continuous (pairAmp Em Ep)) (hρs : Function.support (pairAmp Em Ep) ⊆ cBox 4 C)
    (hρ1 : ∫ y, pairAmp Em Ep y = 1)
    (hgap : ∀ v ∈ Icc (R / 4) (3 * R), ∀ x', cutoff χ η v h R x' ≠ 0 → 0 < gap h x v x')
    (hsep : ∀ v ∈ Icc (R / 4) (3 * R), ∀ x', cutoff χ η v h R x' ≠ 0 → χm (offL x') ≠ 0 →
      χp (offR x') ≠ 0 → ClusterSep Em Ep (gapShift Fr h x v x') x')
    (hSc : ∀ v ∈ Icc (R / 4) (3 * R), Continuous (Function.uncurry
      (pairKer S Em Ep m₀ ϑ (kerScal χ η σ m h R x v) (gapShift Fr h x v))))
    {w : ℝ → (Fin 4 → ℤ) → ℝ} (hw : ∀ v ∈ Icc (R / 4) (3 * R), Summable (w v))
    (hbound : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y n, ‖torusCoeff (fun x' =>
      pairKer S Em Ep m₀ ϑ (kerScal χ η σ m h R x v) (gapShift Fr h x v) x' y) n‖ ≤ w v n)
    (hshb : ∀ y, pairAmp Em Ep y ≠ 0 → |corrU h y| ≤ R / 4)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφs : Function.support φ ⊆ Icc (R / 2) (2 * R))
    (hdiag : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y, pairAmp Em Ep y ≠ 0 →
      pairKer S Em Ep m₀ ϑ (kerScal χ η σ m h R x v) (gapShift Fr h x v) y y =
        φ (v + corrU h y)) :
    blockFn (lawPairRS (suppRefl (sumBase base) c)) (constEdge (edgeLim Dm.toTruncBlocks Wm x))
      (constEdge (edgeLim Dp.toTruncBlocks Wp x))
      (TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R
        (lawU (suppRefl (sumBase base) c) hT Fr)) R x =
        ∫ u, φ u := by
  refine blockFn_eq_integral_of_edgeData Hm Hp hWm hWp hsum_m hsum_p _ hR
    (F := fun v => qiuKernelFn (lawP (suppRefl (sumBase base) c) hT Fr) χ η σ m h R (x : ℂ) v)
    hF hC hCm hCp
    (fun v _ => ?_) (fun v _ n => qiuKernelU_eq _ _ _ _ _ _ _ _ n _ v) hsum
    (ρ := fun y => (pairAmp Em Ep y : ℂ)) (Complex.continuous_ofReal.comp hρ) (fun y hy => ?_) ?_
    (S := fun v => pairKer S Em Ep m₀ ϑ (kerScal χ η σ m h R x v) (gapShift Fr h x v)) hSc
    (fun v _ y x' hx' => ?_) hw hbound
    (fun v hv a b x' => pairFn_qiu_eq_integral hT Fr Hm Hp Em Ep hS hm hm1 hϑ χ η σ m h R v
      (hgap v hv x') (hsep v hv x') a b)
    (corrU h).continuous (fun y hy => hshb y (Complex.ofReal_ne_zero.1 hy)) hφ hφs
    (fun v hv y hy => hdiag v hv y (Complex.ofReal_ne_zero.1 hy))
  · refine Function.support_subset_iff'.2 fun x' hx' => ?_
    have : χ x' = 0 := by by_contra h0; exact hx' (hχ h0)
    rw [qiuKernelFn_real, kerScal, KernelDerivative.cutoff, this, zero_mul, zero_mul, zero_smul]
  · exact hρs (Complex.ofReal_ne_zero.1 hy)
  · rw [integral_complex_ofReal, hρ1, Complex.ofReal_one]
  · refine hχ fun h0 => hx' ?_
    simp [pairKer, kerScal, KernelDerivative.cutoff, h0]

/-- **The edge vectors of Qiu's blocks are `EdgeTests`**: planar position `qiuPos` with the sign
`s` of the side, density `ρ`, transverse profile `h⁻² f(· - 2h e)`, outer tests moved past the
slab. -/
noncomputable def EdgeTests.ofQiu {D : SlabBlockData base c} {χ' : ℝ × ℝ → ℝ}
    {Wf : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)} (P : QiuProfile d) (E : QiuNormal c)
    (s : ℤˣ) (hD : ∀ b n, blkTest D b n = qiuShifted P E b (signIdx s n)) (Pl : PlanarFrame d)
    (hL : ∀ z, Pl.L z = c.real.L z) (hY : ∀ z, Pl.Y z = P.Y z) (he : Pl.e = E.e)
    (H : EdgeData D.toTruncBlocks χ' Wf x) {k : ℕ} {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ}
    {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hu : ∀ A, χ' A ≠ 0 → ∃ a : MonoApprox (suppFamily (sumBase base)) hd'.out id (H.u A) (G A) R,
      ∀ n i, a.j n i ∈ posIdx (suppFamily (sumBase base)) c.real) :
    EdgeTests (T := suppFamily (sumBase base)) (c := c) χ' H.g k :=
  EdgeTests.ofEdgeData D H hR hu (qiuPos Pl P.h_pos.ne' s) (qiuPlanar P s) (qiuTrans P E)
    fun n z => by rw [hD, hD]; exact qiuShifted_phase P E Pl hL hY he s n z

omit hd' [Countable B] [MomentScales d] in
/-- The hypothesis `hD` of `EdgeTests.ofQiu` for Qiu's blocks with the sign `s`. -/
theorem blkTest_qiuBlockData_signed (base₀ : B → SuppBase d) (P : QiuProfile d) (E : QiuNormal c)
    (v : Fin d → ℚ) (hv : realVec v = (4 * P.h) • E.e) (s : ℤˣ) (b : Bool) (n : ℤ × ℤ) :
    blkTest ((qiuBlockData base₀ P E v hv).signed s) b n = qiuShifted P E b (signIdx s n) := by
  cases b <;> rfl

end Block

end StatMech.Ising.Scaling.Law.TwoSep
