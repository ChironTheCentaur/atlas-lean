/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawL4Rep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetDerivs
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuTower
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedModel

/-!
# The `L⁴` Representatives `hrep` of Eq. `(one)`

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`, `lem:cost`. `eq_one_qiuAt` asks (`hrep`) that every offset coefficient of
the right side vectors at a real angle be the class of an `L⁴` half-space variable, with `L⁴` norm
`≤ C₁ fourierWeight q`, one `C₁` for all frames, heights and angles. This file supplies it for
the moved vectors `offU A = [∏ᵢ X(G0 i (· + φ A))]` of smooth compactly supported base tests.

* `abs_iterD_le_of_norm_le`: derivative tests along vectors of norm `≤ 1` are bounded by the
  derivatives of order `≤ 4` of the test itself. This is what makes the constant uniform in the
  height: the offset directions are `h e` and `h u` with `h ≤ 1/4`.
* `exists_rep_offsetCoeff_offU`: over any family with supported density, if `W A z` is the model
  vector `offW A` at every offset where the cutoff is nonzero, then `offsetCoeff χ W q z` is the
  class of an `L⁴` variable, a.e. equal to `coeffE χ offU q`, of norm
  `≤ stripRepConst d R K B · fourierWeight q`.
* `hrep_qiuAt`: the hypothesis `hrep` of `eq_one_qiuAt`, verbatim, for coefficients
  `Wp α k q = offsetCoeff χ (WW α k) q`, with that constant.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawStripRep

open Filter Topology MeasureTheory Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.LawPairing StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.OffsetFourierDecay StatMech.Ising.Scaling.OffsetDerivsMove
open scoped ENNReal ContDiff

variable {d : ℕ}

/-- Derivative tests of orders `p, q ≤ 2` along vectors of norm `≤ 1` are bounded by the
derivatives of order `≤ 4` of the test. -/
theorem abs_iterD_le_of_norm_le {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {a b : Fin d → ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {B : ℝ} (hB : ∀ n ≤ 4, ∀ z, ‖iteratedFDeriv ℝ n g z‖ ≤ B)
    {p q : ℕ} (hp : p ≤ 2) (hq : q ≤ 2) (z : Fin d → ℝ) : |iterD a b p q g z| ≤ B := by
  refine (abs_iterD_le hg a b p q z).trans ?_
  have h1 : ‖a‖ ^ p * ‖b‖ ^ q ≤ 1 :=
    (mul_le_mul (pow_le_one₀ (norm_nonneg _) ha) (pow_le_one₀ (norm_nonneg _) hb)
      (by positivity) zero_le_one).trans_eq (one_mul 1)
  calc ‖a‖ ^ p * ‖b‖ ^ q * ‖iteratedFDeriv ℝ (q + p) g z‖
      ≤ 1 * ‖iteratedFDeriv ℝ (q + p) g z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ B := by rw [one_mul]; exact hB _ (by omega) z

/-- The constant of the `L⁴` representatives: cutoff bound `K`, test bound `B`, boxes `R`. -/
noncomputable def stripRepConst (d : ℕ) {k : ℕ} (R : Fin k → ℕ) (K B : ℝ) : ℝ :=
  4 * (16 * K ^ 2 * offN d R B)

theorem stripRepConst_nonneg {k : ℕ} (R : Fin k → ℕ) (K : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ stripRepConst d R K B := by
  have := offN_nonneg d R hB
  unfold stripRepConst; positivity

section Rep

variable [hd : Fact (2 < d)] {T : TestFamily d} {c : ChartMirror d}
  (F : FamilyReflection T c.real) {k : ℕ} {G0 : Fin k → (Fin d → ℝ) → ℝ} {e₀ a b : Fin d → ℝ}
  {R : Fin k → ℕ}

/-- **`hrep` for the moved vector**: if `W A z` is the model offset vector wherever the cutoff
`χ = c₁ ⊗ c₂` is nonzero, its offset coefficient is the class of an `L⁴` half-space variable of
norm `≤ stripRepConst d R K B · fourierWeight q`. -/
theorem exists_rep_offsetCoeff_offU [MomentScales d] (hT : IsSuppDense T c.real) (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox c.real G0 e₀ a b R) {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂)
    {K : ℝ} (hK0 : 0 ≤ K) (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {B : ℝ} (hB0 : 0 ≤ B) (hBd : ∀ p ≤ 2, ∀ q ≤ 2, ∀ i z, |iterD a b p q (G0 i) z| ≤ B)
    {W : ℝ × ℝ → ℂ → lawE F} {x : ℝ}
    (hW : ∀ A : ℝ × ℝ, c₁ 0 A.1 * c₂ 0 A.2 ≠ 0 → W A x = offW F hT hG hB A) (q : ℤ × ℤ) :
    ∃ Wq : OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
        (halfV (T := T) (posIdx T c.real) hd.out),
      (Wq : lawE F) = offsetCoeff (fun A => c₁ 0 A.1 * c₂ 0 A.2) W q x ∧
      (Wq.vec : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd.out : Measure (ℕ → ℝ))]
        ((coeffE (fun A => c₁ 0 A.1 * c₂ 0 A.2) (offU (hd := hd.out) hT hR hG hB) q :
          Lp ℂ 4 (isingLaw T hd.out : Measure (ℕ → ℝ))) : (ℕ → ℝ) → ℂ) ∧
      MemLp (Wq.vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd.out : Measure (ℕ → ℝ)) ∧
      eLpNorm (Wq.vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd.out : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal (stripRepConst d R K B * fourierWeight q) := by
  obtain ⟨D, hD⟩ := offsetDerivs_offU (hd := hd.out) hT hR hG hGc hB hc₁ hc₂ hK0 hK₁ hK₂ hB0 hBd
  exact hrep_of_derivs (R := reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
    (V := halfV (T := T) (posIdx T c.real) hd.out) (Submodule.isClosed_topologicalClosure _)
    (W := W) (S := {x}) (u := fun _ => offU (hd := hd.out) hT hR hG hB)
    (fun _ _ A _ => mem_halfV_offU hT hR hG hB A) (fun _ _ => D) (fun _ _ => hD)
    (fun y hy A _ h => by
      rw [mem_singleton_iff.1 hy, hW A h]
      exact offW_eq F hT hR hG hB A) q x rfl

end Rep

section Qiu

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d} [hd' : Fact (2 < d)]

/-- **`hrep` of `eq_one_qiuAt`**: for `Wp α k q = offsetCoeff χ (WW α k) q`, where `WW α k A x` is
the model offset vector of base tests `G0 α k x` with derivatives of order `≤ 4` bounded by one
`B`, offset directions of norm `≤ 1` and boxes `R`, the representatives exist with the single
constant `stripRepConst d R K B` for every frame `α`, height `k` and angle `|x| ≤ X`. -/
theorem hrep_qiuAt [MomentScales d] {μc cs : ℝ} (hμ : 0 < μc) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
    {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) (base₀ : B₀ → SuppBase d) (P₀ : QiuProfile d)
    (E : QiuNormal c)
    (hT : IsSuppDense (suppFamily (sumBase (qiuTowerBase base₀
      (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) c.real)
    {m : ℕ} {R : Fin m → ℕ} (hR : ∀ i, 1 ≤ R i) {X : ℝ}
    {G0 : ℝ → ℕ → ℝ → Fin m → (Fin d → ℝ) → ℝ} {v a b : ℝ → ℕ → ℝ → Fin d → ℝ}
    (hG : ∀ α k x i, ContDiff ℝ ∞ (G0 α k x i))
    (hGc : ∀ α k x i, HasCompactSupport (G0 α k x i))
    (hB : ∀ α k x, OffsetBox c.real (G0 α k x) (v α k x) (a α k x) (b α k x) R)
    (ha : ∀ α k x, ‖a α k x‖ ≤ 1) (hb : ∀ α k x, ‖b α k x‖ ≤ 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hBd : ∀ α k x i, ∀ n ≤ 4, ∀ z, ‖iteratedFDeriv ℝ n (G0 α k x i) z‖ ≤ B)
    {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ} (hK0 : 0 ≤ K)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {WW : ℝ → ℕ → ℝ × ℝ → ℂ → lawE (suppRefl (sumBase (qiuTowerBase base₀
      (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)}
    (hWW : ∀ α k, ∀ x : ℝ, |x| ≤ X → ∀ A : ℝ × ℝ, c₁ 0 A.1 * c₂ 0 A.2 ≠ 0 →
      WW α k A x = offW (suppRefl (sumBase (qiuTowerBase base₀
        (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c) hT (hG α k x) (hB α k x) A) :
    ∀ α k q, ∀ x : ℝ, |x| ≤ X →
      ∃ W : OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) c.real) hd'.out),
        (W : lawE (suppRefl (sumBase (qiuTowerBase base₀
          (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)) =
            offsetCoeff (fun A => c₁ 0 A.1 * c₂ 0 A.2) (WW α k) q x ∧
        MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ∧
        eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ≤
          ENNReal.ofReal (stripRepConst d R K B * fourierWeight q) := by
  intro α k q x hx
  obtain ⟨W, h1, -, h3, h4⟩ := exists_rep_offsetCoeff_offU _ hT hR (hG α k x) (hGc α k x)
    (hB α k x) hc₁ hc₂ hK0 hK₁ hK₂ hB0
    (fun p hp q hq i z => abs_iterD_le_of_norm_le (hG α k x i) (ha α k x) (hb α k x)
      (hBd α k x i) hp hq z) (hWW α k x hx) q
  exact ⟨W, h1, h3, h4⟩

end Qiu

end StatMech.Ising.Scaling.LawStripRep
