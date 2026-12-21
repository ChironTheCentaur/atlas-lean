/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHalfPoleSchurCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastKernelCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHalfPoleSchurCert

/-!
# Parent-Rectangle Continuum Facts (`P46-C2b`, shared continuum)

The continuum (Δ-box) part of a tile certificate depends on the rectangle only through the
enclosures of the functional on that rectangle. A Δ-box checked once on a *parent* rectangle
`P` therefore gives a pointwise semantic fact at every `(Δ_σ, Δ_ε) ∈ P`, and so on every tile
`R ⊆ P` that uses the same functional `α`.

* `EvenSegSem` / `OddSegSem`: the semantic block fact at one point, for one spin and a
  Δ-window `[a, b]`.
* `checkEvenSegFast` / `checkOddSegFast`: a box chain ending at `b` (not at the cone cut);
  `evenSegOn_of_check` / `oddSegOn_of_check` turn a passing chain on `P` into the semantic fact
  on all of `P` (same box checkers `checkEvenBoxFast` / `checkOddBoxFast`, no new arithmetic).
* `EvenFromSem` / `OddFromSem`: the fact for all `Δ ≥ a`; built from segments and the cone tail.
* `not_isingMixedODE_on_rect_bi_fast_halfpole_schur_sem`: the master tile theorem with the
  continuum hypotheses replaced by those semantic facts.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

section ParentContinuum

/-- Even cone hypothesis at one point (as produced by a tile's own cone check). -/
def EvenConeAt (L : ℕ) (hL : Odd L) (Dα : ℕ) (αList : Fin 5 → List ℤ) (p0N : ℤ) (Dp : ℕ)
    (wStart : ℤ) (Dw : ℕ) (ds de : ℝ) : Prop :=
  ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
    2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
    ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y

/-- Odd (physical) cone hypothesis at one point. -/
def OddConeAt (L : ℕ) (hL : Odd L) (Dα : ℕ) (αList : Fin 5 → List ℤ) (p0N : ℤ) (Dp : ℕ)
    (ds de : ℝ) : Prop :=
  ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
    0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
    0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p

/-- Even block positivity at `(ds, de)`, spin `ℓ`, for every `Δ ∈ [aN/aD, bN/bD]`. -/
def EvenSegSem (L : ℕ) (hL : Odd L) (Dα : ℕ) (αList : Fin 5 → List ℤ) (p0N : ℤ) (Dp : ℕ)
    (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (bN : ℤ) (bD : ℕ) (ds de : ℝ) : Prop :=
  ∀ (wStart : ℤ) (Dw : ℕ), 0 < Dw → 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2 →
    EvenConeAt L hL Dα αList p0N Dp wStart Dw ds de →
    ∀ Δ : ℝ, (aN : ℝ) / (aD : ℝ) ≤ Δ → Δ ≤ (bN : ℝ) / (bD : ℝ) →
    ∀ B : MixedEvenBlockDataL L hL ds de Δ ℓ,
      EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
      ∀ x y : ℝ, 0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y)

/-- Even block positivity at `(ds, de)`, spin `ℓ`, for every `Δ ≥ aN/aD`. -/
def EvenFromSem (L : ℕ) (hL : Odd L) (Dα : ℕ) (αList : Fin 5 → List ℤ) (p0N : ℤ) (Dp : ℕ)
    (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (ds de : ℝ) : Prop :=
  ∀ (wStart : ℤ) (Dw : ℕ), 0 < Dw → 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2 →
    EvenConeAt L hL Dα αList p0N Dp wStart Dw ds de →
    ∀ Δ : ℝ, (aN : ℝ) / (aD : ℝ) ≤ Δ →
    ∀ B : MixedEvenBlockDataL L hL ds de Δ ℓ,
      EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
      ∀ x y : ℝ, 0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y)

/-- Odd block positivity at `(ds, de)`, spin `ℓ`, for every `Δ ∈ [aN/aD, bN/bD]`. -/
def OddSegSem (L : ℕ) (hL : Odd L) (Dα : ℕ) (αList : Fin 5 → List ℤ) (p0N : ℤ) (Dp : ℕ)
    (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (bN : ℤ) (bD : ℕ) (ds de : ℝ) : Prop :=
  OddConeAt L hL Dα αList p0N Dp ds de →
    ∀ Δ : ℝ, (aN : ℝ) / (aD : ℝ) ≤ Δ → Δ ≤ (bN : ℝ) / (bD : ℝ) → (ℓ = 0 → 3 ≤ Δ) →
    ∀ B : MixedOddBlockDataL L hL ds de Δ ℓ,
      OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n) →
      0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec

/-- Odd block positivity at `(ds, de)`, spin `ℓ`, for every `Δ ≥ aN/aD`. -/
def OddFromSem (L : ℕ) (hL : Odd L) (Dα : ℕ) (αList : Fin 5 → List ℤ) (p0N : ℤ) (Dp : ℕ)
    (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (ds de : ℝ) : Prop :=
  OddConeAt L hL Dα αList p0N Dp ds de →
    ∀ Δ : ℝ, (aN : ℝ) / (aD : ℝ) ≤ Δ → (ℓ = 0 → 3 ≤ Δ) →
    ∀ B : MixedOddBlockDataL L hL ds de Δ ℓ,
      OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n) →
      0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec

/-- A fact that holds at every point of the rectangle `[sLoN, sHiN] × [eLoN, eHiN] / Dr`. -/
def OnRect (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (F : ℝ → ℝ → Prop) : Prop :=
  ∀ ds de : ℝ, (sLoN : ℝ) / (Dr : ℝ) ≤ ds → ds ≤ (sHiN : ℝ) / (Dr : ℝ) →
    (eLoN : ℝ) / (Dr : ℝ) ≤ de → de ≤ (eHiN : ℝ) / (Dr : ℝ) → F ds de

/-- Boolean sub-rectangle test (`R ⊆ P`, cross-multiplied, `0 < DrR`, `0 < DrP`). -/
def rectSubB (sLoR sHiR eLoR eHiR : ℤ) (DrR : ℕ) (sLoP sHiP eLoP eHiP : ℤ) (DrP : ℕ) : Bool :=
  decide (0 < DrR) && decide (0 < DrP) &&
  decide (sLoP * (DrR : ℤ) ≤ sLoR * (DrP : ℤ)) && decide (sHiR * (DrP : ℤ) ≤ sHiP * (DrR : ℤ)) &&
  decide (eLoP * (DrR : ℤ) ≤ eLoR * (DrP : ℤ)) && decide (eHiR * (DrP : ℤ) ≤ eHiP * (DrR : ℤ))

theorem div_le_div_of_cross {a b : ℤ} {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (h : a * (d : ℤ) ≤ b * (c : ℤ)) : (a : ℝ) / (c : ℝ) ≤ (b : ℝ) / (d : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_div_iff₀ hcR hdR]; exact_mod_cast h

/-- Restriction of a rectangle fact to a sub-rectangle. -/
theorem OnRect.mono {sLoP sHiP eLoP eHiP : ℤ} {DrP : ℕ} {F : ℝ → ℝ → Prop}
    (hP : OnRect sLoP sHiP eLoP eHiP DrP F)
    {sLoR sHiR eLoR eHiR : ℤ} {DrR : ℕ}
    (hsub : rectSubB sLoR sHiR eLoR eHiR DrR sLoP sHiP eLoP eHiP DrP = true) :
    OnRect sLoR sHiR eLoR eHiR DrR F := by
  unfold rectSubB at hsub
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
  obtain ⟨⟨⟨⟨⟨hR, hP0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hsub
  intro ds de hs0 hs1 he0 he1
  exact hP ds de ((div_le_div_of_cross hP0 hR h1).trans hs0)
    (hs1.trans (div_le_div_of_cross hR hP0 h2))
    ((div_le_div_of_cross hP0 hR h3).trans he0) (he1.trans (div_le_div_of_cross hR hP0 h4))

/-! ### Composition: segments and cone tail -/

theorem EvenSegSem.toFrom {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ}
    {Dp : ℕ} {ℓ : ℕ} {aN bN cN : ℤ} {aD bD cD : ℕ} {ds de : ℝ}
    (hseg : EvenSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD ds de)
    (hfrom : EvenFromSem L hL Dα αList p0N Dp ℓ cN cD ds de)
    (hcb : (cN : ℝ) / (cD : ℝ) ≤ (bN : ℝ) / (bD : ℝ)) :
    EvenFromSem L hL Dα αList p0N Dp ℓ aN aD ds de := by
  intro wStart Dw hDw hbound hcone Δ hΔ B hode x y
  by_cases hle : Δ ≤ (bN : ℝ) / (bD : ℝ)
  · exact hseg wStart Dw hDw hbound hcone Δ hΔ hle B hode x y
  · exact hfrom wStart Dw hDw hbound hcone Δ (hcb.trans (le_of_not_ge hle)) B hode x y

theorem OddSegSem.toFrom {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ}
    {Dp : ℕ} {ℓ : ℕ} {aN bN cN : ℤ} {aD bD cD : ℕ} {ds de : ℝ}
    (hseg : OddSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD ds de)
    (hfrom : OddFromSem L hL Dα αList p0N Dp ℓ cN cD ds de)
    (hcb : (cN : ℝ) / (cD : ℝ) ≤ (bN : ℝ) / (bD : ℝ)) :
    OddFromSem L hL Dα αList p0N Dp ℓ aN aD ds de := by
  intro hcone Δ hΔ hgap B hode
  by_cases hle : Δ ≤ (bN : ℝ) / (bD : ℝ)
  · exact hseg hcone Δ hΔ hle hgap B hode
  · exact hfrom hcone Δ (hcb.trans (le_of_not_ge hle)) hgap B hode

/-- Cone tail: above the cut `p0N / Dp` every even block is positive by the cone alone. -/
theorem evenFromSem_tail {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ}
    {Dp : ℕ} (hDp : 0 < Dp) (hp0 : 0 < p0N) {ℓ : ℕ} {aN : ℤ} {aD : ℕ} (haD : 0 < aD)
    (hcut : p0N * (aD : ℤ) ≤ aN * (Dp : ℤ)) {ds de : ℝ} :
    EvenFromSem L hL Dα αList p0N Dp ℓ aN aD ds de := by
  intro wStart Dw hDw hbound hcone Δ hΔ B hode x y
  have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := (div_le_div_of_cross hDp haD hcut).trans hΔ
  refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
  intro k _
  have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
    have h0 := casimir3d_ge_cone_lo_fk hDw hDp hp0 hbound Δ (Δ + 2 * (k : ℝ)) (by linarith)
    have hle : casimir3d Δ 0 ≤ casimir3d Δ ℓ := by
      unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
    exact h0.trans hle
  have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
    rcases B.hunit with ⟨rfl, hΔu⟩ | ⟨hℓ2, _, hΔu⟩
    · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith
    · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      unfold casimir3d; nlinarith
  exact hcone (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) (by linarith) hC_lo hC_hi x y

/-- Cone tail for odd blocks. -/
theorem oddFromSem_tail {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ}
    {Dp : ℕ} (hDp : 0 < Dp) {ℓ : ℕ} {aN : ℤ} {aD : ℕ} (haD : 0 < aD)
    (hcut : p0N * (aD : ℤ) ≤ aN * (Dp : ℤ)) {ds de : ℝ} :
    OddFromSem L hL Dα αList p0N Dp ℓ aN aD ds de := by
  intro hconeO Δ hΔ hgap B hode
  have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := (div_le_div_of_cross hDp haD hcut).trans hΔ
  have hpiv : ∀ n : ℕ, 1 ≤ n →
      diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0 := by
    intro n hn
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
    · exact (oddDiagODEPivot_pos (Or.inl ⟨rfl, hgap rfl⟩) hn).ne'
    · exact (oddDiagODEPivot_pos (Or.inr ⟨hℓ1, hΔu⟩) hn).ne'
  refine B.pair_nonneg_of_diagODE hode hpiv (mixedVecOfIntList L Dα αList) 0 (by simp) ?_
  intro k _
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hC_bounds : 0 ≤ casimir3d Δ ℓ ∧ casimir3d Δ ℓ ≤ 2 * (Δ + (k : ℝ)) ^ 2 := by
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
    · unfold casimir3d; simp; constructor <;> nlinarith [hgap rfl]
    · have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
      unfold casimir3d; constructor <;> nlinarith
  have hc := hconeO (casimir3d Δ ℓ) (Δ + (k : ℝ)) (by linarith) hC_bounds.1 hC_bounds.2
  rcases Nat.even_or_odd (ℓ + k) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
  · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2


/-! ### Segment box chains -/

/-- Even box chain for spin `ℓ` that must reach `bN / bD` (instead of the cone cut). -/
def checkEvenSegFast (S L : ℕ) (sqrt2I : SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (m11Col m12Col m22Col : WPolyI)
    (hsI hσI heI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (bN : ℤ) (bD : ℕ)
    (curN : ℤ) (curD : ℕ) : List EvenFastBox → Bool
  | [] => decide (bN * (curD : ℤ) ≤ curN * (bD : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkEvenBoxFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI ℓ p0N Dp box &&
    checkEvenSegFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI ℓ p0N Dp
      bN bD box.hiN box.DΔ rest

theorem checkEvenSegFast_nil {S L : ℕ} {sqrt2I : SInterval}
    {m11C3 m12C3 m22C3 : WPolyC3} {m11Col m12Col m22Col : WPolyI}
    {hsI hσI heI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {bN : ℤ} {bD : ℕ} {curN : ℤ} {curD : ℕ}
    (h : bN * (curD : ℤ) ≤ curN * (bD : ℤ)) :
    checkEvenSegFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp bN bD curN curD [] = true := by
  simp [checkEvenSegFast, h]

theorem checkEvenSegFast_cons {S L : ℕ} {sqrt2I : SInterval}
    {m11C3 m12C3 m22C3 : WPolyC3} {m11Col m12Col m22Col : WPolyI}
    {hsI hσI heI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {bN : ℤ} {bD : ℕ} {curN : ℤ} {curD : ℕ}
    {box : EvenFastBox} {rest : List EvenFastBox}
    (hD : 0 < box.DΔ) (hlink : box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))
    (hb : checkEvenBoxFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp box = true)
    (hr : checkEvenSegFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp bN bD box.hiN box.DΔ rest = true) :
    checkEvenSegFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp bN bD curN curD (box :: rest) = true := by
  simp [checkEvenSegFast, hD, hlink, hb, hr]

/-- Odd box chain for spin `ℓ` that must reach `bN / bD`. -/
def checkOddSegFast (S L : ℕ) (sqrt2I : SInterval)
    (pPosQ2 pNegQ2 : WPolyQ2) (pPosCol pNegCol : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (bN : ℤ) (bD : ℕ)
    (curN : ℤ) (curD : ℕ) : List OddFastBox → Bool
  | [] => decide (bN * (curD : ℤ) ≤ curN * (bD : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkOddBoxFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr ℓ p0N Dp box &&
    checkOddSegFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr ℓ p0N Dp
      bN bD box.hiN box.DΔ rest

theorem checkOddSegFast_nil {S L : ℕ} {sqrt2I : SInterval}
    {pPosQ2 pNegQ2 : WPolyQ2} {pPosCol pNegCol : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {bN : ℤ} {bD : ℕ}
    {curN : ℤ} {curD : ℕ} (h : bN * (curD : ℤ) ≤ curN * (bD : ℤ)) :
    checkOddSegFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr ℓ p0N Dp
      bN bD curN curD [] = true := by
  simp [checkOddSegFast, h]

theorem checkOddSegFast_cons {S L : ℕ} {sqrt2I : SInterval}
    {pPosQ2 pNegQ2 : WPolyQ2} {pPosCol pNegCol : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {bN : ℤ} {bD : ℕ}
    {curN : ℤ} {curD : ℕ} {box : OddFastBox} {rest : List OddFastBox}
    (hD : 0 < box.DΔ) (hlink : box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))
    (hb : checkOddBoxFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp box = true)
    (hr : checkOddSegFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr ℓ p0N Dp
      bN bD box.hiN box.DΔ rest = true) :
    checkOddSegFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr ℓ p0N Dp
      bN bD curN curD (box :: rest) = true := by
  simp [checkOddSegFast, hD, hlink, hb, hr]

/-- Pointwise even chain soundness. `strict`: `cur < Δ`; the chain must be non-empty to cover
`Δ = cur` (handled by `evenSeg_chain_sem`). -/
private theorem evenSeg_chain_strict {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {s0 hs e0 he σ0 : ℝ} {hsI hσI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhσ : hσI.Mem S ((hs + he) / 2)) (hhe : heI.Mem S he)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    {m11C3 m12C3 m22C3 : WPolyC3} {m11Col m12Col m22Col : WPolyI}
    {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (hm11 : WPolyC3Encloses S L hs m11C3 f11)
    (hm12 : WPolyC3Encloses S L ((hs + he) / 2) m12C3 f12)
    (hm22 : WPolyC3Encloses S L he m22C3 f22)
    {ds de : ℝ}
    (hδs0 : -hs ≤ ds - s0) (hδs1 : ds - s0 ≤ hs)
    (hδe0 : -he ≤ de - e0) (hδe1 : de - e0 ≤ he)
    (hσ_eq : (ds + de) / 2 - σ0 = ((ds - s0) + (de - e0)) / 2)
    (hm11C : WPolyEncloses S L m11Col (fun C p => f11 (ds - s0) C p))
    (hm12C : WPolyEncloses S L m12Col (fun C p => f12 ((ds + de) / 2 - σ0) C p))
    (hm22C : WPolyEncloses S L m22Col (fun C p => f22 (de - e0) C p))
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 (ds - s0) C p * x ^ 2 +
        2 * f12 ((ds + de) / 2 - σ0) C p * x * y +
        f22 (de - e0) C p * y ^ 2)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcone : EvenConeAt L hL Dα αList p0N Dp wStart Dw ds de)
    {ℓ : ℕ} {bN : ℤ} {bD : ℕ} (hbD : 0 < bD) (boxes : List EvenFastBox) :
    ∀ (curN : ℤ) (curD : ℕ), 0 < curD →
      checkEvenSegFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
        ℓ p0N Dp bN bD curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) < Δ → Δ ≤ (bN : ℝ) / (bD : ℝ) →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) → ∀ x y : ℝ,
        0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ hΔ hΔb B hode x y
    unfold checkEvenSegFast at hok; simp only [decide_eq_true_eq] at hok
    have h1 := div_le_div_of_cross hbD hcurD hok
    exact absurd (hΔb.trans h1) (not_le.mpr hΔ)
  | cons box rest ih =>
    intro curN curD hcurD hok Δ hΔ hΔb B hode x y
    unfold checkEvenSegFast at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hlo_le := div_le_div_of_cross hDΔ hcurD hlink
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · exact evenBoxFast_nonneg hL hS h2 hDα αList hhs hhσ hhe hhs_nn hhe_nn hm11 hm12 hm22
        hδs0 hδs1 hδe0 hδe1 hσ_eq hm11C hm12C hm22C hquad hDw hDp hp0 hbound hcone hbox
        (hlo_le.trans hΔ.le) hle B hode x y
    · exact ih box.hiN box.DΔ hDΔ hrest (lt_of_not_ge hle) hΔb B hode x y

/-- Pointwise odd chain soundness (strict start). -/
private theorem oddSeg_chain_strict {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pPosQ2 pNegQ2 : WPolyQ2} {pPosCol pNegCol : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hPos : WPolyQ2Encloses S L (((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
      (((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) pPosQ2
      (fun ts te C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList)
        (((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + ts)
        (((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + te) C 1 p))
    (hNeg : WPolyQ2Encloses S L (((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
      (((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) pNegQ2
      (fun ts te C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList)
        (((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + ts)
        (((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + te) C (-1) p))
    (hPosC : WPolyEncloses S L pPosCol
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p))
    (hNegC : WPolyEncloses S L pNegCol
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p))
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp)
    (hconeO : OddConeAt L hL Dα αList p0N Dp ds de)
    {ℓ : ℕ} {bN : ℤ} {bD : ℕ} (hbD : 0 < bD) (boxes : List OddFastBox) :
    ∀ (curN : ℤ) (curD : ℕ), 0 < curD →
      checkOddSegFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
        ℓ p0N Dp bN bD curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) < Δ → Δ ≤ (bN : ℝ) / (bD : ℝ) → (ℓ = 0 → 3 ≤ Δ) →
      ∀ (B : MixedOddBlockDataL L hL ds de Δ ℓ),
        OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n) →
        0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ hΔ hΔb hgap B hode
    unfold checkOddSegFast at hok; simp only [decide_eq_true_eq] at hok
    have h1 := div_le_div_of_cross hbD hcurD hok
    exact absurd (hΔb.trans h1) (not_le.mpr hΔ)
  | cons box rest ih =>
    intro curN curD hcurD hok Δ hΔ hΔb hgap B hode
    unfold checkOddSegFast at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hlo_le := div_le_div_of_cross hDΔ hcurD hlink
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · exact oddBoxFast_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg hPosC
        hNegC hDp hconeO hbox (hlo_le.trans hΔ.le) hle hgap B hode
    · exact ih box.hiN box.DΔ hDΔ hrest (lt_of_not_ge hle) hΔb hgap B hode

/-! ### Rectangle-level segment facts (the parent module's theorems) -/

/-- **Even segment on a rectangle.** A passing non-empty even chain for spin `ℓ` from `aN/aD`
to `bN/bD` on rectangle `P` (with `P`'s own matrix / collapse checks) gives `EvenSegSem` at every
point of `P`. -/
theorem evenSegOn_of_check {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (m11C3 m12C3 m22C3 : WPolyC3) (m11Col m12Col m22Col : WPolyI)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
    (hmat : checkEvenMatC3 S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11C3 m12C3 m22C3 = true)
    (hm11Col : WPolyI.checkEncloses L (m11C3.collapse S L (rectHalfI S sLoN sHiN Dr)) m11Col = true)
    (hm12Col : WPolyI.checkEncloses L
      (m12C3.collapse S L (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))) m12Col =
      true)
    (hm22Col : WPolyI.checkEncloses L (m22C3.collapse S L (rectHalfI S eLoN eHiN Dr)) m22Col = true)
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ) (hbD : 0 < bD)
    (box : EvenFastBox) (rest : List EvenFastBox)
    (hchain : checkEvenSegFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col
      (rectHalfI S sLoN sHiN Dr) (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))
      (rectHalfI S eLoN eHiN Dr) ℓ p0N Dp bN bD aN aD (box :: rest) = true) :
    OnRect sLoN sHiN eLoN eHiN Dr (EvenSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD) := by
  intro ds de hs0 hs1 he0 he1
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  set hσ : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  have hhs_nn : 0 ≤ hs := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hsle) (by positivity)
  have hhe_nn : 0 ≤ he := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hele) (by positivity)
  have hhsI : (rectHalfI S sLoN sHiN Dr).Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hheI : (rectHalfI S eLoN eHiN Dr).Mem S he := SInterval.mem_ofRat hS _ hDr2
  have hhσI : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S hσ :=
    SInterval.mem_ofRat hS _ hDr4
  have hhσ_eq : hσ = (hs + he) / 2 := by
    simp only [hσ, hs, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hσ0_eq : (ds + de) / 2 - σ0 = ((ds - s0) + (de - e0)) / 2 := by
    simp only [σ0, s0, e0, Int.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hδs0 : -hs ≤ ds - s0 := by
    have : s0 - hs = (sLoN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδs1 : ds - s0 ≤ hs := by
    have : s0 + hs = (sHiN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδe0 : -he ≤ de - e0 := by
    have : e0 - he = (eLoN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδe1 : de - e0 ≤ he := by
    have : e0 + he = (eHiN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδσ0 : -hσ ≤ (ds + de) / 2 - σ0 := by rw [hhσ_eq, hσ0_eq]; linarith
  have hδσ1 : (ds + de) / 2 - σ0 ≤ hσ := by rw [hhσ_eq, hσ0_eq]; linarith
  obtain ⟨f11, f12, f22, hm11, hm12, hm22, hquad_all⟩ :=
    checkEvenMatC3_encloses hL hS hDα αList eqTableW heqT m11C3 m12C3 m22C3 hDr hmat
  have hquad := hquad_all ds de
  have hm11C : WPolyEncloses S L m11Col (fun C p => f11 (ds - s0) C p) :=
    (hm11.collapse_encloses hS hhsI hδs0 hδs1).of_checkEncloses hS hm11Col
  have hm12C : WPolyEncloses S L m12Col (fun C p => f12 ((ds + de) / 2 - σ0) C p) :=
    (hm12.collapse_encloses hS hhσI hδσ0 hδσ1).of_checkEncloses hS hm12Col
  have hm22C : WPolyEncloses S L m22Col (fun C p => f22 (de - e0) C p) :=
    (hm22.collapse_encloses hS hheI hδe0 hδe1).of_checkEncloses hS hm22Col
  have hm12' : WPolyC3Encloses S L ((hs + he) / 2) m12C3 f12 := by rwa [← hhσ_eq]
  have hhσI' : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S
      ((hs + he) / 2) := by rwa [← hhσ_eq]
  intro wStart Dw hDw hbound hcone Δ hΔa hΔb B hode x y
  unfold checkEvenSegFast at hchain
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchain
  rcases hchain with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
  have hlo_le := div_le_div_of_cross hDΔ haD hlink
  by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
  · exact evenBoxFast_nonneg hL hS h2 hDα αList hhsI hhσI' hheI hhs_nn hhe_nn hm11 hm12' hm22
      hδs0 hδs1 hδe0 hδe1 hσ0_eq hm11C hm12C hm22C hquad hDw hDp hp0 hbound hcone hbox
      (hlo_le.trans hΔa) hle B hode x y
  · exact evenSeg_chain_strict hL hS h2 hDα αList hhsI hhσI' hheI hhs_nn hhe_nn hm11 hm12' hm22
      hδs0 hδs1 hδe0 hδe1 hσ0_eq hm11C hm12C hm22C hquad hDw hDp hp0 hbound hcone hbD rest
      box.hiN box.DΔ hDΔ hrest (lt_of_not_ge hle) hΔb B hode x y

/-- **Odd segment on a rectangle.** -/
theorem oddSegOn_of_check {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pmTableC3 rpTableC3 : List (List WPolyC3)} {pPosQ2 pNegQ2 : WPolyQ2}
    {pPosCol pNegCol : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
    (hpmT : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m)
        (((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
        ((pmTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => pmBlockTaylor C
          ((((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) + tδ)
          (fun k => radialPowTaylorRec k p) n m))
    (hrpT : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m)
        (((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
        ((rpTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => rpBlockTaylor C
          ((((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) + tδ)
          (fun k => radialPowTaylorRec k p) n m))
    (hpsi : checkOddPsiQ2 S L sLoN sHiN eLoN eHiN Dr αList pmTableC3 rpTableC3 pPosQ2 pNegQ2 =
      true)
    (hpPosCol : WPolyI.checkEncloses L
      (pPosQ2.collapse S L (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr)) pPosCol = true)
    (hpNegCol : WPolyI.checkEncloses L
      (pNegQ2.collapse S L (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr)) pNegCol = true)
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp)
    (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ) (hbD : 0 < bD)
    (box : OddFastBox) (rest : List OddFastBox)
    (hchain : checkOddSegFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp bN bD aN aD (box :: rest) = true) :
    OnRect sLoN sHiN eLoN eHiN Dr (OddSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD) := by
  intro ds de hs0 hs1 he0 he1
  have hDr2 : 0 < 2 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  have hhs_nn : 0 ≤ hs := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hsle) (by positivity)
  have hhe_nn : 0 ≤ he := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hele) (by positivity)
  have hhsI : (rectHalfI S sLoN sHiN Dr).Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hheI : (rectHalfI S eLoN eHiN Dr).Mem S he := SInterval.mem_ofRat hS _ hDr2
  have hδs0 : -hs ≤ ds - s0 := by
    have : s0 - hs = (sLoN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδs1 : ds - s0 ≤ hs := by
    have : s0 + hs = (sHiN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδe0 : -he ≤ de - e0 := by
    have : e0 - he = (eLoN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδe1 : de - e0 ≤ he := by
    have : e0 + he = (eHiN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  obtain ⟨hPos, hNeg⟩ := checkOddPsiQ2_encloses hL hS hDα αList hDr hpmT hrpT hpsi
  have hs_sub : ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (ds - s0) = ds := by
    dsimp only [s0]; ring
  have he_sub : ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (de - e0) = de := by
    dsimp only [e0]; ring
  have hPosC : WPolyEncloses S L pPosCol
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p) := by
    have hc :=
      (hPos.collapse_encloses hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1).of_checkEncloses
      hS hpPosCol
    simpa only [hs_sub, he_sub] using hc
  have hNegC : WPolyEncloses S L pNegCol
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) := by
    have hc :=
      (hNeg.collapse_encloses hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1).of_checkEncloses
      hS hpNegCol
    simpa only [hs_sub, he_sub] using hc
  intro hconeO Δ hΔa hΔb hgap B hode
  unfold checkOddSegFast at hchain
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchain
  rcases hchain with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
  have hlo_le := div_le_div_of_cross hDΔ haD hlink
  by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
  · exact oddBoxFast_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg hPosC
      hNegC hDp hconeO hbox (hlo_le.trans hΔa) hle hgap B hode
  · exact oddSeg_chain_strict hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg hPosC
      hNegC hDp hconeO hbD rest box.hiN box.DΔ hDΔ hrest (lt_of_not_ge hle) hΔb hgap B hode

/-- List form of `evenSegOn_of_check` (non-empty chain given as a list). -/
theorem evenSegOn_of_check_list {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (m11C3 m12C3 m22C3 : WPolyC3) (m11Col m12Col m22Col : WPolyI)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
    (hmat : checkEvenMatC3 S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11C3 m12C3 m22C3 = true)
    (hm11Col : WPolyI.checkEncloses L (m11C3.collapse S L (rectHalfI S sLoN sHiN Dr)) m11Col = true)
    (hm12Col : WPolyI.checkEncloses L
      (m12C3.collapse S L (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))) m12Col =
      true)
    (hm22Col : WPolyI.checkEncloses L (m22C3.collapse S L (rectHalfI S eLoN eHiN Dr)) m22Col = true)
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ) (hbD : 0 < bD)
    (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (hchain : checkEvenSegFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col
      (rectHalfI S sLoN sHiN Dr) (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))
      (rectHalfI S eLoN eHiN Dr) ℓ p0N Dp bN bD aN aD boxes = true) :
    OnRect sLoN sHiN eLoN eHiN Dr (EvenSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD) := by
  cases boxes with
  | nil => simp at hne
  | cons box rest =>
    exact evenSegOn_of_check hL hS h2 hDα αList eqTableW heqT m11C3 m12C3 m22C3 m11Col m12Col
      m22Col hDr hsle hele hmat hm11Col hm12Col hm22Col hDp hp0 ℓ aN aD haD bN bD hbD box rest
      hchain

/-- List form of `oddSegOn_of_check`. -/
theorem oddSegOn_of_check_list {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pmTableC3 rpTableC3 : List (List WPolyC3)} {pPosQ2 pNegQ2 : WPolyQ2}
    {pPosCol pNegCol : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
    (hpmT : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m)
        (((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
        ((pmTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => pmBlockTaylor C
          ((((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) + tδ)
          (fun k => radialPowTaylorRec k p) n m))
    (hrpT : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m)
        (((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
        ((rpTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => rpBlockTaylor C
          ((((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) + tδ)
          (fun k => radialPowTaylorRec k p) n m))
    (hpsi : checkOddPsiQ2 S L sLoN sHiN eLoN eHiN Dr αList pmTableC3 rpTableC3 pPosQ2 pNegQ2 =
      true)
    (hpPosCol : WPolyI.checkEncloses L
      (pPosQ2.collapse S L (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr)) pPosCol = true)
    (hpNegCol : WPolyI.checkEncloses L
      (pNegQ2.collapse S L (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr)) pNegCol = true)
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp)
    (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ) (hbD : 0 < bD)
    (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (hchain : checkOddSegFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp bN bD aN aD boxes = true) :
    OnRect sLoN sHiN eLoN eHiN Dr (OddSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD) := by
  cases boxes with
  | nil => simp at hne
  | cons box rest =>
    exact oddSegOn_of_check hL hS h2 hDα αList hDr hsle hele hpmT hrpT hpsi hpPosCol hpNegCol
      hDp ℓ aN aD haD bN bD hbD box rest hchain

/-! ### Rectangle-level composition (segments from several sources, cone tail, start shift) -/

section OnRectCompose
variable {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ} {Dp : ℕ}
  {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {ℓ : ℕ}

theorem evenFromOn_cons {aN bN cN : ℤ} {aD bD cD : ℕ} (hbD : 0 < bD) (hcD : 0 < cD)
    (hs : OnRect sLoN sHiN eLoN eHiN Dr (EvenSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD))
    (hf : OnRect sLoN sHiN eLoN eHiN Dr (EvenFromSem L hL Dα αList p0N Dp ℓ cN cD))
    (hcb : cN * (bD : ℤ) ≤ bN * (cD : ℤ)) :
    OnRect sLoN sHiN eLoN eHiN Dr (EvenFromSem L hL Dα αList p0N Dp ℓ aN aD) :=
  fun ds de h1 h2 h3 h4 => (hs ds de h1 h2 h3 h4).toFrom (hf ds de h1 h2 h3 h4)
    (div_le_div_of_cross hcD hbD hcb)

theorem oddFromOn_cons {aN bN cN : ℤ} {aD bD cD : ℕ} (hbD : 0 < bD) (hcD : 0 < cD)
    (hs : OnRect sLoN sHiN eLoN eHiN Dr (OddSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD))
    (hf : OnRect sLoN sHiN eLoN eHiN Dr (OddFromSem L hL Dα αList p0N Dp ℓ cN cD))
    (hcb : cN * (bD : ℤ) ≤ bN * (cD : ℤ)) :
    OnRect sLoN sHiN eLoN eHiN Dr (OddFromSem L hL Dα αList p0N Dp ℓ aN aD) :=
  fun ds de h1 h2 h3 h4 => (hs ds de h1 h2 h3 h4).toFrom (hf ds de h1 h2 h3 h4)
    (div_le_div_of_cross hcD hbD hcb)

theorem evenFromOn_tail {aN : ℤ} {aD : ℕ} (hDp : 0 < Dp) (hp0 : 0 < p0N) (haD : 0 < aD)
    (hcut : p0N * (aD : ℤ) ≤ aN * (Dp : ℤ)) :
    OnRect sLoN sHiN eLoN eHiN Dr (EvenFromSem L hL Dα αList p0N Dp ℓ aN aD) :=
  fun _ _ _ _ _ _ => evenFromSem_tail hDp hp0 haD hcut

theorem oddFromOn_tail {aN : ℤ} {aD : ℕ} (hDp : 0 < Dp) (haD : 0 < aD)
    (hcut : p0N * (aD : ℤ) ≤ aN * (Dp : ℤ)) :
    OnRect sLoN sHiN eLoN eHiN Dr (OddFromSem L hL Dα αList p0N Dp ℓ aN aD) :=
  fun _ _ _ _ _ _ => oddFromSem_tail hDp haD hcut

/-- Start shift: a fact from `a` gives the fact from any `a' ≥ a`. -/
theorem evenFromOn_start {aN aN' : ℤ} {aD aD' : ℕ} (haD : 0 < aD) (haD' : 0 < aD')
    (hf : OnRect sLoN sHiN eLoN eHiN Dr (EvenFromSem L hL Dα αList p0N Dp ℓ aN aD))
    (h : aN * (aD' : ℤ) ≤ aN' * (aD : ℤ)) :
    OnRect sLoN sHiN eLoN eHiN Dr (EvenFromSem L hL Dα αList p0N Dp ℓ aN' aD') :=
  fun ds de h1 h2 h3 h4 wStart Dw hDw hb hc Δ hΔ =>
    hf ds de h1 h2 h3 h4 wStart Dw hDw hb hc Δ ((div_le_div_of_cross haD haD' h).trans hΔ)

theorem oddFromOn_start {aN aN' : ℤ} {aD aD' : ℕ} (haD : 0 < aD) (haD' : 0 < aD')
    (hf : OnRect sLoN sHiN eLoN eHiN Dr (OddFromSem L hL Dα αList p0N Dp ℓ aN aD))
    (h : aN * (aD' : ℤ) ≤ aN' * (aD : ℤ)) :
    OnRect sLoN sHiN eLoN eHiN Dr (OddFromSem L hL Dα αList p0N Dp ℓ aN' aD') :=
  fun ds de h1 h2 h3 h4 hc Δ hΔ =>
    hf ds de h1 h2 h3 h4 hc Δ ((div_le_div_of_cross haD haD' h).trans hΔ)

end OnRectCompose

/-! ### Assembling all spins on a rectangle -/

/-- A segment ending at or above the cone cut gives the `From` fact (segment + cone tail). -/
theorem evenFromOn_of_seg {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ}
    {Dp : ℕ} (hDp : 0 < Dp) (hp0 : 0 < p0N) {ℓ : ℕ} {aN bN : ℤ} {aD bD : ℕ} (hbD : 0 < bD)
    (hcut : p0N * (bD : ℤ) ≤ bN * (Dp : ℤ))
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ}
    (h : OnRect sLoN sHiN eLoN eHiN Dr (EvenSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD)) :
    OnRect sLoN sHiN eLoN eHiN Dr (EvenFromSem L hL Dα αList p0N Dp ℓ aN aD) :=
  fun ds de h1 h2 h3 h4 => (h ds de h1 h2 h3 h4).toFrom
    (evenFromSem_tail (aN := bN) (aD := bD) hDp hp0 hbD hcut) le_rfl

theorem oddFromOn_of_seg {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ}
    {Dp : ℕ} (hDp : 0 < Dp) {ℓ : ℕ} {aN bN : ℤ} {aD bD : ℕ} (hbD : 0 < bD)
    (hcut : p0N * (bD : ℤ) ≤ bN * (Dp : ℤ))
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ}
    (h : OnRect sLoN sHiN eLoN eHiN Dr (OddSegSem L hL Dα αList p0N Dp ℓ aN aD bN bD)) :
    OnRect sLoN sHiN eLoN eHiN Dr (OddFromSem L hL Dα αList p0N Dp ℓ aN aD) :=
  fun ds de h1 h2 h3 h4 => (h ds de h1 h2 h3 h4).toFrom
    (oddFromSem_tail (aN := bN) (aD := bD) hDp hbD hcut) le_rfl

/-- All even spins on a rectangle from the first `nE` spins plus the cone cut. -/
theorem evenAllOn_of_spins {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ}
    {Dp : ℕ} (hDp : 0 < Dp) (hp0 : 0 < p0N) {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (nE : ℕ)
    (hcut : p0N ≤ ((2 * nE + 1 : ℕ) : ℤ) * (Dp : ℤ))
    (h : ∀ idx < nE, OnRect sLoN sHiN eLoN eHiN Dr (EvenFromSem L hL Dα αList p0N Dp (2 * idx)
      (if 2 * idx = 0 then 3 else ((2 * idx + 1 : ℕ) : ℤ)) 1)) :
    OnRect sLoN sHiN eLoN eHiN Dr (fun ds de => ∀ ℓ : ℕ, Even ℓ →
      EvenFromSem L hL Dα αList p0N Dp ℓ (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de) := by
  intro ds de h1 h2 h3 h4 ℓ hev
  obtain ⟨idx, rfl⟩ : ∃ idx, ℓ = 2 * idx := by obtain ⟨m, hm⟩ := hev; exact ⟨m, by omega⟩
  by_cases hidx : idx < nE
  · exact h idx hidx ds de h1 h2 h3 h4
  · refine evenFromSem_tail hDp hp0 one_pos ?_
    push Not at hidx
    split_ifs with h0
    · have : nE = 0 := by omega
      subst this; simp at hcut; push_cast; nlinarith
    · push_cast
      have : ((2 * nE + 1 : ℕ) : ℤ) ≤ ((2 * idx + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this hcut
      nlinarith [Int.natCast_nonneg Dp]

/-- All odd spins on a rectangle from the first `nO` spins plus the cone cut. -/
theorem oddAllOn_of_spins {L : ℕ} {hL : Odd L} {Dα : ℕ} {αList : Fin 5 → List ℤ} {p0N : ℤ}
    {Dp : ℕ} (hDp : 0 < Dp) {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (nO : ℕ)
    (hcut : p0N ≤ ((nO + 1 : ℕ) : ℤ) * (Dp : ℤ))
    (h : ∀ ℓ < nO, OnRect sLoN sHiN eLoN eHiN Dr (OddFromSem L hL Dα αList p0N Dp ℓ
      (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1)) :
    OnRect sLoN sHiN eLoN eHiN Dr (fun ds de => ∀ ℓ : ℕ,
      OddFromSem L hL Dα αList p0N Dp ℓ (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de) := by
  intro ds de h1 h2 h3 h4 ℓ
  by_cases hℓ : ℓ < nO
  · exact h ℓ hℓ ds de h1 h2 h3 h4
  · refine oddFromSem_tail hDp one_pos ?_
    push Not at hℓ
    split_ifs with h0
    · have : nO = 0 := by omega
      subst this; simp at hcut; push_cast; nlinarith
    · push_cast
      have : ((nO + 1 : ℕ) : ℤ) ≤ ((ℓ + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this hcut
      nlinarith [Int.natCast_nonneg Dp]

/-- **Master tile theorem, semantic continuum.** Identical to
`not_isingMixedODE_on_rect_bi_fast_halfpole_schur`, except that the even/odd continuum checks
on the tile are replaced by semantic facts on the tile (typically restricted from a parent
rectangle with `OnRect.mono` and assembled from segments with `EvenSegSem.toFrom`). -/
theorem not_isingMixedODE_on_rect_bi_fast_halfpole_schur_sem.{u, v} (S L M : ℕ) (hL : Odd L)
    (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (pmTableC3 rpTableC3 : List (List WPolyC3))
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (m11Col m12Col m22Col pPosCol pNegCol : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hwEnd : (wEnd : ℝ) / (Dw : ℝ) = 1)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (Keps Ksig nS nE : ℕ) (poleEps poleSig : Bool)
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (hpmT : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m)
        (((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
        ((pmTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => pmBlockTaylor C
          ((((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) + tδ)
          (fun k => radialPowTaylorRec k p) n m))
    (hrpT : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m)
        (((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
        ((rpTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => rpBlockTaylor C
          ((((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) + tδ)
          (fun k => radialPowTaylorRec k p) n m))
    (hmat : checkEvenMatC3 S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11C3 m12C3 m22C3 = true)
    (hpsi : checkOddPsiQ2 S L sLoN sHiN eLoN eHiN Dr αList pmTableC3 rpTableC3 pPosQ2 pNegQ2 =
      true)
    (hm11Col : WPolyI.checkEncloses L (m11C3.collapse S L (rectHalfI S sLoN sHiN Dr)) m11Col = true)
    (hm12Col : WPolyI.checkEncloses L
      (m12C3.collapse S L (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))) m12Col =
      true)
    (hm22Col : WPolyI.checkEncloses L (m22C3.collapse S L (rectHalfI S eLoN eHiN Dr)) m22Col = true)
    (hpPosCol : WPolyI.checkEncloses L
      (pPosQ2.collapse S L (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr)) pPosCol = true)
    (hpNegCol : WPolyI.checkEncloses L
      (pNegQ2.collapse S L (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr)) pNegCol = true)
    (hconeE : allPsdConePartitionC3 S L (rectHalfI S sLoN sHiN Dr)
      (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))
      (rectHalfI S eLoN eHiN Dr) m11C3 m12C3 m22C3 p0N Dw Dp ws = true)
    (hconePos : allNonnegConePartitionQ2 S L (rectHalfI S sLoN sHiN Dr)
      (rectHalfI S eLoN eHiN Dr) pPosQ2 p0N Dw Dp ws = true)
    (hconeNeg : allNonnegConePartitionQ2 S L (rectHalfI S sLoN sHiN Dr)
      (rectHalfI S eLoN eHiN Dr) pNegQ2 p0N Dw Dp ws = true)
    (hid : checkIdRectC3 S L αList sLoN sHiN eLoN eHiN Dr = true)
    (hiso : checkIsoQuad2HalfPoleSchurSubGrid S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE poleEps poleSig = true)
    (hEs : OnRect sLoN sHiN eLoN eHiN Dr (fun ds de => ∀ ℓ : ℕ, Even ℓ →
      EvenFromSem L hL Dα αList p0N Dp ℓ (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de))
    (hOs : OnRect sLoN sHiN eLoN eHiN Dr (fun ds de => ∀ ℓ : ℕ,
      OddFromSem L hL Dα αList p0N Dp ℓ (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de))
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    ¬ isingMixedODE.{u, v} L hL ds de := by
  rintro ⟨Sol⟩
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  set hσ : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  have hhs_nn : 0 ≤ hs := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hsle) (by positivity)
  have hhe_nn : 0 ≤ he := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hele) (by positivity)
  have hhsI : (rectHalfI S sLoN sHiN Dr).Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hheI : (rectHalfI S eLoN eHiN Dr).Mem S he := SInterval.mem_ofRat hS _ hDr2
  have hhσI : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S hσ :=
    SInterval.mem_ofRat hS _ hDr4
  have hhσ_eq : hσ = (hs + he) / 2 := by
    simp only [hσ, hs, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hσ0_eq : (ds + de) / 2 - σ0 = ((ds - s0) + (de - e0)) / 2 := by
    simp only [σ0, s0, e0, Int.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hδs0 : -hs ≤ ds - s0 := by
    have : s0 - hs = (sLoN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδs1 : ds - s0 ≤ hs := by
    have : s0 + hs = (sHiN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδe0 : -he ≤ de - e0 := by
    have : e0 - he = (eLoN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδe1 : de - e0 ≤ he := by
    have : e0 + he = (eHiN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδσ0 : -hσ ≤ (ds + de) / 2 - σ0 := by rw [hhσ_eq, hσ0_eq]; linarith
  have hδσ1 : (ds + de) / 2 - σ0 ≤ hσ := by rw [hhσ_eq, hσ0_eq]; linarith
  obtain ⟨f11, f12, f22, hm11, hm12, hm22, hquad_all⟩ :=
    checkEvenMatC3_encloses hL hS hDα αList eqTableW heqT m11C3 m12C3 m22C3 hDr hmat
  have hquad := hquad_all ds de
  obtain ⟨hPos, hNeg⟩ := checkOddPsiQ2_encloses hL hS hDα αList hDr hpmT hrpT hpsi
  have hm11C : WPolyEncloses S L m11Col (fun C p => f11 (ds - s0) C p) :=
    (hm11.collapse_encloses hS hhsI hδs0 hδs1).of_checkEncloses hS hm11Col
  have hm12C : WPolyEncloses S L m12Col (fun C p => f12 ((ds + de) / 2 - σ0) C p) :=
    (hm12.collapse_encloses hS hhσI hδσ0 hδσ1).of_checkEncloses hS hm12Col
  have hm22C : WPolyEncloses S L m22Col (fun C p => f22 (de - e0) C p) :=
    (hm22.collapse_encloses hS hheI hδe0 hδe1).of_checkEncloses hS hm22Col
  have hs_sub : ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (ds - s0) = ds := by
    dsimp only [s0]; ring
  have he_sub : ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (de - e0) = de := by
    dsimp only [e0]; ring
  have hPosC : WPolyEncloses S L pPosCol
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p) := by
    have hc :=
      (hPos.collapse_encloses hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1).of_checkEncloses
      hS hpPosCol
    simpa only [hs_sub, he_sub] using hc
  have hNegC : WPolyEncloses S L pNegCol
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) := by
    have hc :=
      (hNeg.collapse_encloses hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1).of_checkEncloses
      hS hpNegCol
    simpa only [hs_sub, he_sub] using hc
  have hconeE_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
    intro C p hp hC0 hC1 x y
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    have hnn := WPolyC3Encloses.quadForm_nonneg_on_cone_c3 hS hhsI hhσI hheI hm11 hm12 hm22
      hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1 wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconeE
      hp hp_pos hC0 hC1' x y
    exact nonneg_of_mul_nonneg_right (by rw [hquad C p x y]; linarith) hDαR
  have hconeO_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := by
    intro C p hp hC0 hC1
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    have hp1 := hPos.nonneg_on_cone_q2 hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconePos hp hp_pos hC0 hC1'
    have hm1 := hNeg.nonneg_on_cone_q2 hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconeNeg hp hp_pos hC0 hC1'
    simp only [hs_sub, he_sub] at hp1 hm1
    exact ⟨nonneg_of_mul_nonneg_right hp1 hDαR, nonneg_of_mul_nonneg_right hm1 hDαR⟩
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hconeO_phys : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := fun C p hp hC0 hC1 =>
    hconeO_ext C p hp (by
      have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
          (sq_nonneg p)
      linarith) hC1
  refine Sol.toMixedCorrelator3DSolutionL.exclusion (mixedVecOfIntList L Dα αList) ?_ ?_ ?_ ?_
  · exact mixedId_pos_of_checkIdRectC3 hL hS hDα αList hid hs0 hs1 he0 he1
  · intro x y
    unfold checkIsoQuad2HalfPoleSchurSubGrid at hiso
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hiso
    rcases hiso with ⟨⟨hnS, hnE⟩, hcells⟩
    obtain ⟨i, hi, his0, his1⟩ := exists_subgrid_idx_schur hnS hs0 hs1
    obtain ⟨j, hj, hje0, hje1⟩ := exists_subgrid_idx_schur hnE he0 he1
    have hcell := hcells i hi j hj
    have hDr_sub : 0 < Dr * nS * nE := Nat.mul_pos (Nat.mul_pos hDr hnS) hnE
    have hnSR : (0 : ℝ) < (nS : ℝ) := by exact_mod_cast hnS
    have hnER : (0 : ℝ) < (nE : ℝ) := by exact_mod_cast hnE
    have hs0' : (((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) ≤ ds := by
      have : (((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
          ((Dr * nS * nE : ℕ) : ℝ) =
          (sLoN : ℝ) / (Dr : ℝ) + (i : ℝ) * ((sHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ)) /
            (nS : ℝ) := by push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
      linarith
    have hs1' : ds ≤ (((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) := by
      have : (((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
          ((Dr * nS * nE : ℕ) : ℝ) =
          (sLoN : ℝ) / (Dr : ℝ) + ((i + 1 : ℕ) : ℝ) *
            ((sHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ)) / (nS : ℝ) := by
        push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
      linarith
    have he0' : (((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) ≤ de := by
      have : (((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
          ((Dr * nS * nE : ℕ) : ℝ) =
          (eLoN : ℝ) / (Dr : ℝ) + (j : ℝ) * ((eHiN : ℝ) / (Dr : ℝ) - (eLoN : ℝ) / (Dr : ℝ)) /
            (nE : ℝ) := by push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
      linarith
    have he1' : de ≤ (((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) := by
      have : (((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
          ((Dr * nS * nE : ℕ) : ℝ) =
          (eLoN : ℝ) / (Dr : ℝ) + ((j + 1 : ℕ) : ℝ) *
            ((eHiN : ℝ) / (Dr : ℝ) - (eLoN : ℝ) / (Dr : ℝ)) / (nE : ℝ) := by
        push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
      linarith
    exact isoQuad2HalfPoleSchurCell_nonneg hL hS h2 hroots hDα αList hDr hDr_sub hDw hDp hp0
      hbound hcell hs0' hs1' he0' he1' hm11 hm12 hm22 hquad hPos hNeg hconeE_ext hconeO_ext Sol x y
  · intro i x y
    have hev : Even (Sol.ℓE i) := (Sol.blockE i).even_spin
    have hΔ0 : (((if Sol.ℓE i = 0 then 3 else ((Sol.ℓE i + 1 : ℕ) : ℤ)) : ℤ) : ℝ) /
        ((1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
      simp only [Nat.cast_one, div_one]
      split_ifs with h0
      · norm_cast; exact Sol.gapE i h0
      · rcases (Sol.blockE i).hunit with ⟨h0', _⟩ | ⟨_, _, hΔ⟩
        · exact absurd h0' h0
        · push_cast; exact hΔ
    exact hEs ds de hs0 hs1 he0 he1 (Sol.ℓE i) hev wStart Dw hDw hbound hconeE_ext
      (Sol.ΔE i) hΔ0 (Sol.blockE i) (Sol.hE_ode i) x y
  · intro k
    have hgap : Sol.ℓO k = 0 → 3 ≤ Sol.ΔO k := Sol.gapO k
    have hΔ0 : (((if Sol.ℓO k = 0 then 3 else ((Sol.ℓO k + 1 : ℕ) : ℤ)) : ℤ) : ℝ) /
        ((1 : ℕ) : ℝ) ≤ Sol.ΔO k := by
      simp only [Nat.cast_one, div_one]
      rcases (Sol.blockO k).hunit with ⟨h0, _⟩ | ⟨hℓ1, hΔ⟩
      · simp only [h0, ↓reduceIte, Int.cast_ofNat]; exact hgap h0
      · have hne : Sol.ℓO k ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; push_cast; exact hΔ.le
    exact hOs ds de hs0 hs1 he0 he1 (Sol.ℓO k) hconeO_phys (Sol.ΔO k) hΔ0 hgap (Sol.blockO k)
      (Sol.hO_ode k)

end ParentContinuum

end Bootstrap3D
end Criticality
end Ising
end StatMech
