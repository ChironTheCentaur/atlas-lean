/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ChordGen
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ExplicitCertificates

/-!
# Side conditions of the ladder and step certificates

The certificates `CertLadder21F`, `CertLadder22F` (Lemma E.1 (a), (b)), `Cert22F` (Section E.4)
and `Cert23StepsF` (Lemma E.1 (c)) are `ChordCertF` / `StepCertF`: mark bounds `h` in an interval
and a `MarkedCertF` for the system whose caps are `capGen v (kapA a) (slopeW …)`. The deposit
files (`certificates/ladders/N2x/m*.json`) give `h` and cap constants `b`, `w` (all over `10⁶`).

* `ChordSide` / `StepSide`: the file's `h` lies in the interval the statement asks, and the file's
  `b`, `w` dominate `kapA a` and the statement's slopes `slopeW …`;
* `capGen_le_lin`: then the statement's caps are at most the file's linear caps
  `min {b_rs + w_rs u + w_sr u', 1 − 2/2.64²}` on nonnegative marks, so that the domains of the
  file's rows contain those of the statement's system;
* `ChordSide.certF`, `StepSide.certF`: a `MarkedCertF` for the statement's system with the file's
  `h` gives the field's certificate.

The instances for the 18 files are in `LadderSideData.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.LadderSide

open D4Packing.PackingBounds D4Packing.CasePairsData

/-- A `2 × 2` table. -/
noncomputable def m22 (x y z t : ℝ) : Fin 2 → Fin 2 → ℝ := fun r s =>
  if r = 0 then (if s = 0 then x else y) else (if s = 0 then z else t)

@[simp] theorem f2_zero (x y : ℝ) : f2 x y 0 = x := rfl
@[simp] theorem f2_one (x y : ℝ) : f2 x y 1 = y := rfl
@[simp] theorem m22_zero_zero (x y z t : ℝ) : m22 x y z t 0 0 = x := rfl
@[simp] theorem m22_zero_one (x y z t : ℝ) : m22 x y z t 0 1 = y := rfl
@[simp] theorem m22_one_zero (x y z t : ℝ) : m22 x y z t 1 0 = z := rfl
@[simp] theorem m22_one_one (x y z t : ℝ) : m22 x y z t 1 1 = t := rfl
@[simp] theorem aStd_zero : aStd 0 = 2 := rfl
@[simp] theorem aStd_one : aStd 1 = 2.115246 := rfl

/-- The side conditions of a `ChordCertF` certificate with mark bounds `h` and cap constants
`b`, `w`: `min{1, A_r} ≤ h_r ≤ 1`, `κ(a_r, a_s) ≤ b_rs` and `w_rs` at least the slope of (4.2). -/
def ChordSide {n : ℕ} (cls : Fin n → Fin 2) (a v : Fin 2 → ℝ) (σ : ℝ) (h : Fin 2 → ℝ)
    (b w : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ r, hmin cls a v σ r ≤ h r ∧ h r ≤ 1) ∧
    ∀ r s, kapA a r s ≤ b r s ∧ slopeW a v (chordD a v (chordT cls a σ)) r s ≤ w r s

/-- The side conditions of a `StepCertF` certificate with mark bounds `h` and cap constants
`b`, `w`: `min{1, (v_r − a_r)/d_r} ≤ h_r ≤ 1`, `κ(a_r, a_s) ≤ b_rs` and `w_rs` at least the slope of
Lemma 6.3. -/
def StepSide (a v d : Fin 2 → ℝ) (h : Fin 2 → ℝ) (b w : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ r, stepH a v d r ≤ h r ∧ h r ≤ 1) ∧
    ∀ r s, kapA a r s ≤ b r s ∧ slopeW a (stepV a v d) d r s ≤ w r s

/-- Caps with smaller constants and slopes are smaller on nonnegative marks, and `capGen` is at
most its linear part. -/
theorem capGen_le_lin {v : Fin 2 → ℝ} {b w b' w' : Fin 2 → Fin 2 → ℝ} {r s : Fin 2} {u u' : ℝ}
    (hb : b r s ≤ b' r s) (hw : w r s ≤ w' r s) (hw' : w s r ≤ w' s r) (hu : 0 ≤ u)
    (hu' : 0 ≤ u') :
    capGen v b w r s u u' ≤ min (b' r s + w' r s * u + w' s r * u') (1 - 2 / 2.64 ^ 2) := by
  unfold capGen
  refine (min_le_right _ _).trans (min_le_min ?_ le_rfl)
  nlinarith [mul_le_mul_of_nonneg_right hw hu, mul_le_mul_of_nonneg_right hw' hu']

theorem ChordSide.cap_le {n : ℕ} {cls : Fin n → Fin 2} {a v : Fin 2 → ℝ} {σ : ℝ}
    {h : Fin 2 → ℝ} {b w : Fin 2 → Fin 2 → ℝ} (H : ChordSide cls a v σ h b w) (r s : Fin 2)
    {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    capGen v (kapA a) (slopeW a v (chordD a v (chordT cls a σ))) r s u u' ≤
      min (b r s + w r s * u + w s r * u') (1 - 2 / 2.64 ^ 2) :=
  capGen_le_lin (H.2 r s).1 (H.2 r s).2 (H.2 s r).2 hu hu'

theorem StepSide.cap_le {a v d : Fin 2 → ℝ} {h : Fin 2 → ℝ} {b w : Fin 2 → Fin 2 → ℝ}
    (H : StepSide a v d h b w) (r s : Fin 2) {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    capGen (stepV a v d) (kapA a) (slopeW a (stepV a v d) d) r s u u' ≤
      min (b r s + w r s * u + w s r * u') (1 - 2 / 2.64 ^ 2) :=
  capGen_le_lin (H.2 r s).1 (H.2 r s).2 (H.2 s r).2 hu hu'

/-- A `MarkedCertF` for the statement's system with the file's mark bounds gives `ChordCertF`. -/
theorem ChordSide.certF {n : ℕ} {cls : Fin n → Fin 2} {a v : Fin 2 → ℝ} {σ : ℝ}
    {h : Fin 2 → ℝ} {b w : Fin 2 → Fin 2 → ℝ} (H : ChordSide cls a v σ h b w)
    (C : MarkedCertF cls h (capGen v (kapA a) (slopeW a v (chordD a v (chordT cls a σ))))) :
    ChordCertF cls a v σ :=
  ⟨h, H.1, C⟩

/-- A `MarkedCertF` for the statement's system with the file's mark bounds gives `StepCertF`. -/
theorem StepSide.certF {n : ℕ} {cls : Fin n → Fin 2} {a v d : Fin 2 → ℝ} {h : Fin 2 → ℝ}
    {b w : Fin 2 → Fin 2 → ℝ} (H : StepSide a v d h b w)
    (C : MarkedCertF cls h (capGen (stepV a v d) (kapA a) (slopeW a (stepV a v d) d))) :
    StepCertF cls a v d :=
  ⟨h, H.1, C⟩

end D4Packing.CasePairs.LadderSide
