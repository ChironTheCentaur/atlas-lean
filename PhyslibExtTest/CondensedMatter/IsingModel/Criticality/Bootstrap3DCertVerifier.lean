/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCertVerifier

open StatMech.Ising.Criticality.Bootstrap3D

#check @QSqrt2.toReal_nonneg_of_isNonneg
#check @QSqrt2.toReal_pos_of_isPos
#check @QInterval.mem_sqrt2Ival
#check @QInterval.mem_ofQSqrt2
#check @sum_power1_eq_bern1
#check @sum_power2_eq_bern2
#check @rect_pos_of_power2Q_bern
#check @evalPolyQSqrt2_nonneg_of_shifted
#check @evalPoly2QSqrt2_nonneg_of_shifted
#check @quadForm_nonneg_of_shifted_poly2
#check @mixedPairL_identity_eq_evalPower2Q
#check @mixedPairL_identity_pos_of_bern2Q
#check @mixedPairL_identity_pos_of_bern2Z
#check @evalPoly2ZSqrt2_nonneg_of_shifted
#check @quadForm_nonneg_of_shifted_poly2Z

/-- Smoke test 1 (`Λ = 3`): certify the real `mixedCert1Alpha` identity positivity on
`[51/100, 5184/10000] × [9/10, 1]` directly via `mixedPairL_identity_pos_of_bern2Z` and pure
kernel `by decide` (pure kernel reduction, zero `ring`). -/
private def mixedCert1AlphaZ : Fin 5 → List ℤ
  | ⟨0, _⟩ => [-1000, 73, 0]
  | ⟨1, _⟩ => [343, 18, 1]
  | ⟨2, _⟩ => [139, 64, -1]
  | ⟨3, _⟩ => [244, 67, 2]
  | ⟨4, _⟩ => [-81, -12, 0]

example {ds de : ℝ}
    (hs0 : ((5100 : ℤ) : ℝ) / (10000 : ℕ) ≤ ds) (hs1 : ds ≤ ((5184 : ℤ) : ℝ) / (10000 : ℕ))
    (he0 : ((9000 : ℤ) : ℝ) / (10000 : ℕ) ≤ de) (he1 : de ≤ ((10000 : ℤ) : ℝ) / (10000 : ℕ)) :
    0 < mixedPairL (mixedVecOfIntList 3 100 mixedCert1AlphaZ)
      (mixedIdentityVecL 3 (by decide) ds de) :=
  mixedPairL_identity_pos_of_bern2Z 3 (by decide) 100 10000 (by decide) (by decide)
    mixedCert1AlphaZ 5100 5184 9000 10000 (by decide) (by decide) (by decide) hs0 hs1 he0 he1

/-- Smoke test 2 (`Λ = 15`, `5 × 36 = 180` 220-bit integer entries): certify a full dense
220-bit `Λ = 15` functional on the Top slab `[5170/10000, 5184/10000] × [14250/10000, 14600/10000]`
by pure kernel `by decide`. -/
private def s220 : ℤ :=
  1684996666696914987166688442938726917102321526408785780068975640576

private def denseRow15 (head : ℤ) : List ℤ :=
  head :: (List.range 35).map fun k => if k % 2 == 0 then 1 else -1

private def syntheticL15AlphaZ : Fin 5 → List ℤ
  | ⟨0, _⟩ => denseRow15 (-s220)
  | ⟨1, _⟩ => denseRow15 s220
  | ⟨2, _⟩ => denseRow15 0
  | ⟨3, _⟩ => denseRow15 s220
  | ⟨4, _⟩ => denseRow15 (1000000000 * s220)

private theorem syntheticL15_bern :
    allPosIdentityBern2Z 15 (syntheticL15AlphaZ 0) (syntheticL15AlphaZ 1)
      (syntheticL15AlphaZ 3) (syntheticL15AlphaZ 4) 5170 5184 14250 14600 10000 = true := by
  decide

example {ds de : ℝ}
    (hs0 : ((5170 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ ds)
    (hs1 : ds ≤ ((5184 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ))
    (he0 : ((14250 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ de)
    (he1 : de ≤ ((14600 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ)) :
    0 < mixedPairL (mixedVecOfIntList 15 10000 syntheticL15AlphaZ)
      (mixedIdentityVecL 15 ⟨7, rfl⟩ ds de) :=
  mixedPairL_identity_pos_of_bern2Z 15 ⟨7, rfl⟩ 10000 10000 (by decide) (by decide)
    syntheticL15AlphaZ 5170 5184 14250 14600 (by decide) (by decide) syntheticL15_bern
    hs0 hs1 he0 he1

/-- Smoke test 3 (`ℤ[√2]` shifted-Taylor infinite-tail positivity): certifies
`(3 - 2√2) + (-5 + 2√2) p + (1 + √2) C p + p² ≥ 0` for all `C ≥ 0, p ≥ 5/2` by pure `by decide`. -/
private def sampleTailPolyZ : ℕ → ℕ → ZSqrt2
  | 0, 0 => ⟨3, -2⟩
  | 0, 1 => ⟨-5, 2⟩
  | 0, 2 => ⟨1, 0⟩
  | 1, 1 => ⟨1, 1⟩
  | _, _ => ⟨0, 0⟩

example {C p : ℝ} (hC : ((0 : ℤ) : ℝ) / (1 : ℕ) ≤ C) (hp : ((5 : ℤ) : ℝ) / (2 : ℕ) ≤ p) :
    0 ≤ evalPoly2ZSqrt2 1 2 sampleTailPolyZ C p :=
  evalPoly2ZSqrt2_nonneg_of_shifted sampleTailPolyZ 0 5 1 2 (by decide) (by decide)
    (by decide) hC hp

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.mixedPairL_identity_pos_of_bern2Q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mixedPairL_identity_pos_of_bern2Q

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.mixedPairL_identity_pos_of_bern2Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mixedPairL_identity_pos_of_bern2Z

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.evalPoly2ZSqrt2_nonneg_of_shifted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalPoly2ZSqrt2_nonneg_of_shifted

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.quadForm_nonneg_of_shifted_poly2Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadForm_nonneg_of_shifted_poly2Z
