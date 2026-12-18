/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ExplicitCertificates

/-!
# The ordinary pairs: the statement's mark bounds and caps against the deposit's

`CertStdF n N` (the field `cases.ordinary`, one statement per pair of `stdPairs`) asks for a
certificate of the system with the mark bounds `ū_r = hStd N (n − N) 0 r = min{1, A_r}` **exactly**
and the caps `capGen vStd (kapA aStd) (slopeW aStd vStd d)` of Lemma 4.2. The deposit's files
`certificates/pairs/<n>-<N>/two_class.json` (and `32-24/marked.json`) carry their own mark bounds
`h`, cap constants `b` and slopes `w`, in units of `10⁻⁶`, rounded up; the deposit checker
(`checker/marked/marked.py`, `step_a_chord`, `caps_at_least`) asks only `min{1, A_r} ≤ h_r ≤ 1`,
`b_rs ≥ κ(a_r, a_s)` and `w_rs ≥` the slope of the lemma.

This file holds the generic part of the bridge between the two:

* `OrdSide n N D`: the scalar side conditions of a file `D` against `CertStdF n N`
  (proved per pair in `OrdinarySide.lean`, from generated data);
* `OrdSide.cap_le`: the statement's cap is at most the file's affine cap `b + w u + w' u'` for
  marks `u, u' ≥ 0`, so the statement's domains lie in the file's;
* `rootA_rescale`: the file's three-point form with weight `1 − u/h'` (its own `h' ≥ ū_r`) is the
  sum of two forms of `IsTermF` for the statement's system, `RootA r 0 k D F` and
  `RootA r 1 k D ((1/ū_r − 1/h') • F)`, the second matrix positive semidefinite when `F` is
  (`Matrix.PosSemidef.smul`). So rounding `h` up in the file does not leave the statement's
  term set.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary

open D4Packing.PackingBounds Real Finset D4Packing.Cases D4Packing.CasePairs Matrix

/-! ## The file's numbers -/

/-- The mark bounds `h`, cap constants `b` and slopes `w` of a deposit file, as the integers of the
file (units of `10⁻⁶`). -/
structure DepCaps where
  /-- `h` of the file. -/
  h : Fin 2 → ℤ
  /-- `b` of the file. -/
  b : Fin 2 → Fin 2 → ℤ
  /-- `w` of the file. -/
  w : Fin 2 → Fin 2 → ℤ

namespace DepCaps

/-- The mark bound `h_r` as a real number. -/
noncomputable def hR (D : DepCaps) (r : Fin 2) : ℝ := (D.h r : ℝ) / 10 ^ 6
/-- The cap constant `b_rs` as a real number. -/
noncomputable def bR (D : DepCaps) (r s : Fin 2) : ℝ := (D.b r s : ℝ) / 10 ^ 6
/-- The slope `w_rs` as a real number. -/
noncomputable def wR (D : DepCaps) (r s : Fin 2) : ℝ := (D.w r s : ℝ) / 10 ^ 6

end DepCaps

/-- The slopes of the statement `CertStdF n N`. -/
noncomputable def wStd (n N : ℕ) : Fin 2 → Fin 2 → ℝ :=
  slopeW aStd vStd (chordD aStd vStd (chordT (cls2 (n := n) N) aStd 0))

/-- The caps of the statement `CertStdF n N`. -/
noncomputable def capStd (n N : ℕ) : Fin 2 → Fin 2 → ℝ → ℝ → ℝ :=
  capGen vStd (kapA aStd) (wStd n N)

theorem certStdF_iff (n N : ℕ) :
    CasePairsData.CertStdF n N ↔
      CasePairsData.MarkedCertF (cls2 (n := n) N) (hStd N (n - N) 0) (capStd n N) :=
  Iff.rfl

/-- The scalar side conditions of a file `D` against `CertStdF n N`: the statement's mark bounds are
positive and at most the file's, which are at most `1`; the statement's cap constants and slopes
are at most the file's. -/
structure OrdSide (n N : ℕ) (D : DepCaps) : Prop where
  hpos : ∀ r, 0 < hStd N (n - N) 0 r
  hle : ∀ r, hStd N (n - N) 0 r ≤ D.hR r
  hle1 : ∀ r, D.hR r ≤ 1
  ble : ∀ r s, kapA aStd r s ≤ D.bR r s
  wle : ∀ r s, wStd n N r s ≤ D.wR r s

/-- The statement's cap is at most the file's affine cap, for nonnegative marks. -/
theorem OrdSide.cap_le {n N : ℕ} {D : DepCaps} (H : OrdSide n N D) (r s : Fin 2) {u u' : ℝ}
    (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    capStd n N r s u u' ≤ D.bR r s + D.wR r s * u + D.wR s r * u' := by
  unfold capStd capGen
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  have h1 := H.ble r s
  have h2 := mul_le_mul_of_nonneg_right (H.wle r s) hu
  have h3 := mul_le_mul_of_nonneg_right (H.wle s r) hu'
  linarith

/-- The statement's cap is at most the file's cap of the same shape `capGen vStd b w`. -/
theorem OrdSide.cap_le_gen {n N : ℕ} {D : DepCaps} (H : OrdSide n N D) (r s : Fin 2) {u u' : ℝ}
    (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    capStd n N r s u u' ≤ capGen vStd D.bR D.wR r s u u' := by
  unfold capStd capGen
  refine min_le_min le_rfl (min_le_min ?_ le_rfl)
  have h1 := H.ble r s
  have h2 := mul_le_mul_of_nonneg_right (H.wle r s) hu
  have h3 := mul_le_mul_of_nonneg_right (H.wle s r) hu'
  linarith

/-! ## Closed forms of the statement's numbers -/

theorem Tstd_eq (N m : ℕ) : Tstd N m 0 = N + m * P 0.115246 - 24 := by
  unfold Tstd; rw [K1_a1]; ring

theorem chordA_zero (T : ℝ) : chordA aStd vStd T 0 = (1 - P 0.11525) / T := by
  unfold chordA aStd vStd; simp only [↓reduceIte]; rw [K1_two, K1_v0]

theorem chordA_one (T : ℝ) : chordA aStd vStd T 1 = P 0.115246 / T := by
  unfold chordA aStd vStd; simp only [one_ne_zero, ↓reduceIte]; rw [K1_a1, K1_v1, sub_zero]

theorem hStd_zero (N m : ℕ) :
    hStd N m 0 0 = min 1 ((1 - P 0.11525) / (N + m * P 0.115246 - 24)) := by
  unfold hStd; rw [chordA_zero, Tstd_eq]

theorem hStd_one (N m : ℕ) :
    hStd N m 0 1 = min 1 (P 0.115246 / (N + m * P 0.115246 - 24)) := by
  unfold hStd; rw [chordA_one, Tstd_eq]

theorem wStd_eq {n N : ℕ} (hN : N ≤ n) (r s : Fin 2) :
    wStd n N r s = slopeW aStd vStd (chordD aStd vStd (Tstd N (n - N) 0)) r s := by
  unfold wStd; rw [chordT_std hN]

/-! ## The file's three-point forms in the statement's term set -/

theorem formB_smul {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] (x : ι → E4) (i : ι)
    (c : ℝ) (F : Matrix m m ℝ) (q : ι → m → ℝ) (k : ℕ) (e : m → ℝ) :
    D4Packing.Engine.formB x i (c • F) q k e = c * D4Packing.Engine.formB x i F q k e := by
  unfold D4Packing.Engine.formB
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_add, Finset.mul_sum]
  ring_nf

-- `RootA` sums over a classically decided filter (`MarkedBound/Defs.lean`); the statement uses
-- the same instance.
set_option linter.style.openClassical false in
open Classical in
/-- The file's three-point form `Σ_{r_i = r} (1 − u_i/h') Ψ_i`, with its own mark bound `h'`, is
`RootA r 0 k D F + RootA r 1 k D ((1/ū_r − 1/h') • F)` for the statement's system. -/
theorem rootA_rescale {C ι : Type} [Fintype C] [Fintype ι]
    (S : D4Packing.Marked.System C ι) (r : C) (hr : 0 < S.h r) (h' : ℝ) (k : ℕ) (D : C → ℤ)
    (F : Matrix (D4Packing.Engine.IdxA C D k) (D4Packing.Engine.IdxA C D k) ℝ)
    (a : Fin (if k = 0 then 1 else 0) → ℝ) (x : ι → E4) (u : ι → ℝ) :
    ∑ i ∈ univ.filter (fun i => S.cls i = r), (1 - u i / h') *
        D4Packing.Engine.formB x i F (D4Packing.Engine.qA D k S.cls x i) k
          (D4Packing.Engine.eA a) =
      S.RootA r 0 k D F a x u + S.RootA r 1 k D ((1 / S.h r - 1 / h') • F) a x u := by
  unfold D4Packing.Marked.System.RootA D4Packing.Engine.omega
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hci : S.cls i = r := (Finset.mem_filter.mp hi).2
  rw [formB_smul]
  simp only [↓reduceIte, hr.ne', one_ne_zero]
  field_simp
  ring

end D4Packing.CasePairs.Ordinary
