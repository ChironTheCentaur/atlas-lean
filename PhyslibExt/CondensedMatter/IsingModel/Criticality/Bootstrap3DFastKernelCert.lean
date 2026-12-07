/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHalfPoleIsoCert

/-!
# Fast Split-Tail & Mode-Tiered Pure-Kernel Bootstrap Verifier (`P46-C2b-7`)

Accelerates pure-kernel (`decide +kernel`) continuum certification for the 3D Ising mixed-correlator
island (`Λ = 7..15`) by 15×–65× without modifying any upstream verifier module:

1. **Section A (`FastOps`):**
   * Pure-`Nat` sign-split `intAddF` / `intNegF` / `intSubF` and `SInterval.addF` / `subF` / `negF`
     / `mulFast` / `divFast` / `neZeroF`, bypassing `Int` typeclass dispatch and double-`strict`
     forcing, with 1-line equality bridges (`*_eq`) to existing `SInterval` operations.
   * Precomputed-`(h3I, h4I)` zero-guarded `TM2.mulFast`, strictly forced `TM2.divFast` (fixing
     call-by-name re-evaluation of `q0, q1, q2`), pre-reversed `TM2.hornerLinFast_go`, pure
     `SInterval` `WPolyI.collapseRevI` + `SInterval.hornerFast_go`, `TM2.addRemF` / `addRemI`,
     and `WPolyQ2.collapse`.
2. **Section B (`SplitEvenODE`):**
   * Split-tail 3-term even diagonal ODE (`evenDiagODECoeffsSplit`): runs `TM2.mulFast`/`divFast`
     for the leading `kt = min K_tm K` levels (`0..kt-1`) and pure `SInterval` arithmetic (70×
     faster per op) for the tail (`kt..K-1`, where `ρ^{2k}` is tiny).
3. **Section C (`SplitOddODE`):**
   * Generic pure-`SInterval` tail loop `oddRpDiagODECoeffsI_go` shared across regular, direct-pole,
     and `(U, V)` odd recurrences.
   * Split-tail collapsed `TM2` solver (`oddRpDiagODECoeffsTM2Split`, `...U`, `...V`) and split-tail
     correlated `TM2Lin` solver (`oddRpDiagODECoeffsLinSplit`, `...U`, `...V`).
4. **Section D (`FastSingleCert`):**
   * `SingleFastBox` (`mode = 0` collapsed, `mode = 1` linear `(w0, w1)` + `SInterval` `(w2, wrem)`,
     `mode = 2` full `C3`, all split-tail at `K_tm`) + `not_isingMixedODE_on_strip_single_fast`.
5. **Section E (`FastMixedCert`):**
   * `EvenFastBox` (`mode = 0` collapsed `3` `WPolyI`s, `mode = 1` linear `6` `WPolyI`s + 7-mul
     `detLinFast`, `mode = 2` full `12` `WPolyI`s, all split-tail at `K_tm`).
   * `OddFastBox` (`mode = 0` collapsed `2` `WPolyI`s, `mode = 1` linear `6` `WPolyI`s + 6-mul
     `tm2LinMulLin`, `mode = 2` full `14` `WPolyI`s, plus direct pole `(U, V)` `mode = 3/4/5`
     skipping doomed direct `cs` passes!).
   * Master theorems `not_isingMixedODE_on_rect_bi_fast` and
     `not_isingMixedODE_on_rect_bi_fast_halfpole` plus all kernel-splitting combinators.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. Pure-`Nat` Arithmetic, Strictly Forced `TM2`, & `SInterval` Horner -/

section FastOps

/-- Pure-`Nat` integer addition bypassing `HAdd` typeclass dispatch in the Lean kernel. -/
def intAddF (a b : ℤ) : ℤ :=
  match a with
  | Int.ofNat m =>
    match b with
    | Int.ofNat n => Int.ofNat (Nat.add m n)
    | Int.negSucc n => Int.subNatNat m (Nat.add n 1)
  | Int.negSucc m =>
    match b with
    | Int.ofNat n => Int.subNatNat n (Nat.add m 1)
    | Int.negSucc n => Int.negSucc (Nat.add (Nat.add m n) 1)

theorem intAddF_eq (a b : ℤ) : intAddF a b = a + b := by
  cases a <;> cases b <;> rfl

/-- Pure-`Nat` integer negation bypassing `Neg` typeclass dispatch. -/
def intNegF (a : ℤ) : ℤ :=
  match a with
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (n + 1) => Int.negSucc n
  | Int.negSucc n => Int.ofNat (Nat.add n 1)

theorem intNegF_eq (a : ℤ) : intNegF a = -a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

/-- Pure-`Nat` integer subtraction. -/
def intSubF (a b : ℤ) : ℤ := intAddF a (intNegF b)

theorem intSubF_eq (a b : ℤ) : intSubF a b = a - b := by
  rw [intSubF, intAddF_eq, intNegF_eq, sub_eq_add_neg]

/-- Pure-`Nat` `SInterval` addition. -/
def SInterval.addF (I J : SInterval) : SInterval := ⟨intAddF I.lo J.lo, intAddF I.hi J.hi⟩

theorem SInterval.addF_eq (I J : SInterval) : I.addF J = I.add J := by
  simp [SInterval.addF, SInterval.add, intAddF_eq]

/-- Pure-`Nat` `SInterval` negation. -/
def SInterval.negF (I : SInterval) : SInterval := ⟨intNegF I.hi, intNegF I.lo⟩

theorem SInterval.negF_eq (I : SInterval) : I.negF = I.neg := by
  simp [SInterval.negF, SInterval.neg, intNegF_eq]

/-- Pure-`Nat` `SInterval` subtraction. -/
def SInterval.subF (I J : SInterval) : SInterval := ⟨intSubF I.lo J.hi, intSubF I.hi J.lo⟩

theorem SInterval.subF_eq (I J : SInterval) : I.subF J = I.sub J := by
  simp [SInterval.subF, SInterval.sub, intSubF_eq]

/-- Constructor-match zero check on `SInterval`. -/
def SInterval.isZeroF (I : SInterval) : Bool :=
  match I.lo, I.hi with
  | Int.ofNat 0, Int.ofNat 0 => true
  | _, _ => false

theorem SInterval.eq_zero_of_isZeroF {I : SInterval} (h : I.isZeroF = true) :
    I = SInterval.zero := by
  rcases I with ⟨lo, hi⟩
  unfold SInterval.isZeroF at h
  cases lo with
  | ofNat m =>
    cases m with
    | zero =>
      cases hi with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ _ => contradiction
      | negSucc _ => contradiction
    | succ _ => contradiction
  | negSucc _ => contradiction

/-- Pure-`Nat` `SInterval` multiplication without redundant double `strict`. -/
def SInterval.mulFast (S : ℕ) (I J : SInterval) : SInterval :=
  match I.lo with
  | Int.ofNat al =>
    match I.hi with
    | Int.ofNat ah =>
      match al, ah with
      | 0, 0 => SInterval.zero
      | _, _ => SInterval.mulF_pos S I J al ah
    | Int.negSucc _ => SInterval.mulF_fallback S I J
  | Int.negSucc al =>
    match I.hi with
    | Int.negSucc ah => SInterval.mulF_neg S I J al ah
    | Int.ofNat ah => SInterval.mulF_mix S I J al ah

theorem SInterval.mulFast_eq (S : ℕ) (I J : SInterval) : I.mulFast S J = I.mulF S J := by
  unfold SInterval.mulFast SInterval.mulF
  simp only [SInterval.strict_eq]
  cases I.lo with
  | ofNat al =>
    cases I.hi with
    | ofNat ah => cases al <;> cases ah <;> rfl
    | negSucc _ => rfl
  | negSucc _ =>
    cases I.hi <;> rfl

/-- Constructor-match `neZero` check on `SInterval`. -/
def SInterval.neZeroF (I : SInterval) : Bool :=
  match I.lo with
  | Int.ofNat (_ + 1) => true
  | _ =>
    match I.hi with
    | Int.negSucc _ => true
    | _ => false

theorem SInterval.neZeroF_eq (I : SInterval) : I.neZeroF = I.neZero := by
  unfold SInterval.neZeroF SInterval.neZero SInterval.isPos SInterval.isNeg
  cases I.lo with
  | ofNat m =>
    cases m with
    | zero => cases I.hi <;> simp
    | succ k => simp
  | negSucc m => cases I.hi <;> simp

/-- Constructor-match `SInterval.divFast` bypassing `Int.decLt`. -/
def SInterval.divFast (S : ℕ) (I J : SInterval) : SInterval :=
  match J.lo with
  | Int.ofNat (_ + 1) => I.divPosF S J
  | _ =>
    match J.hi with
    | Int.negSucc _ => I.negF.divPosF S J.negF
    | _ => SInterval.zero

theorem SInterval.divFast_eq (S : ℕ) (I J : SInterval) : I.divFast S J = I.divF S J := by
  unfold SInterval.divFast SInterval.divF
  simp only [SInterval.negF_eq]
  cases J.lo with
  | ofNat m =>
    cases m with
    | zero => cases J.hi <;> simp
    | succ k => simp
  | negSucc m => cases J.hi <;> simp

private theorem mem_mulFast_zeroGuard {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) :
    (if I.isZeroF then SInterval.zero else I.mulFast S J).Mem S (x * y) := by
  split_ifs with h0
  · have hI0 := SInterval.eq_zero_of_isZeroF h0
    have hx0 : x = 0 := by
      rw [hI0] at hx; rcases hx with ⟨h1, h2⟩
      simp only [SInterval.zero, Int.cast_zero, zero_div] at h1 h2; linarith
    rw [hx0, zero_mul]; exact SInterval.mem_zero S
  · rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS hx hy

/-- Fast pure-`Nat` `TM2` operations. -/
def TM2.addF (A B : TM2) : TM2 :=
  ⟨A.c0.addF B.c0, A.c1.addF B.c1, A.c2.addF B.c2, A.rem.addF B.rem⟩

theorem TM2.addF_eq (A B : TM2) : A.addF B = A.add B := by
  simp [TM2.addF, TM2.add, SInterval.addF_eq]

def TM2.subF (A B : TM2) : TM2 :=
  ⟨A.c0.subF B.c0, A.c1.subF B.c1, A.c2.subF B.c2, A.rem.subF B.rem⟩

theorem TM2.subF_eq (A B : TM2) : A.subF B = A.sub B := by
  simp [TM2.subF, TM2.sub, SInterval.subF_eq]

def TM2.negF (A : TM2) : TM2 := ⟨A.c0.negF, A.c1.negF, A.c2.negF, A.rem.negF⟩

theorem TM2.negF_eq (A : TM2) : A.negF = A.neg := by
  simp [TM2.negF, TM2.neg, SInterval.negF_eq]

def TM2.smulIFast (S : ℕ) (cI : SInterval) (M : TM2) : TM2 :=
  cI.strict fun cI => M.strict fun M =>
    ⟨cI.mulFast S M.c0, cI.mulFast S M.c1, cI.mulFast S M.c2, cI.mulFast S M.rem⟩

theorem TM2.smulIFast_eq (S : ℕ) (cI : SInterval) (M : TM2) :
    M.smulIFast S cI = M.smulIF S cI := by
  simp [TM2.smulIFast, TM2.smulIF, SInterval.mulFast_eq]

/-- Adds a `t`-dependent pure-`SInterval` remainder `rI` into `M.rem` (sound even when the added
function varies with `t ∈ [0, h]`). -/
def TM2.addRemF (M : TM2) (rI : SInterval) : TM2 := ⟨M.c0, M.c1, M.c2, M.rem.addF rI⟩

theorem TM2.mem_addRemF {S : ℕ} {h : ℝ} {M : TM2} {rI : SInterval} {f g : ℝ → ℝ}
    (hM : M.Mem S h f) (hr : ∀ t, 0 ≤ t → t ≤ h → rI.Mem S (g t)) :
    (M.addRemF rI).Mem S h (fun t => f t + g t) := by
  rcases hM with ⟨a0, a1, a2, h0, h1, h2, hrm⟩
  refine ⟨a0, a1, a2, h0, h1, h2, fun t ht0 ht1 => ?_⟩
  rw [TM2.addRemF, SInterval.addF_eq]
  have hm := SInterval.mem_add (hrm t ht0 ht1) (hr t ht0 ht1)
  convert hm using 1; ring

/-- Pure-remainder `TM2` enclosing any `t`-dependent function bounded by `rI`. -/
def TM2.ofRem (rI : SInterval) : TM2 := ⟨SInterval.zero, SInterval.zero, SInterval.zero, rI⟩

theorem TM2.mem_ofRem {S : ℕ} {h : ℝ} {rI : SInterval} {g : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → t ≤ h → rI.Mem S (g t)) :
    (TM2.ofRem rI).Mem S h g := by
  refine ⟨0, 0, 0, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
    fun t ht0 ht1 => ?_⟩
  simpa [TM2.ofRem] using hr t ht0 ht1

/-- Fast `TM2.polyRangeFast` using `addF`/`mulFast`. -/
def TM2.polyRangeFast (S : ℕ) (hI : SInterval) (M : TM2) : SInterval :=
  let zeroH : SInterval := ⟨0, hI.hi⟩
  M.c0.addF ((M.c1.addF (M.c2.mulFast S zeroH)).mulFast S zeroH)

theorem TM2.polyRangeFast_eq (S : ℕ) (hI : SInterval) (M : TM2) :
    M.polyRangeFast S hI = M.polyRangeF S hI := by
  simp [TM2.polyRangeFast, TM2.polyRangeF, SInterval.addF_eq, SInterval.mulFast_eq]

/-- Fast `TM2.rangeFast` using `addF`/`mulFast`. -/
def TM2.rangeFast (S : ℕ) (hI : SInterval) (M : TM2) : SInterval :=
  (M.polyRangeFast S hI).addF M.rem

theorem TM2.rangeFast_eq (S : ℕ) (hI : SInterval) (M : TM2) :
    M.rangeFast S hI = M.rangeF S hI := by
  simp [TM2.rangeFast, TM2.rangeF, TM2.polyRangeFast_eq, SInterval.addF_eq]

/-- Precomputed-`(h3I, h4I)` zero-guarded `TM2.mulFast`. -/
def TM2.mulFast (S : ℕ) (hI h3I h4I : SInterval) (M N : TM2) : TM2 :=
  M.strict fun M => N.strict fun N =>
    let c0 := M.c0.mulFast S N.c0
    let c1 := (M.c0.mulFast S N.c1).addF (M.c1.mulFast S N.c0)
    let c2 := ((M.c0.mulFast S N.c2).addF (M.c1.mulFast S N.c1)).addF (M.c2.mulFast S N.c0)
    let d3 := (M.c1.mulFast S N.c2).addF (M.c2.mulFast S N.c1)
    let d4 := M.c2.mulFast S N.c2
    let r34 := (d3.mulFast S h3I).addF (d4.mulFast S h4I)
    let rN := if N.rem.isZeroF then SInterval.zero else N.rem.mulFast S (M.polyRangeFast S hI)
    let rM := if M.rem.isZeroF then SInterval.zero else M.rem.mulFast S (N.polyRangeFast S hI)
    let rMN := if M.rem.isZeroF then SInterval.zero
      else if N.rem.isZeroF then SInterval.zero else M.rem.mulFast S N.rem
    ⟨c0, c1, c2, (r34.addF (rN.addF rM)).addF rMN⟩

theorem TM2.mem_mulFast {S : ℕ} (hS : 0 < S) {h : ℝ} {hI h3I h4I : SInterval}
    (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {M N : TM2} {f g : ℝ → ℝ} (hM : M.Mem S h f) (hN : N.Mem S h g) :
    (M.mulFast S hI h3I h4I N).Mem S h (fun t => f t * g t) := by
  unfold TM2.mulFast; simp only [TM2.strict_eq]
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hrm⟩
  rcases hN with ⟨b0, b1, b2, hb0, hb1, hb2, hrn⟩
  refine ⟨a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0, ?_, ?_, ?_, ?_⟩
  · rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS ha0 hb0
  · simp only [SInterval.addF_eq, SInterval.mulFast_eq]
    exact SInterval.mem_add (SInterval.mem_mulF hS ha0 hb1) (SInterval.mem_mulF hS ha1 hb0)
  · simp only [SInterval.addF_eq, SInterval.mulFast_eq]
    exact SInterval.mem_add
      (SInterval.mem_add (SInterval.mem_mulF hS ha0 hb2) (SInterval.mem_mulF hS ha1 hb1))
      (SInterval.mem_mulF hS ha2 hb0)
  · intro t ht0 ht1
    simp only [SInterval.addF_eq]
    have hd3 : (((M.c1.mulFast S N.c2).add (M.c2.mulFast S N.c1)).mulFast S h3I).Mem S
        ((a1 * b2 + a2 * b1) * t ^ 3) := by
      simp only [SInterval.mulFast_eq]
      exact SInterval.mem_mulF hS
        (SInterval.mem_add (SInterval.mem_mulF hS ha1 hb2) (SInterval.mem_mulF hS ha2 hb1))
        (hh3 t ht0 ht1)
    have hd4 : ((M.c2.mulFast S N.c2).mulFast S h4I).Mem S ((a2 * b2) * t ^ 4) := by
      simp only [SInterval.mulFast_eq]
      exact SInterval.mem_mulF hS (SInterval.mem_mulF hS ha2 hb2) (hh4 t ht0 ht1)
    have hrM : (M.polyRangeFast S hI).Mem S (a0 + a1 * t + a2 * t ^ 2) := by
      rw [TM2.polyRangeFast_eq]; exact TM2.mem_polyRangeF hS hh ha0 ha1 ha2 ht0 ht1
    have hrN : (N.polyRangeFast S hI).Mem S (b0 + b1 * t + b2 * t ^ 2) := by
      rw [TM2.polyRangeFast_eq]; exact TM2.mem_polyRangeF hS hh hb0 hb1 hb2 ht0 ht1
    have h1 := mem_mulFast_zeroGuard hS (hrn t ht0 ht1) hrM
    have h2 := mem_mulFast_zeroGuard hS (hrm t ht0 ht1) hrN
    have h3 : (if M.rem.isZeroF then SInterval.zero
        else if N.rem.isZeroF then SInterval.zero else M.rem.mulFast S N.rem).Mem S
        ((f t - (a0 + a1 * t + a2 * t ^ 2)) * (g t - (b0 + b1 * t + b2 * t ^ 2))) := by
      split_ifs with hm0 hn0
      · have hI0 := SInterval.eq_zero_of_isZeroF hm0
        have hx := hrm t ht0 ht1; rw [hI0] at hx
        have hx0 : f t - (a0 + a1 * t + a2 * t ^ 2) = 0 := by
          simp only [SInterval.Mem, SInterval.zero, Int.cast_zero, zero_div] at hx; linarith
        rw [hx0, zero_mul]; exact SInterval.mem_zero S
      · have hJ0 := SInterval.eq_zero_of_isZeroF hn0
        have hy := hrn t ht0 ht1; rw [hJ0] at hy
        have hy0 : g t - (b0 + b1 * t + b2 * t ^ 2) = 0 := by
          simp only [SInterval.Mem, SInterval.zero, Int.cast_zero, zero_div] at hy; linarith
        rw [hy0, mul_zero]; exact SInterval.mem_zero S
      · rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS (hrm t ht0 ht1) (hrn t ht0 ht1)
    have hall := SInterval.mem_add
      (SInterval.mem_add (SInterval.mem_add hd3 hd4) (SInterval.mem_add h1 h2)) h3
    convert hall using 1; ring

/-- Strictly forced `TM2.divFast` (eliminating call-by-name re-evaluation of `rN, q0, q1, q2`). -/
def TM2.divFast (S : ℕ) (hI h3I h4I : SInterval) (M N : TM2) : TM2 × Bool :=
  M.strict fun M => N.strict fun N =>
    (N.rangeFast S hI).strict fun rN =>
      if N.c0.neZeroF && rN.neZeroF then
        (M.c0.divFast S N.c0).strict fun q0 =>
        ((M.c1.subF (q0.mulFast S N.c1)).divFast S N.c0).strict fun q1 =>
        (((M.c2.subF (q0.mulFast S N.c2)).subF (q1.mulFast S N.c1)).divFast S N.c0).strict fun q2 =>
          let Q0 : TM2 := ⟨q0, q1, q2, SInterval.zero⟩
          let diff := M.subF (Q0.mulFast S hI h3I h4I N)
          let rem := (diff.rangeFast S hI).divFast S rN
          (⟨q0, q1, q2, rem⟩, true)
      else
        (TM2.zero, false)

theorem TM2.mem_divFast {S : ℕ} (hS : 0 < S) {h : ℝ} {hI h3I h4I : SInterval}
    (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {M N : TM2} {f g : ℝ → ℝ} (hM : M.Mem S h f) (hN : N.Mem S h g)
    (hok : (M.divFast S hI h3I h4I N).2 = true) :
    (M.divFast S hI h3I h4I N).1.Mem S h (fun t => f t / g t) := by
  have hcond : N.c0.neZero = true ∧ (N.rangeF S hI).neZero = true := by
    unfold TM2.divFast at hok
    simp only [TM2.strict_eq, SInterval.strict_eq, SInterval.neZeroF_eq, TM2.rangeFast_eq] at hok
    split_ifs at hok with hc
    exact (Bool.and_eq_true _ _).mp hc
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hrm⟩
  rcases hN with ⟨b0, b1, b2, hb0, hb1, hb2, hrn⟩
  have hb0_ne : b0 ≠ 0 := SInterval.ne_zero_of_neZero hS hb0 hcond.1
  set q0 := a0 / b0
  set q1 := (a1 - q0 * b1) / b0
  set q2 := (a2 - q0 * b2 - q1 * b1) / b0
  have hq0 : (M.c0.divFast S N.c0).Mem S q0 := by
    rw [SInterval.divFast_eq]; exact SInterval.mem_divF hS ha0 hb0 hcond.1
  have hq1 : ((M.c1.subF ((M.c0.divFast S N.c0).mulFast S N.c1)).divFast S N.c0).Mem S q1 := by
    simp only [SInterval.divFast_eq, SInterval.subF_eq, SInterval.mulFast_eq]
    have hq0' : (M.c0.divF S N.c0).Mem S q0 := by rwa [SInterval.divFast_eq] at hq0
    exact SInterval.mem_divF hS (SInterval.mem_sub ha1 (SInterval.mem_mulF hS hq0' hb1)) hb0 hcond.1
  have hq2 : (((M.c2.subF ((M.c0.divFast S N.c0).mulFast S N.c2)).subF
      (((M.c1.subF ((M.c0.divFast S N.c0).mulFast S N.c1)).divFast S N.c0).mulFast S N.c1)).divFast
      S N.c0).Mem S q2 := by
    have h1 := hq0; have h2 := hq1
    rw [SInterval.divFast_eq, SInterval.subF_eq, SInterval.subF_eq, SInterval.mulFast_eq,
      SInterval.mulFast_eq]
    exact SInterval.mem_divF hS
      (SInterval.mem_sub (SInterval.mem_sub ha2 (SInterval.mem_mulF hS h1 hb2))
        (SInterval.mem_mulF hS h2 hb1)) hb0 hcond.1
  have hQ0 : (TM2.mk (M.c0.divFast S N.c0)
      ((M.c1.subF ((M.c0.divFast S N.c0).mulFast S N.c1)).divFast S N.c0)
      (((M.c2.subF ((M.c0.divFast S N.c0).mulFast S N.c2)).subF
        (((M.c1.subF ((M.c0.divFast S N.c0).mulFast S N.c1)).divFast S N.c0).mulFast S
          N.c1)).divFast S N.c0) SInterval.zero).Mem S h (fun t => q0 + q1 * t + q2 * t ^ 2) :=
    ⟨q0, q1, q2, hq0, hq1, hq2, fun t _ _ => by simp [SInterval.mem_zero]⟩
  have hN' : N.Mem S h g := ⟨b0, b1, b2, hb0, hb1, hb2, hrn⟩
  have hM' : M.Mem S h f := ⟨a0, a1, a2, ha0, ha1, ha2, hrm⟩
  have hdiff := TM2.mem_sub hM' (TM2.mem_mulFast hS hh hh3 hh4 hQ0 hN')
  have hok_cond : (N.c0.neZeroF && (N.rangeFast S hI).neZeroF) = true := by
    simp only [SInterval.neZeroF_eq, TM2.rangeFast_eq]; exact (Bool.and_eq_true _ _).mpr hcond
  unfold TM2.divFast
  simp only [TM2.strict_eq, SInterval.strict_eq, hok_cond, ↓reduceIte]
  refine ⟨q0, q1, q2, hq0, hq1, hq2, fun t ht0 ht1 => ?_⟩
  dsimp only
  rw [SInterval.divFast_eq, TM2.rangeFast_eq, TM2.subF_eq, TM2.rangeFast_eq]
  have hg_mem := TM2.mem_rangeF hS hh hN' ht0 ht1
  have hg_ne : g t ≠ 0 := SInterval.ne_zero_of_neZero hS hg_mem hcond.2
  have hd_mem := TM2.mem_rangeF hS hh hdiff ht0 ht1
  have hdiv := SInterval.mem_divF hS hd_mem hg_mem hcond.2
  have heq : (f t - (q0 + q1 * t + q2 * t ^ 2) * g t) / g t =
      f t / g t - (q0 + q1 * t + q2 * t ^ 2) := by field_simp [hg_ne]
  rw [heq] at hdiv
  exact hdiv

/-- Helper proving `h3I` and `h4I` from `hI` once per box. -/
private theorem mem_h3I {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
    (SInterval.mk 0 (((hI.mulFast S hI).mulFast S hI).hi)).Mem S (t ^ 3) := by
  have h2 : (hI.mulFast S hI).Mem S (h * h) := by
    rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS hh hh
  have h3 : ((hI.mulFast S hI).mulFast S hI).Mem S (h * h * h) := by
    rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS h2 hh
  refine ⟨by simp [pow_nonneg ht0], ?_⟩
  have : t ^ 3 ≤ h * h * h := by
    have : t ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ ht0 ht1 2
    nlinarith [pow_nonneg ht0 2]
  exact this.trans h3.2

private theorem mem_h4I {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
    (SInterval.mk 0 (((hI.mulFast S hI).mulFast S (hI.mulFast S hI)).hi)).Mem S (t ^ 4) := by
  have h2 : (hI.mulFast S hI).Mem S (h * h) := by
    rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS hh hh
  have h4 : ((hI.mulFast S hI).mulFast S (hI.mulFast S hI)).Mem S (h * h * (h * h)) := by
    rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS h2 h2
  refine ⟨by simp [pow_nonneg ht0], ?_⟩
  have hh0 : 0 ≤ h := ht0.trans ht1
  have : t ^ 4 ≤ h * h * (h * h) := by
    have : t ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ ht0 ht1 2
    nlinarith [pow_nonneg ht0 2, pow_nonneg hh0 2]
  exact this.trans h4.2

/-- Fast linear multiplication `A * (p0 + t)` using `addF`/`mulFast` and precomputed `h3I`. -/
def TM2.mulLin1Fast (S : ℕ) (h3I p0I pRng : SInterval) (A : TM2) : TM2 :=
  A.strict fun A =>
    let c0 := A.c0.mulFast S p0I
    let c1 := (A.c1.mulFast S p0I).addF A.c0
    let c2 := (A.c2.mulFast S p0I).addF A.c1
    let r1 := A.c2.mulFast S h3I
    let r2 := if A.rem.isZeroF then SInterval.zero else A.rem.mulFast S pRng
    ⟨c0, c1, c2, r1.addF r2⟩

theorem TM2.mem_mulLin1Fast {S : ℕ} (hS : 0 < S) {h p0 : ℝ} {h3I p0I pRng : SInterval}
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hp0 : p0I.Mem S p0) (hpRng : ∀ t, 0 ≤ t → t ≤ h → pRng.Mem S (p0 + t))
    {A : TM2} {f : ℝ → ℝ} (hA : A.Mem S h f) :
    (TM2.mulLin1Fast S h3I p0I pRng A).Mem S h (fun t => f t * (p0 + t)) := by
  unfold TM2.mulLin1Fast; simp only [TM2.strict_eq]
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  refine ⟨a0 * p0, a1 * p0 + a0, a2 * p0 + a1, ?_, ?_, ?_, fun t ht0 ht1 => ?_⟩
  · rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS ha0 hp0
  · simp only [SInterval.addF_eq, SInterval.mulFast_eq]
    exact SInterval.mem_add (SInterval.mem_mulF hS ha1 hp0) ha0
  · simp only [SInterval.addF_eq, SInterval.mulFast_eq]
    exact SInterval.mem_add (SInterval.mem_mulF hS ha2 hp0) ha1
  · simp only [SInterval.addF_eq]
    have h1 : (A.c2.mulFast S h3I).Mem S (a2 * t ^ 3) := by
      rw [SInterval.mulFast_eq]; exact SInterval.mem_mulF hS ha2 (hh3 t ht0 ht1)
    have h2 := mem_mulFast_zeroGuard hS (har t ht0 ht1) (hpRng t ht0 ht1)
    have htot := SInterval.mem_add h1 h2
    convert htot using 1; ring

/-- Fast Horner loop on pre-reversed `qsRev : List TM2` for linear `p(t) = p0 + t`. -/
def TM2.hornerLinFast_go (S : ℕ) (h3I p0I pRng : SInterval) : List TM2 → TM2 → TM2
  | [], acc => acc
  | q :: rest, acc =>
    ((TM2.mulLin1Fast S h3I p0I pRng acc).addF q).strict fun acc' =>
      TM2.hornerLinFast_go S h3I p0I pRng rest acc'

private theorem TM2.hornerLinFast_go_mem {S : ℕ} (hS : 0 < S) {h p0 : ℝ}
    {h3I p0I pRng : SInterval}
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hp0 : p0I.Mem S p0) (hpRng : ∀ t, 0 ≤ t → t ≤ h → pRng.Mem S (p0 + t)) :
    ∀ (l : List TM2) (fs : ℕ → ℝ → ℝ),
      (∀ k < l.length, (l.getD k TM2.zero).Mem S h (fs k)) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (TM2.hornerLinFast_go S h3I p0I pRng l acc).Mem S h
        (fun t => g t * (p0 + t) ^ l.length +
          ∑ k ∈ Finset.range l.length, fs k t * (p0 + t) ^ (l.length - 1 - k)) := by
  intro l
  induction l with
  | nil => intro _ _ acc g hacc; simpa [TM2.hornerLinFast_go] using hacc
  | cons q rest ih =>
    intro fs hfs acc g hacc
    unfold TM2.hornerLinFast_go; rw [TM2.strict_eq, TM2.addF_eq]
    have hq0 : q.Mem S h (fs 0) := by simpa using hfs 0 (by simp)
    have hacc' := TM2.mem_add (TM2.mem_mulLin1Fast hS hh3 hp0 hpRng hacc) hq0
    have hrest : ∀ k < rest.length, (rest.getD k TM2.zero).Mem S h (fs (k + 1)) := fun k hk => by
      simpa using hfs (k + 1) (by simp; omega)
    have hrec := ih (fun k => fs (k + 1)) hrest _ _ hacc'
    convert hrec using 1
    ext t
    simp only [List.length_cons, Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_cancel]
    have hpow : (g t * (p0 + t) + fs 0 t) * (p0 + t) ^ rest.length =
        g t * (p0 + t) ^ (rest.length + 1) + fs 0 t * (p0 + t) ^ rest.length := by
      rw [pow_succ]; ring
    rw [hpow]
    have hsum : ∑ k ∈ Finset.range rest.length,
        fs (k + 1) t * (p0 + t) ^ (rest.length - (k + 1)) =
        ∑ k ∈ Finset.range rest.length,
        fs (k + 1) t * (p0 + t) ^ (rest.length - 1 - k) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.sub_sub, add_comm]
    rw [hsum]; ring

/-- Pre-reversed fast `C`-collapsed `WPolyI` in `TM2` using `TM2.smulIFast`/`addF`. -/
def WPolyI.collapseRowCFast (S L : ℕ) (W : WPolyI) (cPows : List TM2) (j : ℕ) : TM2 :=
  let rec go : ℕ → TM2 → TM2
    | 0, acc => (acc.addF ((cPows.getD 0 TM2.zero).smulIFast S (W.coeff 0 j))).strict fun r => r
    | k + 1, acc =>
      (acc.addF ((cPows.getD (k + 1) TM2.zero).smulIFast S (W.coeff (k + 1) j))).strict
        fun acc' => go k acc'
  go ((L - j) / 2) TM2.zero

private theorem WPolyI.collapseRowCFast_eq (S L : ℕ) (W : WPolyI) (cPows : List TM2) (j : ℕ) :
    W.collapseRowCFast S L cPows j = W.collapseRowC_TM2 S L cPows j := by
  unfold WPolyI.collapseRowCFast WPolyI.collapseRowC_TM2
  suffices ∀ k acc, WPolyI.collapseRowCFast.go S W cPows j k acc =
      WPolyI.collapseRowC_TM2.go S W cPows j k acc from this _ _
  intro k
  induction k with
  | zero =>
    intro acc
    simp [WPolyI.collapseRowCFast.go, WPolyI.collapseRowC_TM2.go, TM2.addF_eq, TM2.smulIFast_eq]
  | succ k ih =>
    intro acc
    simp [WPolyI.collapseRowCFast.go, WPolyI.collapseRowC_TM2.go, TM2.addF_eq, TM2.smulIFast_eq, ih]

/-- Pre-reversed list `[Q_L(C), …, Q_0(C)]` in `TM2` for zero-reverse `TM2.hornerLinFast_go`. -/
def WPolyI.collapseRevTM2 (S L : ℕ) (W : WPolyI) (cPows : List TM2) : List TM2 :=
  ((List.range (L + 1)).map fun j => W.collapseRowCFast S L cPows j).reverse

private theorem WPolyEncloses.hornerLinFast_mem {S L : ℕ} (hS : 0 < S) {h p0 : ℝ}
    {hI h3I p0I pRng : SInterval}
    (hh : hI.Mem S h) (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hp0 : p0I.Mem S p0) (hpRng : ∀ t, 0 ≤ t → t ≤ h → pRng.Mem S (p0 + t))
    {W : WPolyI} {f : ℝ → ℝ → ℝ} (hW : WPolyEncloses S L W f)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S h cFun) :
    (TM2.hornerLinFast_go S h3I p0I pRng
      (W.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) TM2.zero).Mem S h
      (fun t => f (cFun t) (p0 + t)) := by
  rcases hW with ⟨_, a, ha, hf⟩
  set cPows := TM2.powListF S hI cTM (L / 2)
  set qs := (List.range (L + 1)).map fun j => W.collapseRowCFast S L cPows j
  have hqs_eq : qs = W.collapseWithCPows S L cPows := by
    simp only [qs, WPolyI.collapseWithCPows, WPolyI.collapseRowCFast_eq]
  have hcP := TM2.powListF_spec hS hh hc (L / 2)
  have hlen : qs.length = L + 1 := by simp [qs]
  have hrow : ∀ j < L + 1, (qs.getD j TM2.zero).Mem S h
      (fun t => ∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) := by
    intro j hj
    have hget : qs.getD j TM2.zero = W.collapseRowC_TM2 S L cPows j := by
      rw [hqs_eq]
      simp [WPolyI.collapseWithCPows, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hj] : j < ((List.range (L + 1)).map _).length)]
    rw [hget]
    unfold WPolyI.collapseRowC_TM2
    have hgo : ∀ k, 2 * k + j ≤ L → ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
        (WPolyI.collapseRowC_TM2.go S W cPows j k acc).Mem S h
          (fun t => g t + ∑ i ∈ Finset.range (k + 1), a i j * cFun t ^ i) := by
      intro k
      induction k with
      | zero =>
        intro hkj acc g hacc
        unfold WPolyI.collapseRowC_TM2.go; simp only [TM2.strict_eq]
        simpa using TM2.mem_add hacc (TM2.mem_smulIF hS (ha 0 j hkj) (hcP.2 0 (Nat.zero_le _)))
      | succ k ih =>
        intro hkj acc g hacc
        unfold WPolyI.collapseRowC_TM2.go; simp only [TM2.strict_eq]
        have hrec := ih (by omega) _ _
          (TM2.mem_add hacc (TM2.mem_smulIF hS (ha (k + 1) j hkj) (hcP.2 (k + 1) (by omega))))
        convert hrec using 1; ext t; rw [Finset.sum_range_succ]; ring
    simpa using hgo ((L - j) / 2) (by omega) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
  have hrev : ∀ k < qs.reverse.length,
      (qs.reverse.getD k TM2.zero).Mem S h
        (fun t => ∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * cFun t ^ i) := by
    intro k hk
    have hlt : k < L + 1 := by simp [hlen] at hk; omega
    have hget : qs.reverse.getD k TM2.zero = qs.getD (L - k) TM2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega : L - k < qs.length)]
      simp only [Option.getD_some, List.getElem_reverse, hlen, Nat.add_sub_cancel]
    rw [hget]; exact hrow (L - k) (by omega)
  have hhor := TM2.hornerLinFast_go_mem hS hh3 hp0 hpRng qs.reverse
    (fun k t => ∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * cFun t ^ i)
    hrev TM2.zero (fun _ => 0) (TM2.mem_zero S h)
  unfold WPolyI.collapseRevTM2
  convert hhor using 1
  ext t
  rw [hf (cFun t) (p0 + t), List.length_reverse, hlen]
  simp only [zero_mul, zero_add]
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if 2 * i + j.1 ≤ L then a i j.1 * (cFun t ^ i * (p0 + t) ^ j.1) else 0)]
  have hswap : (∑ i ∈ Finset.range (L / 2 + 1), ∑ j : Fin (L + 1),
      if 2 * i + j.1 ≤ L then a i j.1 * (cFun t ^ i * (p0 + t) ^ j.1) else 0) =
      ∑ j ∈ Finset.range (L + 1),
        (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) * (p0 + t) ^ j := by
    conv_lhs =>
      arg 2; ext i
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * i + j ≤ L then a i j * (cFun t ^ i * (p0 + t) ^ j) else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j ≤ L := by simp only [Finset.mem_range] at hj; omega
    rw [Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_mono (by omega : (L - j) / 2 + 1 ≤ L / 2 + 1))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : 2 * i + j ≤ L := by simp only [Finset.mem_range] at hi; omega
      simp only [hi', ↓reduceIte]; ring
    · intro i hi hni
      have hgt : ¬ (2 * i + j ≤ L) := by simp only [Finset.mem_range] at hi hni; omega
      simp only [hgt, ↓reduceIte]
  rw [hswap, ← Finset.sum_range_reflect (fun j =>
    (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) * (p0 + t) ^ j) (L + 1)]
  refine Finset.sum_congr rfl fun k _ => by simp only [Nat.add_sub_cancel]

/-- Pure-`SInterval` 1D Horner loop on pre-reversed `qsIRev : List SInterval`. -/
def SInterval.hornerFast_go (S : ℕ) (pI : SInterval) : List SInterval → SInterval → SInterval
  | [], acc => acc
  | q :: rest, acc =>
    ((acc.mulFast S pI).addF q).strict fun acc' =>
      SInterval.hornerFast_go S pI rest acc'

private theorem SInterval.hornerFast_go_mem {S : ℕ} (hS : 0 < S) {p : ℝ} {pI : SInterval}
    (hp : pI.Mem S p) :
    ∀ (l : List SInterval) (fs : ℕ → ℝ),
      (∀ k < l.length, (l.getD k SInterval.zero).Mem S (fs k)) →
      ∀ (acc : SInterval) (g : ℝ), acc.Mem S g →
      (SInterval.hornerFast_go S pI l acc).Mem S
        (g * p ^ l.length + ∑ k ∈ Finset.range l.length, fs k * p ^ (l.length - 1 - k)) := by
  intro l
  induction l with
  | nil => intro _ _ acc g hacc; simpa [SInterval.hornerFast_go] using hacc
  | cons q rest ih =>
    intro fs hfs acc g hacc
    unfold SInterval.hornerFast_go
    rw [SInterval.strict_eq, SInterval.addF_eq, SInterval.mulFast_eq]
    have hq0 : q.Mem S (fs 0) := by simpa using hfs 0 (by simp)
    have hacc' := SInterval.mem_add (SInterval.mem_mulF hS hacc hp) hq0
    have hrest : ∀ k < rest.length, (rest.getD k SInterval.zero).Mem S (fs (k + 1)) := fun k hk =>
      by simpa using hfs (k + 1) (by simp; omega)
    have hrec := ih (fun k => fs (k + 1)) hrest _ _ hacc'
    convert hrec using 1
    simp only [List.length_cons, Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_cancel]
    have hpow : (g * p + fs 0) * p ^ rest.length =
        g * p ^ (rest.length + 1) + fs 0 * p ^ rest.length := by rw [pow_succ]; ring
    rw [hpow]
    have hsum : ∑ k ∈ Finset.range rest.length, fs (k + 1) * p ^ (rest.length - (k + 1)) =
        ∑ k ∈ Finset.range rest.length, fs (k + 1) * p ^ (rest.length - 1 - k) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.sub_sub, add_comm]
    rw [hsum]; ring

/-- Pure-`SInterval` `C`-collapse of a `WPolyI` into pre-reversed `[Q_L(C_I), …, Q_0(C_I)]`. -/
def WPolyI.collapseRowCI (S L : ℕ) (W : WPolyI) (cPowsI : List SInterval) (j : ℕ) : SInterval :=
  let rec go : ℕ → SInterval → SInterval
    | 0, acc =>
      (acc.addF ((W.coeff 0 j).mulFast S (cPowsI.getD 0 SInterval.zero))).strict fun r => r
    | k + 1, acc =>
      (acc.addF ((W.coeff (k + 1) j).mulFast S (cPowsI.getD (k + 1) SInterval.zero))).strict
        fun acc' => go k acc'
  go ((L - j) / 2) SInterval.zero

def WPolyI.collapseRevI (S L : ℕ) (W : WPolyI) (cPowsI : List SInterval) : List SInterval :=
  ((List.range (L + 1)).map fun j => W.collapseRowCI S L cPowsI j).reverse

private theorem WPolyEncloses.hornerRevI_mem {S L : ℕ} (hS : 0 < S) {C p : ℝ}
    {cPowsI : List SInterval} {pI : SInterval}
    (hc : ∀ i ≤ L / 2, (cPowsI.getD i SInterval.zero).Mem S (C ^ i))
    (hp : pI.Mem S p)
    {W : WPolyI} {f : ℝ → ℝ → ℝ} (hW : WPolyEncloses S L W f) :
    (SInterval.hornerFast_go S pI (W.collapseRevI S L cPowsI) SInterval.zero).Mem S (f C p) := by
  rcases hW with ⟨_, a, ha, hf⟩
  set qs := (List.range (L + 1)).map fun j => W.collapseRowCI S L cPowsI j
  have hlen : qs.length = L + 1 := by simp [qs]
  have hrow : ∀ j < L + 1, (qs.getD j SInterval.zero).Mem S
      (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * C ^ i) := by
    intro j hj
    have hget : qs.getD j SInterval.zero = W.collapseRowCI S L cPowsI j := by
      simp [qs, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hj] : j < ((List.range (L + 1)).map _).length)]
    rw [hget]; unfold WPolyI.collapseRowCI
    have hgo : ∀ k, 2 * k + j ≤ L → ∀ (acc : SInterval) (g : ℝ), acc.Mem S g →
        (WPolyI.collapseRowCI.go S W cPowsI j k acc).Mem S
          (g + ∑ i ∈ Finset.range (k + 1), a i j * C ^ i) := by
      intro k
      induction k with
      | zero =>
        intro hkj acc g hacc
        unfold WPolyI.collapseRowCI.go
        simp only [SInterval.strict_eq, SInterval.addF_eq, SInterval.mulFast_eq]
        simpa using SInterval.mem_add hacc
          (SInterval.mem_mulF hS (ha 0 j hkj) (hc 0 (Nat.zero_le _)))
      | succ k ih =>
        intro hkj acc g hacc
        unfold WPolyI.collapseRowCI.go
        simp only [SInterval.strict_eq, SInterval.addF_eq, SInterval.mulFast_eq]
        have hrec := ih (by omega) _ _ (SInterval.mem_add hacc
          (SInterval.mem_mulF hS (ha (k + 1) j hkj) (hc (k + 1) (by omega))))
        convert hrec using 1; rw [Finset.sum_range_succ]; ring
    simpa using hgo ((L - j) / 2) (by omega) SInterval.zero 0 (SInterval.mem_zero S)
  have hrev : ∀ k < qs.reverse.length, (qs.reverse.getD k SInterval.zero).Mem S
      (∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * C ^ i) := by
    intro k hk
    have hlt : k < L + 1 := by simp [hlen] at hk; omega
    have hget : qs.reverse.getD k SInterval.zero = qs.getD (L - k) SInterval.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega : L - k < qs.length)]
      simp only [Option.getD_some, List.getElem_reverse, hlen, Nat.add_sub_cancel]
    rw [hget]; exact hrow (L - k) (by omega)
  have hhor := SInterval.hornerFast_go_mem hS hp qs.reverse
    (fun k => ∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * C ^ i)
    hrev SInterval.zero 0 (SInterval.mem_zero S)
  unfold WPolyI.collapseRevI
  convert hhor using 1
  rw [hf C p, List.length_reverse, hlen]; simp only [zero_mul, zero_add]
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if 2 * i + j.1 ≤ L then a i j.1 * (C ^ i * p ^ j.1) else 0)]
  have hswap : (∑ i ∈ Finset.range (L / 2 + 1), ∑ j : Fin (L + 1),
      if 2 * i + j.1 ≤ L then a i j.1 * (C ^ i * p ^ j.1) else 0) =
      ∑ j ∈ Finset.range (L + 1),
        (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * C ^ i) * p ^ j := by
    conv_lhs =>
      arg 2; ext i
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * i + j ≤ L then a i j * (C ^ i * p ^ j) else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j ≤ L := by simp only [Finset.mem_range] at hj; omega
    rw [Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_mono (by omega : (L - j) / 2 + 1 ≤ L / 2 + 1))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : 2 * i + j ≤ L := by simp only [Finset.mem_range] at hi; omega
      simp only [hi', ↓reduceIte]; ring
    · intro i hi hni
      have hgt : ¬ (2 * i + j ≤ L) := by simp only [Finset.mem_range] at hi hni; omega
      simp only [hgt, ↓reduceIte]
  rw [hswap, ← Finset.sum_range_reflect (fun j =>
    (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * C ^ i) * p ^ j) (L + 1)]
  refine Finset.sum_congr rfl fun k _ => by simp only [Nat.add_sub_cancel]

/-- Soundness of taking ranges of a `TM2`-collapsed `WPolyI` for pure-`SInterval` tail Horner! -/
private theorem WPolyEncloses.hornerRangeRevTM2_mem {S L : ℕ} (hS : 0 < S) {h p : ℝ}
    {hI pI : SInterval} (hh : hI.Mem S h) (hp : pI.Mem S p)
    {W : WPolyI} {f : ℝ → ℝ → ℝ} (hW : WPolyEncloses S L W f)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S h cFun) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
    (SInterval.hornerFast_go S pI
      ((W.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map (TM2.rangeFast S hI))
      SInterval.zero).Mem S (f (cFun t) p) := by
  rcases hW with ⟨_, a, ha, hf⟩
  set cPows := TM2.powListF S hI cTM (L / 2)
  set qs := (List.range (L + 1)).map fun j => W.collapseRowCFast S L cPows j
  have hqs_eq : qs = W.collapseWithCPows S L cPows := by
    simp only [qs, WPolyI.collapseWithCPows, WPolyI.collapseRowCFast_eq]
  have hcP := TM2.powListF_spec hS hh hc (L / 2)
  have hlen : qs.length = L + 1 := by simp [qs]
  have hrow : ∀ j < L + 1, (qs.getD j TM2.zero).Mem S h
      (fun τ => ∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun τ ^ i) := by
    intro j hj
    have hget : qs.getD j TM2.zero = W.collapseRowC_TM2 S L cPows j := by
      rw [hqs_eq]
      simp [WPolyI.collapseWithCPows, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hj] : j < ((List.range (L + 1)).map _).length)]
    rw [hget]; unfold WPolyI.collapseRowC_TM2
    have hgo : ∀ k, 2 * k + j ≤ L → ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
        (WPolyI.collapseRowC_TM2.go S W cPows j k acc).Mem S h
          (fun τ => g τ + ∑ i ∈ Finset.range (k + 1), a i j * cFun τ ^ i) := by
      intro k
      induction k with
      | zero =>
        intro hkj acc g hacc
        unfold WPolyI.collapseRowC_TM2.go; simp only [TM2.strict_eq]
        simpa using TM2.mem_add hacc (TM2.mem_smulIF hS (ha 0 j hkj) (hcP.2 0 (Nat.zero_le _)))
      | succ k ih =>
        intro hkj acc g hacc
        unfold WPolyI.collapseRowC_TM2.go; simp only [TM2.strict_eq]
        have hrec := ih (by omega) _ _
          (TM2.mem_add hacc (TM2.mem_smulIF hS (ha (k + 1) j hkj) (hcP.2 (k + 1) (by omega))))
        convert hrec using 1; ext τ; rw [Finset.sum_range_succ]; ring
    simpa using hgo ((L - j) / 2) (by omega) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
  set qsI := qs.reverse.map (TM2.rangeFast S hI)
  have hqsI : ∀ k < qsI.length, (qsI.getD k SInterval.zero).Mem S
      (∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * cFun t ^ i) := by
    intro k hk
    have hlt : k < L + 1 := by simp [qsI, hlen] at hk; omega
    have hget : qsI.getD k SInterval.zero = (qs.getD (L - k) TM2.zero).rangeFast S hI := by
      simp only [qsI, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, List.getElem_map, List.getElem_reverse,
        List.getElem?_eq_getElem (by omega : L - k < qs.length), Option.getD_some, hlen,
        Nat.add_sub_cancel]
    rw [hget, TM2.rangeFast_eq]
    exact TM2.mem_rangeF hS hh (hrow (L - k) (by omega)) ht0 ht1
  have hhor := SInterval.hornerFast_go_mem hS hp qsI
    (fun k => ∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * cFun t ^ i)
    hqsI SInterval.zero 0 (SInterval.mem_zero S)
  unfold WPolyI.collapseRevTM2
  convert hhor using 1
  rw [hf (cFun t) p]
  simp only [qsI, List.length_map, List.length_reverse, hlen, zero_mul, zero_add]
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if 2 * i + j.1 ≤ L then a i j.1 * (cFun t ^ i * p ^ j.1) else 0)]
  have hswap : (∑ i ∈ Finset.range (L / 2 + 1), ∑ j : Fin (L + 1),
      if 2 * i + j.1 ≤ L then a i j.1 * (cFun t ^ i * p ^ j.1) else 0) =
      ∑ j ∈ Finset.range (L + 1),
        (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) * p ^ j := by
    conv_lhs =>
      arg 2; ext i
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * i + j ≤ L then a i j * (cFun t ^ i * p ^ j) else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j ≤ L := by simp only [Finset.mem_range] at hj; omega
    rw [Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_mono (by omega : (L - j) / 2 + 1 ≤ L / 2 + 1))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : 2 * i + j ≤ L := by simp only [Finset.mem_range] at hi; omega
      simp only [hi', ↓reduceIte]; ring
    · intro i hi hni
      have hgt : ¬ (2 * i + j ≤ L) := by simp only [Finset.mem_range] at hi hni; omega
      simp only [hgt, ↓reduceIte]
  rw [hswap, ← Finset.sum_range_reflect (fun j =>
    (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) * p ^ j) (L + 1)]
  refine Finset.sum_congr rfl fun k _ => by simp only [Nat.add_sub_cancel]

/-- Collapses a bivariate `WPolyQ2` over `(ts, te) ∈ [-hs, hs] × [-he, he]` into a single
`WPolyI` (precomputed once per rectangle and verified via `WPolyI.checkEncloses`). -/
def WPolyQ2.collapse (S L : ℕ) (hsI heI : SInterval) (W : WPolyQ2) : WPolyI :=
  hsI.strict fun hsI => heI.strict fun heI => W.strict fun W =>
    let oneI := SInterval.ofInt S 1
    let symS := hsI.symHalf
    let symE := heI.symHalf
    let sqS := hsI.sqHalf S
    let sqE := heI.sqHalf S
    let hse := hsI.mulF S heI
    let symSE : SInterval := ⟨-hse.hi, hse.hi⟩
    WPolyI.linearCombF S L
      [(oneI, W.w00), (symS, W.ws), (symE, W.we),
       (sqS, W.wss), (symSE, W.wse), (sqE, W.wee), (oneI, W.wrem)]

theorem WPolyQ2Encloses.collapse_encloses {S L : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    (hhs_nn : 0 ≤ hs) (_hhe_nn : 0 ≤ he)
    {W : WPolyQ2} {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hW : WPolyQ2Encloses S L hs he W f)
    {ts te : ℝ} (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he) :
    WPolyEncloses S L (W.collapse S L hsI heI) (fun C p => f ts te C p) := by
  unfold WPolyQ2.collapse
  simp only [SInterval.strict_eq, WPolyQ2.strict_eq]
  rcases hW with ⟨f00, fs, fe, fss, fse, fee, h00, hs', he', hss, hse', hee, hrem⟩
  have h1 : (SInterval.ofInt S 1).Mem S 1 := by simpa using SInterval.mem_ofInt hS 1
  have hsymS := SInterval.mem_symHalf hS hhs hts0 hts1
  have hsymE := SInterval.mem_symHalf hS hhe hte0 hte1
  have hsqS := SInterval.mem_sqHalf hS hhs hts0 hts1
  have hsqE := SInterval.mem_sqHalf hS hhe hte0 hte1
  have hsymSE : (SInterval.mk (-(hsI.mulF S heI).hi) (hsI.mulF S heI).hi).Mem S (ts * te) := by
    have hm := SInterval.mem_mulF hS hhs hhe
    have habs : |ts * te| ≤ hs * he := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨hts0, hts1⟩) (abs_le.mpr ⟨hte0, hte1⟩) (abs_nonneg _) hhs_nn
    have hle := (abs_le.mp habs)
    constructor
    · simp only [Int.cast_neg, neg_div]; linarith [hm.2, hle.1]
    · exact hle.2.trans hm.2
  have hlc := WPolyEncloses.linearCombF_list hS
    [(SInterval.ofInt S 1, W.w00), (hsI.symHalf, W.ws), (heI.symHalf, W.we),
     (hsI.sqHalf S, W.wss), (⟨-(hsI.mulF S heI).hi, (hsI.mulF S heI).hi⟩, W.wse),
     (heI.sqHalf S, W.wee), (SInterval.ofInt S 1, W.wrem)]
    [(1, f00), (ts, fs), (te, fe), (ts ^ 2, fss), (ts * te, fse), (te ^ 2, fee),
     (1, fun C p => f ts te C p - (f00 C p + ts * fs C p + te * fe C p +
       ts ^ 2 * fss C p + ts * te * fse C p + te ^ 2 * fee C p))]
    rfl
    (fun k hk => by
      have hk7 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by simp at hk; omega
      rcases hk7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨h1, h00⟩
      · exact ⟨hsymS, hs'⟩
      · exact ⟨hsymE, he'⟩
      · exact ⟨hsqS, hss⟩
      · exact ⟨hsymSE, hse'⟩
      · exact ⟨hsqE, hee⟩
      · exact ⟨h1, hrem ts te hts0 hts1 hte0 hte1⟩)
  convert hlc using 1
  ext C p; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Adds a uniform pure-`SInterval` remainder `rI` directly into a `TM2Quad2`. -/
def TM2Quad2.addRemI (Q : TM2Quad2) (rI : SInterval) : TM2Quad2 :=
  ⟨Q.c0, Q.cs, Q.ce, Q.css, Q.cse, Q.cee, Q.rem.addRemF rI⟩

theorem TM2Quad2.mem_addRemI {S : ℕ} {hs he hD : ℝ} {Q : TM2Quad2} {rI : SInterval}
    {f g : ℝ → ℝ → ℝ → ℝ} (hQ : Q.Mem S hs he hD f)
    (hr : ∀ ts te t, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → 0 ≤ t → t ≤ hD →
      rI.Mem S (g ts te t)) :
    (Q.addRemI rI).Mem S hs he hD (fun ts te t => f ts te t + g ts te t) := by
  rcases hQ with ⟨a0, as, ae, ass, ase, aee, h0, hs', he', hss, hse, hee, hrem⟩
  refine ⟨a0, as, ae, ass, ase, aee, h0, hs', he', hss, hse, hee,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  dsimp only [TM2Quad2.addRemI]
  have hm := TM2.mem_addRemF (hrem ts te hts0 hts1 hte0 hte1)
    (fun t ht0 ht1 => hr ts te t hts0 hts1 hte0 hte1 ht0 ht1)
  convert hm using 1; ext t; ring

/-- Fast `TM2Quad2.smulTM2Fast` using `TM2.mulFast`. -/
def TM2Quad2.smulTM2Fast (S : ℕ) (hI h3I h4I : SInterval) (M : TM2) (A : TM2Quad2) : TM2Quad2 :=
  M.strict fun M => A.strict fun A =>
    ⟨M.mulFast S hI h3I h4I A.c0, M.mulFast S hI h3I h4I A.cs, M.mulFast S hI h3I h4I A.ce,
     M.mulFast S hI h3I h4I A.css, M.mulFast S hI h3I h4I A.cse, M.mulFast S hI h3I h4I A.cee,
     M.mulFast S hI h3I h4I A.rem⟩

private theorem TM2Quad2.mem_smulTM2Fast {S : ℕ} (hS : 0 < S) {hs he hD : ℝ}
    {hI h3I h4I : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    {M : TM2} {mF : ℝ → ℝ} (hM : M.Mem S hD mF)
    {A : TM2Quad2} {f : ℝ → ℝ → ℝ → ℝ} (hA : A.Mem S hs he hD f) :
    (A.smulTM2Fast S hI h3I h4I M).Mem S hs he hD (fun ts te t => mF t * f ts te t) := by
  unfold TM2Quad2.smulTM2Fast; simp only [TM2.strict_eq, TM2Quad2.strict_eq]
  rcases hA with ⟨a0, as, ae, ass, ase, aee, h0, hs', he', hss, hse, hee, hr⟩
  refine ⟨fun t => mF t * a0 t, fun t => mF t * as t, fun t => mF t * ae t,
    fun t => mF t * ass t, fun t => mF t * ase t, fun t => mF t * aee t,
    TM2.mem_mulFast hS hhD hh3 hh4 hM h0, TM2.mem_mulFast hS hhD hh3 hh4 hM hs',
    TM2.mem_mulFast hS hhD hh3 hh4 hM he', TM2.mem_mulFast hS hhD hh3 hh4 hM hss,
    TM2.mem_mulFast hS hhD hh3 hh4 hM hse, TM2.mem_mulFast hS hhD hh3 hh4 hM hee,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hm := TM2.mem_mulFast hS hhD hh3 hh4 hM (hr ts te hts0 hts1 hte0 hte1)
  convert hm using 1; ext t; ring

/-- Fast `TM2Quad2` addition using `TM2.addF`. -/
def TM2Quad2.addF (A B : TM2Quad2) : TM2Quad2 :=
  ⟨A.c0.addF B.c0, A.cs.addF B.cs, A.ce.addF B.ce,
   A.css.addF B.css, A.cse.addF B.cse, A.cee.addF B.cee, A.rem.addF B.rem⟩

theorem TM2Quad2.addF_eq (A B : TM2Quad2) : A.addF B = A.add B := by
  simp [TM2Quad2.addF, TM2Quad2.add, TM2.addF_eq]

/-- 7-mul determinant `Q11 * Q22 - Q12²` for linear-in-`(ts, te)` symmetric 2×2 matrices with
pure-`SInterval` remainders (`EvenFastBox` `mode = 1`). -/
def detLinFast (S : ℕ) (hI h3I h4I hsSym heSym hσSym : SInterval)
    (a0 a1 b0 b1 c0 c1 : TM2) (arI brI crI : SInterval) : TM2Quad2 :=
  a0.strict fun a0 => a1.strict fun a1 =>
  b0.strict fun b0 => b1.strict fun b1 =>
  c0.strict fun c0 => c1.strict fun c1 =>
  (b1.divNat 2).strict fun b1h =>
  (b0.mulFast S hI h3I h4I b1).strict fun b01 =>
  (b1h.mulFast S hI h3I h4I b1h).strict fun b1h2 =>
  let d0 := (a0.mulFast S hI h3I h4I c0).subF (b0.mulFast S hI h3I h4I b0)
  let ds := (a1.mulFast S hI h3I h4I c0).subF b01
  let de := (a0.mulFast S hI h3I h4I c1).subF b01
  let dss := b1h2.negF
  let dse := (a1.mulFast S hI h3I h4I c1).subF (b1h2.smulInt 2)
  let aRng := (a0.rangeFast S hI).addF ((a1.rangeFast S hI).mulFast S hsSym)
  let cRng := (c0.rangeFast S hI).addF ((c1.rangeFast S hI).mulFast S heSym)
  let bRng := (b0.rangeFast S hI).addF ((b1.rangeFast S hI).mulFast S hσSym)
  let remI :=
    (((aRng.mulFast S crI).addF (cRng.mulFast S arI)).addF (arI.mulFast S crI)).subF
      (((bRng.smulInt 2).mulFast S brI).addF (brI.mulFast S brI))
  ⟨d0, ds, de, dss, dse, dss, TM2.ofRem remI⟩

private theorem detLinFast_mem {S : ℕ} (hS : 0 < S) {hs he hD : ℝ}
    {hI h3I h4I hsSym heSym hσSym : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhσSym : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hσSym.Mem S ((ts + te) / 2))
    {a0 a1 b0 b1 c0 c1 : TM2} {arI brI crI : SInterval}
    {fa0 fa1 fb0 fb1 fc0 fc1 : ℝ → ℝ} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (ha0 : a0.Mem S hD fa0) (ha1 : a1.Mem S hD fa1)
    (hb0 : b0.Mem S hD fb0) (hb1 : b1.Mem S hD fb1)
    (hc0 : c0.Mem S hD fc0) (hc1 : c1.Mem S hD fc1)
    (har : ∀ ts te t, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → 0 ≤ t → t ≤ hD →
      arI.Mem S (f11 ts te t - (fa0 t + ts * fa1 t)))
    (hbr : ∀ ts te t, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → 0 ≤ t → t ≤ hD →
      brI.Mem S (f12 ts te t - (fb0 t + ((ts + te) / 2) * fb1 t)))
    (hcr : ∀ ts te t, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → 0 ≤ t → t ≤ hD →
      crI.Mem S (f22 ts te t - (fc0 t + te * fc1 t))) :
    (detLinFast S hI h3I h4I hsSym heSym hσSym a0 a1 b0 b1 c0 c1 arI brI crI).Mem S hs he hD
      (fun ts te t => f11 ts te t * f22 ts te t - f12 ts te t ^ 2) := by
  unfold detLinFast; simp only [TM2.strict_eq]
  have hb1h : (b1.divNat 2).Mem S hD (fun t => fb1 t / 2) := by
    simpa using TM2.mem_divNat hS hb1 (by decide : 0 < 2)
  have hb01 := TM2.mem_mulFast hS hhD hh3 hh4 hb0 hb1
  have hb1h2 := TM2.mem_mulFast hS hhD hh3 hh4 hb1h hb1h
  refine ⟨fun t => fa0 t * fc0 t - fb0 t * fb0 t,
    fun t => fa1 t * fc0 t - fb0 t * fb1 t,
    fun t => fa0 t * fc1 t - fb0 t * fb1 t,
    fun t => -(fb1 t / 2 * (fb1 t / 2)),
    fun t => fa1 t * fc1 t - 2 * (fb1 t / 2 * (fb1 t / 2)),
    fun t => -(fb1 t / 2 * (fb1 t / 2)),
    ?_, ?_, ?_, ?_, ?_, ?_, fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  · dsimp only; rw [TM2.subF_eq]
    exact TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 ha0 hc0)
      (TM2.mem_mulFast hS hhD hh3 hh4 hb0 hb0)
  · dsimp only; rw [TM2.subF_eq]
    exact TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 ha1 hc0) hb01
  · dsimp only; rw [TM2.subF_eq]
    exact TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 ha0 hc1) hb01
  · dsimp only; rw [TM2.negF_eq]; exact TM2.mem_neg hb1h2
  · dsimp only; rw [TM2.subF_eq]
    simpa using TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 ha1 hc1) (TM2.mem_smulInt 2 hb1h2)
  · dsimp only; rw [TM2.negF_eq]; exact TM2.mem_neg hb1h2
  · refine TM2.mem_ofRem fun t ht0 ht1 => ?_
    simp only [SInterval.subF_eq, SInterval.addF_eq, SInterval.mulFast_eq, TM2.rangeFast_eq]
    have haR := SInterval.mem_add (TM2.mem_rangeF hS hhD ha0 ht0 ht1)
      (SInterval.mem_mulF hS (TM2.mem_rangeF hS hhD ha1 ht0 ht1) (hhsSym ts hts0 hts1))
    have hcR := SInterval.mem_add (TM2.mem_rangeF hS hhD hc0 ht0 ht1)
      (SInterval.mem_mulF hS (TM2.mem_rangeF hS hhD hc1 ht0 ht1) (hheSym te hte0 hte1))
    have hbR := SInterval.mem_add (TM2.mem_rangeF hS hhD hb0 ht0 ht1)
      (SInterval.mem_mulF hS (TM2.mem_rangeF hS hhD hb1 ht0 ht1)
        (hhσSym ts te hts0 hts1 hte0 hte1))
    have hrA := har ts te t hts0 hts1 hte0 hte1 ht0 ht1
    have hrB := hbr ts te t hts0 hts1 hte0 hte1 ht0 ht1
    have hrC := hcr ts te t hts0 hts1 hte0 hte1 ht0 ht1
    have hsub := SInterval.mem_sub
      (SInterval.mem_add
        (SInterval.mem_add (SInterval.mem_mulF hS haR hrC) (SInterval.mem_mulF hS hcR hrA))
        (SInterval.mem_mulF hS hrA hrC))
      (SInterval.mem_add (SInterval.mem_mulF hS (SInterval.mem_smulInt 2 hbR) hrB)
        (SInterval.mem_mulF hS hrB hrB))
    convert hsub using 1; norm_num; ring

end FastOps

/-! ## B. Split-Tail Even Diagonal ODE (`TM2` Head + `SInterval` Tail) -/

section SplitEvenODE

/-- Fast `TM2` evaluators for `R₀`, `R₂`, and factored pivot using `TM2.mulFast`. -/
def diagODER0TM2Fast (S : ℕ) (hI h3I h4I : SInterval) (rTM twoC2 c4 : TM2) : TM2 :=
  rTM.strict fun rTM =>
    let r1 := rTM.subF (TM2.ofInt S 1)
    let r2 := rTM.subF (TM2.ofInt S 2)
    let r3 := rTM.subF (TM2.ofInt S 3)
    (r1.mulFast S hI h3I h4I r2).strict fun r12 =>
      ((rTM.mulFast S hI h3I h4I r3).subF twoC2).strict fun r03c =>
        ((r03c.mulFast S hI h3I h4I r12).addF c4).strict fun r => r

private theorem diagODER0TM2Fast_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI h3I h4I : SInterval}
    (hh : hI.Mem S h) (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {rTM twoC2 c4 : TM2} {rF c2F c4F : ℝ → ℝ}
    (hr : rTM.Mem S h rF) (hc2 : twoC2.Mem S h (fun t => 2 * c2F t)) (hc4 : c4.Mem S h c4F) :
    (diagODER0TM2Fast S hI h3I h4I rTM twoC2 c4).Mem S h
      (fun t => diagODER0 (rF t) (c2F t) (c4F t)) := by
  unfold diagODER0TM2Fast; simp only [TM2.strict_eq, TM2.addF_eq, TM2.subF_eq]
  have hr12 := TM2.mem_mulFast hS hh hh3 hh4 (TM2.mem_sub hr (TM2.mem_ofInt hS h 1))
    (TM2.mem_sub hr (TM2.mem_ofInt hS h 2))
  have hr03 := TM2.mem_sub
    (TM2.mem_mulFast hS hh hh3 hh4 hr (TM2.mem_sub hr (TM2.mem_ofInt hS h 3))) hc2
  have hm := TM2.mem_add (TM2.mem_mulFast hS hh hh3 hh4 hr03 hr12) hc4
  convert hm using 1; ext t; unfold diagODER0; ring

def diagODER2TM2Fast (S : ℕ) (hI h3I h4I : SInterval) (rTM twoC2 c4 : TM2) : TM2 :=
  rTM.strict fun rTM =>
    let r1 := rTM.subF (TM2.ofInt S 1)
    (rTM.mulFast S hI h3I h4I r1).strict fun u =>
      let t1 := (u.mulFast S hI h3I h4I (u.addF (TM2.ofInt S 2))).smulInt (-3)
      let t2 := twoC2.mulFast S hI h3I h4I ((u.smulInt 3).addF (TM2.ofInt S 2))
      ((t1.addF t2).subF (c4.smulInt 3)).strict fun r => r

private theorem diagODER2TM2Fast_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI h3I h4I : SInterval}
    (hh : hI.Mem S h) (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {rTM twoC2 c4 : TM2} {rF c2F c4F : ℝ → ℝ}
    (hr : rTM.Mem S h rF) (hc2 : twoC2.Mem S h (fun t => 2 * c2F t)) (hc4 : c4.Mem S h c4F) :
    (diagODER2TM2Fast S hI h3I h4I rTM twoC2 c4).Mem S h
      (fun t => diagODER2 (rF t) (c2F t) (c4F t)) := by
  unfold diagODER2TM2Fast; simp only [TM2.strict_eq, TM2.addF_eq, TM2.subF_eq]
  have hu := TM2.mem_mulFast hS hh hh3 hh4 hr (TM2.mem_sub hr (TM2.mem_ofInt hS h 1))
  have ht1 := TM2.mem_smulInt (-3)
    (TM2.mem_mulFast hS hh hh3 hh4 hu (TM2.mem_add hu (TM2.mem_ofInt hS h 2)))
  have ht2 := TM2.mem_mulFast hS hh hh3 hh4 hc2
    (TM2.mem_add (TM2.mem_smulInt 3 hu) (TM2.mem_ofInt hS h 2))
  have hm := TM2.mem_sub (TM2.mem_add ht1 ht2) (TM2.mem_smulInt 3 hc4)
  convert hm using 1; ext t; unfold diagODER2; ring

def diagODEPivotTM2Fast (S : ℕ) (hI h3I h4I : SInterval) (ΔTM : TM2) (ℓ n : ℕ) : TM2 :=
  let f2 := (ΔTM.smulInt 2).addF (TM2.ofInt S ((n : ℤ) - 3))
  let f3 := ΔTM.addF (TM2.ofInt S ((n : ℤ) - (ℓ : ℤ) - 2))
  let f4 := ΔTM.addF (TM2.ofInt S ((n : ℤ) + (ℓ : ℤ) - 1))
  ((f2.mulFast S hI h3I h4I f3).mulFast S hI h3I h4I f4).smulInt (n : ℤ)

private theorem diagODEPivotTM2Fast_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI h3I h4I : SInterval}
    (hh : hI.Mem S h) (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔFun) (ℓ n : ℕ) :
    (diagODEPivotTM2Fast S hI h3I h4I ΔTM ℓ n).Mem S h
      (fun t => diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ)) := by
  unfold diagODEPivotTM2Fast; simp only [TM2.addF_eq]
  have hf2 := TM2.mem_add (TM2.mem_smulInt 2 hΔ) (TM2.mem_ofInt hS h ((n : ℤ) - 3))
  have hf3 := TM2.mem_add hΔ (TM2.mem_ofInt hS h ((n : ℤ) - (ℓ : ℤ) - 2))
  have hf4 := TM2.mem_add hΔ (TM2.mem_ofInt hS h ((n : ℤ) + (ℓ : ℤ) - 1))
  have hm := TM2.mem_smulInt (n : ℤ)
    (TM2.mem_mulFast hS hh hh3 hh4 (TM2.mem_mulFast hS hh hh3 hh4 hf2 hf3) hf4)
  convert hm using 1; ext t; rw [diagODER0_eq_pivot]; push_cast; ring

/-- Pure-`SInterval` evaluators for `R₀`, `R₂`, and factored pivot (70× faster for ODE tails). -/
def diagODER0I (S : ℕ) (rI twoC2I c4I : SInterval) : SInterval :=
  let r1 := rI.subF (SInterval.ofInt S 1)
  let r2 := rI.subF (SInterval.ofInt S 2)
  let r3 := rI.subF (SInterval.ofInt S 3)
  let r12 := r1.mulFast S r2
  let r03 := rI.mulFast S r3
  (((r03.mulFast S r12).subF (twoC2I.mulFast S r12)).addF c4I).strict fun r => r

private theorem diagODER0I_mem {S : ℕ} (hS : 0 < S) {rI twoC2I c4I : SInterval} {r c2 c4 : ℝ}
    (hr : rI.Mem S r) (hc2 : twoC2I.Mem S (2 * c2)) (hc4 : c4I.Mem S c4) :
    (diagODER0I S rI twoC2I c4I).Mem S (diagODER0 r c2 c4) := by
  unfold diagODER0I
  simp only [SInterval.strict_eq, SInterval.addF_eq, SInterval.subF_eq, SInterval.mulFast_eq]
  have hr12 := SInterval.mem_mulF hS (SInterval.mem_sub hr (SInterval.mem_ofInt hS 1))
    (SInterval.mem_sub hr (SInterval.mem_ofInt hS 2))
  have hr03 := SInterval.mem_mulF hS hr (SInterval.mem_sub hr (SInterval.mem_ofInt hS 3))
  have hm := SInterval.mem_add
    (SInterval.mem_sub (SInterval.mem_mulF hS hr03 hr12) (SInterval.mem_mulF hS hc2 hr12)) hc4
  convert hm using 1; unfold diagODER0; ring

def diagODER2I (S : ℕ) (rI twoC2I c4I : SInterval) : SInterval :=
  let u := rI.mulFast S (rI.subF (SInterval.ofInt S 1))
  let t1 := (u.mulFast S (u.addF (SInterval.ofInt S 2))).smulInt (-3)
  let t2 := twoC2I.mulFast S ((u.smulInt 3).addF (SInterval.ofInt S 2))
  ((t1.addF t2).subF (c4I.smulInt 3)).strict fun r => r

private theorem diagODER2I_mem {S : ℕ} (hS : 0 < S) {rI twoC2I c4I : SInterval} {r c2 c4 : ℝ}
    (hr : rI.Mem S r) (hc2 : twoC2I.Mem S (2 * c2)) (hc4 : c4I.Mem S c4) :
    (diagODER2I S rI twoC2I c4I).Mem S (diagODER2 r c2 c4) := by
  unfold diagODER2I
  simp only [SInterval.strict_eq, SInterval.addF_eq, SInterval.subF_eq, SInterval.mulFast_eq]
  have hu := SInterval.mem_mulF hS hr (SInterval.mem_sub hr (SInterval.mem_ofInt hS 1))
  have ht1 := SInterval.mem_smulInt (-3)
    (SInterval.mem_mulF hS hu (SInterval.mem_add hu (SInterval.mem_ofInt hS 2)))
  have ht2 := SInterval.mem_mulF hS hc2
    (SInterval.mem_add (SInterval.mem_smulInt 3 hu) (SInterval.mem_ofInt hS 2))
  have hm := SInterval.mem_sub (SInterval.mem_add ht1 ht2) (SInterval.mem_smulInt 3 hc4)
  convert hm using 1; unfold diagODER2; ring

def diagODEPivotI (S : ℕ) (ΔI : SInterval) (ℓ n : ℕ) : SInterval :=
  let f2 := (ΔI.smulInt 2).addF (SInterval.ofInt S ((n : ℤ) - 3))
  let f3 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - (ℓ : ℤ) - 2))
  let f4 := ΔI.addF (SInterval.ofInt S ((n : ℤ) + (ℓ : ℤ) - 1))
  (((f2.mulFast S f3).mulFast S f4).smulInt (n : ℤ)).strict fun r => r

private theorem diagODEPivotI_mem {S : ℕ} (hS : 0 < S) {ΔI : SInterval} {Δ : ℝ}
    (hΔ : ΔI.Mem S Δ) (ℓ n : ℕ) :
    (diagODEPivotI S ΔI ℓ n).Mem S (diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ)) := by
  unfold diagODEPivotI
  simp only [SInterval.strict_eq, SInterval.addF_eq, SInterval.mulFast_eq]
  have hf2 := SInterval.mem_add (SInterval.mem_smulInt 2 hΔ) (SInterval.mem_ofInt hS ((n : ℤ) - 3))
  have hf3 := SInterval.mem_add hΔ (SInterval.mem_ofInt hS ((n : ℤ) - (ℓ : ℤ) - 2))
  have hf4 := SInterval.mem_add hΔ (SInterval.mem_ofInt hS ((n : ℤ) + (ℓ : ℤ) - 1))
  have hm := SInterval.mem_smulInt (n : ℤ)
    (SInterval.mem_mulF hS (SInterval.mem_mulF hS hf2 hf3) hf4)
  convert hm using 1; rw [diagODER0_eq_pivot]; push_cast; ring

/-- Fast `TM2` loop returning reversed accumulator `[c_{kt-1}, …, c_0]` for direct tail seeding. -/
def evenDiagODECoeffsFastTM2_go (S : ℕ) (hI h3I h4I : SInterval) (ΔTM twoC2 c4 : TM2)
    (ℓ K' : ℕ) : ℕ → List TM2 → List TM2 × Bool
  | 0, acc => (acc, true)
  | rem + 1, acc =>
    let cur := K' - rem
    let n := 2 * cur
    let r2 := ΔTM.addF (TM2.ofInt S ((n : ℤ) - 2))
    let term1 := (diagODER2TM2Fast S hI h3I h4I r2 twoC2 c4).mulFast S hI h3I h4I
      (acc.getD 0 TM2.zero)
    let term2 := if 2 ≤ cur then
      let r4 := ΔTM.addF (TM2.ofInt S ((n : ℤ) - 4))
      (diagODER2TM2Fast S hI h3I h4I r4.negF twoC2 c4).negF.mulFast S hI h3I h4I
        (acc.getD 1 TM2.zero)
    else TM2.zero
    let term3 := if 3 ≤ cur then
      let r6 := ΔTM.addF (TM2.ofInt S ((n : ℤ) - 6))
      (diagODER0TM2Fast S hI h3I h4I r6.negF twoC2 c4).negF.mulFast S hI h3I h4I
        (acc.getD 2 TM2.zero)
    else TM2.zero
    let rhs := (term1.addF term2).addF term3
    let piv := diagODEPivotTM2Fast S hI h3I h4I ΔTM ℓ n
    match rhs.negF.divFast S hI h3I h4I piv with
    | (ck, ok) =>
      if ok then ck.strict fun ck =>
        evenDiagODECoeffsFastTM2_go S hI h3I h4I ΔTM twoC2 c4 ℓ K' rem (ck :: acc)
      else ([], false)

private theorem evenDiagODECoeffsFastTM2_go_mem {S : ℕ} (hS : 0 < S) {h : ℝ}
    {hI h3I h4I : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K' : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun)
    (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ)) :
    ∀ (rem : ℕ), rem ≤ K' → ∀ (acc : List TM2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i TM2.zero).Mem S h
        (fun t => evenDiagODECoeff (ΔFun t) ℓ (K' - rem - i))) →
      (evenDiagODECoeffsFastTM2_go S hI h3I h4I ΔTM twoC2 c4 ℓ K' rem acc).2 = true →
      (evenDiagODECoeffsFastTM2_go S hI h3I h4I ΔTM twoC2 c4 ℓ K' rem acc).1.length = K' + 1 ∧
      ∀ i ≤ K',
        ((evenDiagODECoeffsFastTM2_go S hI h3I h4I ΔTM twoC2 c4 ℓ K' rem acc).1.getD i
          TM2.zero).Mem S h (fun t => evenDiagODECoeff (ΔFun t) ℓ (K' - i)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc hlen hmem _
    unfold evenDiagODECoeffsFastTM2_go
    refine ⟨by omega, fun i hi => ?_⟩
    simpa using hmem i (by omega)
  | succ rem ih =>
    intro hrem acc hlen hmem hok
    unfold evenDiagODECoeffsFastTM2_go at hok ⊢
    dsimp only at hok ⊢
    set cur := K' - rem
    set r2 := ΔTM.addF (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 2))
    set term1 := (diagODER2TM2Fast S hI h3I h4I r2 twoC2 c4).mulFast S hI h3I h4I
      (acc.getD 0 TM2.zero)
    set term2 := if 2 ≤ cur then
      (diagODER2TM2Fast S hI h3I h4I (ΔTM.addF (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 4))).negF
        twoC2 c4).negF.mulFast S hI h3I h4I (acc.getD 1 TM2.zero) else TM2.zero
    set term3 := if 3 ≤ cur then
      (diagODER0TM2Fast S hI h3I h4I (ΔTM.addF (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 6))).negF
        twoC2 c4).negF.mulFast S hI h3I h4I (acc.getD 2 TM2.zero) else TM2.zero
    set rhs := (term1.addF term2).addF term3
    set piv := diagODEPivotTM2Fast S hI h3I h4I ΔTM ℓ (2 * cur)
    have hdiv_ok : (rhs.negF.divFast S hI h3I h4I piv).2 = true := by
      cases h : rhs.negF.divFast S hI h3I h4I piv with
      | mk ck ok => rw [h] at hok; cases ok <;> [simp at hok; rfl]
    have h1 : term1.Mem S h (fun t => diagODER2 (ΔFun t + 2 * (cur : ℝ) - 2)
        (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) *
        evenDiagODECoeff (ΔFun t) ℓ (cur - 1)) := by
      have hr2 : r2.Mem S h (fun t => ΔFun t + 2 * (cur : ℝ) - 2) := by
        dsimp only [r2]; rw [TM2.addF_eq]
        have := TM2.mem_add hΔ (TM2.mem_ofInt hS h (((2 * cur : ℕ) : ℤ) - 2))
        convert this using 1; ext t; push_cast; ring
      have hc1 := hmem 0 (by omega); rw [show K' - (rem + 1) - 0 = cur - 1 by omega] at hc1
      exact TM2.mem_mulFast hS hh hh3 hh4 (diagODER2TM2Fast_mem hS hh hh3 hh4 hr2 hc2 hc4) hc1
    have h2 : term2.Mem S h (fun t => if 2 ≤ cur then
        diagODER4 (ΔFun t + 2 * (cur : ℝ) - 4) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) *
          evenDiagODECoeff (ΔFun t) ℓ (cur - 2) else 0) := by
      dsimp only [term2]
      split_ifs with h2c
      · have hr4 : (ΔTM.addF (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 4))).negF.Mem S h
            (fun t => -(ΔFun t + 2 * (cur : ℝ) - 4)) := by
          rw [TM2.negF_eq, TM2.addF_eq]
          have := TM2.mem_neg (TM2.mem_add hΔ (TM2.mem_ofInt hS h (((2 * cur : ℕ) : ℤ) - 4)))
          convert this using 1; ext t; push_cast; ring
        have hc2' := hmem 1 (by omega); rw [show K' - (rem + 1) - 1 = cur - 2 by omega] at hc2'
        have hneg : (diagODER2TM2Fast S hI h3I h4I
            (ΔTM.addF (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 4))).negF twoC2 c4).negF.Mem S h
            (fun t => -diagODER2 (-(ΔFun t + 2 * (cur : ℝ) - 4)) (diagODEC2 (ΔFun t) ℓ)
              (diagODEC4 (ΔFun t) ℓ)) := by
          rw [TM2.negF_eq]; exact TM2.mem_neg (diagODER2TM2Fast_mem hS hh hh3 hh4 hr4 hc2 hc4)
        have hm := TM2.mem_mulFast hS hh hh3 hh4 hneg hc2'
        convert hm using 1; ext t; unfold diagODER4; rfl
      · exact TM2.mem_zero S h
    have h3 : term3.Mem S h (fun t => if 3 ≤ cur then
        diagODER6 (ΔFun t + 2 * (cur : ℝ) - 6) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) *
          evenDiagODECoeff (ΔFun t) ℓ (cur - 3) else 0) := by
      dsimp only [term3]
      split_ifs with h3c
      · have hr6 : (ΔTM.addF (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 6))).negF.Mem S h
            (fun t => -(ΔFun t + 2 * (cur : ℝ) - 6)) := by
          rw [TM2.negF_eq, TM2.addF_eq]
          have := TM2.mem_neg (TM2.mem_add hΔ (TM2.mem_ofInt hS h (((2 * cur : ℕ) : ℤ) - 6)))
          convert this using 1; ext t; push_cast; ring
        have hc3' := hmem 2 (by omega); rw [show K' - (rem + 1) - 2 = cur - 3 by omega] at hc3'
        have hneg : (diagODER0TM2Fast S hI h3I h4I
            (ΔTM.addF (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 6))).negF twoC2 c4).negF.Mem S h
            (fun t => -diagODER0 (-(ΔFun t + 2 * (cur : ℝ) - 6)) (diagODEC2 (ΔFun t) ℓ)
              (diagODEC4 (ΔFun t) ℓ)) := by
          rw [TM2.negF_eq]; exact TM2.mem_neg (diagODER0TM2Fast_mem hS hh hh3 hh4 hr6 hc2 hc4)
        have hm := TM2.mem_mulFast hS hh hh3 hh4 hneg hc3'
        convert hm using 1; ext t; unfold diagODER6; rfl
      · exact TM2.mem_zero S h
    have hrhs : rhs.Mem S h (fun t =>
        diagODER2 (ΔFun t + 2 * (cur : ℝ) - 2) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) *
          evenDiagODECoeff (ΔFun t) ℓ (cur - 1) +
        (if 2 ≤ cur then diagODER4 (ΔFun t + 2 * (cur : ℝ) - 4) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) * evenDiagODECoeff (ΔFun t) ℓ (cur - 2) else 0) +
        (if 3 ≤ cur then diagODER6 (ΔFun t + 2 * (cur : ℝ) - 6) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) * evenDiagODECoeff (ΔFun t) ℓ (cur - 3) else 0)) := by
      dsimp only [rhs]; simp only [TM2.addF_eq]; exact TM2.mem_add (TM2.mem_add h1 h2) h3
    have hck_raw := TM2.mem_divFast hS hh hh3 hh4 (by rw [TM2.negF_eq]; exact TM2.mem_neg hrhs)
      (diagODEPivotTM2Fast_mem hS hh hh3 hh4 hΔ ℓ (2 * cur)) hdiv_ok
    have hck : (rhs.negF.divFast S hI h3I h4I piv).1.Mem S h
        (fun t => evenDiagODECoeff (ΔFun t) ℓ cur) := by
      convert hck_raw using 1; ext t
      obtain ⟨m, hm⟩ : ∃ m, cur = m + 1 := ⟨cur - 1, by omega⟩
      rw [hm, evenDiagODECoeff]
      simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega,
        show m + 1 - 3 = m - 2 by omega, Nat.cast_mul, Nat.cast_ofNat]
    cases hd : rhs.negF.divFast S hI h3I h4I piv with
    | mk ck ok =>
      rw [hd] at hdiv_ok hck hok; dsimp only at hdiv_ok hck; subst hdiv_ok
      simp only [↓reduceIte, TM2.strict_eq] at hok ⊢
      refine ih (by omega) (ck :: acc) (by simp [hlen]; omega) ?_ hok
      intro i hi
      cases i with
      | zero => simpa [cur] using hck
      | succ j =>
        have hj := hmem j (by simp at hi; omega)
        rw [show K' - (rem + 1) - j = K' - rem - (j + 1) by omega] at hj
        simpa using hj

/-- Pure-`SInterval` tail loop for the 3-term even diagonal ODE (`k = kt..K-1`). -/
def evenDiagODECoeffsI_go (S : ℕ) (ΔI twoC2I c4I : SInterval) (ℓ K' : ℕ) :
    ℕ → List SInterval → List SInterval × Bool
  | 0, acc => (acc, true)
  | rem + 1, acc =>
    let cur := K' - rem
    let n := 2 * cur
    let r2 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 2))
    let term1 := (diagODER2I S r2 twoC2I c4I).mulFast S (acc.getD 0 SInterval.zero)
    let term2 := if 2 ≤ cur then
      let r4 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 4))
      (diagODER2I S r4.negF twoC2I c4I).negF.mulFast S (acc.getD 1 SInterval.zero)
    else SInterval.zero
    let term3 := if 3 ≤ cur then
      let r6 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 6))
      (diagODER0I S r6.negF twoC2I c4I).negF.mulFast S (acc.getD 2 SInterval.zero)
    else SInterval.zero
    let rhs := (term1.addF term2).addF term3
    let piv := diagODEPivotI S ΔI ℓ n
    if piv.neZeroF then
      (rhs.negF.divFast S piv).strict fun ck =>
        evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' rem (ck :: acc)
    else ([], false)

private theorem evenDiagODECoeffsI_go_mem {S : ℕ} (hS : 0 < S) {Δ : ℝ}
    {ΔI twoC2I c4I : SInterval} (ℓ K' : ℕ)
    (hΔ : ΔI.Mem S Δ) (hc2 : twoC2I.Mem S (2 * diagODEC2 Δ ℓ)) (hc4 : c4I.Mem S (diagODEC4 Δ ℓ)) :
    ∀ (rem : ℕ), rem ≤ K' → ∀ (acc : List SInterval),
      (∀ i < 3, i ≤ K' - rem → (acc.getD i SInterval.zero).Mem S
        (evenDiagODECoeff Δ ℓ (K' - rem - i))) →
      (evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' rem acc).2 = true →
      (evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' rem acc).1.length = acc.length + rem ∧
      ∀ i < rem,
        ((evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' rem acc).1.getD i SInterval.zero).Mem S
          (evenDiagODECoeff Δ ℓ (K' - i)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc _ _; unfold evenDiagODECoeffsI_go; exact ⟨by simp, fun i hi => by omega⟩
  | succ rem ih =>
    intro hrem acc hmem hok
    unfold evenDiagODECoeffsI_go at hok ⊢
    dsimp only at hok ⊢
    set cur := K' - rem
    set piv := diagODEPivotI S ΔI ℓ (2 * cur)
    have hpiv_ok : piv.neZeroF = true := by
      by_cases hp : piv.neZeroF = true
      · exact hp
      · simp [hp] at hok
    simp only [hpiv_ok, ↓reduceIte, SInterval.strict_eq] at hok ⊢
    have h1 : ((diagODER2I S (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 2))) twoC2I
        c4I).mulFast S (acc.getD 0 SInterval.zero)).Mem S
        (diagODER2 (Δ + 2 * (cur : ℝ) - 2) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) *
          evenDiagODECoeff Δ ℓ (cur - 1)) := by
      have hr2 : (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 2))).Mem S
          (Δ + 2 * (cur : ℝ) - 2) := by
        rw [SInterval.addF_eq]
        have := SInterval.mem_add hΔ (SInterval.mem_ofInt hS (((2 * cur : ℕ) : ℤ) - 2))
        convert this using 1; push_cast; ring
      have hc1 := hmem 0 (by omega) (by omega)
      rw [show K' - (rem + 1) - 0 = cur - 1 by omega] at hc1
      rw [SInterval.mulFast_eq]
      exact SInterval.mem_mulF hS (diagODER2I_mem hS hr2 hc2 hc4) hc1
    have h2 : (if 2 ≤ cur then
        (diagODER2I S (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 4))).negF twoC2I
          c4I).negF.mulFast S (acc.getD 1 SInterval.zero) else SInterval.zero).Mem S
        (if 2 ≤ cur then diagODER4 (Δ + 2 * (cur : ℝ) - 4) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) *
          evenDiagODECoeff Δ ℓ (cur - 2) else 0) := by
      split_ifs with h2c
      · have hr4 : (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 4))).negF.Mem S
            (-(Δ + 2 * (cur : ℝ) - 4)) := by
          rw [SInterval.negF_eq, SInterval.addF_eq]
          have := SInterval.mem_neg
            (SInterval.mem_add hΔ (SInterval.mem_ofInt hS (((2 * cur : ℕ) : ℤ) - 4)))
          convert this using 1; push_cast; ring
        have hc2' := hmem 1 (by omega) (by omega)
        rw [show K' - (rem + 1) - 1 = cur - 2 by omega] at hc2'
        rw [SInterval.mulFast_eq, SInterval.negF_eq]
        have hm := SInterval.mem_mulF hS (SInterval.mem_neg (diagODER2I_mem hS hr4 hc2 hc4)) hc2'
        convert hm using 1; unfold diagODER4; rfl
      · exact SInterval.mem_zero S
    have h3 : (if 3 ≤ cur then
        (diagODER0I S (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 6))).negF twoC2I
          c4I).negF.mulFast S (acc.getD 2 SInterval.zero) else SInterval.zero).Mem S
        (if 3 ≤ cur then diagODER6 (Δ + 2 * (cur : ℝ) - 6) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) *
          evenDiagODECoeff Δ ℓ (cur - 3) else 0) := by
      split_ifs with h3c
      · have hr6 : (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 6))).negF.Mem S
            (-(Δ + 2 * (cur : ℝ) - 6)) := by
          rw [SInterval.negF_eq, SInterval.addF_eq]
          have := SInterval.mem_neg
            (SInterval.mem_add hΔ (SInterval.mem_ofInt hS (((2 * cur : ℕ) : ℤ) - 6)))
          convert this using 1; push_cast; ring
        have hc3' := hmem 2 (by omega) (by omega)
        rw [show K' - (rem + 1) - 2 = cur - 3 by omega] at hc3'
        rw [SInterval.mulFast_eq, SInterval.negF_eq]
        have hm := SInterval.mem_mulF hS (SInterval.mem_neg (diagODER0I_mem hS hr6 hc2 hc4)) hc3'
        convert hm using 1; unfold diagODER6; rfl
      · exact SInterval.mem_zero S
    set ck := (((((diagODER2I S (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 2))) twoC2I
      c4I).mulFast S (acc.getD 0 SInterval.zero)).addF
      (if 2 ≤ cur then (diagODER2I S (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 4))).negF
        twoC2I c4I).negF.mulFast S (acc.getD 1 SInterval.zero) else SInterval.zero)).addF
      (if 3 ≤ cur then (diagODER0I S (ΔI.addF (SInterval.ofInt S (((2 * cur : ℕ) : ℤ) - 6))).negF
        twoC2I c4I).negF.mulFast S (acc.getD 2 SInterval.zero) else SInterval.zero)).negF.divFast
      S piv)
    have hck : ck.Mem S (evenDiagODECoeff Δ ℓ cur) := by
      have hrhs := SInterval.mem_add (SInterval.mem_add h1 h2) h3
      have hdiv := SInterval.mem_divF hS (SInterval.mem_neg hrhs)
        (diagODEPivotI_mem hS hΔ ℓ (2 * cur)) (by rwa [← SInterval.neZeroF_eq])
      rw [← SInterval.divFast_eq, ← SInterval.negF_eq, ← SInterval.addF_eq,
        ← SInterval.addF_eq] at hdiv
      convert hdiv using 1
      obtain ⟨m, hm⟩ : ∃ m, cur = m + 1 := ⟨cur - 1, by omega⟩
      rw [hm, evenDiagODECoeff]
      simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega,
        show m + 1 - 3 = m - 2 by omega, Nat.cast_mul, Nat.cast_ofNat]
    have hnext : ∀ i < 3, i ≤ K' - rem →
        ((ck :: acc).getD i SInterval.zero).Mem S (evenDiagODECoeff Δ ℓ (K' - rem - i)) := by
      intro i hi3 hiK
      cases i with
      | zero => simpa [cur] using hck
      | succ j =>
        have hj := hmem j (by omega) (by omega)
        rw [show K' - (rem + 1) - j = K' - rem - (j + 1) by omega] at hj
        simpa using hj
    have hrec := ih (by omega) (ck :: acc) hnext hok
    have hcur_mem : ((evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' rem (ck :: acc)).1.getD rem
        SInterval.zero).Mem S (evenDiagODECoeff Δ ℓ (K' - rem)) := by
      have htail_eq : ∀ (r : ℕ) (a : List SInterval),
          (evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' r a).2 = true →
          ∀ idx < a.length,
            (evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' r a).1.getD (r + idx) SInterval.zero =
              a.getD idx SInterval.zero := by
        intro r
        induction r with
        | zero => intro a _ idx _; simp [evenDiagODECoeffsI_go]
        | succ r' ihr =>
          intro a hok' idx hidx
          unfold evenDiagODECoeffsI_go at hok' ⊢; dsimp only at hok' ⊢
          by_cases hp : (diagODEPivotI S ΔI ℓ (2 * (K' - r'))).neZeroF = true
          · simp only [hp, ↓reduceIte, SInterval.strict_eq] at hok' ⊢
            have hstep := ihr (_ :: a) hok' (idx + 1) (by simp; omega)
            rw [show r' + 1 + idx = r' + (idx + 1) by omega, hstep]; rfl
          · simp [hp] at hok'
      have heq := htail_eq rem (ck :: acc) hok 0 (by simp)
      simp only [add_zero, List.getD_cons_zero] at heq
      rw [heq]; exact hck
    refine ⟨by simp [hrec.1]; omega, fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact hrec.2 i hlt
    · exact hcur_mem

/-- Split-tail even diagonal ODE solver returning `(csTM, csTail, ok)` where `csTM` has length
`kt = min ktIn K` (`0..kt-1` in `TM2`) and `csTail` has length `K - kt` (`kt..K-1` in
`SInterval`). -/
def evenDiagODECoeffsSplit (S : ℕ) (hI h3I h4I : SInterval)
    (ΔTM twoC2 c4 : TM2) (ΔI twoC2I c4I : SInterval) (ℓ K ktIn : ℕ) :
    List TM2 × List SInterval × Bool :=
  let kt := min ktIn K
  if kt = 0 then
    match K with
    | 0 => ([], [], true)
    | K' + 1 =>
      match evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' K' [SInterval.ofInt S 1] with
      | (accRev, ok) => if ok then ([], accRev.reverse, true) else ([], [], false)
  else
    match evenDiagODECoeffsFastTM2_go S hI h3I h4I ΔTM twoC2 c4 ℓ (kt - 1) (kt - 1)
        [TM2.ofInt S 1] with
    | (tmRev, ok1) =>
      if !ok1 then ([], [], false)
      else if kt = K then (tmRev.reverse, [], true)
      else
        let seed := (tmRev.take 3).map (TM2.rangeFast S hI)
        match evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ (K - 1) (K - kt) seed with
        | (tailRev, ok2) =>
          if ok2 then (tmRev.reverse, (tailRev.take (K - kt)).reverse, true)
          else ([], [], false)

private theorem evenDiagODECoeffsSplit_mem {S : ℕ} (hS : 0 < S) {h : ℝ}
    {hI h3I h4I : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM twoC2 c4 : TM2} {ΔI twoC2I c4I : SInterval} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun)
    (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ h → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ h → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ h → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hok : (evenDiagODECoeffsSplit S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn).2.2 =
      true) :
    let res := evenDiagODECoeffsSplit S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn
    let kt := min ktIn K
    (∀ k < kt, (res.1.getD k TM2.zero).Mem S h (fun t => evenDiagODECoeff (ΔFun t) ℓ k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ t, 0 ≤ t → t ≤ h →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S (evenDiagODECoeff (ΔFun t) ℓ k)) := by
  unfold evenDiagODECoeffsSplit at hok ⊢
  dsimp only at hok ⊢
  set kt := min ktIn K
  by_cases hkt0 : kt = 0
  · simp only [hkt0, ↓reduceIte] at hok ⊢
    refine ⟨fun k hk => by omega, fun k _ hk t ht0 ht1 => ?_⟩
    cases K with
    | zero => omega
    | succ K' =>
      dsimp only at hok ⊢
      cases he : evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' K' [SInterval.ofInt S 1] with
      | mk accRev ok =>
        rw [he] at hok; cases ok
        · simp at hok
        · simp only [↓reduceIte]
          have h0 : ∀ i < 3, i ≤ K' - K' →
              (([SInterval.ofInt S 1] : List SInterval).getD i SInterval.zero).Mem S
                (evenDiagODECoeff (ΔFun t) ℓ (K' - K' - i)) := by
            intro i _ hi; have hi0 : i = 0 := by omega
            subst hi0
            simpa [evenDiagODECoeff] using SInterval.mem_ofInt hS 1
          have hres := evenDiagODECoeffsI_go_mem hS ℓ K' (hΔI t ht0 ht1) (hc2I t ht0 ht1)
            (hc4I t ht0 ht1) K' le_rfl [SInterval.ofInt S 1] h0 (by rw [he])
          rw [he] at hres
          have hlen : accRev.length = K' + 1 := by have := hres.1; simp at this; omega
          rw [Nat.sub_zero]
          have hget : accRev.reverse.getD k SInterval.zero = accRev.getD (K' - k) SInterval.zero :=
            by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [hlen]; omega),
                List.getElem?_eq_getElem (by omega)]
              simp only [Option.getD_some, List.getElem_reverse, hlen, Nat.add_sub_cancel]
          rw [hget]
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
          · have hlast : accRev.getD K' SInterval.zero = SInterval.ofInt S 1 := by
              have htail_eq : ∀ (r : ℕ) (a : List SInterval),
                  (evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' r a).2 = true →
                  ∀ idx < a.length,
                    (evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ K' r a).1.getD (r + idx)
                      SInterval.zero = a.getD idx SInterval.zero := by
                intro r; induction r with
                | zero => intro a _ idx _; simp [evenDiagODECoeffsI_go]
                | succ r' ihr =>
                  intro a hok' idx hidx
                  unfold evenDiagODECoeffsI_go at hok' ⊢; dsimp only at hok' ⊢
                  by_cases hp : (diagODEPivotI S ΔI ℓ (2 * (K' - r'))).neZeroF = true
                  · simp only [hp, ↓reduceIte, SInterval.strict_eq] at hok' ⊢
                    rw [show r' + 1 + idx = r' + (idx + 1) by omega,
                      ihr (_ :: a) hok' (idx + 1) (by simp; omega)]; rfl
                  · simp [hp] at hok'
              have h1 := htail_eq K' [SInterval.ofInt S 1] (by rw [he]) 0 (by simp)
              rw [he] at h1; simpa using h1
            simp only [Nat.sub_zero, hlast, evenDiagODECoeff]
            simpa using SInterval.mem_ofInt hS 1
          · have hm := hres.2 (K' - k) (by omega)
            rw [show K' - (K' - k) = k by omega] at hm; exact hm
  · simp only [hkt0, ↓reduceIte] at hok ⊢
    cases htm : evenDiagODECoeffsFastTM2_go S hI h3I h4I ΔTM twoC2 c4 ℓ (kt - 1) (kt - 1)
        [TM2.ofInt S 1] with
    | mk tmRev ok1 =>
      rw [htm] at hok; cases ok1
      · simp at hok
      · dsimp only at hok ⊢
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have h0tm : ∀ i < ([TM2.ofInt S 1] : List TM2).length,
            (([TM2.ofInt S 1] : List TM2).getD i TM2.zero).Mem S h
              (fun t => evenDiagODECoeff (ΔFun t) ℓ (kt - 1 - (kt - 1) - i)) := by
          intro i hi; have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa [evenDiagODECoeff] using TM2.mem_ofInt hS h 1
        have hres1 := evenDiagODECoeffsFastTM2_go_mem hS hh hh3 hh4 ℓ (kt - 1) hΔ hc2 hc4
          (kt - 1) le_rfl [TM2.ofInt S 1] (by simp) h0tm (by rw [htm])
        rw [htm] at hres1
        have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
        have htm_mem : ∀ k < kt, (tmRev.reverse.getD k TM2.zero).Mem S h
            (fun t => evenDiagODECoeff (ΔFun t) ℓ k) := by
          intro k hk
          have hget : tmRev.reverse.getD k TM2.zero = tmRev.getD (kt - 1 - k) TM2.zero := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [hlen1]; omega),
              List.getElem?_eq_getElem (by omega)]
            simp only [Option.getD_some, List.getElem_reverse, hlen1]
          rw [hget]
          have hm := hres1.2 (kt - 1 - k) (by omega)
          rw [show kt - 1 - (kt - 1 - k) = k by omega] at hm; exact hm
        by_cases hktK : kt = K
        · simp only [hktK, ↓reduceIte] at hok ⊢
          exact ⟨fun k hk => htm_mem k (by omega), fun k hk1 hk2 => by omega⟩
        · simp only [hktK, ↓reduceIte] at hok ⊢
          have hkt_lt : kt < K := by have : kt ≤ K := Nat.min_le_right _ _; omega
          set seed := (tmRev.take 3).map (TM2.rangeFast S hI)
          cases ht : evenDiagODECoeffsI_go S ΔI twoC2I c4I ℓ (K - 1) (K - kt) seed with
          | mk tailRev ok2 =>
            rw [ht] at hok; cases ok2
            · simp at hok
            · simp only [↓reduceIte]
              refine ⟨htm_mem, fun k hk1 hk2 t ht0 ht1 => ?_⟩
              have hseed : ∀ i < 3, i ≤ K - 1 - (K - kt) →
                  (seed.getD i SInterval.zero).Mem S
                    (evenDiagODECoeff (ΔFun t) ℓ (K - 1 - (K - kt) - i)) := by
                intro i hi3 hiK
                have hik : i < kt := by omega
                have hget : seed.getD i SInterval.zero =
                    (tmRev.getD i TM2.zero).rangeFast S hI := by
                  have hlt_s : i < seed.length := by simp [seed, hlen1]; omega
                  simp only [seed, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_s,
                    List.getElem_map, List.getElem_take,
                    List.getElem?_eq_getElem (by omega : i < tmRev.length), Option.getD_some]
                rw [hget, TM2.rangeFast_eq]
                have hm := TM2.mem_rangeF hS hh (hres1.2 i (by omega)) ht0 ht1
                convert hm using 2; omega
              have hres2 := evenDiagODECoeffsI_go_mem hS ℓ (K - 1) (hΔI t ht0 ht1)
                (hc2I t ht0 ht1) (hc4I t ht0 ht1) (K - kt) (by omega) seed hseed (by rw [ht])
              rw [ht] at hres2
              have htl : tailRev.length = seed.length + (K - kt) := hres2.1
              have htake_len : (tailRev.take (K - kt)).length = K - kt := by simp [htl]
              have hidx : k - kt < K - kt := by omega
              have hget : (tailRev.take (K - kt)).reverse.getD (k - kt) SInterval.zero =
                  tailRev.getD (K - 1 - k) SInterval.zero := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simp [htake_len]; omega),
                  List.getElem?_eq_getElem (by omega : K - 1 - k < tailRev.length)]
                simp only [Option.getD_some, List.getElem_reverse, htake_len, List.getElem_take]
                congr 1; omega
              rw [hget]
              have hm := hres2.2 (K - 1 - k) (by omega)
              rw [show K - 1 - (K - 1 - k) = k by omega] at hm; exact hm

end SplitEvenODE

/-! ## C. Split-Tail Odd Diagonal ODE (Collapsed `TM2` & Correlated `TM2Lin` + `SInterval` Tail) -/

section SplitOddODE

private theorem oddRpDiagODECoeffPoleU_add_two' (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (n : ℕ) :
    oddRpDiagODECoeffPoleU Δ ℓ δ (n + 2) =
      -oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeffPoleU Δ ℓ δ) (n + 2) /
        diagODER0 (Δ + ((n + 2 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) := by
  rw [oddRpDiagODECoeffPoleU]; rfl

private theorem oddRpDiagODECoeffPoleV_add_two' (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (n : ℕ) :
    oddRpDiagODECoeffPoleV Δ ℓ δ (n + 2) =
      -oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeffPoleV Δ ℓ δ) (n + 2) /
        diagODER0 (Δ + ((n + 2 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) := by
  rw [oddRpDiagODECoeffPoleV]; rfl

/-- Pure-`SInterval` 7-term odd RHS evaluator (shared across all split-tail odd modes!). -/
def oddRpDiagODERHSI (S : ℕ) (ΔI twoC2I c4I PI : SInterval) (n : ℕ)
    (acc : List SInterval) : SInterval :=
  let r1 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 1))
  let r1m1 := r1.subF (SInterval.ofInt S 1)
  let c1 := (diagODER0I S r1 twoC2I c4I).negF.addF
    ((PI.smulInt 16).mulFast S (r1m1.mulFast S r1m1))
  let t1 := c1.mulFast S (acc.getD 0 SInterval.zero)
  let t2 := if 2 ≤ n then
    let r2 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 2))
    let c2 := (diagODER2I S r2 twoC2I c4I).addF
      ((PI.smulInt 16).mulFast S ((r2.mulFast S r2).subF (SInterval.ofInt S 1)))
    c2.mulFast S (acc.getD 1 SInterval.zero)
  else SInterval.zero
  let t3 := if 3 ≤ n then
    let r3 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 3))
    let q3 := ((r3.mulFast S r3).subF r3).addF (SInterval.ofInt S 2)
    let c3 := (diagODER2I S r3 twoC2I c4I).negF.subF ((PI.smulInt 32).mulFast S q3)
    c3.mulFast S (acc.getD 2 SInterval.zero)
  else SInterval.zero
  let t4 := if 4 ≤ n then
    let r4 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 4))
    let q4 := ((r4.mulFast S r4).addF r4).addF (SInterval.ofInt S 2)
    let c4' := (diagODER2I S r4.negF twoC2I c4I).negF.subF ((PI.smulInt 32).mulFast S q4)
    c4'.mulFast S (acc.getD 3 SInterval.zero)
  else SInterval.zero
  let t5 := if 5 ≤ n then
    let r5 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 5))
    let c5 := (diagODER2I S r5.negF twoC2I c4I).addF
      ((PI.smulInt 16).mulFast S ((r5.mulFast S r5).subF (SInterval.ofInt S 1)))
    c5.mulFast S (acc.getD 4 SInterval.zero)
  else SInterval.zero
  let t6 := if 6 ≤ n then
    let r6 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 6))
    let r6p1 := r6.addF (SInterval.ofInt S 1)
    let c6 := (diagODER0I S r6.negF twoC2I c4I).negF.addF
      ((PI.smulInt 16).mulFast S (r6p1.mulFast S r6p1))
    c6.mulFast S (acc.getD 5 SInterval.zero)
  else SInterval.zero
  let t7 := if 7 ≤ n then
    let r7 := ΔI.addF (SInterval.ofInt S ((n : ℤ) - 7))
    (diagODER0I S r7.negF twoC2I c4I).mulFast S (acc.getD 6 SInterval.zero)
  else SInterval.zero
  ((((((t1.addF t2).addF t3).addF t4).addF t5).addF t6).addF t7).strict fun r => r

private theorem oddRpDiagODERHSI_mem {S : ℕ} (hS : 0 < S) {Δ P : ℝ}
    {ΔI twoC2I c4I PI : SInterval} {ℓ n : ℕ} (hn : 1 ≤ n)
    (hΔ : ΔI.Mem S Δ) (hc2 : twoC2I.Mem S (2 * diagODEC2 Δ ℓ)) (hc4 : c4I.Mem S (diagODEC4 Δ ℓ))
    (hP : PI.Mem S P) {acc : List SInterval} {cFun : ℕ → ℝ}
    (hacc : ∀ i < 7, i < n → (acc.getD i SInterval.zero).Mem S (cFun (n - 1 - i))) :
    (oddRpDiagODERHSI S ΔI twoC2I c4I PI n acc).Mem S (oddRpDiagODERHS Δ ℓ P cFun n) := by
  unfold oddRpDiagODERHSI
  simp only [SInterval.strict_eq, SInterval.addF_eq, SInterval.subF_eq, SInterval.negF_eq,
    SInterval.mulFast_eq]
  have hsh : ∀ d : ℕ, (ΔI.add (SInterval.ofInt S ((n : ℤ) - (d : ℤ)))).Mem S
      (Δ + (n : ℝ) - (d : ℝ)) := fun d => by
    have := SInterval.mem_add hΔ (SInterval.mem_ofInt hS ((n : ℤ) - (d : ℤ)))
    convert this using 1; push_cast; ring
  have hshN : ∀ d : ℕ, (ΔI.add (SInterval.ofInt S ((n : ℤ) - (d : ℤ)))).neg.Mem S
      (-(Δ + (n : ℝ) - (d : ℝ))) := fun d => SInterval.mem_neg (hsh d)
  have ht1 : (((diagODER0I S (ΔI.add (SInterval.ofInt S ((n : ℤ) - 1))) twoC2I c4I).neg.add
      ((PI.smulInt 16).mulF S
        (((ΔI.add (SInterval.ofInt S ((n : ℤ) - 1))).sub (SInterval.ofInt S 1)).mulF S
          ((ΔI.add (SInterval.ofInt S ((n : ℤ) - 1))).sub (SInterval.ofInt S 1))))).mulF S
      (acc.getD 0 SInterval.zero)).Mem S
      ((-diagODER0 (Δ + (n : ℝ) - 1) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * (Δ + (n : ℝ) - 1 - 1) ^ 2) * cFun (n - 1)) := by
    have hr1 := hsh 1
    have hr1m := SInterval.mem_sub hr1 (SInterval.mem_ofInt hS 1)
    have hc1 := SInterval.mem_add (SInterval.mem_neg (diagODER0I_mem hS hr1 hc2 hc4))
      (SInterval.mem_mulF hS (SInterval.mem_smulInt 16 hP) (SInterval.mem_mulF hS hr1m hr1m))
    have hm := SInterval.mem_mulF hS hc1 (hacc 0 (by omega) hn)
    convert hm using 1; simp only [Nat.sub_zero]; push_cast; ring
  have ht2 : (if 2 ≤ n then
      ((diagODER2I S (ΔI.add (SInterval.ofInt S ((n : ℤ) - 2))) twoC2I c4I).add
        ((PI.smulInt 16).mulF S
          (((ΔI.add (SInterval.ofInt S ((n : ℤ) - 2))).mulF S
            (ΔI.add (SInterval.ofInt S ((n : ℤ) - 2)))).sub (SInterval.ofInt S 1)))).mulF S
        (acc.getD 1 SInterval.zero) else SInterval.zero).Mem S
      (if 2 ≤ n then (diagODER2 (Δ + (n : ℝ) - 2) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * ((Δ + (n : ℝ) - 2) ^ 2 - 1)) * cFun (n - 2) else 0) := by
    split_ifs with h2
    · have hr2 := hsh 2
      have hc := SInterval.mem_add (diagODER2I_mem hS hr2 hc2 hc4)
        (SInterval.mem_mulF hS (SInterval.mem_smulInt 16 hP)
          (SInterval.mem_sub (SInterval.mem_mulF hS hr2 hr2) (SInterval.mem_ofInt hS 1)))
      have hm := SInterval.mem_mulF hS hc (hacc 1 (by omega) (by omega))
      convert hm using 1; rw [show n - 1 - 1 = n - 2 by omega]; push_cast; ring
    · exact SInterval.mem_zero S
  have ht3 : (if 3 ≤ n then
      ((diagODER2I S (ΔI.add (SInterval.ofInt S ((n : ℤ) - 3))) twoC2I c4I).neg.sub
        ((PI.smulInt 32).mulF S
          ((((ΔI.add (SInterval.ofInt S ((n : ℤ) - 3))).mulF S
            (ΔI.add (SInterval.ofInt S ((n : ℤ) - 3)))).sub
            (ΔI.add (SInterval.ofInt S ((n : ℤ) - 3)))).add (SInterval.ofInt S 2)))).mulF S
        (acc.getD 2 SInterval.zero) else SInterval.zero).Mem S
      (if 3 ≤ n then (-diagODER2 (Δ + (n : ℝ) - 3) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) -
        32 * P * ((Δ + (n : ℝ) - 3) ^ 2 - (Δ + (n : ℝ) - 3) + 2)) * cFun (n - 3) else 0) := by
    split_ifs with h3
    · have hr3 := hsh 3
      have hc := SInterval.mem_sub (SInterval.mem_neg (diagODER2I_mem hS hr3 hc2 hc4))
        (SInterval.mem_mulF hS (SInterval.mem_smulInt 32 hP)
          (SInterval.mem_add (SInterval.mem_sub (SInterval.mem_mulF hS hr3 hr3) hr3)
            (SInterval.mem_ofInt hS 2)))
      have hm := SInterval.mem_mulF hS hc (hacc 2 (by omega) (by omega))
      convert hm using 1; rw [show n - 1 - 2 = n - 3 by omega]; push_cast; ring
    · exact SInterval.mem_zero S
  have ht4 : (if 4 ≤ n then
      ((diagODER2I S (ΔI.add (SInterval.ofInt S ((n : ℤ) - 4))).neg twoC2I c4I).neg.sub
        ((PI.smulInt 32).mulF S
          ((((ΔI.add (SInterval.ofInt S ((n : ℤ) - 4))).mulF S
            (ΔI.add (SInterval.ofInt S ((n : ℤ) - 4)))).add
            (ΔI.add (SInterval.ofInt S ((n : ℤ) - 4)))).add (SInterval.ofInt S 2)))).mulF S
        (acc.getD 3 SInterval.zero) else SInterval.zero).Mem S
      (if 4 ≤ n then (diagODER4 (Δ + (n : ℝ) - 4) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) -
        32 * P * ((Δ + (n : ℝ) - 4) ^ 2 + (Δ + (n : ℝ) - 4) + 2)) * cFun (n - 4) else 0) := by
    split_ifs with h4
    · have hr4 := hsh 4; have hr4n := hshN 4
      have hc := SInterval.mem_sub (SInterval.mem_neg (diagODER2I_mem hS hr4n hc2 hc4))
        (SInterval.mem_mulF hS (SInterval.mem_smulInt 32 hP)
          (SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF hS hr4 hr4) hr4)
            (SInterval.mem_ofInt hS 2)))
      have hm := SInterval.mem_mulF hS hc (hacc 3 (by omega) (by omega))
      convert hm using 1; rw [show n - 1 - 3 = n - 4 by omega]; unfold diagODER4; push_cast; ring
    · exact SInterval.mem_zero S
  have ht5 : (if 5 ≤ n then
      ((diagODER2I S (ΔI.add (SInterval.ofInt S ((n : ℤ) - 5))).neg twoC2I c4I).add
        ((PI.smulInt 16).mulF S
          (((ΔI.add (SInterval.ofInt S ((n : ℤ) - 5))).mulF S
            (ΔI.add (SInterval.ofInt S ((n : ℤ) - 5)))).sub (SInterval.ofInt S 1)))).mulF S
        (acc.getD 4 SInterval.zero) else SInterval.zero).Mem S
      (if 5 ≤ n then (-diagODER4 (Δ + (n : ℝ) - 5) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * ((Δ + (n : ℝ) - 5) ^ 2 - 1)) * cFun (n - 5) else 0) := by
    split_ifs with h5
    · have hr5 := hsh 5; have hr5n := hshN 5
      have hc := SInterval.mem_add (diagODER2I_mem hS hr5n hc2 hc4)
        (SInterval.mem_mulF hS (SInterval.mem_smulInt 16 hP)
          (SInterval.mem_sub (SInterval.mem_mulF hS hr5 hr5) (SInterval.mem_ofInt hS 1)))
      have hm := SInterval.mem_mulF hS hc (hacc 4 (by omega) (by omega))
      convert hm using 1; rw [show n - 1 - 4 = n - 5 by omega]; unfold diagODER4; push_cast; ring
    · exact SInterval.mem_zero S
  have ht6 : (if 6 ≤ n then
      ((diagODER0I S (ΔI.add (SInterval.ofInt S ((n : ℤ) - 6))).neg twoC2I c4I).neg.add
        ((PI.smulInt 16).mulF S
          (((ΔI.add (SInterval.ofInt S ((n : ℤ) - 6))).add (SInterval.ofInt S 1)).mulF S
            ((ΔI.add (SInterval.ofInt S ((n : ℤ) - 6))).add (SInterval.ofInt S 1))))).mulF S
        (acc.getD 5 SInterval.zero) else SInterval.zero).Mem S
      (if 6 ≤ n then (diagODER6 (Δ + (n : ℝ) - 6) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * (Δ + (n : ℝ) - 6 + 1) ^ 2) * cFun (n - 6) else 0) := by
    split_ifs with h6
    · have hr6p := SInterval.mem_add (hsh 6) (SInterval.mem_ofInt hS 1)
      have hc := SInterval.mem_add (SInterval.mem_neg (diagODER0I_mem hS (hshN 6) hc2 hc4))
        (SInterval.mem_mulF hS (SInterval.mem_smulInt 16 hP) (SInterval.mem_mulF hS hr6p hr6p))
      have hm := SInterval.mem_mulF hS hc (hacc 5 (by omega) (by omega))
      convert hm using 1; rw [show n - 1 - 5 = n - 6 by omega]; unfold diagODER6; push_cast; ring
    · exact SInterval.mem_zero S
  have ht7 : (if 7 ≤ n then
      (diagODER0I S (ΔI.add (SInterval.ofInt S ((n : ℤ) - 7))).neg twoC2I c4I).mulF S
        (acc.getD 6 SInterval.zero) else SInterval.zero).Mem S
      (if 7 ≤ n then (-diagODER6 (Δ + (n : ℝ) - 7) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ)) *
        cFun (n - 7) else 0) := by
    split_ifs with h7
    · have hm := SInterval.mem_mulF hS (diagODER0I_mem hS (hshN 7) hc2 hc4)
        (hacc 6 (by omega) (by omega))
      convert hm using 1; rw [show n - 1 - 6 = n - 7 by omega]; unfold diagODER6; push_cast; ring
    · exact SInterval.mem_zero S
  exact SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add
    (SInterval.mem_add (SInterval.mem_add ht1 ht2) ht3) ht4) ht5) ht6) ht7

/-- Generic pure-`SInterval` tail loop for ANY 7-term odd recurrence (`n ≥ n0`). -/
def oddRpDiagODECoeffsI_go (S : ℕ) (ΔI twoC2I c4I PI : SInterval) (ℓ K' : ℕ) :
    ℕ → List SInterval → List SInterval × Bool
  | 0, acc => (acc, true)
  | rem + 1, acc =>
    let n := K' - rem
    let rhs := oddRpDiagODERHSI S ΔI twoC2I c4I PI n acc
    let piv := diagODEPivotI S ΔI ℓ n
    if piv.neZeroF then
      (rhs.negF.divFast S piv).strict fun cn =>
        oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ K' rem (cn :: acc)
    else ([], false)

private theorem oddRpDiagODECoeffsI_go_mem {S : ℕ} (hS : 0 < S) {Δ P : ℝ}
    {ΔI twoC2I c4I PI : SInterval} (ℓ K' n0 : ℕ) (_hn0 : 1 ≤ n0)
    (cFun : ℕ → ℝ)
    (hstep : ∀ n, n0 ≤ n → cFun n =
      -oddRpDiagODERHS Δ ℓ P cFun n / diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ))
    (hΔ : ΔI.Mem S Δ) (hc2 : twoC2I.Mem S (2 * diagODEC2 Δ ℓ)) (hc4 : c4I.Mem S (diagODEC4 Δ ℓ))
    (hP : PI.Mem S P) :
    ∀ (rem : ℕ), rem ≤ K' → n0 ≤ K' + 1 - rem → ∀ (acc : List SInterval),
      (∀ i < 7, i ≤ K' - rem → (acc.getD i SInterval.zero).Mem S (cFun (K' - rem - i))) →
      (oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ K' rem acc).2 = true →
      (oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ K' rem acc).1.length = acc.length + rem ∧
      ∀ i < rem,
        ((oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ K' rem acc).1.getD i SInterval.zero).Mem S
          (cFun (K' - i)) := by
  intro rem
  induction rem with
  | zero => intro _ _ acc _ _; unfold oddRpDiagODECoeffsI_go; exact ⟨by simp, fun i hi => by omega⟩
  | succ rem ih =>
    intro hrem hn0r acc hmem hok
    unfold oddRpDiagODECoeffsI_go at hok ⊢; dsimp only at hok ⊢
    set n := K' - rem
    set piv := diagODEPivotI S ΔI ℓ n
    have hpiv_ok : piv.neZeroF = true := by split_ifs at hok with hp; exact hp
    simp only [hpiv_ok, ↓reduceIte, SInterval.strict_eq] at hok ⊢
    have hrhs := oddRpDiagODERHSI_mem hS (by omega : 1 ≤ n) hΔ hc2 hc4 hP (cFun := cFun)
      (fun i hi7 hin => by
        have hm := hmem i hi7 (by omega)
        rwa [show K' - (rem + 1) - i = n - 1 - i by omega] at hm)
    set cn := (oddRpDiagODERHSI S ΔI twoC2I c4I PI n acc).negF.divFast S piv
    have hcn : cn.Mem S (cFun n) := by
      rw [hstep n (by omega)]
      dsimp only [cn]; rw [SInterval.divFast_eq, SInterval.negF_eq]
      exact SInterval.mem_divF hS (SInterval.mem_neg hrhs) (diagODEPivotI_mem hS hΔ ℓ n)
        (by rwa [← SInterval.neZeroF_eq])
    have hnext : ∀ i < 7, i ≤ K' - rem →
        ((cn :: acc).getD i SInterval.zero).Mem S (cFun (K' - rem - i)) := by
      intro i hi7 hiK
      cases i with
      | zero => simpa [n] using hcn
      | succ j =>
        have hj := hmem j (by omega) (by omega)
        rw [show K' - (rem + 1) - j = K' - rem - (j + 1) by omega] at hj; simpa using hj
    have hrec := ih (by omega) (by omega) (cn :: acc) hnext hok
    have hcur_mem : ((oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ K' rem (cn :: acc)).1.getD rem
        SInterval.zero).Mem S (cFun (K' - rem)) := by
      have htail_eq : ∀ (r : ℕ) (a : List SInterval),
          (oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ K' r a).2 = true →
          ∀ idx < a.length,
            (oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ K' r a).1.getD (r + idx)
              SInterval.zero = a.getD idx SInterval.zero := by
        intro r; induction r with
        | zero => intro a _ idx _; simp [oddRpDiagODECoeffsI_go]
        | succ r' ihr =>
          intro a hok' idx hidx
          unfold oddRpDiagODECoeffsI_go at hok' ⊢; dsimp only at hok' ⊢
          by_cases hp : (diagODEPivotI S ΔI ℓ (K' - r')).neZeroF = true
          · simp only [hp, ↓reduceIte, SInterval.strict_eq] at hok' ⊢
            rw [show r' + 1 + idx = r' + (idx + 1) by omega,
              ihr (_ :: a) hok' (idx + 1) (by simp; omega)]; rfl
          · simp [hp] at hok'
      have heq := htail_eq rem (cn :: acc) hok 0 (by simp)
      simp only [add_zero, List.getD_cons_zero] at heq; rw [heq]; exact hcn
    refine ⟨by simp [hrec.1]; omega, fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact hrec.2 i hlt
    · exact hcur_mem

/-- Fast `TM2` 7-term odd RHS evaluator using `TM2.mulFast`/`addF`/`subF`/`negF`. -/
def oddRpDiagODERHSTM2Fast (S : ℕ) (hI h3I h4I : SInterval) (ΔTM twoC2 c4 : TM2)
    (PI : SInterval) (n : ℕ) (acc : List TM2) : TM2 :=
  (PI.smulInt 16).strict fun p16 =>
  (PI.smulInt 32).strict fun p32 =>
  let t1 := (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 1))).strict fun r1 =>
    let r1m1 := r1.subF (TM2.ofInt S 1)
    let c1 := (diagODER0TM2Fast S hI h3I h4I r1 twoC2 c4).negF.addF
      ((r1m1.mulFast S hI h3I h4I r1m1).smulIFast S p16)
    c1.mulFast S hI h3I h4I (acc.getD 0 TM2.zero)
  let t2 := if 2 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 2))).strict fun r2 =>
      let c2 := (diagODER2TM2Fast S hI h3I h4I r2 twoC2 c4).addF
        (((r2.mulFast S hI h3I h4I r2).subF (TM2.ofInt S 1)).smulIFast S p16)
      c2.mulFast S hI h3I h4I (acc.getD 1 TM2.zero)
  else TM2.zero
  let t3 := if 3 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 3))).strict fun r3 =>
      let q3 := ((r3.mulFast S hI h3I h4I r3).subF r3).addF (TM2.ofInt S 2)
      let c3 := (diagODER2TM2Fast S hI h3I h4I r3 twoC2 c4).negF.subF (q3.smulIFast S p32)
      c3.mulFast S hI h3I h4I (acc.getD 2 TM2.zero)
  else TM2.zero
  let t4 := if 4 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 4))).strict fun r4 =>
      let q4 := ((r4.mulFast S hI h3I h4I r4).addF r4).addF (TM2.ofInt S 2)
      let c4' := (diagODER2TM2Fast S hI h3I h4I r4.negF twoC2 c4).negF.subF (q4.smulIFast S p32)
      c4'.mulFast S hI h3I h4I (acc.getD 3 TM2.zero)
  else TM2.zero
  let t5 := if 5 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 5))).strict fun r5 =>
      let c5 := (diagODER2TM2Fast S hI h3I h4I r5.negF twoC2 c4).addF
        (((r5.mulFast S hI h3I h4I r5).subF (TM2.ofInt S 1)).smulIFast S p16)
      c5.mulFast S hI h3I h4I (acc.getD 4 TM2.zero)
  else TM2.zero
  let t6 := if 6 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 6))).strict fun r6 =>
      let r6p1 := r6.addF (TM2.ofInt S 1)
      let c6 := (diagODER0TM2Fast S hI h3I h4I r6.negF twoC2 c4).negF.addF
        ((r6p1.mulFast S hI h3I h4I r6p1).smulIFast S p16)
      c6.mulFast S hI h3I h4I (acc.getD 5 TM2.zero)
  else TM2.zero
  let t7 := if 7 ≤ n then
    let r7 := ΔTM.addF (TM2.ofInt S ((n : ℤ) - 7))
    (diagODER0TM2Fast S hI h3I h4I r7.negF twoC2 c4).mulFast S hI h3I h4I (acc.getD 6 TM2.zero)
  else TM2.zero
  ((((((t1.addF t2).addF t3).addF t4).addF t5).addF t6).addF t7).strict fun r => r

private theorem oddRpDiagODERHSTM2Fast_mem {S : ℕ} (hS : 0 < S) {h P : ℝ}
    {hI h3I h4I PI : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} {ℓ n : ℕ} (hn : 1 ≤ n)
    (hΔ : ΔTM.Mem S h ΔFun) (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ)) (hP : PI.Mem S P)
    {acc : List TM2} {cFun : ℝ → ℕ → ℝ}
    (hacc : ∀ i < 7, i < n → (acc.getD i TM2.zero).Mem S h (fun t => cFun t (n - 1 - i))) :
    (oddRpDiagODERHSTM2Fast S hI h3I h4I ΔTM twoC2 c4 PI n acc).Mem S h
      (fun t => oddRpDiagODERHS (ΔFun t) ℓ P (cFun t) n) := by
  unfold oddRpDiagODERHSTM2Fast
  simp only [SInterval.strict_eq, TM2.strict_eq, TM2.addF_eq, TM2.subF_eq, TM2.negF_eq,
    TM2.smulIFast_eq]
  have hsh : ∀ d : ℕ, (ΔTM.add (TM2.ofInt S ((n : ℤ) - (d : ℤ)))).Mem S h
      (fun t => ΔFun t + (n : ℝ) - (d : ℝ)) := fun d => by
    have := TM2.mem_add hΔ (TM2.mem_ofInt hS h ((n : ℤ) - (d : ℤ)))
    convert this using 1; ext t; push_cast; ring
  have hshN : ∀ d : ℕ, (ΔTM.add (TM2.ofInt S ((n : ℤ) - (d : ℤ)))).neg.Mem S h
      (fun t => -(ΔFun t + (n : ℝ) - (d : ℝ))) := fun d => TM2.mem_neg (hsh d)
  have hp16 : (PI.smulInt 16).Mem S (16 * P) := by simpa using SInterval.mem_smulInt 16 hP
  have hp32 : (PI.smulInt 32).Mem S (32 * P) := by simpa using SInterval.mem_smulInt 32 hP
  have ht1 : (((diagODER0TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))) twoC2
      c4).neg.add ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).sub (TM2.ofInt S 1)).mulFast S hI h3I
      h4I ((ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).sub (TM2.ofInt S 1))).smulIF S
      (PI.smulInt 16))).mulFast S hI h3I h4I (acc.getD 0 TM2.zero)).Mem S h
      (fun t => (-diagODER0 (ΔFun t + (n : ℝ) - 1) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) +
        16 * P * (ΔFun t + (n : ℝ) - 1 - 1) ^ 2) * cFun t (n - 1)) := by
    have hr1 := hsh 1; have hr1m := TM2.mem_sub hr1 (TM2.mem_ofInt hS h 1)
    have hc1 := TM2.mem_add (TM2.mem_neg (diagODER0TM2Fast_mem hS hh hh3 hh4 hr1 hc2 hc4))
      (TM2.mem_smulIF hS hp16 (TM2.mem_mulFast hS hh hh3 hh4 hr1m hr1m))
    have hm := TM2.mem_mulFast hS hh hh3 hh4 hc1 (hacc 0 (by omega) hn)
    convert hm using 1; ext t; simp only [Nat.sub_zero]; push_cast; ring
  have ht2 : (if 2 ≤ n then
      ((diagODER2TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))) twoC2 c4).add
        ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))).mulFast S hI h3I h4I
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2)))).sub (TM2.ofInt S 1)).smulIF S
          (PI.smulInt 16))).mulFast S hI h3I h4I (acc.getD 1 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 2 ≤ n then (diagODER2 (ΔFun t + (n : ℝ) - 2) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * P * ((ΔFun t + (n : ℝ) - 2) ^ 2 - 1)) * cFun t (n - 2)
        else 0) := by
    split_ifs with h2
    · have hr2 := hsh 2
      have hc := TM2.mem_add (diagODER2TM2Fast_mem hS hh hh3 hh4 hr2 hc2 hc4)
        (TM2.mem_smulIF hS hp16 (TM2.mem_sub (TM2.mem_mulFast hS hh hh3 hh4 hr2 hr2)
          (TM2.mem_ofInt hS h 1)))
      have hm := TM2.mem_mulFast hS hh hh3 hh4 hc (hacc 1 (by omega) (by omega))
      convert hm using 1; ext t; rw [show n - 1 - 1 = n - 2 by omega]; push_cast; ring
    · exact TM2.mem_zero S h
  have ht3 : (if 3 ≤ n then
      ((diagODER2TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))) twoC2 c4).neg.sub
        (((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))).mulFast S hI h3I h4I
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3)))).sub
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3)))).add (TM2.ofInt S 2)).smulIF S
          (PI.smulInt 32))).mulFast S hI h3I h4I (acc.getD 2 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 3 ≤ n then (-diagODER2 (ΔFun t + (n : ℝ) - 3) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) - 32 * P * ((ΔFun t + (n : ℝ) - 3) ^ 2 -
        (ΔFun t + (n : ℝ) - 3) + 2)) * cFun t (n - 3) else 0) := by
    split_ifs with h3
    · have hr3 := hsh 3
      have hc := TM2.mem_sub (TM2.mem_neg (diagODER2TM2Fast_mem hS hh hh3 hh4 hr3 hc2 hc4))
        (TM2.mem_smulIF hS hp32 (TM2.mem_add (TM2.mem_sub (TM2.mem_mulFast hS hh hh3 hh4 hr3 hr3)
          hr3) (TM2.mem_ofInt hS h 2)))
      have hm := TM2.mem_mulFast hS hh hh3 hh4 hc (hacc 2 (by omega) (by omega))
      convert hm using 1; ext t; rw [show n - 1 - 2 = n - 3 by omega]; push_cast; ring
    · exact TM2.mem_zero S h
  have ht4 : (if 4 ≤ n then
      ((diagODER2TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).neg twoC2 c4).neg.sub
        (((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).mulFast S hI h3I h4I
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4)))).add
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4)))).add (TM2.ofInt S 2)).smulIF S
          (PI.smulInt 32))).mulFast S hI h3I h4I (acc.getD 3 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 4 ≤ n then (diagODER4 (ΔFun t + (n : ℝ) - 4) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) - 32 * P * ((ΔFun t + (n : ℝ) - 4) ^ 2 +
        (ΔFun t + (n : ℝ) - 4) + 2)) * cFun t (n - 4) else 0) := by
    split_ifs with h4
    · have hr4 := hsh 4; have hr4n := hshN 4
      have hc := TM2.mem_sub (TM2.mem_neg (diagODER2TM2Fast_mem hS hh hh3 hh4 hr4n hc2 hc4))
        (TM2.mem_smulIF hS hp32 (TM2.mem_add (TM2.mem_add (TM2.mem_mulFast hS hh hh3 hh4 hr4 hr4)
          hr4) (TM2.mem_ofInt hS h 2)))
      have hm := TM2.mem_mulFast hS hh hh3 hh4 hc (hacc 3 (by omega) (by omega))
      convert hm using 1; ext t; rw [show n - 1 - 3 = n - 4 by omega]
      unfold diagODER4; push_cast; ring
    · exact TM2.mem_zero S h
  have ht5 : (if 5 ≤ n then
      ((diagODER2TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).neg twoC2 c4).add
        ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).mulFast S hI h3I h4I
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5)))).sub (TM2.ofInt S 1)).smulIF S
          (PI.smulInt 16))).mulFast S hI h3I h4I (acc.getD 4 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 5 ≤ n then (-diagODER4 (ΔFun t + (n : ℝ) - 5) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * P * ((ΔFun t + (n : ℝ) - 5) ^ 2 - 1)) * cFun t (n - 5)
        else 0) := by
    split_ifs with h5
    · have hr5 := hsh 5; have hr5n := hshN 5
      have hc := TM2.mem_add (diagODER2TM2Fast_mem hS hh hh3 hh4 hr5n hc2 hc4)
        (TM2.mem_smulIF hS hp16 (TM2.mem_sub (TM2.mem_mulFast hS hh hh3 hh4 hr5 hr5)
          (TM2.mem_ofInt hS h 1)))
      have hm := TM2.mem_mulFast hS hh hh3 hh4 hc (hacc 4 (by omega) (by omega))
      convert hm using 1; ext t; rw [show n - 1 - 4 = n - 5 by omega]
      unfold diagODER4; push_cast; ring
    · exact TM2.mem_zero S h
  have ht6 : (if 6 ≤ n then
      ((diagODER0TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).neg twoC2 c4).neg.add
        ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).add (TM2.ofInt S 1)).mulFast S hI h3I h4I
          ((ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).add (TM2.ofInt S 1))).smulIF S
          (PI.smulInt 16))).mulFast S hI h3I h4I (acc.getD 5 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 6 ≤ n then (diagODER6 (ΔFun t + (n : ℝ) - 6) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * P * (ΔFun t + (n : ℝ) - 6 + 1) ^ 2) * cFun t (n - 6)
        else 0) := by
    split_ifs with h6
    · have hr6p := TM2.mem_add (hsh 6) (TM2.mem_ofInt hS h 1)
      have hc := TM2.mem_add (TM2.mem_neg (diagODER0TM2Fast_mem hS hh hh3 hh4 (hshN 6) hc2 hc4))
        (TM2.mem_smulIF hS hp16 (TM2.mem_mulFast hS hh hh3 hh4 hr6p hr6p))
      have hm := TM2.mem_mulFast hS hh hh3 hh4 hc (hacc 5 (by omega) (by omega))
      convert hm using 1; ext t; rw [show n - 1 - 5 = n - 6 by omega]
      unfold diagODER6; push_cast; ring
    · exact TM2.mem_zero S h
  have ht7 : (if 7 ≤ n then
      (diagODER0TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 7))).neg twoC2 c4).mulFast S
        hI h3I h4I (acc.getD 6 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 7 ≤ n then (-diagODER6 (ΔFun t + (n : ℝ) - 7) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ)) * cFun t (n - 7) else 0) := by
    split_ifs with h7
    · have hm := TM2.mem_mulFast hS hh hh3 hh4
        (diagODER0TM2Fast_mem hS hh hh3 hh4 (hshN 7) hc2 hc4) (hacc 6 (by omega) (by omega))
      convert hm using 1; ext t; rw [show n - 1 - 6 = n - 7 by omega]
      unfold diagODER6; push_cast; ring
    · exact TM2.mem_zero S h
  exact TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add
    (TM2.mem_add ht1 ht2) ht3) ht4) ht5) ht6) ht7

/-- Generic fast `TM2` odd loop returning reversed accumulator `[c_{kt-1}, …, c_0]`. -/
def oddRpDiagODECoeffsTM2Fast_go (S : ℕ) (hI h3I h4I : SInterval) (ΔTM twoC2 c4 : TM2)
    (PI : SInterval) (ℓ K' : ℕ) : ℕ → List TM2 → List TM2 × Bool
  | 0, acc => (acc, true)
  | rem + 1, acc =>
    let n := K' - rem
    let rhs := oddRpDiagODERHSTM2Fast S hI h3I h4I ΔTM twoC2 c4 PI n acc
    let piv := diagODEPivotTM2Fast S hI h3I h4I ΔTM ℓ n
    match rhs.negF.divFast S hI h3I h4I piv with
    | (cn, ok) =>
      if ok then cn.strict fun cn =>
        oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ K' rem (cn :: acc)
      else ([], false)

private theorem oddRpDiagODECoeffsTM2Fast_go_mem {S : ℕ} (hS : 0 < S) {h P : ℝ}
    {hI h3I h4I PI : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K' n0 : ℕ) (_hn0 : 1 ≤ n0)
    (cFun : ℝ → ℕ → ℝ)
    (hstep : ∀ t n, n0 ≤ n → cFun t n =
      -oddRpDiagODERHS (ΔFun t) ℓ P (cFun t) n /
        diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ))
    (hΔ : ΔTM.Mem S h ΔFun) (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ)) (hP : PI.Mem S P) :
    ∀ (rem : ℕ), rem ≤ K' → n0 ≤ K' + 1 - rem → ∀ (acc : List TM2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i TM2.zero).Mem S h (fun t => cFun t (K' - rem - i))) →
      (oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ K' rem acc).2 = true →
      (oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ K' rem acc).1.length = K' + 1 ∧
      ∀ i ≤ K', ((oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ K' rem acc).1.getD i
        TM2.zero).Mem S h (fun t => cFun t (K' - i)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ acc hlen hmem _
    unfold oddRpDiagODECoeffsTM2Fast_go
    exact ⟨by omega, fun i hi => by simpa using hmem i (by omega)⟩
  | succ rem ih =>
    intro hrem hn0r acc hlen hmem hok
    unfold oddRpDiagODECoeffsTM2Fast_go at hok ⊢; dsimp only at hok ⊢
    set n := K' - rem
    set rhs := oddRpDiagODERHSTM2Fast S hI h3I h4I ΔTM twoC2 c4 PI n acc
    set piv := diagODEPivotTM2Fast S hI h3I h4I ΔTM ℓ n
    have hdiv_ok : (rhs.negF.divFast S hI h3I h4I piv).2 = true := by
      cases h : rhs.negF.divFast S hI h3I h4I piv with
      | mk cn ok => rw [h] at hok; cases ok <;> [simp at hok; rfl]
    have hrhs := oddRpDiagODERHSTM2Fast_mem hS hh hh3 hh4 (by omega : 1 ≤ n) hΔ hc2 hc4 hP
      (cFun := cFun) (fun i _ hin => by
        have hm := hmem i (by omega)
        rwa [show K' - (rem + 1) - i = n - 1 - i by omega] at hm)
    have hcn_raw := TM2.mem_divFast hS hh hh3 hh4
      (by rw [TM2.negF_eq]; exact TM2.mem_neg hrhs)
      (diagODEPivotTM2Fast_mem hS hh hh3 hh4 hΔ ℓ n) hdiv_ok
    have hcn : (rhs.negF.divFast S hI h3I h4I piv).1.Mem S h (fun t => cFun t n) := by
      convert hcn_raw using 1; ext t; exact hstep t n (by omega)
    cases hd : rhs.negF.divFast S hI h3I h4I piv with
    | mk cn ok =>
      rw [hd] at hdiv_ok hcn hok; dsimp only at hdiv_ok hcn; subst hdiv_ok
      simp only [↓reduceIte, TM2.strict_eq] at hok ⊢
      refine ih (by omega) (by omega) (cn :: acc) (by simp [hlen]; omega) ?_ hok
      intro i hi
      cases i with
      | zero => simpa [n] using hcn
      | succ j =>
        have hj := hmem j (by simp at hi; omega)
        rw [show K' - (rem + 1) - j = K' - rem - (j + 1) by omega] at hj; simpa using hj

/-- Helper stitching a reversed `TM2` prefix `[c_{kt-1}, …, c_0]` with a pure-`SInterval` tail
`[c_{kt}, …, c_{K-1}]` (`kt ≥ n0`). -/
def finishOddTM2Split (S : ℕ) (hI ΔI twoC2I c4I PI : SInterval) (ℓ K kt : ℕ)
    (tmRev : List TM2) : List TM2 × List SInterval × Bool :=
  if kt = K then (tmRev.reverse, [], true)
  else
    let seed := (tmRev.take 7).map (TM2.rangeFast S hI)
    match oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ (K - 1) (K - kt) seed with
    | (tailRev, ok2) =>
      if ok2 then (tmRev.reverse, (tailRev.take (K - kt)).reverse, true)
      else ([], [], false)

private theorem finishOddTM2Split_mem {S : ℕ} (hS : 0 < S) {h P : ℝ}
    {hI ΔI twoC2I c4I PI : SInterval} (hh : hI.Mem S h)
    {ΔFun : ℝ → ℝ} (ℓ K kt n0 : ℕ) (hn0 : 1 ≤ n0) (hkt0 : n0 ≤ kt) (hktK : kt ≤ K)
    (cFun : ℝ → ℕ → ℝ)
    (hstep : ∀ t n, n0 ≤ n → cFun t n =
      -oddRpDiagODERHS (ΔFun t) ℓ P (cFun t) n /
        diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ h → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ h → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ h → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hP : PI.Mem S P) {tmRev : List TM2}
    (hlen : tmRev.length = kt)
    (htm : ∀ i < kt, (tmRev.getD i TM2.zero).Mem S h (fun t => cFun t (kt - 1 - i)))
    (hok : (finishOddTM2Split S hI ΔI twoC2I c4I PI ℓ K kt tmRev).2.2 = true) :
    let res := finishOddTM2Split S hI ΔI twoC2I c4I PI ℓ K kt tmRev
    (∀ k < kt, (res.1.getD k TM2.zero).Mem S h (fun t => cFun t k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ t, 0 ≤ t → t ≤ h →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S (cFun t k)) := by
  have htm_rev : ∀ k < kt, (tmRev.reverse.getD k TM2.zero).Mem S h (fun t => cFun t k) := by
    intro k hk
    have hget : tmRev.reverse.getD k TM2.zero = tmRev.getD (kt - 1 - k) TM2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen]; omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.getElem_reverse, hlen]
    rw [hget]
    have hm := htm (kt - 1 - k) (by omega)
    rwa [show kt - 1 - (kt - 1 - k) = k by omega] at hm
  dsimp only
  unfold finishOddTM2Split at hok ⊢
  split_ifs at hok ⊢ with heq
  · exact ⟨htm_rev, fun k hk1 hk2 => by omega⟩
  · dsimp only at hok ⊢
    set seed := (tmRev.take 7).map (TM2.rangeFast S hI)
    cases ht : oddRpDiagODECoeffsI_go S ΔI twoC2I c4I PI ℓ (K - 1) (K - kt) seed with
    | mk tailRev ok2 =>
      rw [ht] at hok; cases ok2
      · simp at hok
      · simp only [↓reduceIte]
        refine ⟨htm_rev, fun k hk1 hk2 t ht0 ht1 => ?_⟩
        have hseed : ∀ i < 7, i ≤ K - 1 - (K - kt) →
            (seed.getD i SInterval.zero).Mem S (cFun t (K - 1 - (K - kt) - i)) := by
          intro i hi7 hiK
          have hik : i < kt := by omega
          have hget : seed.getD i SInterval.zero = (tmRev.getD i TM2.zero).rangeFast S hI := by
            have hlt_s : i < seed.length := by simp [seed, hlen]; omega
            simp only [seed, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_s,
              List.getElem_map, List.getElem_take,
              List.getElem?_eq_getElem (by omega : i < tmRev.length), Option.getD_some]
          rw [hget, TM2.rangeFast_eq]
          have hm := TM2.mem_rangeF hS hh (htm i hik) ht0 ht1
          convert hm using 2; omega
        have hres2 := oddRpDiagODECoeffsI_go_mem hS ℓ (K - 1) n0 hn0 (cFun t) (hstep t)
          (hΔI t ht0 ht1) (hc2I t ht0 ht1) (hc4I t ht0 ht1) hP (K - kt) (by omega) (by omega)
          seed hseed (by rw [ht])
        rw [ht] at hres2
        have htl : tailRev.length = seed.length + (K - kt) := hres2.1
        have htake_len : (tailRev.take (K - kt)).length = K - kt := by simp [htl]
        have hget : (tailRev.take (K - kt)).reverse.getD (k - kt) SInterval.zero =
            tailRev.getD (K - 1 - k) SInterval.zero := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [htake_len]; omega),
            List.getElem?_eq_getElem (by omega : K - 1 - k < tailRev.length)]
          simp only [Option.getD_some, List.getElem_reverse, htake_len, List.getElem_take]
          congr 1; omega
        rw [hget]
        have hm := hres2.2 (K - 1 - k) (by omega)
        rwa [show K - 1 - (K - 1 - k) = k by omega] at hm

/-- Split-tail collapsed-`TM2` odd solver (non-pole or direct pole, `kt ≥ 2` when `K ≥ 2`). -/
def oddRpDiagODECoeffsTM2Split (S : ℕ) (hI h3I h4I : SInterval)
    (ΔTM twoC2 c4 : TM2) (ΔI twoC2I c4I PI : SInterval) (ℓ K ktIn : ℕ) (isPole : Bool) :
    List TM2 × List SInterval × Bool :=
  let kt := min (max ktIn (if isPole then 2 else 1)) K
  if isPole then
    match K with
    | 0 => ([], [], true)
    | 1 => ([ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))], [], true)
    | _ + 2 =>
      let u0 := ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))
      let num1 := (ΔTM.subF (TM2.ofInt S 1)).smulIFast S (PI.smulInt (-8))
      let den1 := ΔTM.addF (TM2.ofInt S (ℓ : ℤ))
      match num1.divFast S hI h3I h4I den1 with
      | (u1, ok1) =>
        if !ok1 then ([], [], false)
        else
          u0.strict fun u0 => u1.strict fun u1 =>
          match oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ
              (kt - 1) (kt - 2) [u1, u0] with
          | (tmRev, ok) =>
            if ok then finishOddTM2Split S hI ΔI twoC2I c4I PI ℓ K kt tmRev
            else ([], [], false)
  else
    match K with
    | 0 => ([], [], true)
    | _ + 1 =>
      match oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ
          (kt - 1) (kt - 1) [TM2.ofInt S 1] with
      | (tmRev, ok) =>
        if ok then finishOddTM2Split S hI ΔI twoC2I c4I PI ℓ K kt tmRev
        else ([], [], false)

/-- Split-tail collapsed-`TM2` `U`-basis pole solver (`mode = 3`). -/
def oddRpDiagODECoeffsTM2SplitU (S : ℕ) (hI h3I h4I : SInterval)
    (ΔTM twoC2 c4 : TM2) (ΔI twoC2I c4I PI : SInterval) (ℓ K ktIn : ℕ) :
    List TM2 × List SInterval × Bool :=
  let kt := min (max ktIn 2) K
  match K with
  | 0 => ([], [], true)
  | 1 => ([TM2.ofInt S 1], [], true)
  | _ + 2 =>
    match oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ
        (kt - 1) (kt - 2) [TM2.zero, TM2.ofInt S 1] with
    | (tmRev, ok) =>
      if ok then finishOddTM2Split S hI ΔI twoC2I c4I PI ℓ K kt tmRev
      else ([], [], false)

/-- Split-tail collapsed-`TM2` `V`-basis pole solver (`mode = 3`). -/
def oddRpDiagODECoeffsTM2SplitV (S : ℕ) (hI h3I h4I : SInterval)
    (ΔTM twoC2 c4 : TM2) (ΔI twoC2I c4I PI : SInterval) (ℓ K ktIn : ℕ) :
    List TM2 × List SInterval × Bool :=
  let kt := min (max ktIn 2) K
  match K with
  | 0 => ([], [], true)
  | 1 => ([TM2.zero], [], true)
  | _ + 2 =>
    let num1 := (ΔTM.subF (TM2.ofInt S 1)).smulInt 8
    let den1 := ΔTM.addF (TM2.ofInt S (ℓ : ℤ))
    match num1.divFast S hI h3I h4I den1 with
    | (v1, ok1) =>
      if !ok1 then ([], [], false)
      else
        v1.strict fun v1 =>
        match oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ
            (kt - 1) (kt - 2) [v1, TM2.zero] with
        | (tmRev, ok) =>
          if ok then finishOddTM2Split S hI ΔI twoC2I c4I PI ℓ K kt tmRev
          else ([], [], false)

private theorem oddRpDiagODECoeffsTM2Split_mem {S : ℕ} (hS : 0 < S) {h δ : ℝ}
    {hI h3I h4I ΔI twoC2I c4I PI : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun) (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ h → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ h → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ h → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hP : PI.Mem S (-(δ ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsTM2Split S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I PI ℓ K ktIn
      false).2.2 = true) :
    let res := oddRpDiagODECoeffsTM2Split S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I PI ℓ K ktIn false
    let kt := min (max ktIn 1) K
    (∀ k < kt, (res.1.getD k TM2.zero).Mem S h (fun t => oddRpDiagODECoeff (ΔFun t) ℓ δ k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ t, 0 ≤ t → t ≤ h →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S (oddRpDiagODECoeff (ΔFun t) ℓ δ k)) := by
  dsimp only
  unfold oddRpDiagODECoeffsTM2Split at hok ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
  cases K with
  | zero => exact ⟨fun k hk => by omega, fun k _ hk => by omega⟩
  | succ K' =>
    set kt := min (max ktIn 1) (K' + 1)
    have hkt1 : 1 ≤ kt := by omega
    have hktK : kt ≤ K' + 1 := Nat.min_le_right _ _
    cases htm : oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ (kt - 1) (kt - 1)
        [TM2.ofInt S 1] with
    | mk tmRev ok =>
      rw [htm] at hok; cases ok
      · simp at hok
      · simp only [↓reduceIte] at hok ⊢
        have hstep : ∀ t n, 1 ≤ n → oddRpDiagODECoeff (ΔFun t) ℓ δ n =
            -oddRpDiagODERHS (ΔFun t) ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeff (ΔFun t) ℓ δ) n /
              diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
          intro t n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact oddRpDiagODECoeff_succ (ΔFun t) ℓ δ m
        have h0 : ∀ i < ([TM2.ofInt S 1] : List TM2).length,
            (([TM2.ofInt S 1] : List TM2).getD i TM2.zero).Mem S h
              (fun t => oddRpDiagODECoeff (ΔFun t) ℓ δ (kt - 1 - (kt - 1) - i)) := by
          intro i hi; have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa [oddRpDiagODECoeff] using TM2.mem_ofInt hS h 1
        have hres1 := oddRpDiagODECoeffsTM2Fast_go_mem hS hh hh3 hh4 ℓ (kt - 1) 1 le_rfl
          (fun t => oddRpDiagODECoeff (ΔFun t) ℓ δ) hstep hΔ hc2 hc4 hP (kt - 1) le_rfl (by omega)
          [TM2.ofInt S 1] (by simp) h0 (by rw [htm])
        rw [htm] at hres1
        have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
        exact finishOddTM2Split_mem hS hh ℓ (K' + 1) kt 1 le_rfl hkt1 hktK
          (fun t => oddRpDiagODECoeff (ΔFun t) ℓ δ) hstep hΔI hc2I hc4I hP (by omega)
          (fun i hi => hres1.2 i (by omega)) hok

private theorem oddRpDiagODECoeffsTM2Split_pole_mem {S : ℕ} (hS : 0 < S) {h δ : ℝ}
    {hI h3I h4I ΔI twoC2I c4I PI : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun) (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ h → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ h → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ h → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hP : PI.Mem S (-(δ ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsTM2Split S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I PI ℓ K ktIn
      true).2.2 = true) :
    let res := oddRpDiagODECoeffsTM2Split S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I PI ℓ K ktIn true
    let kt := min (max ktIn 2) K
    (∀ k < kt, (res.1.getD k TM2.zero).Mem S h (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ t, 0 ≤ t → t ≤ h →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S (oddRpDiagODECoeffPole (ΔFun t) ℓ δ k)) := by
  dsimp only
  unfold oddRpDiagODECoeffsTM2Split at hok ⊢
  simp only [↓reduceIte] at hok ⊢
  cases K with
  | zero => exact ⟨fun k hk => by omega, fun k _ hk => by omega⟩
  | succ K1 =>
    cases K1 with
    | zero =>
      refine ⟨fun k hk => ?_, fun k hk1 hk2 => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getD_cons_zero, TM2.subF_eq]
      have hm := TM2.mem_sub hΔ (TM2.mem_ofInt hS h ((ℓ + 1 : ℕ) : ℤ))
      convert hm using 1; ext t; unfold oddRpDiagODECoeffPole; push_cast; ring
    | succ K' =>
      set kt := min (max ktIn 2) (K' + 2)
      have hkt2 : 2 ≤ kt := by omega
      have hktK : kt ≤ K' + 2 := Nat.min_le_right _ _
      dsimp only at hok ⊢
      cases hd : ((ΔTM.subF (TM2.ofInt S 1)).smulIFast S (PI.smulInt (-8))).divFast S hI h3I h4I
          (ΔTM.addF (TM2.ofInt S (ℓ : ℤ))) with
      | mk u1 ok1 =>
        rw [hd] at hok; cases ok1
        · simp at hok
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TM2.strict_eq] at hok ⊢
          have hu0 : (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))).Mem S h
              (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ 0) := by
            rw [TM2.subF_eq]
            have hm := TM2.mem_sub hΔ (TM2.mem_ofInt hS h ((ℓ + 1 : ℕ) : ℤ))
            convert hm using 1; ext t; unfold oddRpDiagODECoeffPole; push_cast; ring
          have hu1 : u1.Mem S h (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ 1) := by
            have hp8 : (PI.smulInt (-8)).Mem S ((-8 : ℝ) * -(δ ^ 2 / 4)) := by
              simpa using SInterval.mem_smulInt (-8) hP
            have hnum : ((ΔTM.subF (TM2.ofInt S 1)).smulIFast S (PI.smulInt (-8))).Mem S h
                (fun t => ((-8 : ℝ) * -(δ ^ 2 / 4)) * (ΔFun t - 1)) := by
              rw [TM2.smulIFast_eq, TM2.subF_eq]
              simpa using TM2.mem_smulIF hS hp8 (TM2.mem_sub hΔ (TM2.mem_ofInt hS h 1))
            have hden : (ΔTM.addF (TM2.ofInt S (ℓ : ℤ))).Mem S h (fun t => ΔFun t + (ℓ : ℝ)) := by
              rw [TM2.addF_eq]; simpa using TM2.mem_add hΔ (TM2.mem_ofInt hS h (ℓ : ℤ))
            have hm := TM2.mem_divFast hS hh hh3 hh4 hnum hden (by rw [hd])
            rw [hd] at hm
            convert hm using 1; ext t; unfold oddRpDiagODECoeffPole; ring
          cases htm : oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ (kt - 1)
              (kt - 2) [u1, ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))] with
          | mk tmRev ok =>
            rw [htm] at hok; cases ok
            · simp at hok
            · simp only [↓reduceIte] at hok ⊢
              have hstep : ∀ t n, 2 ≤ n → oddRpDiagODECoeffPole (ΔFun t) ℓ δ n =
                  -oddRpDiagODERHS (ΔFun t) ℓ (-(δ ^ 2 / 4))
                    (oddRpDiagODECoeffPole (ΔFun t) ℓ δ) n /
                    diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ)
                      (diagODEC4 (ΔFun t) ℓ) := by
                intro t n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
                exact oddRpDiagODECoeffPole_add_two (ΔFun t) ℓ δ m
              have h0 : ∀ i < ([u1, ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))] : List TM2).length,
                  (([u1, ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))] : List TM2).getD i
                    TM2.zero).Mem S h
                    (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ (kt - 1 - (kt - 2) - i)) := by
                intro i hi; have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
                rcases hi2 with rfl | rfl
                · rw [show kt - 1 - (kt - 2) - 0 = 1 by omega]; simpa using hu1
                · rw [show kt - 1 - (kt - 2) - 1 = 0 by omega]; simpa using hu0
              have hres1 := oddRpDiagODECoeffsTM2Fast_go_mem hS hh hh3 hh4 ℓ (kt - 1) 2 (by omega)
                (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ) hstep hΔ hc2 hc4 hP (kt - 2)
                (by omega) (by omega) _ (by simp; omega) h0 (by rw [htm])
              rw [htm] at hres1
              have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
              exact finishOddTM2Split_mem hS hh ℓ (K' + 2) kt 2 (by omega) hkt2 hktK
                (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ) hstep hΔI hc2I hc4I hP (by omega)
                (fun i hi => hres1.2 i (by omega)) hok

private theorem oddRpDiagODECoeffsTM2SplitU_mem {S : ℕ} (hS : 0 < S) {h δ : ℝ}
    {hI h3I h4I ΔI twoC2I c4I PI : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun) (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ h → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ h → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ h → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hP : PI.Mem S (-(δ ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsTM2SplitU S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I PI ℓ K ktIn).2.2 =
      true) :
    let res := oddRpDiagODECoeffsTM2SplitU S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I PI ℓ K ktIn
    let kt := min (max ktIn 2) K
    (∀ k < kt, (res.1.getD k TM2.zero).Mem S h (fun t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ δ k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ t, 0 ≤ t → t ≤ h →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S (oddRpDiagODECoeffPoleU (ΔFun t) ℓ δ k)) := by
  dsimp only
  unfold oddRpDiagODECoeffsTM2SplitU at hok ⊢
  cases K with
  | zero => exact ⟨fun k hk => by omega, fun k _ hk => by omega⟩
  | succ K1 =>
    cases K1 with
    | zero =>
      refine ⟨fun k hk => ?_, fun k hk1 hk2 => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [oddRpDiagODECoeffPoleU] using TM2.mem_ofInt hS h 1
    | succ K' =>
      set kt := min (max ktIn 2) (K' + 2)
      have hkt2 : 2 ≤ kt := by omega
      have hktK : kt ≤ K' + 2 := Nat.min_le_right _ _
      dsimp only at hok ⊢
      cases htm : oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ (kt - 1) (kt - 2)
          [TM2.zero, TM2.ofInt S 1] with
      | mk tmRev ok =>
        rw [htm] at hok; cases ok
        · simp at hok
        · simp only [↓reduceIte] at hok ⊢
          have hstep : ∀ t n, 2 ≤ n → oddRpDiagODECoeffPoleU (ΔFun t) ℓ δ n =
              -oddRpDiagODERHS (ΔFun t) ℓ (-(δ ^ 2 / 4))
                (oddRpDiagODECoeffPoleU (ΔFun t) ℓ δ) n /
                diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
            intro t n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            exact oddRpDiagODECoeffPoleU_add_two' (ΔFun t) ℓ δ m
          have h0 : ∀ i < ([TM2.zero, TM2.ofInt S 1] : List TM2).length,
              (([TM2.zero, TM2.ofInt S 1] : List TM2).getD i TM2.zero).Mem S h
                (fun t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ δ (kt - 1 - (kt - 2) - i)) := by
            intro i hi; have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases hi2 with rfl | rfl
            · rw [show kt - 1 - (kt - 2) - 0 = 1 by omega]
              simpa [oddRpDiagODECoeffPoleU] using TM2.mem_zero S h
            · rw [show kt - 1 - (kt - 2) - 1 = 0 by omega]
              simpa [oddRpDiagODECoeffPoleU] using TM2.mem_ofInt hS h 1
          have hres1 := oddRpDiagODECoeffsTM2Fast_go_mem hS hh hh3 hh4 ℓ (kt - 1) 2 (by omega)
            (fun t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ δ) hstep hΔ hc2 hc4 hP (kt - 2)
            (by omega) (by omega) _ (by simp; omega) h0 (by rw [htm])
          rw [htm] at hres1
          have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
          exact finishOddTM2Split_mem hS hh ℓ (K' + 2) kt 2 (by omega) hkt2 hktK
            (fun t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ δ) hstep hΔI hc2I hc4I hP (by omega)
            (fun i hi => hres1.2 i (by omega)) hok

private theorem oddRpDiagODECoeffsTM2SplitV_mem {S : ℕ} (hS : 0 < S) {h δ : ℝ}
    {hI h3I h4I ΔI twoC2I c4I PI : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun) (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ h → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ h → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ h → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hP : PI.Mem S (-(δ ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsTM2SplitV S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I PI ℓ K ktIn).2.2 =
      true) :
    let res := oddRpDiagODECoeffsTM2SplitV S hI h3I h4I ΔTM twoC2 c4 ΔI twoC2I c4I PI ℓ K ktIn
    let kt := min (max ktIn 2) K
    (∀ k < kt, (res.1.getD k TM2.zero).Mem S h (fun t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ δ k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ t, 0 ≤ t → t ≤ h →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S (oddRpDiagODECoeffPoleV (ΔFun t) ℓ δ k)) := by
  dsimp only
  unfold oddRpDiagODECoeffsTM2SplitV at hok ⊢
  cases K with
  | zero => exact ⟨fun k hk => by omega, fun k _ hk => by omega⟩
  | succ K1 =>
    cases K1 with
    | zero =>
      refine ⟨fun k hk => ?_, fun k hk1 hk2 => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [oddRpDiagODECoeffPoleV] using TM2.mem_zero S h
    | succ K' =>
      set kt := min (max ktIn 2) (K' + 2)
      have hkt2 : 2 ≤ kt := by omega
      have hktK : kt ≤ K' + 2 := Nat.min_le_right _ _
      dsimp only at hok ⊢
      cases hd : ((ΔTM.subF (TM2.ofInt S 1)).smulInt 8).divFast S hI h3I h4I
          (ΔTM.addF (TM2.ofInt S (ℓ : ℤ))) with
      | mk v1 ok1 =>
        rw [hd] at hok; cases ok1
        · simp at hok
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TM2.strict_eq] at hok ⊢
          have hv1 : v1.Mem S h (fun t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ δ 1) := by
            have hnum : ((ΔTM.subF (TM2.ofInt S 1)).smulInt 8).Mem S h
                (fun t => 8 * (ΔFun t - 1)) := by
              rw [TM2.subF_eq]
              simpa using TM2.mem_smulInt 8 (TM2.mem_sub hΔ (TM2.mem_ofInt hS h 1))
            have hden : (ΔTM.addF (TM2.ofInt S (ℓ : ℤ))).Mem S h (fun t => ΔFun t + (ℓ : ℝ)) := by
              rw [TM2.addF_eq]; simpa using TM2.mem_add hΔ (TM2.mem_ofInt hS h (ℓ : ℤ))
            have hm := TM2.mem_divFast hS hh hh3 hh4 hnum hden (by rw [hd])
            rw [hd] at hm
            convert hm using 1; ext t; unfold oddRpDiagODECoeffPoleV; ring
          cases htm : oddRpDiagODECoeffsTM2Fast_go S hI h3I h4I ΔTM twoC2 c4 PI ℓ (kt - 1)
              (kt - 2) [v1, TM2.zero] with
          | mk tmRev ok =>
            rw [htm] at hok; cases ok
            · simp at hok
            · simp only [↓reduceIte] at hok ⊢
              have hstep : ∀ t n, 2 ≤ n → oddRpDiagODECoeffPoleV (ΔFun t) ℓ δ n =
                  -oddRpDiagODERHS (ΔFun t) ℓ (-(δ ^ 2 / 4))
                    (oddRpDiagODECoeffPoleV (ΔFun t) ℓ δ) n /
                    diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ)
                      (diagODEC4 (ΔFun t) ℓ) := by
                intro t n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
                exact oddRpDiagODECoeffPoleV_add_two' (ΔFun t) ℓ δ m
              have h0 : ∀ i < ([v1, TM2.zero] : List TM2).length,
                  (([v1, TM2.zero] : List TM2).getD i TM2.zero).Mem S h
                    (fun t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ δ (kt - 1 - (kt - 2) - i)) := by
                intro i hi; have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
                rcases hi2 with rfl | rfl
                · rw [show kt - 1 - (kt - 2) - 0 = 1 by omega]; simpa using hv1
                · rw [show kt - 1 - (kt - 2) - 1 = 0 by omega]
                  simpa [oddRpDiagODECoeffPoleV] using TM2.mem_zero S h
              have hres1 := oddRpDiagODECoeffsTM2Fast_go_mem hS hh hh3 hh4 ℓ (kt - 1) 2 (by omega)
                (fun t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ δ) hstep hΔ hc2 hc4 hP (kt - 2)
                (by omega) (by omega) _ (by simp; omega) h0 (by rw [htm])
              rw [htm] at hres1
              have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
              exact finishOddTM2Split_mem hS hh ℓ (K' + 2) kt 2 (by omega) hkt2 hktK
                (fun t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ δ) hstep hΔI hc2I hc4I hP (by omega)
                (fun i hi => hres1.2 i (by omega)) hok

/-- Fast range enclosure of a `TM2Lin` on `[-hδ, hδ] × [0, hD]` into a pure `SInterval`. -/
def TM2Lin.rangeFast (S : ℕ) (hDI hδSym : SInterval) (X : TM2Lin) : SInterval :=
  ((X.a0.rangeFast S hDI).addF ((X.a1.rangeFast S hDI).mulFast S hδSym)).addF
    (X.rem.rangeFast S hDI)

private theorem TM2Lin.mem_rangeFast {S : ℕ} (hS : 0 < S) {hδ hD : ℝ} {hDI hδSym : SInterval}
    (hhD : hDI.Mem S hD) (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {X : TM2Lin} {f : ℝ → ℝ → ℝ} (hX : X.Mem S hδ hD f)
    {tδ t : ℝ} (htδ0 : -hδ ≤ tδ) (htδ1 : tδ ≤ hδ) (ht0 : 0 ≤ t) (ht1 : t ≤ hD) :
    (X.rangeFast S hDI hδSym).Mem S (f tδ t) := by
  unfold TM2Lin.rangeFast
  simp only [SInterval.addF_eq, SInterval.mulFast_eq, TM2.rangeFast_eq]
  rcases hX with ⟨u0, u1, h0, h1, hr⟩
  have hm := SInterval.mem_add
    (SInterval.mem_add (TM2.mem_rangeF hS hhD h0 ht0 ht1)
      (SInterval.mem_mulF hS (TM2.mem_rangeF hS hhD h1 ht0 ht1) (hSym tδ htδ0 htδ1)))
    (TM2.mem_rangeF hS hhD (hr tδ htδ0 htδ1) ht0 ht1)
  convert hm using 1; ring

/-- Fast `TM2Lin` operations using `TM2.mulFast`/`addF`/`subF`/`negF`. -/
def TM2Lin.addF (A B : TM2Lin) : TM2Lin := ⟨A.a0.addF B.a0, A.a1.addF B.a1, A.rem.addF B.rem⟩
def TM2Lin.negF (A : TM2Lin) : TM2Lin := ⟨A.a0.negF, A.a1.negF, A.rem.negF⟩
def TM2Lin.smulTM2Fast (S : ℕ) (hI h3I h4I : SInterval) (M : TM2) (X : TM2Lin) : TM2Lin :=
  M.strict fun M => X.strict fun X =>
    ⟨M.mulFast S hI h3I h4I X.a0, M.mulFast S hI h3I h4I X.a1, M.mulFast S hI h3I h4I X.rem⟩
def TM2Lin.smulIFast (S : ℕ) (cI : SInterval) (X : TM2Lin) : TM2Lin :=
  cI.strict fun cI => X.strict fun X =>
    ⟨X.a0.smulIFast S cI, X.a1.smulIFast S cI, X.rem.smulIFast S cI⟩

def TM2Lin.mulPLinFast (S : ℕ) (p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (X : TM2Lin) : TM2Lin :=
  X.strict fun X =>
    let b0 := X.a0.smulIFast S p0I
    let b1 := (X.a1.smulIFast S p0I).addF (X.a0.smulIFast S p1I)
    let r1 := X.a1.smulIFast S p1hδ2
    let r2 := (X.a0.addF (X.a1.smulIFast S hδSym)).smulIFast S premI
    let r3 := X.rem.smulIFast S pFullI
    ⟨b0, b1, (r1.addF r2).addF r3⟩

private theorem TM2Lin.addF_eq (A B : TM2Lin) : A.addF B = A.add B := by
  simp [TM2Lin.addF, TM2Lin.add, TM2.addF_eq]

private theorem TM2Lin.negF_eq (A : TM2Lin) : A.negF = A.neg := by
  simp [TM2Lin.negF, TM2Lin.neg, TM2.negF_eq]

private theorem TM2Lin.smulIFast_eq (S : ℕ) (cI : SInterval) (X : TM2Lin) :
    X.smulIFast S cI = X.smulIF S cI := by
  simp [TM2Lin.smulIFast, TM2Lin.smulIF, TM2.smulIFast_eq]

private theorem TM2Lin.mulPLinFast_eq (S : ℕ) (p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (X : TM2Lin) :
    X.mulPLinFast S p0I p1I premI p1hδ2 pFullI hδSym =
      X.mulPLin S p0I p1I premI p1hδ2 pFullI hδSym := by
  simp [TM2Lin.mulPLinFast, TM2Lin.mulPLin, TM2.smulIFast_eq, TM2.addF_eq]

private theorem TM2Lin.mem_smulTM2Fast {S : ℕ} (hS : 0 < S) {hδ hD : ℝ}
    {hI h3I h4I : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    {M : TM2} {mF : ℝ → ℝ} (hM : M.Mem S hD mF)
    {X : TM2Lin} {f : ℝ → ℝ → ℝ} (hX : X.Mem S hδ hD f) :
    (X.smulTM2Fast S hI h3I h4I M).Mem S hδ hD (fun tδ t => mF t * f tδ t) := by
  unfold TM2Lin.smulTM2Fast; simp only [TM2.strict_eq, TM2Lin.strict_eq]
  rcases hX with ⟨u0, u1, h0, h1, hr⟩
  refine ⟨fun t => mF t * u0 t, fun t => mF t * u1 t,
    TM2.mem_mulFast hS hhD hh3 hh4 hM h0, TM2.mem_mulFast hS hhD hh3 hh4 hM h1,
    fun tδ ht0 ht1 => ?_⟩
  have hm := TM2.mem_mulFast hS hhD hh3 hh4 hM (hr tδ ht0 ht1)
  convert hm using 1; ext t; ring

/-- Fast `TM2Lin` 7-term odd RHS evaluator using `TM2.mulFast`. -/
def oddRpDiagODERHSTM2LinFast (S : ℕ) (hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (n : ℕ) (acc : List TM2Lin) : TM2Lin :=
  let mulP (X : TM2Lin) : TM2Lin := X.mulPLinFast S p0I p1I premI p1hδ2 pFullI hδSym
  let t1 := (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 1))).strict fun r1 =>
    let r1m1 := r1.subF (TM2.ofInt S 1)
    let c1_0 := (diagODER0TM2Fast S hI h3I h4I r1 twoC2 c4).negF
    let c1_P := (r1m1.mulFast S hI h3I h4I r1m1).smulInt 16
    let x1 := acc.getD 0 TM2Lin.zero
    (x1.smulTM2Fast S hI h3I h4I c1_0).addF ((mulP x1).smulTM2Fast S hI h3I h4I c1_P)
  let t2 := if 2 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 2))).strict fun r2 =>
      let c2_0 := diagODER2TM2Fast S hI h3I h4I r2 twoC2 c4
      let c2_P := ((r2.mulFast S hI h3I h4I r2).subF (TM2.ofInt S 1)).smulInt 16
      let x2 := acc.getD 1 TM2Lin.zero
      (x2.smulTM2Fast S hI h3I h4I c2_0).addF ((mulP x2).smulTM2Fast S hI h3I h4I c2_P)
  else TM2Lin.zero
  let t3 := if 3 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 3))).strict fun r3 =>
      let c3_0 := (diagODER2TM2Fast S hI h3I h4I r3 twoC2 c4).negF
      let c3_P := (((r3.mulFast S hI h3I h4I r3).subF r3).addF (TM2.ofInt S 2)).smulInt (-32)
      let x3 := acc.getD 2 TM2Lin.zero
      (x3.smulTM2Fast S hI h3I h4I c3_0).addF ((mulP x3).smulTM2Fast S hI h3I h4I c3_P)
  else TM2Lin.zero
  let t4 := if 4 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 4))).strict fun r4 =>
      let c4_0 := (diagODER2TM2Fast S hI h3I h4I r4.negF twoC2 c4).negF
      let c4_P := (((r4.mulFast S hI h3I h4I r4).addF r4).addF (TM2.ofInt S 2)).smulInt (-32)
      let x4 := acc.getD 3 TM2Lin.zero
      (x4.smulTM2Fast S hI h3I h4I c4_0).addF ((mulP x4).smulTM2Fast S hI h3I h4I c4_P)
  else TM2Lin.zero
  let t5 := if 5 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 5))).strict fun r5 =>
      let c5_0 := diagODER2TM2Fast S hI h3I h4I r5.negF twoC2 c4
      let c5_P := ((r5.mulFast S hI h3I h4I r5).subF (TM2.ofInt S 1)).smulInt 16
      let x5 := acc.getD 4 TM2Lin.zero
      (x5.smulTM2Fast S hI h3I h4I c5_0).addF ((mulP x5).smulTM2Fast S hI h3I h4I c5_P)
  else TM2Lin.zero
  let t6 := if 6 ≤ n then
    (ΔTM.addF (TM2.ofInt S ((n : ℤ) - 6))).strict fun r6 =>
      let r6p1 := r6.addF (TM2.ofInt S 1)
      let c6_0 := (diagODER0TM2Fast S hI h3I h4I r6.negF twoC2 c4).negF
      let c6_P := (r6p1.mulFast S hI h3I h4I r6p1).smulInt 16
      let x6 := acc.getD 5 TM2Lin.zero
      (x6.smulTM2Fast S hI h3I h4I c6_0).addF ((mulP x6).smulTM2Fast S hI h3I h4I c6_P)
  else TM2Lin.zero
  let t7 := if 7 ≤ n then
    let r7 := ΔTM.addF (TM2.ofInt S ((n : ℤ) - 7))
    (acc.getD 6 TM2Lin.zero).smulTM2Fast S hI h3I h4I
      (diagODER0TM2Fast S hI h3I h4I r7.negF twoC2 c4)
  else TM2Lin.zero
  ((((((t1.addF t2).addF t3).addF t4).addF t5).addF t6).addF t7).strict fun r => r

private theorem oddRpDiagODERHSTM2LinFast_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} {ℓ n : ℕ} (hn : 1 ≤ n)
    (hΔ : ΔTM.Mem S hD ΔFun) (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    {acc : List TM2Lin} {cFun : ℝ → ℝ → ℕ → ℝ}
    (hacc : ∀ i < 7, i < n → (acc.getD i TM2Lin.zero).Mem S hδ hD
      (fun tδ t => cFun tδ t (n - 1 - i))) :
    (oddRpDiagODERHSTM2LinFast S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 n
      acc).Mem S hδ hD
      (fun tδ t => oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4)) (cFun tδ t) n) := by
  unfold oddRpDiagODERHSTM2LinFast
  simp only [TM2Lin.strict_eq, TM2.strict_eq, TM2Lin.addF_eq, TM2Lin.mulPLinFast_eq, TM2.addF_eq,
    TM2.subF_eq, TM2.negF_eq]
  have hsh : ∀ d : ℕ, (ΔTM.add (TM2.ofInt S ((n : ℤ) - (d : ℤ)))).Mem S hD
      (fun t => ΔFun t + (n : ℝ) - (d : ℝ)) := fun d => by
    have := TM2.mem_add hΔ (TM2.mem_ofInt hS hD ((n : ℤ) - (d : ℤ)))
    convert this using 1; ext t; push_cast; ring
  have hshN : ∀ d : ℕ, (ΔTM.add (TM2.ofInt S ((n : ℤ) - (d : ℤ)))).neg.Mem S hD
      (fun t => -(ΔFun t + (n : ℝ) - (d : ℝ))) := fun d => TM2.mem_neg (hsh d)
  have hP : ∀ (X : TM2Lin) (f : ℝ → ℝ → ℝ), X.Mem S hδ hD f →
      (X.mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).Mem S hδ hD
        (fun tδ t => (-((δ0 + tδ) ^ 2 / 4)) * f tδ t) := fun X f hX =>
    TM2Lin.mem_mulPLin hS hp0 hp1 hprem hp12 hpFull hSym hX
  have ht1 : (((acc.getD 0 TM2Lin.zero).smulTM2Fast S hI h3I h4I
      (diagODER0TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))) twoC2 c4).neg).add
      (((acc.getD 0 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2Fast S hI h3I
        h4I ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).sub (TM2.ofInt S 1)).mulFast S hI h3I h4I
          ((ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).sub (TM2.ofInt S 1))).smulInt 16))).Mem S hδ hD
      (fun tδ t => (-diagODER0 (ΔFun t + (n : ℝ) - 1) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) * (ΔFun t + (n : ℝ) - 1 - 1) ^ 2) *
        cFun tδ t (n - 1)) := by
    have hr1 := hsh 1; have hr1m := TM2.mem_sub hr1 (TM2.mem_ofInt hS hD 1)
    have hx := hacc 0 (by omega) hn
    have hm := TM2Lin.mem_add
      (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
        (TM2.mem_neg (diagODER0TM2Fast_mem hS hhD hh3 hh4 hr1 hc2 hc4)) hx)
      (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
        (TM2.mem_smulInt 16 (TM2.mem_mulFast hS hhD hh3 hh4 hr1m hr1m)) (hP _ _ hx))
    convert hm using 1; ext tδ t; simp only [Nat.sub_zero]; push_cast; ring
  have ht2 : (if 2 ≤ n then
      ((acc.getD 1 TM2Lin.zero).smulTM2Fast S hI h3I h4I
        (diagODER2TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))) twoC2 c4)).add
      (((acc.getD 1 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2Fast S hI h3I
        h4I ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))).mulFast S hI h3I h4I
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2)))).sub (TM2.ofInt S 1)).smulInt 16))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 2 ≤ n then (diagODER2 (ΔFun t + (n : ℝ) - 2) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) * ((ΔFun t + (n : ℝ) - 2) ^ 2 - 1)) *
        cFun tδ t (n - 2) else 0) := by
    split_ifs with h2
    · have hr2 := hsh 2; have hx := hacc 1 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (diagODER2TM2Fast_mem hS hhD hh3 hh4 hr2 hc2 hc4) hx)
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (TM2.mem_smulInt 16 (TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 hr2 hr2)
            (TM2.mem_ofInt hS hD 1))) (hP _ _ hx))
      convert hm using 1; ext tδ t; rw [show n - 1 - 1 = n - 2 by omega]; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht3 : (if 3 ≤ n then
      ((acc.getD 2 TM2Lin.zero).smulTM2Fast S hI h3I h4I
        (diagODER2TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))) twoC2 c4).neg).add
      (((acc.getD 2 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2Fast S hI h3I
        h4I (((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))).mulFast S hI h3I h4I
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3)))).sub (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3)))).add
          (TM2.ofInt S 2)).smulInt (-32)))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 3 ≤ n then (-diagODER2 (ΔFun t + (n : ℝ) - 3) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) - 32 * (-((δ0 + tδ) ^ 2 / 4)) * ((ΔFun t + (n : ℝ) - 3) ^ 2 -
        (ΔFun t + (n : ℝ) - 3) + 2)) * cFun tδ t (n - 3) else 0) := by
    split_ifs with h3
    · have hr3 := hsh 3; have hx := hacc 2 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (TM2.mem_neg (diagODER2TM2Fast_mem hS hhD hh3 hh4 hr3 hc2 hc4)) hx)
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (TM2.mem_smulInt (-32) (TM2.mem_add (TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 hr3 hr3)
            hr3) (TM2.mem_ofInt hS hD 2))) (hP _ _ hx))
      convert hm using 1; ext tδ t; rw [show n - 1 - 2 = n - 3 by omega]; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht4 : (if 4 ≤ n then
      ((acc.getD 3 TM2Lin.zero).smulTM2Fast S hI h3I h4I
        (diagODER2TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).neg twoC2
          c4).neg).add
      (((acc.getD 3 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2Fast S hI h3I
        h4I (((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).mulFast S hI h3I h4I
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4)))).add (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4)))).add
          (TM2.ofInt S 2)).smulInt (-32)))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 4 ≤ n then (diagODER4 (ΔFun t + (n : ℝ) - 4) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) - 32 * (-((δ0 + tδ) ^ 2 / 4)) * ((ΔFun t + (n : ℝ) - 4) ^ 2 +
        (ΔFun t + (n : ℝ) - 4) + 2)) * cFun tδ t (n - 4) else 0) := by
    split_ifs with h4
    · have hr4 := hsh 4; have hx := hacc 3 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (TM2.mem_neg (diagODER2TM2Fast_mem hS hhD hh3 hh4 (hshN 4) hc2 hc4)) hx)
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (TM2.mem_smulInt (-32) (TM2.mem_add (TM2.mem_add (TM2.mem_mulFast hS hhD hh3 hh4 hr4 hr4)
            hr4) (TM2.mem_ofInt hS hD 2))) (hP _ _ hx))
      convert hm using 1; ext tδ t; rw [show n - 1 - 3 = n - 4 by omega]
      unfold diagODER4; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht5 : (if 5 ≤ n then
      ((acc.getD 4 TM2Lin.zero).smulTM2Fast S hI h3I h4I
        (diagODER2TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).neg twoC2 c4)).add
      (((acc.getD 4 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2Fast S hI h3I
        h4I ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).mulFast S hI h3I h4I
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5)))).sub (TM2.ofInt S 1)).smulInt 16))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 5 ≤ n then (-diagODER4 (ΔFun t + (n : ℝ) - 5) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) * ((ΔFun t + (n : ℝ) - 5) ^ 2 - 1)) *
        cFun tδ t (n - 5) else 0) := by
    split_ifs with h5
    · have hr5 := hsh 5; have hx := hacc 4 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (diagODER2TM2Fast_mem hS hhD hh3 hh4 (hshN 5) hc2 hc4) hx)
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (TM2.mem_smulInt 16 (TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 hr5 hr5)
            (TM2.mem_ofInt hS hD 1))) (hP _ _ hx))
      convert hm using 1; ext tδ t; rw [show n - 1 - 4 = n - 5 by omega]
      unfold diagODER4; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht6 : (if 6 ≤ n then
      ((acc.getD 5 TM2Lin.zero).smulTM2Fast S hI h3I h4I
        (diagODER0TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).neg twoC2
          c4).neg).add
      (((acc.getD 5 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2Fast S hI h3I
        h4I ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).add (TM2.ofInt S 1)).mulFast S hI h3I h4I
          ((ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).add (TM2.ofInt S 1))).smulInt 16))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 6 ≤ n then (diagODER6 (ΔFun t + (n : ℝ) - 6) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) * (ΔFun t + (n : ℝ) - 6 + 1) ^ 2) *
        cFun tδ t (n - 6) else 0) := by
    split_ifs with h6
    · have hr6p := TM2.mem_add (hsh 6) (TM2.mem_ofInt hS hD 1); have hx := hacc 5 (by omega)
        (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (TM2.mem_neg (diagODER0TM2Fast_mem hS hhD hh3 hh4 (hshN 6) hc2 hc4)) hx)
        (TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
          (TM2.mem_smulInt 16 (TM2.mem_mulFast hS hhD hh3 hh4 hr6p hr6p)) (hP _ _ hx))
      convert hm using 1; ext tδ t; rw [show n - 1 - 5 = n - 6 by omega]
      unfold diagODER6; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht7 : (if 7 ≤ n then
      (acc.getD 6 TM2Lin.zero).smulTM2Fast S hI h3I h4I
        (diagODER0TM2Fast S hI h3I h4I (ΔTM.add (TM2.ofInt S ((n : ℤ) - 7))).neg twoC2 c4)
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 7 ≤ n then (-diagODER6 (ΔFun t + (n : ℝ) - 7) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ)) * cFun tδ t (n - 7) else 0) := by
    split_ifs with h7
    · have hm := TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4
        (diagODER0TM2Fast_mem hS hhD hh3 hh4 (hshN 7) hc2 hc4) (hacc 6 (by omega) (by omega))
      convert hm using 1; ext tδ t; rw [show n - 1 - 6 = n - 7 by omega]
      unfold diagODER6; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  exact TM2Lin.mem_add (TM2Lin.mem_add (TM2Lin.mem_add (TM2Lin.mem_add (TM2Lin.mem_add
    (TM2Lin.mem_add ht1 ht2) ht3) ht4) ht5) ht6) ht7

/-- Generic fast `TM2Lin` odd loop returning reversed accumulator `[c_{kt-1}, …, c_0]`. -/
def oddRpDiagODECoeffsTM2LinFast_go (S : ℕ)
    (hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (ℓ K' : ℕ) : ℕ → List TM2Lin → List TM2Lin × Bool
  | 0, acc => (acc, true)
  | rem + 1, acc =>
    let n := K' - rem
    let rhs := oddRpDiagODERHSTM2LinFast S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 n acc
    let piv := diagODEPivotTM2Fast S hI h3I h4I ΔTM ℓ n
    match (TM2.ofInt S 1).divFast S hI h3I h4I piv with
    | (invPiv, ok) =>
      if ok then
        (rhs.negF.smulTM2Fast S hI h3I h4I invPiv).strict fun cn =>
          oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
            ΔTM twoC2 c4 ℓ K' rem (cn :: acc)
      else ([], false)

private theorem oddRpDiagODECoeffsTM2LinFast_go_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K' n0 : ℕ) (_hn0 : 1 ≤ n0)
    (cFun : ℝ → ℝ → ℕ → ℝ)
    (hstep : ∀ tδ t n, n0 ≤ n → cFun tδ t n =
      -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4)) (cFun tδ t) n /
        diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ))
    (hΔ : ΔTM.Mem S hD ΔFun) (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ)) :
    ∀ (rem : ℕ), rem ≤ K' → n0 ≤ K' + 1 - rem → ∀ (acc : List TM2Lin),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i TM2Lin.zero).Mem S hδ hD
        (fun tδ t => cFun tδ t (K' - rem - i))) →
      (oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM twoC2 c4 ℓ K' rem acc).2 = true →
      (oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM twoC2 c4 ℓ K' rem acc).1.length = K' + 1 ∧
      ∀ i ≤ K', ((oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM twoC2 c4 ℓ K' rem acc).1.getD i TM2Lin.zero).Mem S hδ hD
        (fun tδ t => cFun tδ t (K' - i)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ acc hlen hmem _
    unfold oddRpDiagODECoeffsTM2LinFast_go
    exact ⟨by omega, fun i hi => by simpa using hmem i (by omega)⟩
  | succ rem ih =>
    intro hrem hn0r acc hlen hmem hok
    unfold oddRpDiagODECoeffsTM2LinFast_go at hok ⊢; dsimp only at hok ⊢
    set n := K' - rem
    set rhs := oddRpDiagODERHSTM2LinFast S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 n acc
    set piv := diagODEPivotTM2Fast S hI h3I h4I ΔTM ℓ n
    cases hd : (TM2.ofInt S 1).divFast S hI h3I h4I piv with
    | mk invPiv ok =>
      rw [hd] at hok; cases ok
      · simp at hok
      · simp only [↓reduceIte, TM2Lin.strict_eq] at hok ⊢
        have hinv := TM2.mem_divFast hS hhD hh3 hh4 (TM2.mem_ofInt hS hD 1)
          (diagODEPivotTM2Fast_mem hS hhD hh3 hh4 hΔ ℓ n) (by rw [hd])
        rw [hd] at hinv
        have hrhs := oddRpDiagODERHSTM2LinFast_mem hS hhD hh3 hh4 hp0 hp1 hprem hp12 hpFull hSym
          (by omega : 1 ≤ n) hΔ hc2 hc4 (cFun := cFun) (fun i _ hin => by
            have hm := hmem i (by omega)
            rwa [show K' - (rem + 1) - i = n - 1 - i by omega] at hm)
        have hcn : (rhs.negF.smulTM2Fast S hI h3I h4I invPiv).Mem S hδ hD
            (fun tδ t => cFun tδ t n) := by
          have hneg : rhs.negF.Mem S hδ hD
              (fun tδ t => -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4)) (cFun tδ t) n) := by
            rw [TM2Lin.negF_eq]; exact TM2Lin.mem_neg hrhs
          have hm := TM2Lin.mem_smulTM2Fast hS hhD hh3 hh4 hinv hneg
          convert hm using 1; ext tδ t; rw [hstep tδ t n (by omega)]; push_cast; ring
        refine ih (by omega) (by omega) (_ :: acc) (by simp [hlen]; omega) ?_ hok
        intro i hi
        cases i with
        | zero => simpa [n] using hcn
        | succ j =>
          have hj := hmem j (by simp at hi; omega)
          rw [show K' - (rem + 1) - j = K' - rem - (j + 1) by omega] at hj; simpa using hj

/-- Stitches a reversed `TM2Lin` prefix with a pure-`SInterval` tail (`k = kt..K-1`). -/
def finishOddLinSplit (S : ℕ) (hDI hδSym ΔI twoC2I c4I pFullI : SInterval) (ℓ K kt : ℕ)
    (tmRev : List TM2Lin) : List TM2Lin × List SInterval × Bool :=
  if kt = K then (tmRev.reverse, [], true)
  else
    let seed := (tmRev.take 7).map (TM2Lin.rangeFast S hDI hδSym)
    match oddRpDiagODECoeffsI_go S ΔI twoC2I c4I pFullI ℓ (K - 1) (K - kt) seed with
    | (tailRev, ok2) =>
      if ok2 then (tmRev.reverse, (tailRev.take (K - kt)).reverse, true)
      else ([], [], false)

private theorem finishOddLinSplit_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hDI hδSym ΔI twoC2I c4I pFullI : SInterval} (hhD : hDI.Mem S hD)
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    {ΔFun : ℝ → ℝ} (ℓ K kt n0 : ℕ) (hn0 : 1 ≤ n0) (hkt0 : n0 ≤ kt) (hktK : kt ≤ K)
    (cFun : ℝ → ℝ → ℕ → ℝ)
    (hstep : ∀ tδ t n, n0 ≤ n → cFun tδ t n =
      -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4)) (cFun tδ t) n /
        diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ hD → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ hD → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ hD → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    {tmRev : List TM2Lin} (hlen : tmRev.length = kt)
    (htm : ∀ i < kt, (tmRev.getD i TM2Lin.zero).Mem S hδ hD (fun tδ t => cFun tδ t (kt - 1 - i)))
    (hok : (finishOddLinSplit S hDI hδSym ΔI twoC2I c4I pFullI ℓ K kt tmRev).2.2 = true) :
    let res := finishOddLinSplit S hDI hδSym ΔI twoC2I c4I pFullI ℓ K kt tmRev
    (∀ k < kt, (res.1.getD k TM2Lin.zero).Mem S hδ hD (fun tδ t => cFun tδ t k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ tδ t, -hδ ≤ tδ → tδ ≤ hδ → 0 ≤ t → t ≤ hD →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S (cFun tδ t k)) := by
  have htm_rev : ∀ k < kt, (tmRev.reverse.getD k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => cFun tδ t k) := by
    intro k hk
    have hget : tmRev.reverse.getD k TM2Lin.zero = tmRev.getD (kt - 1 - k) TM2Lin.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen]; omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.getElem_reverse, hlen]
    rw [hget]
    have hm := htm (kt - 1 - k) (by omega)
    rwa [show kt - 1 - (kt - 1 - k) = k by omega] at hm
  dsimp only
  unfold finishOddLinSplit at hok ⊢
  split_ifs at hok ⊢ with heq
  · exact ⟨htm_rev, fun k hk1 hk2 => by omega⟩
  · dsimp only at hok ⊢
    set seed := (tmRev.take 7).map (TM2Lin.rangeFast S hDI hδSym)
    cases ht : oddRpDiagODECoeffsI_go S ΔI twoC2I c4I pFullI ℓ (K - 1) (K - kt) seed with
    | mk tailRev ok2 =>
      rw [ht] at hok; cases ok2
      · simp at hok
      · simp only [↓reduceIte]
        refine ⟨htm_rev, fun k hk1 hk2 tδ t htδ0 htδ1 ht0 ht1 => ?_⟩
        have hseed : ∀ i < 7, i ≤ K - 1 - (K - kt) →
            (seed.getD i SInterval.zero).Mem S (cFun tδ t (K - 1 - (K - kt) - i)) := by
          intro i hi7 hiK
          have hik : i < kt := by omega
          have hget : seed.getD i SInterval.zero =
              (tmRev.getD i TM2Lin.zero).rangeFast S hDI hδSym := by
            have hlt_s : i < seed.length := by simp [seed, hlen]; omega
            simp only [seed, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_s,
              List.getElem_map, List.getElem_take,
              List.getElem?_eq_getElem (by omega : i < tmRev.length), Option.getD_some]
          rw [hget]
          have hm := TM2Lin.mem_rangeFast hS hhD hSym (htm i hik) htδ0 htδ1 ht0 ht1
          convert hm using 2; omega
        have hres2 := oddRpDiagODECoeffsI_go_mem hS ℓ (K - 1) n0 hn0 (cFun tδ t) (hstep tδ t)
          (hΔI t ht0 ht1) (hc2I t ht0 ht1) (hc4I t ht0 ht1) (hpFull tδ htδ0 htδ1) (K - kt)
          (by omega) (by omega) seed hseed (by rw [ht])
        rw [ht] at hres2
        have htl : tailRev.length = seed.length + (K - kt) := hres2.1
        have htake_len : (tailRev.take (K - kt)).length = K - kt := by simp [htl]
        have hget : (tailRev.take (K - kt)).reverse.getD (k - kt) SInterval.zero =
            tailRev.getD (K - 1 - k) SInterval.zero := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [htake_len]; omega),
            List.getElem?_eq_getElem (by omega : K - 1 - k < tailRev.length)]
          simp only [Option.getD_some, List.getElem_reverse, htake_len, List.getElem_take]
          congr 1; omega
        rw [hget]
        have hm := hres2.2 (K - 1 - k) (by omega)
        rwa [show K - 1 - (K - 1 - k) = k by omega] at hm

/-- Split-tail correlated `TM2Lin` odd solver (non-pole or direct pole). -/
def oddRpDiagODECoeffsLinSplit (S : ℕ)
    (hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (ΔI twoC2I c4I : SInterval) (ℓ K ktIn : ℕ) (isPole : Bool) :
    List TM2Lin × List SInterval × Bool :=
  let kt := min (max ktIn (if isPole then 2 else 1)) K
  if isPole then
    match K with
    | 0 => ([], [], true)
    | 1 => ([TM2Lin.const (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))], [], true)
    | _ + 2 =>
      let u0 := TM2Lin.const (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))
      let num1 := (ΔTM.subF (TM2.ofInt S 1)).smulInt (-8)
      let den1 := ΔTM.addF (TM2.ofInt S (ℓ : ℤ))
      match num1.divFast S hI h3I h4I den1 with
      | (f1, ok1) =>
        if !ok1 then ([], [], false)
        else
          let u1 : TM2Lin := ⟨f1.smulIFast S p0I, f1.smulIFast S p1I, f1.smulIFast S premI⟩
          u0.strict fun u0 => u1.strict fun u1 =>
          match oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
              ΔTM twoC2 c4 ℓ (kt - 1) (kt - 2) [u1, u0] with
          | (tmRev, ok) =>
            if ok then finishOddLinSplit S hI hδSym ΔI twoC2I c4I pFullI ℓ K kt tmRev
            else ([], [], false)
  else
    match K with
    | 0 => ([], [], true)
    | _ + 1 =>
      match oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
          ΔTM twoC2 c4 ℓ (kt - 1) (kt - 1) [TM2Lin.const (TM2.ofInt S 1)] with
      | (tmRev, ok) =>
        if ok then finishOddLinSplit S hI hδSym ΔI twoC2I c4I pFullI ℓ K kt tmRev
        else ([], [], false)

/-- Split-tail correlated `TM2Lin` `U`-basis pole solver (`mode = 4, 5`). -/
def oddRpDiagODECoeffsLinSplitU (S : ℕ)
    (hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (ΔI twoC2I c4I : SInterval) (ℓ K ktIn : ℕ) :
    List TM2Lin × List SInterval × Bool :=
  let kt := min (max ktIn 2) K
  match K with
  | 0 => ([], [], true)
  | 1 => ([TM2Lin.const (TM2.ofInt S 1)], [], true)
  | _ + 2 =>
    match oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM twoC2 c4 ℓ (kt - 1) (kt - 2) [TM2Lin.zero, TM2Lin.const (TM2.ofInt S 1)] with
    | (tmRev, ok) =>
      if ok then finishOddLinSplit S hI hδSym ΔI twoC2I c4I pFullI ℓ K kt tmRev
      else ([], [], false)

/-- Split-tail correlated `TM2Lin` `V`-basis pole solver (`mode = 4, 5`). -/
def oddRpDiagODECoeffsLinSplitV (S : ℕ)
    (hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (ΔI twoC2I c4I : SInterval) (ℓ K ktIn : ℕ) :
    List TM2Lin × List SInterval × Bool :=
  let kt := min (max ktIn 2) K
  match K with
  | 0 => ([], [], true)
  | 1 => ([TM2Lin.zero], [], true)
  | _ + 2 =>
    let num1 := (ΔTM.subF (TM2.ofInt S 1)).smulInt 8
    let den1 := ΔTM.addF (TM2.ofInt S (ℓ : ℤ))
    match num1.divFast S hI h3I h4I den1 with
    | (f1, ok1) =>
      if !ok1 then ([], [], false)
      else
        (TM2Lin.const f1).strict fun v1 =>
        match oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
            ΔTM twoC2 c4 ℓ (kt - 1) (kt - 2) [v1, TM2Lin.zero] with
        | (tmRev, ok) =>
          if ok then finishOddLinSplit S hI hδSym ΔI twoC2I c4I pFullI ℓ K kt tmRev
          else ([], [], false)

private theorem oddRpDiagODECoeffsLinSplit_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym ΔI twoC2I c4I : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S hD ΔFun) (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ hD → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ hD → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ hD → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hok : (oddRpDiagODECoeffsLinSplit S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn false).2.2 = true) :
    let res := oddRpDiagODECoeffsLinSplit S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn false
    let kt := min (max ktIn 1) K
    (∀ k < kt, (res.1.getD k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ) k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ tδ t, -hδ ≤ tδ → tδ ≤ hδ → 0 ≤ t → t ≤ hD →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S (oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ) k)) := by
  dsimp only
  unfold oddRpDiagODECoeffsLinSplit at hok ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
  cases K with
  | zero => exact ⟨fun k hk => by omega, fun k _ hk => by omega⟩
  | succ K' =>
    set kt := min (max ktIn 1) (K' + 1)
    have hkt1 : 1 ≤ kt := by omega
    have hktK : kt ≤ K' + 1 := Nat.min_le_right _ _
    cases htm : oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM twoC2 c4 ℓ (kt - 1) (kt - 1) [TM2Lin.const (TM2.ofInt S 1)] with
    | mk tmRev ok =>
      rw [htm] at hok; cases ok
      · simp at hok
      · simp only [↓reduceIte] at hok ⊢
        have hstep : ∀ tδ t n, 1 ≤ n → oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ) n =
            -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4))
              (oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ)) n /
              diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
          intro tδ t n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact oddRpDiagODECoeff_succ (ΔFun t) ℓ (δ0 + tδ) m
        have h0 : ∀ i < ([TM2Lin.const (TM2.ofInt S 1)] : List TM2Lin).length,
            (([TM2Lin.const (TM2.ofInt S 1)] : List TM2Lin).getD i TM2Lin.zero).Mem S hδ hD
              (fun tδ t => oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ) (kt - 1 - (kt - 1) - i)) := by
          intro i hi; have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa [oddRpDiagODECoeff] using TM2Lin.mem_const (hδ := hδ) (TM2.mem_ofInt hS hD 1)
        have hres1 := oddRpDiagODECoeffsTM2LinFast_go_mem hS hhD hh3 hh4 hp0 hp1 hprem hp12 hpFull
          hSym ℓ (kt - 1) 1 le_rfl (fun tδ t => oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ)) hstep
          hΔ hc2 hc4 (kt - 1) le_rfl (by omega) _ (by simp) h0 (by rw [htm])
        rw [htm] at hres1
        have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
        exact finishOddLinSplit_mem hS hhD hSym hpFull ℓ (K' + 1) kt 1 le_rfl hkt1 hktK
          (fun tδ t => oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ)) hstep hΔI hc2I hc4I (by omega)
          (fun i hi => hres1.2 i (by omega)) hok

private theorem oddRpDiagODECoeffsLinSplit_pole_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym ΔI twoC2I c4I : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S hD ΔFun) (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ hD → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ hD → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ hD → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hok : (oddRpDiagODECoeffsLinSplit S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn true).2.2 = true) :
    let res := oddRpDiagODECoeffsLinSplit S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn true
    let kt := min (max ktIn 2) K
    (∀ k < kt, (res.1.getD k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ tδ t, -hδ ≤ tδ → tδ ≤ hδ → 0 ≤ t → t ≤ hD →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S
        (oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) k)) := by
  dsimp only
  unfold oddRpDiagODECoeffsLinSplit at hok ⊢
  simp only [↓reduceIte] at hok ⊢
  cases K with
  | zero => exact ⟨fun k hk => by omega, fun k _ hk => by omega⟩
  | succ K1 =>
    cases K1 with
    | zero =>
      refine ⟨fun k hk => ?_, fun k hk1 hk2 => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getD_cons_zero, TM2.subF_eq]
      have hm := TM2Lin.mem_const (hδ := hδ)
        (TM2.mem_sub hΔ (TM2.mem_ofInt hS hD ((ℓ + 1 : ℕ) : ℤ)))
      convert hm using 1; ext tδ t; unfold oddRpDiagODECoeffPole; push_cast; ring
    | succ K' =>
      set kt := min (max ktIn 2) (K' + 2)
      have hkt2 : 2 ≤ kt := by omega
      have hktK : kt ≤ K' + 2 := Nat.min_le_right _ _
      dsimp only at hok ⊢
      cases hd : ((ΔTM.subF (TM2.ofInt S 1)).smulInt (-8)).divFast S hI h3I h4I
          (ΔTM.addF (TM2.ofInt S (ℓ : ℤ))) with
      | mk f1 ok1 =>
        rw [hd] at hok; cases ok1
        · simp at hok
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TM2Lin.strict_eq] at hok ⊢
          have hf1 : f1.Mem S hD (fun t => (-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))) := by
            have hnum : ((ΔTM.subF (TM2.ofInt S 1)).smulInt (-8)).Mem S hD
                (fun t => -8 * (ΔFun t - 1)) := by
              rw [TM2.subF_eq]
              simpa using TM2.mem_smulInt (-8) (TM2.mem_sub hΔ (TM2.mem_ofInt hS hD 1))
            have hden : (ΔTM.addF (TM2.ofInt S (ℓ : ℤ))).Mem S hD (fun t => ΔFun t + (ℓ : ℝ)) := by
              rw [TM2.addF_eq]; simpa using TM2.mem_add hΔ (TM2.mem_ofInt hS hD (ℓ : ℤ))
            have hm := TM2.mem_divFast hS hhD hh3 hh4 hnum hden (by rw [hd])
            rw [hd] at hm; convert hm using 1
          have hu0 : (TM2Lin.const (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))).Mem S hδ hD
              (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) 0) := by
            rw [TM2.subF_eq]
            have hm := TM2Lin.mem_const (hδ := hδ)
              (TM2.mem_sub hΔ (TM2.mem_ofInt hS hD ((ℓ + 1 : ℕ) : ℤ)))
            convert hm using 1; ext tδ t; unfold oddRpDiagODECoeffPole; push_cast; ring
          have hu1 : (TM2Lin.mk (f1.smulIFast S p0I) (f1.smulIFast S p1I)
              (f1.smulIFast S premI)).Mem S hδ hD
              (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) 1) := by
            simp only [TM2.smulIFast_eq]
            refine ⟨fun t => -(δ0 ^ 2 / 4) * ((-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))),
              fun t => -(δ0 / 2) * ((-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))),
              TM2.mem_smulIF hS hp0 hf1, TM2.mem_smulIF hS hp1 hf1, fun tδ ht0 ht1 => ?_⟩
            have hm := TM2.mem_smulIF hS (hprem tδ ht0 ht1) hf1
            convert hm using 1; ext t; unfold oddRpDiagODECoeffPole; ring
          cases htm : oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
              ΔTM twoC2 c4 ℓ (kt - 1) (kt - 2)
              [⟨f1.smulIFast S p0I, f1.smulIFast S p1I, f1.smulIFast S premI⟩,
               TM2Lin.const (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))] with
          | mk tmRev ok =>
            rw [htm] at hok; cases ok
            · simp at hok
            · simp only [↓reduceIte] at hok ⊢
              have hstep : ∀ tδ t n, 2 ≤ n → oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) n =
                  -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4))
                    (oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ)) n /
                    diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ)
                      (diagODEC4 (ΔFun t) ℓ) := by
                intro tδ t n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
                exact oddRpDiagODECoeffPole_add_two (ΔFun t) ℓ (δ0 + tδ) m
              have h0 : ∀ i < ([⟨f1.smulIFast S p0I, f1.smulIFast S p1I, f1.smulIFast S premI⟩,
                    TM2Lin.const (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))] : List TM2Lin).length,
                  (([⟨f1.smulIFast S p0I, f1.smulIFast S p1I, f1.smulIFast S premI⟩,
                    TM2Lin.const (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))] : List TM2Lin).getD i
                    TM2Lin.zero).Mem S hδ hD
                    (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ)
                      (kt - 1 - (kt - 2) - i)) := by
                intro i hi; have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
                rcases hi2 with rfl | rfl
                · rw [show kt - 1 - (kt - 2) - 0 = 1 by omega]; simpa using hu1
                · rw [show kt - 1 - (kt - 2) - 1 = 0 by omega]; simpa using hu0
              have hres1 := oddRpDiagODECoeffsTM2LinFast_go_mem hS hhD hh3 hh4 hp0 hp1 hprem hp12
                hpFull hSym ℓ (kt - 1) 2 (by omega)
                (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ)) hstep hΔ hc2 hc4 (kt - 2)
                (by omega) (by omega) _ (by simp; omega) h0 (by rw [htm])
              rw [htm] at hres1
              have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
              exact finishOddLinSplit_mem hS hhD hSym hpFull ℓ (K' + 2) kt 2 (by omega) hkt2 hktK
                (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ)) hstep hΔI hc2I hc4I
                (by omega) (fun i hi => hres1.2 i (by omega)) hok

private theorem oddRpDiagODECoeffsLinSplitU_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym ΔI twoC2I c4I : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S hD ΔFun) (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ hD → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ hD → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ hD → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hok : (oddRpDiagODECoeffsLinSplitU S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn).2.2 = true) :
    let res := oddRpDiagODECoeffsLinSplitU S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn
    let kt := min (max ktIn 2) K
    (∀ k < kt, (res.1.getD k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ) k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ tδ t, -hδ ≤ tδ → tδ ≤ hδ → 0 ≤ t → t ≤ hD →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S
        (oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ) k)) := by
  dsimp only
  unfold oddRpDiagODECoeffsLinSplitU at hok ⊢
  cases K with
  | zero => exact ⟨fun k hk => by omega, fun k _ hk => by omega⟩
  | succ K1 =>
    cases K1 with
    | zero =>
      refine ⟨fun k hk => ?_, fun k hk1 hk2 => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [oddRpDiagODECoeffPoleU] using TM2Lin.mem_const (hδ := hδ) (TM2.mem_ofInt hS hD 1)
    | succ K' =>
      set kt := min (max ktIn 2) (K' + 2)
      have hkt2 : 2 ≤ kt := by omega
      have hktK : kt ≤ K' + 2 := Nat.min_le_right _ _
      dsimp only at hok ⊢
      cases htm : oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
          ΔTM twoC2 c4 ℓ (kt - 1) (kt - 2) [TM2Lin.zero, TM2Lin.const (TM2.ofInt S 1)] with
      | mk tmRev ok =>
        rw [htm] at hok; cases ok
        · simp at hok
        · simp only [↓reduceIte] at hok ⊢
          have hstep : ∀ tδ t n, 2 ≤ n → oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ) n =
              -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4))
                (oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ)) n /
                diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
            intro tδ t n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            exact oddRpDiagODECoeffPoleU_add_two' (ΔFun t) ℓ (δ0 + tδ) m
          have h0 : ∀ i < ([TM2Lin.zero, TM2Lin.const (TM2.ofInt S 1)] : List TM2Lin).length,
              (([TM2Lin.zero, TM2Lin.const (TM2.ofInt S 1)] : List TM2Lin).getD i
                TM2Lin.zero).Mem S hδ hD
                (fun tδ t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ)
                  (kt - 1 - (kt - 2) - i)) := by
            intro i hi; have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases hi2 with rfl | rfl
            · rw [show kt - 1 - (kt - 2) - 0 = 1 by omega]
              simpa [oddRpDiagODECoeffPoleU] using TM2Lin.mem_zero S hδ hD
            · rw [show kt - 1 - (kt - 2) - 1 = 0 by omega]
              simpa [oddRpDiagODECoeffPoleU] using
                TM2Lin.mem_const (hδ := hδ) (TM2.mem_ofInt hS hD 1)
          have hres1 := oddRpDiagODECoeffsTM2LinFast_go_mem hS hhD hh3 hh4 hp0 hp1 hprem hp12
            hpFull hSym ℓ (kt - 1) 2 (by omega)
            (fun tδ t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ)) hstep hΔ hc2 hc4 (kt - 2)
            (by omega) (by omega) _ (by simp; omega) h0 (by rw [htm])
          rw [htm] at hres1
          have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
          exact finishOddLinSplit_mem hS hhD hSym hpFull ℓ (K' + 2) kt 2 (by omega) hkt2 hktK
            (fun tδ t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ)) hstep hΔI hc2I hc4I
            (by omega) (fun i hi => hres1.2 i (by omega)) hok

private theorem oddRpDiagODECoeffsLinSplitV_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym ΔI twoC2I c4I : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K ktIn : ℕ)
    (hΔ : ΔTM.Mem S hD ΔFun) (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    (hΔI : ∀ t, 0 ≤ t → t ≤ hD → ΔI.Mem S (ΔFun t))
    (hc2I : ∀ t, 0 ≤ t → t ≤ hD → twoC2I.Mem S (2 * diagODEC2 (ΔFun t) ℓ))
    (hc4I : ∀ t, 0 ≤ t → t ≤ hD → c4I.Mem S (diagODEC4 (ΔFun t) ℓ))
    (hok : (oddRpDiagODECoeffsLinSplitV S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn).2.2 = true) :
    let res := oddRpDiagODECoeffsLinSplitV S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
      ΔTM twoC2 c4 ΔI twoC2I c4I ℓ K ktIn
    let kt := min (max ktIn 2) K
    (∀ k < kt, (res.1.getD k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ) k)) ∧
    (∀ k, kt ≤ k → k < K → ∀ tδ t, -hδ ≤ tδ → tδ ≤ hδ → 0 ≤ t → t ≤ hD →
      (res.2.1.getD (k - kt) SInterval.zero).Mem S
        (oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ) k)) := by
  dsimp only
  unfold oddRpDiagODECoeffsLinSplitV at hok ⊢
  cases K with
  | zero => exact ⟨fun k hk => by omega, fun k _ hk => by omega⟩
  | succ K1 =>
    cases K1 with
    | zero =>
      refine ⟨fun k hk => ?_, fun k hk1 hk2 => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [oddRpDiagODECoeffPoleV] using TM2Lin.mem_zero S hδ hD
    | succ K' =>
      set kt := min (max ktIn 2) (K' + 2)
      have hkt2 : 2 ≤ kt := by omega
      have hktK : kt ≤ K' + 2 := Nat.min_le_right _ _
      dsimp only at hok ⊢
      cases hd : ((ΔTM.subF (TM2.ofInt S 1)).smulInt 8).divFast S hI h3I h4I
          (ΔTM.addF (TM2.ofInt S (ℓ : ℤ))) with
      | mk f1 ok1 =>
        rw [hd] at hok; cases ok1
        · simp at hok
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TM2Lin.strict_eq] at hok ⊢
          have hv1 : (TM2Lin.const f1).Mem S hδ hD
              (fun tδ t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ) 1) := by
            have hnum : ((ΔTM.subF (TM2.ofInt S 1)).smulInt 8).Mem S hD
                (fun t => 8 * (ΔFun t - 1)) := by
              rw [TM2.subF_eq]
              simpa using TM2.mem_smulInt 8 (TM2.mem_sub hΔ (TM2.mem_ofInt hS hD 1))
            have hden : (ΔTM.addF (TM2.ofInt S (ℓ : ℤ))).Mem S hD (fun t => ΔFun t + (ℓ : ℝ)) := by
              rw [TM2.addF_eq]; simpa using TM2.mem_add hΔ (TM2.mem_ofInt hS hD (ℓ : ℤ))
            have hm := TM2.mem_divFast hS hhD hh3 hh4 hnum hden (by rw [hd])
            rw [hd] at hm
            have hc := TM2Lin.mem_const (hδ := hδ) hm
            convert hc using 1; ext tδ t; unfold oddRpDiagODECoeffPoleV; ring
          cases htm : oddRpDiagODECoeffsTM2LinFast_go S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
              ΔTM twoC2 c4 ℓ (kt - 1) (kt - 2) [TM2Lin.const f1, TM2Lin.zero] with
          | mk tmRev ok =>
            rw [htm] at hok; cases ok
            · simp at hok
            · simp only [↓reduceIte] at hok ⊢
              have hstep : ∀ tδ t n, 2 ≤ n → oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ) n =
                  -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4))
                    (oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ)) n /
                    diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ)
                      (diagODEC4 (ΔFun t) ℓ) := by
                intro tδ t n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
                exact oddRpDiagODECoeffPoleV_add_two' (ΔFun t) ℓ (δ0 + tδ) m
              have h0 : ∀ i < ([TM2Lin.const f1, TM2Lin.zero] : List TM2Lin).length,
                  (([TM2Lin.const f1, TM2Lin.zero] : List TM2Lin).getD i TM2Lin.zero).Mem S hδ hD
                    (fun tδ t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ)
                      (kt - 1 - (kt - 2) - i)) := by
                intro i hi; have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
                rcases hi2 with rfl | rfl
                · rw [show kt - 1 - (kt - 2) - 0 = 1 by omega]; simpa using hv1
                · rw [show kt - 1 - (kt - 2) - 1 = 0 by omega]
                  simpa [oddRpDiagODECoeffPoleV] using TM2Lin.mem_zero S hδ hD
              have hres1 := oddRpDiagODECoeffsTM2LinFast_go_mem hS hhD hh3 hh4 hp0 hp1 hprem hp12
                hpFull hSym ℓ (kt - 1) 2 (by omega)
                (fun tδ t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ)) hstep hΔ hc2 hc4 (kt - 2)
                (by omega) (by omega) _ (by simp; omega) h0 (by rw [htm])
              rw [htm] at hres1
              have hlen1 : tmRev.length = kt := by have := hres1.1; simp at this; omega
              exact finishOddLinSplit_mem hS hhD hSym hpFull ℓ (K' + 2) kt 2 (by omega) hkt2 hktK
                (fun tδ t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ)) hstep hΔI hc2I hc4I
                (by omega) (fun i hi => hres1.2 i (by omega)) hok

end SplitOddODE

/-! ## D. Fast Split-Tail & Mode-Tiered Single-Correlator Verifier -/

section FastSingleCert

/-- Fast even/single continuum box specification with split-tail depth `K_tm` and correlation
`mode`: `0` = collapsed `WPolyI`, `1` = linear `(w0, w1)` + `SInterval` `(w2, wrem)`,
`2` = full `WPolyC3` head. -/
structure EvenFastBox where
  loN : ℤ
  hiN : ℤ
  DΔ : ℕ
  K : ℕ
  K_tm : ℕ
  mode : ℕ
  deriving Repr

/-- Evaluates the `TM2` head sum `k = 0..kt-1` for a pre-reversed collapsed `WPolyI`. -/
def evenHeadTM2Fast_go (S : ℕ) (hI h3I h4I Δ0I : SInterval) (qRev : List TM2)
    (rho2Pows : List SInterval) (csTM : List TM2) : ℕ → TM2 → TM2
  | 0, acc => acc
  | k' + 1, acc =>
    let w := (csTM.getD k' TM2.zero).smulIFast S (rho2Pows.getD k' SInterval.zero)
    (Δ0I.addF (SInterval.ofInt S ((2 * k' : ℕ) : ℤ))).strict fun p0I =>
    (p0I.addF ⟨0, hI.hi⟩).strict fun pRng =>
    let v := TM2.hornerLinFast_go S h3I p0I pRng qRev TM2.zero
    (acc.addF (w.mulFast S hI h3I h4I v)).strict fun acc' =>
      evenHeadTM2Fast_go S hI h3I h4I Δ0I qRev rho2Pows csTM k' acc'

private theorem evenHeadTM2Fast_go_mem {S L : ℕ} (hS : 0 < S) {Δ0 h : ℝ}
    {hI h3I h4I Δ0I : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    (hΔ0 : Δ0I.Mem S Δ0)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S h cFun)
    {W : WPolyI} {f : ℝ → ℝ → ℝ} (hW : WPolyEncloses S L W f)
    {csTM : List TM2} {rho2Pows : List SInterval} (ℓ : ℕ) :
    ∀ (k : ℕ),
      (∀ j < k, (csTM.getD j TM2.zero).Mem S h (fun t => evenDiagODECoeff (Δ0 + t) ℓ j)) →
      (∀ j < k, (rho2Pows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j))) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (evenHeadTM2Fast_go S hI h3I h4I Δ0I
        (W.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) rho2Pows csTM k acc).Mem S h
        (fun t => g t + ∑ j ∈ Finset.range k,
          evenDiagODECoeff (Δ0 + t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f (cFun t) (Δ0 + t + 2 * (j : ℝ))) := by
  intro k
  induction k with
  | zero => intro _ _ acc g hacc; simpa [evenHeadTM2Fast_go] using hacc
  | succ k' ih =>
    intro hcs hrho acc g hacc
    unfold evenHeadTM2Fast_go
    simp only [SInterval.strict_eq, TM2.strict_eq, TM2.addF_eq, TM2.smulIFast_eq]
    have hw := TM2.mem_smulIF hS (hrho k' (Nat.lt_succ_self k')) (hcs k' (Nat.lt_succ_self k'))
    have hp0 : (Δ0I.addF (SInterval.ofInt S ((2 * k' : ℕ) : ℤ))).Mem S (Δ0 + 2 * (k' : ℝ)) := by
      rw [SInterval.addF_eq]
      have := SInterval.mem_add hΔ0 (SInterval.mem_ofInt hS ((2 * k' : ℕ) : ℤ))
      simpa [Nat.cast_mul, Nat.cast_ofNat] using this
    have hpRng : ∀ t, 0 ≤ t → t ≤ h →
        ((Δ0I.addF (SInterval.ofInt S ((2 * k' : ℕ) : ℤ))).addF ⟨0, hI.hi⟩).Mem S
          ((Δ0 + 2 * (k' : ℝ)) + t) := fun t ht0 ht1 => by
      rw [SInterval.addF_eq]
      exact SInterval.mem_add hp0 ⟨by simp [ht0], ht1.trans hh.2⟩
    have hv := WPolyEncloses.hornerLinFast_mem hS hh hh3 hp0 hpRng hW hc
    have hacc' := TM2.mem_add hacc (TM2.mem_mulFast hS hh hh3 hh4 hw hv)
    have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
    convert hres using 1
    ext t; rw [Finset.sum_range_succ]
    have hadd : Δ0 + 2 * (k' : ℝ) + t = Δ0 + t + 2 * (k' : ℝ) := by ring
    rw [hadd]; ring

/-- Pure-`SInterval` sum `∑_{j=base}^{base+rem-1} cs[j-base] * rho2[j] * Q(ΔI + 2j)`. -/
def evenRangeIFast_go (S : ℕ) (ΔI : SInterval) (qRevI : List SInterval)
    (rho2Pows csI : List SInterval) (base : ℕ) : ℕ → SInterval → SInterval
  | 0, acc => acc
  | r' + 1, acc =>
    let j := base + r'
    let w := (csI.getD r' SInterval.zero).mulFast S (rho2Pows.getD j SInterval.zero)
    let pI := ΔI.addF (SInterval.ofInt S ((2 * j : ℕ) : ℤ))
    let v := SInterval.hornerFast_go S pI qRevI SInterval.zero
    (acc.addF (w.mulFast S v)).strict fun acc' =>
      evenRangeIFast_go S ΔI qRevI rho2Pows csI base r' acc'

private theorem evenRangeIFast_go_mem {S : ℕ} (hS : 0 < S) {Δ : ℝ} {ΔI : SInterval}
    (hΔ : ΔI.Mem S Δ) {qRevI : List SInterval} {valF : ℝ → ℝ}
    (hq : ∀ pI p, pI.Mem S p → (SInterval.hornerFast_go S pI qRevI SInterval.zero).Mem S (valF p))
    {rho2Pows csI : List SInterval} {cF : ℕ → ℝ} (base : ℕ) :
    ∀ (rem : ℕ),
      (∀ r < rem, (csI.getD r SInterval.zero).Mem S (cF (base + r))) →
      (∀ r < rem, (rho2Pows.getD (base + r) SInterval.zero).Mem S
        (rhoCoord (1 / 2) ^ (2 * (base + r)))) →
      ∀ (acc : SInterval) (g : ℝ), acc.Mem S g →
      (evenRangeIFast_go S ΔI qRevI rho2Pows csI base rem acc).Mem S
        (g + ∑ r ∈ Finset.range rem,
          cF (base + r) * rhoCoord (1 / 2) ^ (2 * (base + r)) *
            valF (Δ + 2 * ((base + r : ℕ) : ℝ))) := by
  intro rem
  induction rem with
  | zero => intro _ _ acc g hacc; simpa [evenRangeIFast_go] using hacc
  | succ r' ih =>
    intro hcs hrho acc g hacc
    unfold evenRangeIFast_go
    rw [SInterval.strict_eq, SInterval.addF_eq, SInterval.mulFast_eq, SInterval.mulFast_eq]
    have hw := SInterval.mem_mulF hS (hcs r' (Nat.lt_succ_self r')) (hrho r' (Nat.lt_succ_self r'))
    have hpI : (ΔI.addF (SInterval.ofInt S ((2 * (base + r') : ℕ) : ℤ))).Mem S
        (Δ + 2 * ((base + r' : ℕ) : ℝ)) := by
      rw [SInterval.addF_eq]
      have := SInterval.mem_add hΔ (SInterval.mem_ofInt hS ((2 * (base + r') : ℕ) : ℤ))
      simpa [Nat.cast_mul, Nat.cast_ofNat] using this
    have hv := hq _ _ hpI
    have hacc' := SInterval.mem_add hacc (SInterval.mem_mulF hS hw hv)
    have hres := ih (fun r hr => hcs r (Nat.lt_succ_of_lt hr))
      (fun r hr => hrho r (Nat.lt_succ_of_lt hr)) _ _ hacc'
    convert hres using 1
    rw [Finset.sum_range_succ]; ring

/-- Sums `∑_{j=0}^{K-1}` as `∑_{j=0}^{kt-1} + ∑_{r=0}^{K-kt-1} (kt + r)`. -/
private theorem sum_range_split_kt (f : ℕ → ℝ) (K kt : ℕ) (hkt : kt ≤ K) :
    ∑ j ∈ Finset.range K, f j =
      (∑ j ∈ Finset.range kt, f j) + ∑ r ∈ Finset.range (K - kt), f (kt + r) := by
  conv_lhs => rw [show K = kt + (K - kt) by omega]
  exact Finset.sum_range_add f kt (K - kt)

/-- Fast 2-point linear check on `t_s ∈ [-hs, hs]` for `e0(t) + ts * e1(t) + er(t) ≥ 0`. -/
def isNonnegLin2TM2 (S : ℕ) (hDI hsI : SInterval) (e0 e1 : TM2) (erI : SInterval) : Bool :=
  (e0.addRemF erI).strict fun c0r =>
  (e1.smulIFast S hsI).strict fun a1 =>
    (c0r.subF a1).isNonnegF S hDI && (c0r.addF a1).isNonnegF S hDI

private theorem nonneg_of_isNonnegLin2TM2 {S : ℕ} (hS : 0 < S) {hs hD : ℝ}
    {hDI hsI : SInterval} (hhD : hDI.Mem S hD) (hhs : hsI.Mem S hs) (_hhs_nn : 0 ≤ hs)
    {e0 e1 : TM2} {erI : SInterval} {g0 g1 : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (h0 : e0.Mem S hD g0) (h1 : e1.Mem S hD g1)
    (hrem : ∀ ts t, -hs ≤ ts → ts ≤ hs → 0 ≤ t → t ≤ hD →
      erI.Mem S (f ts t - (g0 t + ts * g1 t)))
    (hok : isNonnegLin2TM2 S hDI hsI e0 e1 erI = true)
    {ts t : ℝ} (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (ht0 : 0 ≤ t) (ht1 : t ≤ hD) :
    0 ≤ f ts t := by
  unfold isNonnegLin2TM2 at hok
  simp only [TM2.strict_eq, Bool.and_eq_true, TM2.subF_eq, TM2.addF_eq, TM2.smulIFast_eq] at hok
  have hc0r := TM2.mem_addRemF h0 (fun τ hτ0 hτ1 => hrem ts τ hts0 hts1 hτ0 hτ1)
  have ha1 := TM2.mem_smulIF hS hhs h1
  have p0 := TM2.nonneg_of_isNonnegF hS hhD (ht0.trans ht1) (TM2.mem_sub hc0r ha1) hok.1 ht0 ht1
  have p1 := TM2.nonneg_of_isNonnegF hS hhD (ht0.trans ht1) (TM2.mem_add hc0r ha1) hok.2 ht0 ht1
  have hlin : 0 ≤ (g0 t + (f ts t - (g0 t + ts * g1 t))) + ts * g1 t := by
    by_cases hg : 0 ≤ g1 t
    · nlinarith
    · nlinarith
  linarith

/-- Fast single-correlator continuum box checker (`mode = 0, 1, 2` + split-tail `K_tm`). -/
def checkSingleBoxFast (S L : ℕ) (sqrt2I : SInterval) (m11C3 : WPolyC3) (m11Col : WPolyI)
    (hsI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : EvenFastBox) : Bool :=
  decide (0 < box.DΔ) && decide (box.loN ≤ box.hiN) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + 2 * (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  hsI.strict fun hsI =>
  (SInterval.ofRat S box.loN box.DΔ).strict fun Δ0I =>
  (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).strict fun hI =>
  (hI.mulFast S hI).strict fun h2I =>
  (SInterval.mk 0 (h2I.mulFast S hI).hi).strict fun h3I =>
  (SInterval.mk 0 (h2I.mulFast S h2I).hi).strict fun h4I =>
  (TM2.var S Δ0I).strict fun ΔTM =>
  (casimir3dTM2F S hI ΔTM ℓ).strict fun cTM =>
  (((ΔTM.subF (TM2.ofInt S 1)).mulFast S hI h3I h4I (ΔTM.subF (TM2.ofInt S 2))).smulInt
    ((ℓ * (ℓ + 1) : ℕ) : ℤ)).strict fun c4TM =>
  (Δ0I.addF ⟨0, hI.hi⟩).strict fun ΔI =>
  (cTM.rangeFast S hI).strict fun cI =>
  (c4TM.rangeFast S hI).strict fun c4I =>
  (SInterval.rhoHalf S sqrt2I).strict fun rhoI =>
  SInterval.strictList ((rhoI.mulFast S rhoI).powListF S box.K) fun rho2Pows =>
  let kt := min box.K_tm box.K
  match evenDiagODECoeffsSplit S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
  | (csTM, csTail, ok) =>
    if !ok then false
    else
      TM2.strictList csTM fun csTM =>
      SInterval.strictList csTail fun csTail =>
      TM2.strictList (TM2.powListF S hI cTM (L / 2)) fun cPows =>
      if box.mode == 0 then
        TM2.strictList (m11Col.collapseRevTM2 S L cPows) fun qCol =>
        SInterval.strictList (qCol.map (TM2.rangeFast S hI)) fun qColI =>
        let head := evenHeadTM2Fast_go S hI h3I h4I Δ0I qCol rho2Pows csTM kt TM2.zero
        let tail := evenRangeIFast_go S ΔI qColI rho2Pows csTail kt (box.K - kt) SInterval.zero
        (head.addRemF tail).isNonnegF S hI
      else if box.mode == 1 then
        SInterval.strictList (cI.powListF S (L / 2)) fun cPowsI =>
        SInterval.strictList (csTM.map (TM2.rangeFast S hI)) fun csHeadI =>
        TM2.strictList (m11C3.w0.collapseRevTM2 S L cPows) fun q0 =>
        TM2.strictList (m11C3.w1.collapseRevTM2 S L cPows) fun q1 =>
        SInterval.strictList (m11C3.w2.collapseRevI S L cPowsI) fun q2I =>
        SInterval.strictList (m11C3.wrem.collapseRevI S L cPowsI) fun qrI =>
        SInterval.strictList (m11Col.collapseRevI S L cPowsI) fun qColI =>
        let e0 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q0 rho2Pows csTM kt TM2.zero
        let e1 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q1 rho2Pows csTM kt TM2.zero
        let r2 := (evenRangeIFast_go S ΔI q2I rho2Pows csHeadI 0 kt SInterval.zero).mulFast S
          (hsI.sqHalf S)
        let rr := evenRangeIFast_go S ΔI qrI rho2Pows csHeadI 0 kt SInterval.zero
        let rt := evenRangeIFast_go S ΔI qColI rho2Pows csTail kt (box.K - kt) SInterval.zero
        isNonnegLin2TM2 S hI hsI e0 e1 ((r2.addF rr).addF rt)
      else
        SInterval.strictList (cI.powListF S (L / 2)) fun cPowsI =>
        TM2.strictList (m11C3.w0.collapseRevTM2 S L cPows) fun q0 =>
        TM2.strictList (m11C3.w1.collapseRevTM2 S L cPows) fun q1 =>
        TM2.strictList (m11C3.w2.collapseRevTM2 S L cPows) fun q2 =>
        TM2.strictList (m11C3.wrem.collapseRevTM2 S L cPows) fun qr =>
        SInterval.strictList (m11Col.collapseRevI S L cPowsI) fun qColI =>
        let e0 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q0 rho2Pows csTM kt TM2.zero
        let e1 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q1 rho2Pows csTM kt TM2.zero
        let e2 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q2 rho2Pows csTM kt TM2.zero
        let er := evenHeadTM2Fast_go S hI h3I h4I Δ0I qr rho2Pows csTM kt TM2.zero
        let rt := evenRangeIFast_go S ΔI qColI rho2Pows csTail kt (box.K - kt) SInterval.zero
        isNonnegBern3TM2 S hI hsI e0 e1 e2 (er.addRemF rt)

/-- Box-chain checker for a single spin `ℓ` using `checkSingleBoxFast`. -/
def checkSingleSpinBoxesFast (S L : ℕ) (sqrt2I : SInterval) (m11C3 : WPolyC3) (m11Col : WPolyI)
    (hsI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (curN : ℤ) (curD : ℕ) :
    List EvenFastBox → Bool
  | [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkSingleBoxFast S L sqrt2I m11C3 m11Col hsI ℓ p0N Dp box &&
    checkSingleSpinBoxesFast S L sqrt2I m11C3 m11Col hsI ℓ p0N Dp box.hiN box.DΔ rest

private theorem casimir3d_ge_cone_lo_fk {wStart p0N : ℤ} {Dw Dp : ℕ}
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (Δ p : ℝ) (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) :
    2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ casimir3d Δ 0 := by
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
    exact_mod_cast hbound
  have hw_le : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -9 / 4 := by
    have hmul : (8 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) ≤
        (-9 * (Dw : ℝ) * (Dp : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hbR (by positivity)
    have h1 : (8 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) =
        2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 := by
      field_simp [hDwR.ne', hDpR.ne']; ring
    have h2 : (-9 * (Dw : ℝ) * (Dp : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) = -9 / 4 := by
      field_simp [hDwR.ne', hDpR.ne']
    linarith
  have hw_nonpos : (wStart : ℝ) / (Dw : ℝ) ≤ 0 := by
    by_contra hpos; push Not at hpos
    have : (0 : ℝ) < 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 := by positivity
    linarith
  have hp2 : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ p ^ 2 :=
    pow_le_pow_left₀ (by positivity) hp 2
  have hle : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤
      2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonpos_left hp2 (show 2 * ((wStart : ℝ) / (Dw : ℝ)) ≤ 0 by linarith)
    linarith
  have hcas : (-9 : ℝ) / 4 ≤ casimir3d Δ 0 := by
    unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [sq_nonneg (Δ - 3 / 2)]
  linarith

private theorem list_map_rangeFast_getD (S : ℕ) (hI : SInterval) (l : List TM2) (r : ℕ) :
    (l.map (TM2.rangeFast S hI)).getD r SInterval.zero = (l.getD r TM2.zero).rangeFast S hI := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[r]? with
  | none =>
    simp [TM2.rangeFast, TM2.polyRangeFast, TM2.zero, SInterval.zero, SInterval.addF,
      SInterval.mulFast, intAddF]
  | some m => rfl

private theorem singleBoxFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (α0 : List ℤ)
    {s0 hs δ ds : ℝ} {hsI : SInterval} (hhs : hsI.Mem S hs) (hhs_nn : 0 ≤ hs)
    {m11C3 : WPolyC3} {m11Col : WPolyI}
    (hm11 : WPolyC3Encloses S L hs m11C3 (fun d C p =>
      ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (s0 + d) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2))
    (hm11Col : WPolyEncloses S L m11Col (fun C p =>
      ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (s0 + δ) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2))
    (hδlo : -hs ≤ δ) (hδhi : δ ≤ hs) (hds_eq : s0 + δ = ds)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j)
    {ℓ : ℕ} {box : EvenFastBox}
    (hbox : checkSingleBoxFast S L sqrt2I m11C3 m11Col hsI ℓ p0N Dp box = true)
    {Δ de : ℝ} (hΔlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ)
    (hΔhi : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k))) (x y : ℝ) :
    0 ≤ mixedPairL
      (embedSingleVecL (fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ))) (B.vec x y) := by
  unfold checkSingleBoxFast at hbox
  simp only [Bool.and_eq_true, decide_eq_true_eq, SInterval.strict_eq, TM2.strict_eq,
    SInterval.strictList_eq, TM2.strictList_eq] at hbox
  rcases hbox with ⟨⟨⟨hDΔ, hlo_hi⟩, hcut⟩, hrest⟩
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set Δ0 : ℝ := (box.loN : ℝ) / (box.DΔ : ℝ)
  set h : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  set t : ℝ := Δ - Δ0
  have ht0 : 0 ≤ t := by dsimp only [t, Δ0]; linarith
  have ht1 : t ≤ h := by
    have : Δ0 + h = (box.hiN : ℝ) / (box.DΔ : ℝ) := by
      dsimp only [Δ0, h]; push_cast; field_simp [hDΔR.ne']; ring
    dsimp only [t]; linarith
  have hΔ_eq : Δ0 + t = Δ := by dsimp only [t]; ring
  set Δ0I := SInterval.ofRat S box.loN box.DΔ
  set hI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  set h2I := hI.mulFast S hI
  set h3I : SInterval := ⟨0, (h2I.mulFast S hI).hi⟩
  set h4I : SInterval := ⟨0, (h2I.mulFast S h2I).hi⟩
  set ΔTM := TM2.var S Δ0I
  set cTM := casimir3dTM2F S hI ΔTM ℓ
  set c4TM := ((ΔTM.subF (TM2.ofInt S 1)).mulFast S hI h3I h4I
    (ΔTM.subF (TM2.ofInt S 2))).smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ)
  set ΔI := Δ0I.addF ⟨0, hI.hi⟩
  set cI := cTM.rangeFast S hI
  set c4I := c4TM.rangeFast S hI
  set rhoI := SInterval.rhoHalf S sqrt2I
  set rho2Pows := (rhoI.mulFast S rhoI).powListF S box.K
  have hΔ0I : Δ0I.Mem S Δ0 := SInterval.mem_ofRat hS box.loN hDΔ
  have hhI : hI.Mem S h := SInterval.mem_ofRat hS (box.hiN - box.loN) hDΔ
  have hh3 : ∀ τ, 0 ≤ τ → τ ≤ h → h3I.Mem S (τ ^ 3) := fun τ h0 h1 => mem_h3I hS hhI h0 h1
  have hh4 : ∀ τ, 0 ≤ τ → τ ≤ h → h4I.Mem S (τ ^ 4) := fun τ h0 h1 => mem_h4I hS hhI h0 h1
  have hΔTM : ΔTM.Mem S h (fun τ => Δ0 + τ) := TM2.mem_var hS h hΔ0I
  have hcTM : cTM.Mem S h (fun τ => casimir3d (Δ0 + τ) ℓ) := casimir3dTM2F_mem hS hhI hΔTM ℓ
  have hc2TM : cTM.Mem S h (fun τ => 2 * diagODEC2 (Δ0 + τ) ℓ) := by
    convert hcTM using 1; ext τ; unfold diagODEC2; ring
  have hc4TM : c4TM.Mem S h (fun τ => diagODEC4 (Δ0 + τ) ℓ) := by
    dsimp only [c4TM]; simp only [TM2.subF_eq]
    have hm := TM2.mem_smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ)
      (TM2.mem_mulFast hS hhI hh3 hh4 (TM2.mem_sub hΔTM (TM2.mem_ofInt hS h 1))
        (TM2.mem_sub hΔTM (TM2.mem_ofInt hS h 2)))
    convert hm using 1; ext τ; unfold diagODEC4; push_cast; ring
  have hΔI_mem : ∀ τ, 0 ≤ τ → τ ≤ h → ΔI.Mem S (Δ0 + τ) := fun τ h0 h1 => by
    dsimp only [ΔI]; rw [SInterval.addF_eq]
    exact SInterval.mem_add hΔ0I ⟨by simp [h0], h1.trans hhI.2⟩
  have hcI_mem : ∀ τ, 0 ≤ τ → τ ≤ h → cI.Mem S (casimir3d (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    dsimp only [cI]; rw [TM2.rangeFast_eq]; exact TM2.mem_rangeF hS hhI hcTM h0 h1
  have hc2I_mem : ∀ τ, 0 ≤ τ → τ ≤ h → cI.Mem S (2 * diagODEC2 (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    convert hcI_mem τ h0 h1 using 1; unfold diagODEC2; ring
  have hc4I_mem : ∀ τ, 0 ≤ τ → τ ≤ h → c4I.Mem S (diagODEC4 (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    dsimp only [c4I]; rw [TM2.rangeFast_eq]; exact TM2.mem_rangeF hS hhI hc4TM h0 h1
  have hrho2 : (rhoI.mulFast S rhoI).Mem S (rhoCoord (1 / 2) ^ 2) := by
    rw [SInterval.mulFast_eq, sq]
    exact SInterval.mem_mulF hS (SInterval.mem_rhoHalf hS h2) (SInterval.mem_rhoHalf hS h2)
  have hrho2P : ∀ j < box.K, (rho2Pows.getD j SInterval.zero).Mem S
      (rhoCoord (1 / 2) ^ (2 * j)) := fun j hj => by
    have hsp := SInterval.powListF_spec hS hrho2 box.K
    have hm := hsp.2 j (by rw [hsp.1]; omega)
    simpa [pow_mul] using hm
  cases hsp : evenDiagODECoeffsSplit S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
  | mk csTM rest_sp =>
    rcases rest_sp with ⟨csTail, ok⟩
    rw [hsp] at hrest; cases ok
    · simp at hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
      have hode_m := evenDiagODECoeffsSplit_mem hS hhI hh3 hh4 ℓ box.K box.K_tm hΔTM hc2TM hc4TM
        hΔI_mem hc2I_mem hc4I_mem (by rw [hsp])
      rw [hsp] at hode_m
      set kt := min box.K_tm box.K
      have hktK : kt ≤ box.K := Nat.min_le_right _ _
      set F : ℝ → ℝ → ℝ → ℝ := fun d C p =>
        ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv (s0 + d) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2
      have hF_eq : ∀ C p : ℝ, F δ C p =
          (Dα : ℝ) * ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
            oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j :=
        fun C p => by
          dsimp only [F, nCompL, oddCrossingVecL]; rw [hds_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hDαR.ne']
      have hcPI : ∀ τ, 0 ≤ τ → τ ≤ h → ∀ i ≤ L / 2,
          ((cI.powListF S (L / 2)).getD i SInterval.zero).Mem S (casimir3d (Δ0 + τ) ℓ ^ i) :=
        fun τ h0 h1 i hi => by
          have hsp := SInterval.powListF_spec hS (hcI_mem τ h0 h1) (L / 2)
          exact hsp.2 i (by rw [hsp.1]; omega)
      have htailI : ∀ τ, 0 ≤ τ → τ ≤ h →
          (evenRangeIFast_go S ΔI (m11Col.collapseRevI S L (cI.powListF S (L / 2)))
            rho2Pows csTail kt (box.K - kt) SInterval.zero).Mem S
          (∑ r ∈ Finset.range (box.K - kt),
            evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
              F δ (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))) := fun τ h0 h1 => by
        have hm := evenRangeIFast_go_mem hS (hΔI_mem τ h0 h1)
          (fun pI p hp => WPolyEncloses.hornerRevI_mem hS (hcPI τ h0 h1) hp hm11Col)
          (cF := fun j => evenDiagODECoeff (Δ0 + τ) ℓ j) kt (box.K - kt)
          (fun r hr => by
            have := hode_m.2 (kt + r) (by omega) (by omega) τ h0 h1
            simpa [Nat.add_sub_cancel_left] using this)
          (fun r hr => hrho2P (kt + r) (by omega)) SInterval.zero 0 (SInterval.mem_zero S)
        simpa only [zero_add] using hm
      have hhead_nonneg : 0 ≤ ∑ j ∈ Finset.range box.K,
          evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) * F δ (casimir3d Δ ℓ) (Δ + 2 * j) :=
        by
          split_ifs at hrest with hm0 hm1
          · have hhead := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hm11Col ℓ kt
              hode_m.1 (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
            have htail : ∀ τ, 0 ≤ τ → τ ≤ h →
                (evenRangeIFast_go S ΔI
                  ((m11Col.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                    (TM2.rangeFast S hI))
                  rho2Pows csTail kt (box.K - kt) SInterval.zero).Mem S
                (∑ r ∈ Finset.range (box.K - kt),
                  evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                    F δ (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))) :=
              fun τ h0 h1 => by
                have hm := evenRangeIFast_go_mem hS (hΔI_mem τ h0 h1)
                  (fun pI p hp => WPolyEncloses.hornerRangeRevTM2_mem hS hhI hp hm11Col hcTM h0 h1)
                  (cF := fun j => evenDiagODECoeff (Δ0 + τ) ℓ j) kt (box.K - kt)
                  (fun r hr => by
                    have := hode_m.2 (kt + r) (by omega) (by omega) τ h0 h1
                    simpa [Nat.add_sub_cancel_left] using this)
                  (fun r hr => hrho2P (kt + r) (by omega)) SInterval.zero 0 (SInterval.mem_zero S)
                simpa only [zero_add] using hm
            have htot := TM2.mem_addRemF hhead htail
            have hnn := TM2.nonneg_of_isNonnegF hS hhI (ht0.trans ht1) htot hrest ht0 ht1
            rw [zero_add, ← sum_range_split_kt _ box.K kt hktK, hΔ_eq] at hnn; exact hnn
          · rcases hm11 with ⟨f0, f1, f2, hw0, hw1, hw2, hwrem⟩
            have he0 := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw0 ℓ kt hode_m.1
              (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
            have he1 := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw1 ℓ kt hode_m.1
              (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
            have hcsHI : ∀ τ, 0 ≤ τ → τ ≤ h → ∀ r < kt,
                ((csTM.map (TM2.rangeFast S hI)).getD r SInterval.zero).Mem S
                  (evenDiagODECoeff (Δ0 + τ) ℓ (0 + r)) := fun τ h0 h1 r hr => by
              rw [list_map_rangeFast_getD, TM2.rangeFast_eq, zero_add]
              exact TM2.mem_rangeF hS hhI (hode_m.1 r hr) h0 h1
            have hrem_mem : ∀ d τ, -hs ≤ d → d ≤ hs → 0 ≤ τ → τ ≤ h →
                ((((evenRangeIFast_go S ΔI (m11C3.w2.collapseRevI S L (cI.powListF S (L / 2)))
                    rho2Pows (csTM.map (TM2.rangeFast S hI)) 0 kt SInterval.zero).mulFast S
                    (hsI.sqHalf S)).addF
                  (evenRangeIFast_go S ΔI (m11C3.wrem.collapseRevI S L (cI.powListF S (L / 2)))
                    rho2Pows (csTM.map (TM2.rangeFast S hI)) 0 kt SInterval.zero)).addF
                  (evenRangeIFast_go S ΔI (m11Col.collapseRevI S L (cI.powListF S (L / 2)))
                    rho2Pows csTail kt (box.K - kt) SInterval.zero)).Mem S (
                  (∑ j ∈ Finset.range kt,
                    evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                      F d (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
                  (∑ r ∈ Finset.range (box.K - kt),
                    evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                      F δ (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))) -
                  ((0 + ∑ j ∈ Finset.range kt,
                    evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                      f0 (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
                   d * (0 + ∑ j ∈ Finset.range kt,
                    evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                      f1 (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)))) :=
              fun d τ hd0 hd1 h0 h1 => by
                simp only [SInterval.addF_eq, SInterval.mulFast_eq]
                have hr2 := evenRangeIFast_go_mem hS (hΔI_mem τ h0 h1)
                  (fun pI p hp => WPolyEncloses.hornerRevI_mem hS (hcPI τ h0 h1) hp hw2)
                  (cF := fun j => evenDiagODECoeff (Δ0 + τ) ℓ j) 0 kt (hcsHI τ h0 h1)
                  (fun r hr => by simpa using hrho2P r (by omega))
                  SInterval.zero 0 (SInterval.mem_zero S)
                have hrr := evenRangeIFast_go_mem hS (hΔI_mem τ h0 h1)
                  (fun pI p hp =>
                    WPolyEncloses.hornerRevI_mem hS (hcPI τ h0 h1) hp (hwrem d hd0 hd1))
                  (cF := fun j => evenDiagODECoeff (Δ0 + τ) ℓ j) 0 kt (hcsHI τ h0 h1)
                  (fun r hr => by simpa using hrho2P r (by omega))
                  SInterval.zero 0 (SInterval.mem_zero S)
                have hm := SInterval.mem_add
                  (SInterval.mem_add
                    (SInterval.mem_mulF hS hr2 (SInterval.mem_sqHalf hS hhs hd0 hd1)) hrr)
                  (htailI τ h0 h1)
                convert hm using 1
                simp only [zero_add, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
                rw [show ∀ a b c : ℝ, a + b - c = (a - c) + b by intros; ring]
                congr 1; rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
            have hnn := nonneg_of_isNonnegLin2TM2 hS hhI hhs hhs_nn he0 he1 hrem_mem hrest
              hδlo hδhi ht0 ht1
            rw [← sum_range_split_kt _ box.K kt hktK, hΔ_eq] at hnn; exact hnn
          · rcases hm11 with ⟨f0, f1, f2, hw0, hw1, hw2, hwrem⟩
            have he0 := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw0 ℓ kt hode_m.1
              (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
            have he1 := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw1 ℓ kt hode_m.1
              (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
            have he2 := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw2 ℓ kt hode_m.1
              (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
            have hrem_mem : ∀ d, -hs ≤ d → d ≤ hs →
                ((evenHeadTM2Fast_go S hI h3I h4I Δ0I
                    (m11C3.wrem.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2)))
                    rho2Pows csTM kt TM2.zero).addRemF
                  (evenRangeIFast_go S ΔI (m11Col.collapseRevI S L (cI.powListF S (L / 2)))
                    rho2Pows csTail kt (box.K - kt) SInterval.zero)).Mem S h (fun τ =>
                  ((∑ j ∈ Finset.range kt,
                    evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                      F d (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
                   ∑ r ∈ Finset.range (box.K - kt),
                    evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                      F δ (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))) -
                  ((0 + ∑ j ∈ Finset.range kt,
                    evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                      f0 (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
                   d * (0 + ∑ j ∈ Finset.range kt,
                    evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                      f1 (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
                   d ^ 2 * (0 + ∑ j ∈ Finset.range kt,
                    evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                      f2 (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)))) := fun d hd0 hd1 => by
              have hrm := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM (hwrem d hd0 hd1) ℓ kt
                hode_m.1 (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
              have hm := TM2.mem_addRemF hrm htailI
              convert hm using 1; ext τ
              simp only [zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
              rw [show ∀ a b c : ℝ, a + b - c = (a - c) + b by intros; ring]
              congr 1
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            have hnn := nonneg_of_isNonnegBern3TM2 hS hhI hhs hhs_nn he0 he1 he2 hrem_mem hrest
              hδlo hδhi ht0 ht1
            rw [← sum_range_split_kt _ box.K kt hktK, hΔ_eq] at hnn; exact hnn
      let α₀ : Fin (nCompL L) → ℝ := fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)
      refine B.pair_nonneg_of_diagODE hode (embedSingleVecL α₀) box.K x y ?_ ?_
      · have hhead_sc : 0 ≤ ∑ j ∈ Finset.range box.K,
            evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
              ∑ q : Fin (nCompL L), α₀ q * oddCrossingVecL L ds
                (eqBlockTaylor (casimir3d Δ ℓ) (fun k => radialPowTaylorRec k (Δ + 2 * j))) q := by
          refine nonneg_of_mul_nonneg_right ?_ hDαR
          rw [Finset.mul_sum]
          have : ∑ j ∈ Finset.range box.K,
              (Dα : ℝ) * (evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                ∑ q : Fin (nCompL L), α₀ q * oddCrossingVecL L ds
                  (eqBlockTaylor (casimir3d Δ ℓ) (fun k => radialPowTaylorRec k (Δ + 2 * j))) q) =
              ∑ j ∈ Finset.range box.K,
                evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                  F δ (casimir3d Δ ℓ) (Δ + 2 * j) :=
            Finset.sum_congr rfl fun j _ => by rw [hF_eq]; ring
          rw [this]; exact hhead_nonneg
        have hsum_eq : ∑ j ∈ Finset.range box.K,
            evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
              evenQuadL hL (embedSingleVecL α₀) ds de (casimir3d Δ ℓ) (Δ + 2 * j) x y =
            x ^ 2 * ∑ j ∈ Finset.range box.K,
              evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                ∑ q : Fin (nCompL L), α₀ q * oddCrossingVecL L ds
                  (eqBlockTaylor (casimir3d Δ ℓ) (fun k => radialPowTaylorRec k (Δ + 2 * j))) q :=
          by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [evenQuadL_embedSingleVecL]; ring
        rw [hsum_eq]; exact mul_nonneg (sq_nonneg x) hhead_sc
      · intro k hk
        rw [evenQuadL_embedSingleVecL]
        refine mul_nonneg (sq_nonneg x) ?_
        have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
            ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcut
        have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by
          have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h1 : (p0N : ℝ) / (Dp : ℝ) ≤ (box.loN : ℝ) / (box.DΔ : ℝ) + 2 * (box.K : ℝ) := by
            rw [div_le_iff₀ hDpR]
            have : ((box.loN : ℝ) / (box.DΔ : ℝ) + 2 * (box.K : ℝ)) * (Dp : ℝ) =
                (((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ)) / (box.DΔ : ℝ) := by
              field_simp [hDΔR.ne']
            rw [this, le_div_iff₀ hDΔR]; exact hcutR
          linarith
        have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
          have h0 := casimir3d_ge_cone_lo_fk hDw hDp hp0 hbound Δ (Δ + 2 * (k : ℝ)) hp_ge
          have hle : casimir3d Δ 0 ≤ casimir3d Δ ℓ := by
            unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
          exact h0.trans hle
        have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
          have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
          rcases B.hunit with ⟨rfl, hΔ⟩ | ⟨hℓ2, _, hΔ⟩
          · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith
          · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
            unfold casimir3d; nlinarith
        exact hcone (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_ge hC_lo hC_hi

theorem singleSpinBoxesFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (α0 : List ℤ)
    {s0 hs δ ds : ℝ} {hsI : SInterval} (hhs : hsI.Mem S hs) (hhs_nn : 0 ≤ hs)
    {m11C3 : WPolyC3} {m11Col : WPolyI}
    (hm11 : WPolyC3Encloses S L hs m11C3 (fun d C p =>
      ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (s0 + d) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2))
    (hm11Col : WPolyEncloses S L m11Col (fun C p =>
      ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (s0 + δ) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2))
    (hδlo : -hs ≤ δ) (hδhi : δ ≤ hs) (hds_eq : s0 + δ = ds)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j)
    {ℓ : ℕ} (boxes : List EvenFastBox) :
    ∀ (curN : ℤ) (curD : ℕ), 0 < curD →
      checkSingleSpinBoxesFast S L sqrt2I m11C3 m11Col hsI ℓ p0N Dp curN curD boxes = true →
      ∀ {Δ de : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) → ∀ x y : ℝ,
        0 ≤ mixedPairL
          (embedSingleVecL (fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ))) (B.vec x y) := by
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ de hΔ B hode x y
    unfold checkSingleSpinBoxesFast at hok; simp only [decide_eq_true_eq] at hok
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have h1 : (p0N : ℝ) / (Dp : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
        rw [div_le_div_iff₀ hDpR hcurDR]; exact_mod_cast hok
      exact h1.trans hΔ
    refine B.pair_nonneg_of_diagODE hode
      (embedSingleVecL (fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ))) 0 x y
      (by simp) ?_
    intro k _
    rw [evenQuadL_embedSingleVecL]
    refine mul_nonneg (sq_nonneg x) ?_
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
    exact hcone (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) (by linarith) hC_lo hC_hi
  | cons box rest ih =>
    intro curN curD hcurD hok Δ de hΔ B hode x y
    unfold checkSingleSpinBoxesFast at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    have hlo_le : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
      rw [div_le_div_iff₀ hDΔR hcurDR]; exact_mod_cast hlink
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · exact singleBoxFast_nonneg hL hS h2 hDα α0 hhs hhs_nn hm11 hm11Col hδlo hδhi hds_eq
        hDw hDp hp0 hbound hcone hbox (hlo_le.trans hΔ) hle B hode x y
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hle) B hode x y

private theorem derivKeysOdd_le_fk (L : ℕ) : ∀ nm ∈ derivKeysOdd L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm; unfold derivKeysOdd at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨m, _, n, ⟨hn, _⟩, rfl⟩; omega

/-- **Master Fast Single-Correlator Vertical-Strip Exclusion Theorem (`P46-C2b-7`):**
identical guarantees to `not_isingMixedODE_on_strip_single_bi_c3`, using `EvenFastBox` (`mode = 0,
1, 2` + split-tail `K_tm`) and pre-collapsed `m11Col`. -/
theorem not_isingMixedODE_on_strip_single_fast.{u, v} (S L : ℕ) (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    (Dα : ℕ) (hDα : 0 < Dα) (α0 : List ℤ)
    (eqTableW : List (List WPolyI)) (m11C3 : WPolyC3) (m11Col : WPolyI)
    (sLoN sHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hwEnd : (wEnd : ℝ) / (Dw : ℝ) = 1)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (eCutN : ℤ) (De : ℕ) (hDe : 0 < De) (heCut3 : eCutN ≤ 3 * (De : ℤ))
    (scalarBoxes : List EvenFastBox) (spinEvenSpins : List (List EvenFastBox))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (hmat : WPolyC3.checkEncloses L
      (channelPairC3 S L (derivKeysOdd L) α0 (rectMidI S sLoN sHiN Dr)
        (rectHalfI S sLoN sHiN Dr) eqTableW) m11C3 = true)
    (hm11Col : WPolyI.checkEncloses L (m11C3.collapse S L (rectHalfI S sLoN sHiN Dr)) m11Col = true)
    (hcone : allNonnegConePartitionC3 S L (rectHalfI S sLoN sHiN Dr) m11C3 p0N Dw Dp ws = true)
    (hid : checkSingleIdC3 S L α0 sLoN sHiN Dr = true)
    (hSc : checkSingleSpinBoxesFast S L sqrt2I m11C3 m11Col (rectHalfI S sLoN sHiN Dr) 0 p0N Dp
      eCutN De scalarBoxes = true)
    (hSp : decide (p0N ≤ ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hSpBoxes : (List.range spinEvenSpins.length).all (fun idx =>
      checkSingleSpinBoxesFast S L sqrt2I m11C3 m11Col (rectHalfI S sLoN sHiN Dr)
        (2 * (idx + 1)) p0N Dp ((2 * (idx + 1) + 1 : ℕ) : ℤ) 1
        (spinEvenSpins.getD idx [])) = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eCutN : ℝ) / (De : ℝ) ≤ de) :
    ¬ isingMixedODE.{u, v} L hL ds de := by
  have hDr2 : 0 < 2 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDeR : (0 : ℝ) < (De : ℝ) := by exact_mod_cast hDe
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set δ : ℝ := ds - s0
  have hhs_nn : 0 ≤ hs := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hsle) (by positivity)
  have hh : (rectHalfI S sLoN sHiN Dr).Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hδlo : -hs ≤ δ := by
    have : s0 - hs = (sLoN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    dsimp only [δ]; linarith
  have hδhi : δ ≤ hs := by
    have : s0 + hs = (sHiN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    dsimp only [δ]; linarith
  have hds_eq : s0 + δ = ds := by dsimp only [δ]; ring
  have ha0 : (rectMidI S sLoN sHiN Dr).Mem S s0 := SInterval.mem_ofRat hS _ hDr2
  have hm11 := (channelPairC3_encloses hS (derivKeysOdd L) (derivKeysOdd_le_fk L) α0 ha0 hh heqT)
    |>.of_checkEncloses hS hmat
  have hm11C : WPolyEncloses S L m11Col (fun C p =>
      ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (s0 + δ) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) :=
    (hm11.collapse_encloses hS hh hδlo hδhi).of_checkEncloses hS hm11Col
  let α₀ : Fin (nCompL L) → ℝ := fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)
  have hcone_fn : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ ∑ j : Fin (nCompL L), α₀ j *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j := by
    intro C p hp hC0 hC1
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    have hnn := hm11.nonneg_on_cone_c3 hS hh hδlo hδhi wStart wEnd p0N Dw Dp ws hDw hDp hhead
      hlast hcone hp hp_pos hC0 hC1'
    refine nonneg_of_mul_nonneg_right ?_ hDαR
    have heq : (Dα : ℝ) * ∑ j : Fin (nCompL L), α₀ j *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j =
        ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv (s0 + δ) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
      rw [hds_eq]; dsimp only [nCompL, α₀, oddCrossingVecL]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by field_simp [hDαR.ne']
    rw [heq]; exact hnn
  have heCut3R : (eCutN : ℝ) / (De : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hDeR]; exact_mod_cast heCut3
  rintro ⟨Sol⟩
  refine Sol.toMixedCorrelator3DSolutionL.exclusion (embedSingleVecL α₀) ?_ ?_ ?_ ?_
  · unfold mixedPairL mixedIdentityVecL embedSingleVecL
    simp only [Fin.sum_univ_five, zero_mul, Finset.sum_const_zero, add_zero]
    exact singleId_pos_of_checkSingleIdC3 hS hDα α0 hid hs0 hs1
  · intro x y
    have hsig : mixedPairL (embedSingleVecL α₀) Sol.sigBlock.vec = 0 := by
      obtain ⟨_, heq⟩ := mixedPairL_tsum (embedSingleVecL α₀)
        (fun k => Sol.sigBlock.F.rpCoeff k * radialPow (ds + k) 0)
        (fun k => oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))
        Sol.sigBlock.hsumm
      rw [show mixedPairL (embedSingleVecL α₀) Sol.sigBlock.vec = _ from heq]
      simp [mixedPairL_embedSingleVecL_oddTermVecL]
    rw [hsig, mul_zero, add_zero]
    exact singleSpinBoxesFast_nonneg hL hS h2 hDα α0 hh hhs_nn hm11 hm11C hδlo hδhi hds_eq
      hDw hDp hp0 hbound hcone_fn scalarBoxes eCutN De hDe hSc he0 Sol.epsBlock Sol.heps_ode x y
  · intro i x y
    rcases (Sol.blockE i).hunit with ⟨hℓ0, _⟩ | ⟨hℓ2, hev, hΔ⟩
    · have hgap : 3 ≤ Sol.ΔE i := Sol.gapE i hℓ0
      have hres : ∀ (ℓ : ℕ) (_ : ℓ = 0) (B : MixedEvenBlockDataL L hL ds de (Sol.ΔE i) ℓ),
          EvenDiagODE (Sol.ΔE i) ℓ (fun k => B.F.levelSum (2 * k)) →
          0 ≤ mixedPairL (embedSingleVecL α₀) (B.vec x y) := by
        rintro _ rfl B hode
        exact singleSpinBoxesFast_nonneg hL hS h2 hDα α0 hh hhs_nn hm11 hm11C hδlo hδhi hds_eq
          hDw hDp hp0 hbound hcone_fn scalarBoxes eCutN De hDe hSc (heCut3R.trans hgap) B hode x y
      exact hres (Sol.ℓE i) hℓ0 (Sol.blockE i) (Sol.hE_ode i)
    · obtain ⟨idx, hℓeq⟩ : ∃ idx, Sol.ℓE i = 2 * (idx + 1) := ⟨Sol.ℓE i / 2 - 1, by
        obtain ⟨m, hm⟩ := hev; omega⟩
      simp only [List.all_eq_true, List.mem_range] at hSpBoxes
      simp only [decide_eq_true_eq] at hSp
      by_cases hidx : idx < spinEvenSpins.length
      · have hsp := hSpBoxes idx hidx
        rw [← hℓeq] at hsp
        have hΔ0 : (((Sol.ℓE i + 1 : ℕ) : ℤ) : ℝ) / (1 : ℕ) ≤ Sol.ΔE i := by
          simp only [Nat.cast_one, div_one]; push_cast; exact hΔ
        exact singleSpinBoxesFast_nonneg hL hS h2 hDα α0 hh hhs_nn hm11 hm11C hδlo hδhi hds_eq
          hDw hDp hp0 hbound hcone_fn (spinEvenSpins.getD idx []) _ 1 (by decide) hsp hΔ0
          (Sol.blockE i) (Sol.hE_ode i) x y
      · have hcutR : (p0N : ℝ) ≤ ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
          exact_mod_cast hSp
        have hΔ_ge : ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
          have h1 : ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℝ) ≤ (Sol.ℓE i : ℝ) + 1 := by
            exact_mod_cast (show 2 * (spinEvenSpins.length + 1) + 1 ≤ Sol.ℓE i + 1 by omega)
          linarith
        have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Sol.ΔE i := by rw [div_le_iff₀ hDpR]; nlinarith
        refine (Sol.blockE i).pair_nonneg_of_diagODE (Sol.hE_ode i) (embedSingleVecL α₀) 0 x y
          (by simp) ?_
        intro k _
        rw [evenQuadL_embedSingleVecL]
        refine mul_nonneg (sq_nonneg x) ?_
        have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        have hℓR : (2 : ℝ) ≤ (Sol.ℓE i : ℝ) := by exact_mod_cast hℓ2
        have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤
            casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
          have h0 := casimir3d_ge_cone_lo_fk hDw hDp hp0 hbound (Sol.ΔE i)
            (Sol.ΔE i + 2 * (k : ℝ)) (by linarith)
          have hle : casimir3d (Sol.ΔE i) 0 ≤ casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
            unfold casimir3d; simp only [Nat.cast_zero]; nlinarith
          exact h0.trans hle
        have hC_hi : casimir3d (Sol.ΔE i) (Sol.ℓE i) ≤ 2 * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 := by
          unfold casimir3d; nlinarith
        exact hcone_fn (casimir3d (Sol.ΔE i) (Sol.ℓE i)) (Sol.ΔE i + 2 * (k : ℝ))
          (by linarith) hC_lo hC_hi
  · intro k
    obtain ⟨_, heq⟩ := mixedPairL_tsum (embedSingleVecL α₀)
      (fun n => (Sol.blockO k).F.rpCoeff n * radialPow (Sol.ΔO k + n) 0)
      (fun n => oddTermVecL L hL ds de (casimir3d (Sol.ΔO k) (Sol.ℓO k))
        ((-1) ^ (Sol.ℓO k + n)) (Sol.ΔO k + n)) (Sol.blockO k).hsumm
    rw [show mixedPairL (embedSingleVecL α₀) (Sol.blockO k).vec = _ from heq]
    simp [mixedPairL_embedSingleVecL_oddTermVecL]

end FastSingleCert

/-! ## E. Fast Split-Tail & Mode-Tiered Mixed-Correlator Verifier (`EvenFastBox`, `OddFastBox`) -/

section FastMixedCert

/-- Fast even-sector 2×2 PSD continuum box checker (`mode = 0, 1, 2` + split-tail `K_tm`). -/
def checkEvenBoxFast (S L : ℕ) (sqrt2I : SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (m11Col m12Col m22Col : WPolyI)
    (hsI hσI heI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : EvenFastBox) : Bool :=
  decide (0 < box.DΔ) && decide (box.loN ≤ box.hiN) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + 2 * (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  hsI.strict fun hsI => hσI.strict fun hσI => heI.strict fun heI =>
  (SInterval.ofRat S box.loN box.DΔ).strict fun Δ0I =>
  (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).strict fun hI =>
  (hI.mulFast S hI).strict fun h2I =>
  (SInterval.mk 0 (h2I.mulFast S hI).hi).strict fun h3I =>
  (SInterval.mk 0 (h2I.mulFast S h2I).hi).strict fun h4I =>
  (TM2.var S Δ0I).strict fun ΔTM =>
  (casimir3dTM2F S hI ΔTM ℓ).strict fun cTM =>
  (((ΔTM.subF (TM2.ofInt S 1)).mulFast S hI h3I h4I (ΔTM.subF (TM2.ofInt S 2))).smulInt
    ((ℓ * (ℓ + 1) : ℕ) : ℤ)).strict fun c4TM =>
  (Δ0I.addF ⟨0, hI.hi⟩).strict fun ΔI =>
  (cTM.rangeFast S hI).strict fun cI =>
  (c4TM.rangeFast S hI).strict fun c4I =>
  (SInterval.rhoHalf S sqrt2I).strict fun rhoI =>
  SInterval.strictList ((rhoI.mulFast S rhoI).powListF S box.K) fun rho2Pows =>
  let kt := min box.K_tm box.K
  match evenDiagODECoeffsSplit S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
  | (csTM, csTail, ok) =>
    if !ok then false
    else
      TM2.strictList csTM fun csTM =>
      SInterval.strictList csTail fun csTail =>
      TM2.strictList (TM2.powListF S hI cTM (L / 2)) fun cPows =>
      if box.mode == 0 then
        TM2.strictList (m11Col.collapseRevTM2 S L cPows) fun q11 =>
        TM2.strictList (m12Col.collapseRevTM2 S L cPows) fun q12 =>
        TM2.strictList (m22Col.collapseRevTM2 S L cPows) fun q22 =>
        SInterval.strictList (q11.map (TM2.rangeFast S hI)) fun q11I =>
        SInterval.strictList (q12.map (TM2.rangeFast S hI)) fun q12I =>
        SInterval.strictList (q22.map (TM2.rangeFast S hI)) fun q22I =>
        let h11 := (evenHeadTM2Fast_go S hI h3I h4I Δ0I q11 rho2Pows csTM kt TM2.zero).addRemF
          (evenRangeIFast_go S ΔI q11I rho2Pows csTail kt (box.K - kt) SInterval.zero)
        let h12 := (evenHeadTM2Fast_go S hI h3I h4I Δ0I q12 rho2Pows csTM kt TM2.zero).addRemF
          (evenRangeIFast_go S ΔI q12I rho2Pows csTail kt (box.K - kt) SInterval.zero)
        let h22 := (evenHeadTM2Fast_go S hI h3I h4I Δ0I q22 rho2Pows csTM kt TM2.zero).addRemF
          (evenRangeIFast_go S ΔI q22I rho2Pows csTail kt (box.K - kt) SInterval.zero)
        h11.strict fun h11 => h12.strict fun h12 => h22.strict fun h22 =>
          h11.isNonnegF S hI && h22.isNonnegF S hI &&
            ((h11.mulFast S hI h3I h4I h22).subF (h12.mulFast S hI h3I h4I h12)).isNonnegF S hI
      else if box.mode == 1 then
        SInterval.strictList (cI.powListF S (L / 2)) fun cPowsI =>
        SInterval.strictList (csTM.map (TM2.rangeFast S hI)) fun csHeadI =>
        let evalLin (W : WPolyC3) (WCol : WPolyI) (sqI : SInterval) : TM2 × TM2 × SInterval :=
          TM2.strictList (W.w0.collapseRevTM2 S L cPows) fun q0 =>
          TM2.strictList (W.w1.collapseRevTM2 S L cPows) fun q1 =>
          SInterval.strictList (W.w2.collapseRevI S L cPowsI) fun q2I =>
          SInterval.strictList (W.wrem.collapseRevI S L cPowsI) fun qrI =>
          SInterval.strictList (WCol.collapseRevI S L cPowsI) fun qColI =>
          let e0 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q0 rho2Pows csTM kt TM2.zero
          let e1 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q1 rho2Pows csTM kt TM2.zero
          let r2 := (evenRangeIFast_go S ΔI q2I rho2Pows csHeadI 0 kt SInterval.zero).mulFast S sqI
          let rr := evenRangeIFast_go S ΔI qrI rho2Pows csHeadI 0 kt SInterval.zero
          let rt := evenRangeIFast_go S ΔI qColI rho2Pows csTail kt (box.K - kt) SInterval.zero
          (e0, e1, (r2.addF rr).addF rt)
        match evalLin m11C3 m11Col (hsI.sqHalf S),
              evalLin m12C3 m12Col (hσI.sqHalf S),
              evalLin m22C3 m22Col (heI.sqHalf S) with
        | (a0, a1, arI), (b0, b1, brI), (c0, c1, crI) =>
          isNonnegLin2TM2 S hI hsI a0 a1 arI &&
          isNonnegLin2TM2 S hI heI c0 c1 crI &&
          (detLinFast S hI h3I h4I hsI.symHalf heI.symHalf hσI.symHalf
            a0 a1 b0 b1 c0 c1 arI brI crI).isNonnegBern S hI hsI heI
      else
        SInterval.strictList (cI.powListF S (L / 2)) fun cPowsI =>
        let evalFull (W : WPolyC3) (WCol : WPolyI) : TM2 × TM2 × TM2 × TM2 :=
          TM2.strictList (W.w0.collapseRevTM2 S L cPows) fun q0 =>
          TM2.strictList (W.w1.collapseRevTM2 S L cPows) fun q1 =>
          TM2.strictList (W.w2.collapseRevTM2 S L cPows) fun q2 =>
          TM2.strictList (W.wrem.collapseRevTM2 S L cPows) fun qr =>
          SInterval.strictList (WCol.collapseRevI S L cPowsI) fun qColI =>
          let e0 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q0 rho2Pows csTM kt TM2.zero
          let e1 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q1 rho2Pows csTM kt TM2.zero
          let e2 := evenHeadTM2Fast_go S hI h3I h4I Δ0I q2 rho2Pows csTM kt TM2.zero
          let er := (evenHeadTM2Fast_go S hI h3I h4I Δ0I qr rho2Pows csTM kt TM2.zero).addRemF
            (evenRangeIFast_go S ΔI qColI rho2Pows csTail kt (box.K - kt) SInterval.zero)
          (e0, e1, e2, er)
        match evalFull m11C3 m11Col, evalFull m12C3 m12Col, evalFull m22C3 m22Col with
        | (a0, a1, a2, ar), (b0, b1, b2, br), (c0, c1, c2, cr) =>
          (⟨a0, a1, TM2.zero, a2, TM2.zero, TM2.zero, ar⟩ : TM2Quad2).strict fun Q11 =>
          (⟨c0, TM2.zero, c1, TM2.zero, TM2.zero, c2, cr⟩ : TM2Quad2).strict fun Q22 =>
          (b1.divNat 2).strict fun b1h =>
          (b2.divNat 4).strict fun b2q =>
          (b2.divNat 2).strict fun b2h =>
          (⟨b0, b1h, b1h, b2q, b2h, b2q, br⟩ : TM2Quad2).strict fun Q12 =>
          ((Q11.mulF S hI hsI heI Q22).sub (Q12.mulF S hI hsI heI Q12)).strict fun detQ =>
            Q11.isNonnegBern S hI hsI heI && Q22.isNonnegBern S hI hsI heI &&
              detQ.isNonnegBern S hI hsI heI

/-- Box-chain checker for a single even spin `ℓ` using `checkEvenBoxFast`. -/
def checkEvenSpinBoxesFast (S L : ℕ) (sqrt2I : SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (m11Col m12Col m22Col : WPolyI)
    (hsI hσI heI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (curN : ℤ) (curD : ℕ) :
    List EvenFastBox → Bool
  | [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkEvenBoxFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI ℓ p0N Dp box &&
    checkEvenSpinBoxesFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp box.hiN box.DΔ rest

/-- All-even-spins fast continuum checker (`ℓ = 0, 2, …, 2*(n-1)`). -/
def checkEvenContinuumFast (S L : ℕ) (sqrt2I : SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (m11Col m12Col m22Col : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ)
    (evenSpins : List (List EvenFastBox)) : Bool :=
  let hsI := rectHalfI S sLoN sHiN Dr
  let hσI := SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)
  let heI := rectHalfI S eLoN eHiN Dr
  decide (p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range evenSpins.length).all fun idx =>
    let ℓ := 2 * idx
    let dMin : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    checkEvenSpinBoxesFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp dMin 1 (evenSpins.getD idx [])

private theorem psd2x2_nonneg {a b c x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : 0 ≤ a * c - b ^ 2) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb; nlinarith [sq_nonneg y]
  · have hmul : 0 ≤ a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
      have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
          (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
      rw [hid]; nlinarith [sq_nonneg (a * x + b * y), sq_nonneg y]
    exact nonneg_of_mul_nonneg_right hmul hpos

private theorem evenBoxFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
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
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    {ℓ : ℕ} {box : EvenFastBox}
    (hbox : checkEvenBoxFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp box = true)
    {Δ : ℝ} (hΔlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ)
    (hΔhi : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k))) (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  unfold checkEvenBoxFast at hbox
  simp only [Bool.and_eq_true, decide_eq_true_eq, SInterval.strict_eq, TM2.strict_eq,
    SInterval.strictList_eq, TM2.strictList_eq] at hbox
  rcases hbox with ⟨⟨⟨hDΔ, hlo_hi⟩, hcut⟩, hrest⟩
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set Δ0 : ℝ := (box.loN : ℝ) / (box.DΔ : ℝ)
  set h : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  set t : ℝ := Δ - Δ0
  have ht0 : 0 ≤ t := by dsimp only [t, Δ0]; linarith
  have ht1 : t ≤ h := by
    have : Δ0 + h = (box.hiN : ℝ) / (box.DΔ : ℝ) := by
      dsimp only [Δ0, h]; push_cast; field_simp [hDΔR.ne']; ring
    dsimp only [t]; linarith
  have hΔ_eq : Δ0 + t = Δ := by dsimp only [t]; ring
  set Δ0I := SInterval.ofRat S box.loN box.DΔ
  set hI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  set h2I := hI.mulFast S hI
  set h3I : SInterval := ⟨0, (h2I.mulFast S hI).hi⟩
  set h4I : SInterval := ⟨0, (h2I.mulFast S h2I).hi⟩
  set ΔTM := TM2.var S Δ0I
  set cTM := casimir3dTM2F S hI ΔTM ℓ
  set c4TM := ((ΔTM.subF (TM2.ofInt S 1)).mulFast S hI h3I h4I
    (ΔTM.subF (TM2.ofInt S 2))).smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ)
  set ΔI := Δ0I.addF ⟨0, hI.hi⟩
  set cI := cTM.rangeFast S hI
  set c4I := c4TM.rangeFast S hI
  set rhoI := SInterval.rhoHalf S sqrt2I
  set rho2Pows := (rhoI.mulFast S rhoI).powListF S box.K
  have hΔ0I : Δ0I.Mem S Δ0 := SInterval.mem_ofRat hS box.loN hDΔ
  have hhI : hI.Mem S h := SInterval.mem_ofRat hS (box.hiN - box.loN) hDΔ
  have hh3 : ∀ τ, 0 ≤ τ → τ ≤ h → h3I.Mem S (τ ^ 3) := fun τ h0 h1 => mem_h3I hS hhI h0 h1
  have hh4 : ∀ τ, 0 ≤ τ → τ ≤ h → h4I.Mem S (τ ^ 4) := fun τ h0 h1 => mem_h4I hS hhI h0 h1
  have hΔTM : ΔTM.Mem S h (fun τ => Δ0 + τ) := TM2.mem_var hS h hΔ0I
  have hcTM : cTM.Mem S h (fun τ => casimir3d (Δ0 + τ) ℓ) := casimir3dTM2F_mem hS hhI hΔTM ℓ
  have hc2TM : cTM.Mem S h (fun τ => 2 * diagODEC2 (Δ0 + τ) ℓ) := by
    convert hcTM using 1; ext τ; unfold diagODEC2; ring
  have hc4TM : c4TM.Mem S h (fun τ => diagODEC4 (Δ0 + τ) ℓ) := by
    dsimp only [c4TM]; simp only [TM2.subF_eq]
    have hm := TM2.mem_smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ)
      (TM2.mem_mulFast hS hhI hh3 hh4 (TM2.mem_sub hΔTM (TM2.mem_ofInt hS h 1))
        (TM2.mem_sub hΔTM (TM2.mem_ofInt hS h 2)))
    convert hm using 1; ext τ; unfold diagODEC4; push_cast; ring
  have hΔI_mem : ∀ τ, 0 ≤ τ → τ ≤ h → ΔI.Mem S (Δ0 + τ) := fun τ h0 h1 => by
    dsimp only [ΔI]; rw [SInterval.addF_eq]
    exact SInterval.mem_add hΔ0I ⟨by simp [h0], h1.trans hhI.2⟩
  have hcI_mem : ∀ τ, 0 ≤ τ → τ ≤ h → cI.Mem S (casimir3d (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    dsimp only [cI]; rw [TM2.rangeFast_eq]; exact TM2.mem_rangeF hS hhI hcTM h0 h1
  have hc2I_mem : ∀ τ, 0 ≤ τ → τ ≤ h → cI.Mem S (2 * diagODEC2 (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    convert hcI_mem τ h0 h1 using 1; unfold diagODEC2; ring
  have hc4I_mem : ∀ τ, 0 ≤ τ → τ ≤ h → c4I.Mem S (diagODEC4 (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    dsimp only [c4I]; rw [TM2.rangeFast_eq]; exact TM2.mem_rangeF hS hhI hc4TM h0 h1
  have hrho2 : (rhoI.mulFast S rhoI).Mem S (rhoCoord (1 / 2) ^ 2) := by
    rw [SInterval.mulFast_eq, sq]
    exact SInterval.mem_mulF hS (SInterval.mem_rhoHalf hS h2) (SInterval.mem_rhoHalf hS h2)
  have hrho2P : ∀ j < box.K, (rho2Pows.getD j SInterval.zero).Mem S
      (rhoCoord (1 / 2) ^ (2 * j)) := fun j hj => by
    have hsp := SInterval.powListF_spec hS hrho2 box.K
    have hm := hsp.2 j (by rw [hsp.1]; omega)
    simpa [pow_mul] using hm
  cases hsp : evenDiagODECoeffsSplit S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
  | mk csTM rest_sp =>
    rcases rest_sp with ⟨csTail, ok⟩
    rw [hsp] at hrest; cases ok
    · simp at hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
      have hode_m := evenDiagODECoeffsSplit_mem hS hhI hh3 hh4 ℓ box.K box.K_tm hΔTM hc2TM hc4TM
        hΔI_mem hc2I_mem hc4I_mem (by rw [hsp])
      rw [hsp] at hode_m
      set kt := min box.K_tm box.K
      have hktK : kt ≤ box.K := Nat.min_le_right _ _
      set S11 : ℝ → ℝ := fun τ => ∑ j ∈ Finset.range box.K,
        evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f11 (ds - s0) (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)
      set S12 : ℝ → ℝ := fun τ => ∑ j ∈ Finset.range box.K,
        evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f12 ((ds + de) / 2 - σ0) (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)
      set S22 : ℝ → ℝ := fun τ => ∑ j ∈ Finset.range box.K,
        evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f22 (de - e0) (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)
      have hpsd : 0 ≤ S11 t ∧ 0 ≤ S22 t ∧ 0 ≤ S11 t * S22 t - S12 t ^ 2 := by
        have hcPI : ∀ τ, 0 ≤ τ → τ ≤ h → ∀ i ≤ L / 2,
            ((cI.powListF S (L / 2)).getD i SInterval.zero).Mem S (casimir3d (Δ0 + τ) ℓ ^ i) :=
          fun τ h0 h1 i hi => by
            have hsp := SInterval.powListF_spec hS (hcI_mem τ h0 h1) (L / 2)
            exact hsp.2 i (by rw [hsp.1]; omega)
        have htailI : ∀ (WCol : WPolyI) (gC : ℝ → ℝ → ℝ), WPolyEncloses S L WCol gC →
            ∀ τ, 0 ≤ τ → τ ≤ h →
              (evenRangeIFast_go S ΔI (WCol.collapseRevI S L (cI.powListF S (L / 2)))
                rho2Pows csTail kt (box.K - kt) SInterval.zero).Mem S
              (∑ r ∈ Finset.range (box.K - kt),
                evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                  gC (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))) :=
          fun WCol gC hWC τ h0 h1 => by
            have hm := evenRangeIFast_go_mem hS (hΔI_mem τ h0 h1)
              (fun pI p hp => WPolyEncloses.hornerRevI_mem hS (hcPI τ h0 h1) hp hWC)
              (cF := fun j => evenDiagODECoeff (Δ0 + τ) ℓ j) kt (box.K - kt)
              (fun r hr => by
                have := hode_m.2 (kt + r) (by omega) (by omega) τ h0 h1
                simpa [Nat.add_sub_cancel_left] using this)
              (fun r hr => hrho2P (kt + r) (by omega)) SInterval.zero 0 (SInterval.mem_zero S)
            simpa using hm
        split_ifs at hrest with hm0 hm1
        · simp only [Bool.and_eq_true] at hrest
          rcases hrest with ⟨⟨h11ok, h22ok⟩, hdetok⟩
          have hcol : ∀ (WCol : WPolyI) (gC : ℝ → ℝ → ℝ), WPolyEncloses S L WCol gC →
              ((evenHeadTM2Fast_go S hI h3I h4I Δ0I
                  (WCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) rho2Pows csTM kt
                  TM2.zero).addRemF
                (evenRangeIFast_go S ΔI
                  ((WCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                    (TM2.rangeFast S hI))
                  rho2Pows csTail kt (box.K - kt) SInterval.zero)).Mem S h
                (fun τ => ∑ j ∈ Finset.range box.K,
                  evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                    gC (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) := fun WCol gC hWC => by
            have hh1 := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hWC ℓ kt hode_m.1
              (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
            have ht1' : ∀ τ, 0 ≤ τ → τ ≤ h →
                (evenRangeIFast_go S ΔI
                  ((WCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                    (TM2.rangeFast S hI))
                  rho2Pows csTail kt (box.K - kt) SInterval.zero).Mem S
                (∑ r ∈ Finset.range (box.K - kt),
                  evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                    gC (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))) :=
              fun τ h0 h1 => by
                have hm := evenRangeIFast_go_mem hS (hΔI_mem τ h0 h1)
                  (fun pI p hp => WPolyEncloses.hornerRangeRevTM2_mem hS hhI hp hWC hcTM h0 h1)
                  (cF := fun j => evenDiagODECoeff (Δ0 + τ) ℓ j) kt (box.K - kt)
                  (fun r hr => by
                    have := hode_m.2 (kt + r) (by omega) (by omega) τ h0 h1
                    simpa [Nat.add_sub_cancel_left] using this)
                  (fun r hr => hrho2P (kt + r) (by omega)) SInterval.zero 0 (SInterval.mem_zero S)
                simpa only [zero_add] using hm
            have hm := TM2.mem_addRemF hh1 ht1'
            convert hm using 1; ext τ; rw [zero_add, ← sum_range_split_kt _ box.K kt hktK]
          have h11m := hcol m11Col _ hm11C
          have h12m := hcol m12Col _ hm12C
          have h22m := hcol m22Col _ hm22C
          have hdetm := TM2.mem_sub (TM2.mem_mulFast hS hhI hh3 hh4 h11m h22m)
            (TM2.mem_mulFast hS hhI hh3 hh4 h12m h12m)
          rw [← TM2.subF_eq] at hdetm
          exact ⟨TM2.nonneg_of_isNonnegF hS hhI (ht0.trans ht1) h11m h11ok ht0 ht1,
            TM2.nonneg_of_isNonnegF hS hhI (ht0.trans ht1) h22m h22ok ht0 ht1, by
              have hdet := TM2.nonneg_of_isNonnegF hS hhI (ht0.trans ht1) hdetm hdetok ht0 ht1
              rw [← sq] at hdet; exact hdet⟩
        · simp only [Bool.and_eq_true] at hrest
          rcases hrest with ⟨⟨h11ok, h22ok⟩, hdetok⟩
          have hcsHI : ∀ τ, 0 ≤ τ → τ ≤ h → ∀ r < kt,
              ((csTM.map (TM2.rangeFast S hI)).getD r SInterval.zero).Mem S
                (evenDiagODECoeff (Δ0 + τ) ℓ (0 + r)) := fun τ h0 h1 r hr => by
            rw [list_map_rangeFast_getD, TM2.rangeFast_eq, zero_add]
            exact TM2.mem_rangeF hS hhI (hode_m.1 r hr) h0 h1
          have hevLin : ∀ (W : WPolyC3) (WCol : WPolyI) (hd : ℝ) (hdI : SInterval)
              (f : ℝ → ℝ → ℝ → ℝ) (dFixed : ℝ),
              hdI.Mem S hd → WPolyC3Encloses S L hd W f →
              WPolyEncloses S L WCol (fun C p => f dFixed C p) →
              ∃ g0 g1 : ℝ → ℝ,
                (evenHeadTM2Fast_go S hI h3I h4I Δ0I
                  (W.w0.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) rho2Pows csTM kt
                  TM2.zero).Mem S h g0 ∧
                (evenHeadTM2Fast_go S hI h3I h4I Δ0I
                  (W.w1.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) rho2Pows csTM kt
                  TM2.zero).Mem S h g1 ∧
                ∀ d τ, -hd ≤ d → d ≤ hd → 0 ≤ τ → τ ≤ h →
                  ((((evenRangeIFast_go S ΔI (W.w2.collapseRevI S L (cI.powListF S (L / 2)))
                      rho2Pows (csTM.map (TM2.rangeFast S hI)) 0 kt SInterval.zero).mulFast S
                      (hdI.sqHalf S)).addF
                    (evenRangeIFast_go S ΔI (W.wrem.collapseRevI S L (cI.powListF S (L / 2)))
                      rho2Pows (csTM.map (TM2.rangeFast S hI)) 0 kt SInterval.zero)).addF
                    (evenRangeIFast_go S ΔI (WCol.collapseRevI S L (cI.powListF S (L / 2)))
                      rho2Pows csTail kt (box.K - kt) SInterval.zero)).Mem S (
                    ((∑ j ∈ Finset.range kt,
                      evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                        f d (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
                     ∑ r ∈ Finset.range (box.K - kt),
                      evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                        f dFixed (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))) -
                    (g0 τ + d * g1 τ)) := fun W WCol hd hdI f dFixed hhd hW hWC => by
            rcases hW with ⟨f0, f1, f2, hw0, hw1, hw2, hwrem⟩
            refine ⟨_, _,
              evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw0 ℓ kt hode_m.1
                (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h),
              evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw1 ℓ kt hode_m.1
                (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h),
              fun d τ hd0 hd1 h0 h1 => ?_⟩
            simp only [SInterval.addF_eq, SInterval.mulFast_eq]
            have hr2 := evenRangeIFast_go_mem hS (hΔI_mem τ h0 h1)
              (fun pI p hp => WPolyEncloses.hornerRevI_mem hS (hcPI τ h0 h1) hp hw2)
              (cF := fun j => evenDiagODECoeff (Δ0 + τ) ℓ j) 0 kt (hcsHI τ h0 h1)
              (fun r hr => by simpa using hrho2P r (by omega))
              SInterval.zero 0 (SInterval.mem_zero S)
            have hrr := evenRangeIFast_go_mem hS (hΔI_mem τ h0 h1)
              (fun pI p hp => WPolyEncloses.hornerRevI_mem hS (hcPI τ h0 h1) hp (hwrem d hd0 hd1))
              (cF := fun j => evenDiagODECoeff (Δ0 + τ) ℓ j) 0 kt (hcsHI τ h0 h1)
              (fun r hr => by simpa using hrho2P r (by omega))
              SInterval.zero 0 (SInterval.mem_zero S)
            have hm := SInterval.mem_add
              (SInterval.mem_add (SInterval.mem_mulF hS hr2 (SInterval.mem_sqHalf hS hhd hd0 hd1))
                hrr)
              (htailI WCol _ hWC τ h0 h1)
            convert hm using 1
            simp only [zero_add, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
            rw [show ∀ a b c : ℝ, a + b - c = (a - c) + b by intros; ring]
            congr 1; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          obtain ⟨fa0, fa1, ha0, ha1, har⟩ :=
            hevLin m11C3 m11Col hs hsI f11 (ds - s0) hhs hm11 hm11C
          obtain ⟨fb0, fb1, hb0, hb1, hbr⟩ :=
            hevLin m12C3 m12Col ((hs + he) / 2) hσI f12 ((ds + de) / 2 - σ0) hhσ hm12 hm12C
          obtain ⟨fc0, fc1, hc0, hc1, hcr⟩ :=
            hevLin m22C3 m22Col he heI f22 (de - e0) hhe hm22 hm22C
          have hp11 :=
            nonneg_of_isNonnegLin2TM2 hS hhI hhs hhs_nn ha0 ha1 har h11ok hδs0 hδs1 ht0 ht1
          have hp22 :=
            nonneg_of_isNonnegLin2TM2 hS hhI hhe hhe_nn hc0 hc1 hcr h22ok hδe0 hδe1 ht0 ht1
          have hdetM := detLinFast_mem hS hhI hh3 hh4
            (fun ts h0 h1 => SInterval.mem_symHalf hS hhs h0 h1)
            (fun te h0 h1 => SInterval.mem_symHalf hS hhe h0 h1)
            (fun ts te h0 h1 h2 h3 => SInterval.mem_symHalf hS hhσ (by linarith) (by linarith))
            ha0 ha1 hb0 hb1 hc0 hc1
            (fun ts te τ hts0 hts1 _ _ h0 h1 => har ts τ hts0 hts1 h0 h1)
            (fun ts te τ hts0 hts1 hte0 hte1 h0 h1 =>
              hbr ((ts + te) / 2) τ (by linarith) (by linarith) h0 h1)
            (fun ts te τ _ _ hte0 hte1 h0 h1 => hcr te τ hte0 hte1 h0 h1)
          have hpDet := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhs hhe hhs_nn hhe_nn hdetM hdetok
            hδs0 hδs1 hδe0 hδe1 ht0 ht1
          rw [← sum_range_split_kt _ box.K kt hktK] at hp11 hp22
          have h11_eq : (∑ j ∈ Finset.range kt,
              evenDiagODECoeff (Δ0 + t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                f11 (ds - s0) (casimir3d (Δ0 + t) ℓ) (Δ0 + t + 2 * j)) +
              ∑ r ∈ Finset.range (box.K - kt),
                evenDiagODECoeff (Δ0 + t) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                  f11 (ds - s0) (casimir3d (Δ0 + t) ℓ) (Δ0 + t + 2 * ((kt + r : ℕ) : ℝ)) = S11 t :=
            (sum_range_split_kt _ box.K kt hktK).symm
          have h22_eq : (∑ j ∈ Finset.range kt,
              evenDiagODECoeff (Δ0 + t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                f22 (de - e0) (casimir3d (Δ0 + t) ℓ) (Δ0 + t + 2 * j)) +
              ∑ r ∈ Finset.range (box.K - kt),
                evenDiagODECoeff (Δ0 + t) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                  f22 (de - e0) (casimir3d (Δ0 + t) ℓ) (Δ0 + t + 2 * ((kt + r : ℕ) : ℝ)) = S22 t :=
            (sum_range_split_kt _ box.K kt hktK).symm
          have h12_eq : (∑ j ∈ Finset.range kt,
              evenDiagODECoeff (Δ0 + t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                f12 ((ds - s0 + (de - e0)) / 2) (casimir3d (Δ0 + t) ℓ) (Δ0 + t + 2 * j)) +
              ∑ r ∈ Finset.range (box.K - kt),
                evenDiagODECoeff (Δ0 + t) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                  f12 ((ds + de) / 2 - σ0) (casimir3d (Δ0 + t) ℓ)
                    (Δ0 + t + 2 * ((kt + r : ℕ) : ℝ)) =
              S12 t := by
            rw [← hσ_eq]; exact (sum_range_split_kt _ box.K kt hktK).symm
          rw [h11_eq, h22_eq, h12_eq] at hpDet
          exact ⟨hp11, hp22, hpDet⟩
        · simp only [Bool.and_eq_true, TM2Quad2.strict_eq] at hrest
          rcases hrest with ⟨⟨h11ok, h22ok⟩, hdetok⟩
          have hevFull : ∀ (W : WPolyC3) (WCol : WPolyI) (hd : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (dFixed : ℝ),
              WPolyC3Encloses S L hd W f → WPolyEncloses S L WCol (fun C p => f dFixed C p) →
              ∃ g0 g1 g2 : ℝ → ℝ,
                (evenHeadTM2Fast_go S hI h3I h4I Δ0I
                  (W.w0.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) rho2Pows csTM kt
                  TM2.zero).Mem S h g0 ∧
                (evenHeadTM2Fast_go S hI h3I h4I Δ0I
                  (W.w1.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) rho2Pows csTM kt
                  TM2.zero).Mem S h g1 ∧
                (evenHeadTM2Fast_go S hI h3I h4I Δ0I
                  (W.w2.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) rho2Pows csTM kt
                  TM2.zero).Mem S h g2 ∧
                ∀ d, -hd ≤ d → d ≤ hd →
                  ((evenHeadTM2Fast_go S hI h3I h4I Δ0I
                      (W.wrem.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) rho2Pows csTM kt
                      TM2.zero).addRemF
                    (evenRangeIFast_go S ΔI (WCol.collapseRevI S L (cI.powListF S (L / 2)))
                      rho2Pows csTail kt (box.K - kt) SInterval.zero)).Mem S h (fun τ =>
                    ((∑ j ∈ Finset.range kt,
                      evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                        f d (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
                     ∑ r ∈ Finset.range (box.K - kt),
                      evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                        f dFixed (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))) -
                    (g0 τ + d * g1 τ + d ^ 2 * g2 τ)) := fun W WCol hd f dFixed hW hWC => by
            rcases hW with ⟨f0, f1, f2, hw0, hw1, hw2, hwrem⟩
            refine ⟨_, _, _,
              evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw0 ℓ kt hode_m.1
                (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h),
              evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw1 ℓ kt hode_m.1
                (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h),
              evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hw2 ℓ kt hode_m.1
                (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h),
              fun d hd0 hd1 => ?_⟩
            have hrm := evenHeadTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM (hwrem d hd0 hd1) ℓ kt
              hode_m.1 (fun j hj => hrho2P j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
            have hm := TM2.mem_addRemF hrm (htailI WCol _ hWC)
            convert hm using 1; ext τ
            simp only [zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
            rw [show ∀ a b c : ℝ, a + b - c = (a - c) + b by intros; ring]
            congr 1; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          obtain ⟨fa0, fa1, fa2, ha0, ha1, ha2, har⟩ :=
            hevFull m11C3 m11Col hs f11 (ds - s0) hm11 hm11C
          obtain ⟨fb0, fb1, fb2, hb0, hb1, hb2, hbr⟩ :=
            hevFull m12C3 m12Col ((hs + he) / 2) f12 ((ds + de) / 2 - σ0) hm12 hm12C
          obtain ⟨fc0, fc1, fc2, hc0, hc1, hc2, hcr⟩ :=
            hevFull m22C3 m22Col he f22 (de - e0) hm22 hm22C
          set F11 : ℝ → ℝ → ℝ → ℝ := fun ts _ τ =>
            (∑ j ∈ Finset.range kt, evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
              f11 ts (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
            ∑ r ∈ Finset.range (box.K - kt),
              evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                f11 (ds - s0) (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))
          set F12 : ℝ → ℝ → ℝ → ℝ := fun ts te τ =>
            (∑ j ∈ Finset.range kt, evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
              f12 ((ts + te) / 2) (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
            ∑ r ∈ Finset.range (box.K - kt),
              evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                f12 ((ds + de) / 2 - σ0) (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))
          set F22 : ℝ → ℝ → ℝ → ℝ := fun _ te τ =>
            (∑ j ∈ Finset.range kt, evenDiagODECoeff (Δ0 + τ) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
              f22 te (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * j)) +
            ∑ r ∈ Finset.range (box.K - kt),
              evenDiagODECoeff (Δ0 + τ) ℓ (kt + r) * rhoCoord (1 / 2) ^ (2 * (kt + r)) *
                f22 (de - e0) (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + 2 * ((kt + r : ℕ) : ℝ))
          have hQ11 : (TM2Quad2.mk _ _ TM2.zero _ TM2.zero TM2.zero _).Mem S hs he h F11 :=
            ⟨fa0, fa1, fun _ => 0, fa2, fun _ => 0, fun _ => 0, ha0, ha1, TM2.mem_zero S h, ha2,
              TM2.mem_zero S h, TM2.mem_zero S h, fun ts _ hts0 hts1 _ _ => by
                convert har ts hts0 hts1 using 1; ext τ; dsimp only [F11]; ring⟩
          have hQ22 : (TM2Quad2.mk _ TM2.zero _ TM2.zero TM2.zero _ _).Mem S hs he h F22 :=
            ⟨fc0, fun _ => 0, fc1, fun _ => 0, fun _ => 0, fc2, hc0, TM2.mem_zero S h, hc1,
              TM2.mem_zero S h, TM2.mem_zero S h, hc2, fun _ te _ _ hte0 hte1 => by
                convert hcr te hte0 hte1 using 1; ext τ; dsimp only [F22]; ring⟩
          have hQ12 : (TM2Quad2.mk _ _ _ _ _ _ _).Mem S hs he h F12 :=
            ⟨fb0, fun τ => fb1 τ / 2, fun τ => fb1 τ / 2, fun τ => fb2 τ / 4, fun τ => fb2 τ / 2,
              fun τ => fb2 τ / 4, hb0,
              by simpa using TM2.mem_divNat hS hb1 (by decide : 0 < 2),
              by simpa using TM2.mem_divNat hS hb1 (by decide : 0 < 2),
              by simpa using TM2.mem_divNat hS hb2 (by decide : 0 < 4),
              by simpa using TM2.mem_divNat hS hb2 (by decide : 0 < 2),
              by simpa using TM2.mem_divNat hS hb2 (by decide : 0 < 4),
              fun ts te hts0 hts1 hte0 hte1 => by
                convert hbr ((ts + te) / 2) (by linarith) (by linarith) using 1
                ext τ; dsimp only [F12]; ring⟩
          have hdetM := TM2Quad2.mem_sub (TM2Quad2.mem_mulF hS hhI hhs hhe hQ11 hQ22)
            (TM2Quad2.mem_mulF hS hhI hhs hhe hQ12 hQ12)
          have hp11 := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhs hhe hhs_nn hhe_nn hQ11 h11ok
            hδs0 hδs1 hδe0 hδe1 ht0 ht1
          have hp22 := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhs hhe hhs_nn hhe_nn hQ22 h22ok
            hδs0 hδs1 hδe0 hδe1 ht0 ht1
          have hpDet := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhs hhe hhs_nn hhe_nn hdetM hdetok
            hδs0 hδs1 hδe0 hδe1 ht0 ht1
          have h11_eq : F11 (ds - s0) (de - e0) t = S11 t :=
            (sum_range_split_kt _ box.K kt hktK).symm
          have h22_eq : F22 (ds - s0) (de - e0) t = S22 t :=
            (sum_range_split_kt _ box.K kt hktK).symm
          have h12_eq : F12 (ds - s0) (de - e0) t = S12 t := by
            dsimp only [F12]; rw [← hσ_eq]; exact (sum_range_split_kt _ box.K kt hktK).symm
          rw [h11_eq] at hp11 hpDet; rw [h22_eq] at hp22 hpDet; rw [h12_eq] at hpDet
          exact ⟨hp11, hp22, by simpa [sq] using hpDet⟩
      refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) box.K x y ?_ ?_
      · refine nonneg_of_mul_nonneg_right ?_ hDαR
        rw [Finset.mul_sum]
        have hsum : ∑ j ∈ Finset.range box.K,
            (Dα : ℝ) * (evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
              evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ) (Δ + 2 * j) x y) =
            S11 t * x ^ 2 + 2 * S12 t * x * y + S22 t * y ^ 2 := by
          dsimp only [S11, S12, S22]; rw [hΔ_eq]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hq := hquad (casimir3d Δ ℓ) (Δ + 2 * j) x y
          calc (Dα : ℝ) * (evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ) (Δ + 2 * j) x y)
              = evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                ((Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de
                  (casimir3d Δ ℓ) (Δ + 2 * j) x y) := by ring
            _ = _ := by rw [hq]; ring
        rw [hsum]; exact psd2x2_nonneg hpsd.1 hpsd.2.1 hpsd.2.2
      · intro k hk
        have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
            ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcut
        have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by
          have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h1 : (p0N : ℝ) / (Dp : ℝ) ≤ (box.loN : ℝ) / (box.DΔ : ℝ) + 2 * (box.K : ℝ) := by
            rw [div_le_iff₀ hDpR]
            have : ((box.loN : ℝ) / (box.DΔ : ℝ) + 2 * (box.K : ℝ)) * (Dp : ℝ) =
                (((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ)) / (box.DΔ : ℝ) := by
              field_simp [hDΔR.ne']
            rw [this, le_div_iff₀ hDΔR]; exact hcutR
          linarith
        have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
          have h0 := casimir3d_ge_cone_lo_fk hDw hDp hp0 hbound Δ (Δ + 2 * (k : ℝ)) hp_ge
          have hle : casimir3d Δ 0 ≤ casimir3d Δ ℓ := by
            unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
          exact h0.trans hle
        have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
          have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
          rcases B.hunit with ⟨rfl, hΔ⟩ | ⟨hℓ2, _, hΔ⟩
          · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith
          · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
            unfold casimir3d; nlinarith
        exact hcone (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_ge hC_lo hC_hi x y

theorem evenSpinBoxesBiFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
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
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    {ℓ : ℕ} (boxes : List EvenFastBox) :
    ∀ (curN : ℤ) (curD : ℕ), 0 < curD →
      checkEvenSpinBoxesFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
        ℓ p0N Dp curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) → ∀ x y : ℝ,
        0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ hΔ B hode x y
    unfold checkEvenSpinBoxesFast at hok; simp only [decide_eq_true_eq] at hok
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have h1 : (p0N : ℝ) / (Dp : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
        rw [div_le_div_iff₀ hDpR hcurDR]; exact_mod_cast hok
      exact h1.trans hΔ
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
  | cons box rest ih =>
    intro curN curD hcurD hok Δ hΔ B hode x y
    unfold checkEvenSpinBoxesFast at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    have hlo_le : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
      rw [div_le_div_iff₀ hDΔR hcurDR]; exact_mod_cast hlink
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · exact evenBoxFast_nonneg hL hS h2 hDα αList hhs hhσ hhe hhs_nn hhe_nn hm11 hm12 hm22
        hδs0 hδs1 hδe0 hδe1 hσ_eq hm11C hm12C hm22C hquad hDw hDp hp0 hbound hcone hbox
        (hlo_le.trans hΔ) hle B hode x y
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hle) B hode x y

/-- Fast odd continuum box specification with split-tail depth `K_tm`, `mode` (`0` collapsed
direct, `1` linear-Q2 direct, `2` full-Q2 direct, `3` collapsed `(U, V)` pole, `4` linear-Q2
`(U, V)` pole, `5` full-Q2 `(U, V)` pole), and `isPole`. -/
structure OddFastBox where
  loN : ℤ
  hiN : ℤ
  DΔ : ℕ
  K : ℕ
  K_tm : ℕ
  mode : ℕ
  isPole : Bool
  deriving Repr

/-- Evaluates the collapsed `TM2` odd head sum `k = 0..kt-1` (`mode = 0, 3`). -/
def oddHeadColTM2Fast_go (S : ℕ) (hI h3I h4I Δ0I : SInterval) (ℓ : ℕ)
    (qPRev qNRev : List TM2) (rhoPows : List SInterval) (csTM : List TM2) : ℕ → TM2 → TM2
  | 0, acc => acc
  | k' + 1, acc =>
    let w := (csTM.getD k' TM2.zero).smulIFast S (rhoPows.getD k' SInterval.zero)
    (Δ0I.addF (SInterval.ofInt S (k' : ℤ))).strict fun p0I =>
    (p0I.addF ⟨0, hI.hi⟩).strict fun pRng =>
    let v := if (ℓ + k') % 2 = 0 then
        TM2.hornerLinFast_go S h3I p0I pRng qPRev TM2.zero
      else
        TM2.hornerLinFast_go S h3I p0I pRng qNRev TM2.zero
    (acc.addF (w.mulFast S hI h3I h4I v)).strict fun acc' =>
      oddHeadColTM2Fast_go S hI h3I h4I Δ0I ℓ qPRev qNRev rhoPows csTM k' acc'

private theorem oddHeadColTM2Fast_go_mem {S L : ℕ} (hS : 0 < S) {Δ0 h : ℝ}
    {hI h3I h4I Δ0I : SInterval} (hh : hI.Mem S h)
    (hh3 : ∀ t, 0 ≤ t → t ≤ h → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ h → h4I.Mem S (t ^ 4))
    (hΔ0 : Δ0I.Mem S Δ0)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S h cFun)
    {pPosCol pNegCol : WPolyI} {fPos fNeg : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L pPosCol fPos) (hN : WPolyEncloses S L pNegCol fNeg)
    {csTM : List TM2} {rhoPows : List SInterval} {cCoeff : ℝ → ℕ → ℝ} (ℓ : ℕ) :
    ∀ (k : ℕ),
      (∀ j < k, (csTM.getD j TM2.zero).Mem S h (fun t => cCoeff t j)) →
      (∀ j < k, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j)) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (oddHeadColTM2Fast_go S hI h3I h4I Δ0I ℓ
        (pPosCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2)))
        (pNegCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2)))
        rhoPows csTM k acc).Mem S h
        (fun t => g t + ∑ j ∈ Finset.range k,
          cCoeff t j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then fPos (cFun t) (Δ0 + t + (j : ℝ))
             else fNeg (cFun t) (Δ0 + t + (j : ℝ)))) := by
  intro k
  induction k with
  | zero => intro _ _ acc g hacc; simpa [oddHeadColTM2Fast_go] using hacc
  | succ k' ih =>
    intro hcs hrho acc g hacc
    unfold oddHeadColTM2Fast_go
    simp only [SInterval.strict_eq, TM2.strict_eq, TM2.addF_eq, TM2.smulIFast_eq]
    have hw := TM2.mem_smulIF hS (hrho k' (Nat.lt_succ_self k')) (hcs k' (Nat.lt_succ_self k'))
    have hp0 : (Δ0I.addF (SInterval.ofInt S (k' : ℤ))).Mem S (Δ0 + (k' : ℝ)) := by
      rw [SInterval.addF_eq]; simpa using SInterval.mem_add hΔ0 (SInterval.mem_ofInt hS (k' : ℤ))
    have hpRng : ∀ t, 0 ≤ t → t ≤ h →
        ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩).Mem S ((Δ0 + (k' : ℝ)) + t) :=
      fun t ht0 ht1 => by
        rw [SInterval.addF_eq]; exact SInterval.mem_add hp0 ⟨by simp [ht0], ht1.trans hh.2⟩
    have hv : (if (ℓ + k') % 2 = 0 then
        TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
          ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
          (pPosCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) TM2.zero
      else
        TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
          ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
          (pNegCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))) TM2.zero).Mem S h
        (fun t => if (ℓ + k') % 2 = 0 then fPos (cFun t) ((Δ0 + (k' : ℝ)) + t)
          else fNeg (cFun t) ((Δ0 + (k' : ℝ)) + t)) := by
      split_ifs
      · exact WPolyEncloses.hornerLinFast_mem hS hh hh3 hp0 hpRng hP hc
      · exact WPolyEncloses.hornerLinFast_mem hS hh hh3 hp0 hpRng hN hc
    have hacc' := TM2.mem_add hacc (TM2.mem_mulFast hS hh hh3 hh4 hw hv)
    have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
    convert hres using 1
    ext t; rw [Finset.sum_range_succ]
    have hadd : Δ0 + (k' : ℝ) + t = Δ0 + t + (k' : ℝ) := by ring
    rw [hadd]; ring

/-- Pure-`SInterval` odd tail sum `k = base..base+rem-1`. -/
def oddTailIFast_go (S : ℕ) (ΔI : SInterval) (ℓ : ℕ) (qPI qNI : List SInterval)
    (rhoPows csTail : List SInterval) (base : ℕ) : ℕ → SInterval → SInterval
  | 0, acc => acc
  | r' + 1, acc =>
    let j := base + r'
    let w := (csTail.getD r' SInterval.zero).mulFast S (rhoPows.getD j SInterval.zero)
    let pI := ΔI.addF (SInterval.ofInt S (j : ℤ))
    let v := if (ℓ + j) % 2 = 0 then SInterval.hornerFast_go S pI qPI SInterval.zero
      else SInterval.hornerFast_go S pI qNI SInterval.zero
    (acc.addF (w.mulFast S v)).strict fun acc' =>
      oddTailIFast_go S ΔI ℓ qPI qNI rhoPows csTail base r' acc'

private theorem oddTailIFast_go_mem {S : ℕ} (hS : 0 < S) {Δ : ℝ} {ΔI : SInterval} (hΔ : ΔI.Mem S Δ)
    {qPI qNI : List SInterval} {valP valN : ℝ → ℝ}
    (hqP : ∀ pI p, pI.Mem S p → (SInterval.hornerFast_go S pI qPI SInterval.zero).Mem S (valP p))
    (hqN : ∀ pI p, pI.Mem S p → (SInterval.hornerFast_go S pI qNI SInterval.zero).Mem S (valN p))
    {rhoPows csTail : List SInterval} {cF : ℕ → ℝ} (ℓ base : ℕ) :
    ∀ (rem : ℕ),
      (∀ r < rem, (csTail.getD r SInterval.zero).Mem S (cF (base + r))) →
      (∀ r < rem, (rhoPows.getD (base + r) SInterval.zero).Mem S
        (rhoCoord (1 / 2) ^ (base + r))) →
      ∀ (acc : SInterval) (g : ℝ), acc.Mem S g →
      (oddTailIFast_go S ΔI ℓ qPI qNI rhoPows csTail base rem acc).Mem S
        (g + ∑ r ∈ Finset.range rem,
          cF (base + r) * rhoCoord (1 / 2) ^ (base + r) *
            (if (ℓ + (base + r)) % 2 = 0 then valP (Δ + ((base + r : ℕ) : ℝ))
             else valN (Δ + ((base + r : ℕ) : ℝ)))) := by
  intro rem
  induction rem with
  | zero => intro _ _ acc g hacc; simpa [oddTailIFast_go] using hacc
  | succ r' ih =>
    intro hcs hrho acc g hacc
    unfold oddTailIFast_go
    rw [SInterval.strict_eq, SInterval.addF_eq, SInterval.mulFast_eq, SInterval.mulFast_eq]
    have hw := SInterval.mem_mulF hS (hcs r' (Nat.lt_succ_self r')) (hrho r' (Nat.lt_succ_self r'))
    have hpI : (ΔI.addF (SInterval.ofInt S ((base + r' : ℕ) : ℤ))).Mem S
        (Δ + ((base + r' : ℕ) : ℝ)) := by
      rw [SInterval.addF_eq]
      simpa using SInterval.mem_add hΔ (SInterval.mem_ofInt hS ((base + r' : ℕ) : ℤ))
    have hv : (if (ℓ + (base + r')) % 2 = 0 then
        SInterval.hornerFast_go S (ΔI.addF (SInterval.ofInt S ((base + r' : ℕ) : ℤ))) qPI
          SInterval.zero
      else
        SInterval.hornerFast_go S (ΔI.addF (SInterval.ofInt S ((base + r' : ℕ) : ℤ))) qNI
          SInterval.zero).Mem S
        (if (ℓ + (base + r')) % 2 = 0 then valP (Δ + ((base + r' : ℕ) : ℝ))
         else valN (Δ + ((base + r' : ℕ) : ℝ))) := by
      split_ifs
      · exact hqP _ _ hpI
      · exact hqN _ _ hpI
    have hacc' := SInterval.mem_add hacc (SInterval.mem_mulF hS hw hv)
    have hres := ih (fun r hr => hcs r (Nat.lt_succ_of_lt hr))
      (fun r hr => hrho r (Nat.lt_succ_of_lt hr)) _ _ hacc'
    convert hres using 1
    rw [Finset.sum_range_succ]; ring

/-- 6-mul `TM2Lin × (linear-in-(ts,te) + SInterval rem)` product into `TM2Quad2`
(`OddFastBox` `mode = 1, 4`). -/
def tm2LinMulLinFast (S : ℕ) (hI h3I h4I hsSym heSym hδSym : SInterval)
    (W : TM2Lin) (v00 vs ve : TM2) (vRemI : SInterval) : TM2Quad2 :=
  W.strict fun W => v00.strict fun v00 => vs.strict fun vs => ve.strict fun ve =>
  vRemI.strict fun vRemI =>
    let m (x y : TM2) : TM2 := x.mulFast S hI h3I h4I y
    (m W.a1 v00).strict fun u1v0 =>
    (m W.a1 vs).strict fun u1vs =>
    (m W.a1 ve).strict fun u1ve =>
    let c0 := m W.a0 v00
    let cs := (m W.a0 vs).subF u1v0
    let ce := (m W.a0 ve).addF u1v0
    let css := u1vs.negF
    let cse := u1vs.subF u1ve
    let cee := u1ve
    let uLinRng := (W.a0.rangeFast S hI).addF ((W.a1.rangeFast S hI).mulFast S hδSym)
    let vFullRng := (((v00.rangeFast S hI).addF ((vs.rangeFast S hI).mulFast S hsSym)).addF
      ((ve.rangeFast S hI).mulFast S heSym)).addF vRemI
    let remI := (uLinRng.mulFast S vRemI).addF ((W.rem.rangeFast S hI).mulFast S vFullRng)
    (⟨c0, cs, ce, css, cse, cee, TM2.ofRem remI⟩ : TM2Quad2).strict fun r => r

private theorem tm2LinMulLinFast_mem {S : ℕ} (hS : 0 < S) {hs he hD : ℝ}
    {hI h3I h4I hsSym heSym hδSym : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    {W : TM2Lin} {wF : ℝ → ℝ → ℝ} (hW : W.Mem S (hs + he) hD wF)
    {v00 vs ve : TM2} {vRemI : SInterval} {f00 fs fe : ℝ → ℝ} {vF : ℝ → ℝ → ℝ → ℝ}
    (hv00 : v00.Mem S hD f00) (hvs : vs.Mem S hD fs) (hve : ve.Mem S hD fe)
    (hvrem : ∀ ts te t, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → 0 ≤ t → t ≤ hD →
      vRemI.Mem S (vF ts te t - (f00 t + ts * fs t + te * fe t))) :
    (tm2LinMulLinFast S hI h3I h4I hsSym heSym hδSym W v00 vs ve vRemI).Mem S hs he hD
      (fun ts te t => wF (te - ts) t * vF ts te t) := by
  unfold tm2LinMulLinFast
  simp only [TM2Lin.strict_eq, TM2.strict_eq, SInterval.strict_eq, TM2Quad2.strict_eq,
    TM2.addF_eq, TM2.subF_eq, TM2.negF_eq]
  rcases hW with ⟨u0, u1, hu0, hu1, hure⟩
  have hu1v0 := TM2.mem_mulFast hS hhD hh3 hh4 hu1 hv00
  have hu1vs := TM2.mem_mulFast hS hhD hh3 hh4 hu1 hvs
  have hu1ve := TM2.mem_mulFast hS hhD hh3 hh4 hu1 hve
  refine ⟨fun t => u0 t * f00 t,
    fun t => u0 t * fs t - u1 t * f00 t,
    fun t => u0 t * fe t + u1 t * f00 t,
    fun t => -(u1 t * fs t),
    fun t => u1 t * fs t - u1 t * fe t,
    fun t => u1 t * fe t,
    TM2.mem_mulFast hS hhD hh3 hh4 hu0 hv00,
    TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 hu0 hvs) hu1v0,
    TM2.mem_add (TM2.mem_mulFast hS hhD hh3 hh4 hu0 hve) hu1v0,
    TM2.mem_neg hu1vs, TM2.mem_sub hu1vs hu1ve, hu1ve,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  refine TM2.mem_ofRem fun t ht0 ht1 => ?_
  have hδ0 : -(hs + he) ≤ te - ts := by linarith
  have hδ1 : te - ts ≤ hs + he := by linarith
  simp only [SInterval.addF_eq, SInterval.mulFast_eq, TM2.rangeFast_eq]
  have huLin := SInterval.mem_add (TM2.mem_rangeF hS hhD hu0 ht0 ht1)
    (SInterval.mem_mulF hS (TM2.mem_rangeF hS hhD hu1 ht0 ht1) (hhδSym (te - ts) hδ0 hδ1))
  have hvR := hvrem ts te t hts0 hts1 hte0 hte1 ht0 ht1
  have hvFull : ((((v00.rangeF S hI).add ((vs.rangeF S hI).mulF S hsSym)).add
      ((ve.rangeF S hI).mulF S heSym)).add vRemI).Mem S (vF ts te t) := by
    have hm := SInterval.mem_add
      (SInterval.mem_add
        (SInterval.mem_add (TM2.mem_rangeF hS hhD hv00 ht0 ht1)
          (SInterval.mem_mulF hS (TM2.mem_rangeF hS hhD hvs ht0 ht1) (hhsSym ts hts0 hts1)))
        (SInterval.mem_mulF hS (TM2.mem_rangeF hS hhD hve ht0 ht1) (hheSym te hte0 hte1))) hvR
    convert hm using 1; ring
  have hm := SInterval.mem_add (SInterval.mem_mulF hS huLin hvR)
    (SInterval.mem_mulF hS (TM2.mem_rangeF hS hhD (hure (te - ts) hδ0 hδ1) ht0 ht1) hvFull)
  convert hm using 1; ring

/-- Fast linear-`Q2` odd head loop (`k = 0..kt-1`, `mode = 1, 4`). -/
def oddHeadLinFast_go (S : ℕ) (hI h3I h4I Δ0I ΔI hsSym heSym hs2I hseSym he2I hδSym : SInterval)
    (ℓ : ℕ)
    (qP0 qPs qPe : List TM2) (qPssI qPseI qPeeI qPrI : List SInterval)
    (qN0 qNs qNe : List TM2) (qNssI qNseI qNeeI qNrI : List SInterval)
    (rhoPows : List SInterval) (cs : List TM2Lin) : ℕ → TM2Quad2 → TM2Quad2
  | 0, acc => acc
  | k' + 1, acc =>
    let w := (cs.getD k' TM2Lin.zero).smulIFast S (rhoPows.getD k' SInterval.zero)
    (Δ0I.addF (SInterval.ofInt S (k' : ℤ))).strict fun p0I =>
    (p0I.addF ⟨0, hI.hi⟩).strict fun pRng =>
    (ΔI.addF (SInterval.ofInt S (k' : ℤ))).strict fun pI =>
    let term := if (ℓ + k') % 2 = 0 then
      let v0 := TM2.hornerLinFast_go S h3I p0I pRng qP0 TM2.zero
      let vs := TM2.hornerLinFast_go S h3I p0I pRng qPs TM2.zero
      let ve := TM2.hornerLinFast_go S h3I p0I pRng qPe TM2.zero
      let rI := (((SInterval.hornerFast_go S pI qPssI SInterval.zero).mulFast S hs2I).addF
        ((SInterval.hornerFast_go S pI qPseI SInterval.zero).mulFast S hseSym)).addF
        (((SInterval.hornerFast_go S pI qPeeI SInterval.zero).mulFast S he2I).addF
          (SInterval.hornerFast_go S pI qPrI SInterval.zero))
      tm2LinMulLinFast S hI h3I h4I hsSym heSym hδSym w v0 vs ve rI
    else
      let v0 := TM2.hornerLinFast_go S h3I p0I pRng qN0 TM2.zero
      let vs := TM2.hornerLinFast_go S h3I p0I pRng qNs TM2.zero
      let ve := TM2.hornerLinFast_go S h3I p0I pRng qNe TM2.zero
      let rI := (((SInterval.hornerFast_go S pI qNssI SInterval.zero).mulFast S hs2I).addF
        ((SInterval.hornerFast_go S pI qNseI SInterval.zero).mulFast S hseSym)).addF
        (((SInterval.hornerFast_go S pI qNeeI SInterval.zero).mulFast S he2I).addF
          (SInterval.hornerFast_go S pI qNrI SInterval.zero))
      tm2LinMulLinFast S hI h3I h4I hsSym heSym hδSym w v0 vs ve rI
    (acc.addF term).strict fun acc' =>
      oddHeadLinFast_go S hI h3I h4I Δ0I ΔI hsSym heSym hs2I hseSym he2I hδSym ℓ
        qP0 qPs qPe qPssI qPseI qPeeI qPrI qN0 qNs qNe qNssI qNseI qNeeI qNrI rhoPows cs k' acc'

private theorem oddHeadLinFast_go_mem {S L : ℕ} (hS : 0 < S) {Δ0 hs he hD : ℝ}
    {hI h3I h4I Δ0I ΔI hsSym heSym hs2I hseSym he2I hδSym : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hΔ0 : Δ0I.Mem S Δ0) (hΔI : ∀ t, 0 ≤ t → t ≤ hD → ΔI.Mem S (Δ0 + t))
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhs2 : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2))
    (hhse : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te))
    (hhe2 : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2))
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S hD cFun)
    {cPowsI : List SInterval}
    (hcPI : ∀ t, 0 ≤ t → t ≤ hD → ∀ i ≤ L / 2, (cPowsI.getD i SInterval.zero).Mem S (cFun t ^ i))
    {pPosQ2 pNegQ2 : WPolyQ2} {fPos fNeg : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hPos : WPolyQ2Encloses S L hs he pPosQ2 fPos)
    (hNeg : WPolyQ2Encloses S L hs he pNegQ2 fNeg)
    {cs : List TM2Lin} {rhoPows : List SInterval} {cCoeff : ℝ → ℝ → ℕ → ℝ} (ℓ : ℕ) :
    let cPows := TM2.powListF S hI cTM (L / 2)
    ∀ (k : ℕ),
      (∀ j < k, (cs.getD j TM2Lin.zero).Mem S (hs + he) hD (fun tδ t => cCoeff tδ t j)) →
      (∀ j < k, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j)) →
      ∀ (acc : TM2Quad2) (g : ℝ → ℝ → ℝ → ℝ), acc.Mem S hs he hD g →
      (oddHeadLinFast_go S hI h3I h4I Δ0I ΔI hsSym heSym hs2I hseSym he2I hδSym ℓ
        (pPosQ2.w00.collapseRevTM2 S L cPows) (pPosQ2.ws.collapseRevTM2 S L cPows)
        (pPosQ2.we.collapseRevTM2 S L cPows)
        (pPosQ2.wss.collapseRevI S L cPowsI) (pPosQ2.wse.collapseRevI S L cPowsI)
        (pPosQ2.wee.collapseRevI S L cPowsI) (pPosQ2.wrem.collapseRevI S L cPowsI)
        (pNegQ2.w00.collapseRevTM2 S L cPows) (pNegQ2.ws.collapseRevTM2 S L cPows)
        (pNegQ2.we.collapseRevTM2 S L cPows)
        (pNegQ2.wss.collapseRevI S L cPowsI) (pNegQ2.wse.collapseRevI S L cPowsI)
        (pNegQ2.wee.collapseRevI S L cPowsI) (pNegQ2.wrem.collapseRevI S L cPowsI)
        rhoPows cs k acc).Mem S hs he hD
        (fun ts te t => g ts te t + ∑ j ∈ Finset.range k,
          cCoeff (te - ts) t j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then fPos ts te (cFun t) (Δ0 + t + (j : ℝ))
             else fNeg ts te (cFun t) (Δ0 + t + (j : ℝ)))) := by
  intro cPows k
  induction k with
  | zero => intro _ _ acc g hacc; simpa [oddHeadLinFast_go] using hacc
  | succ k' ih =>
    intro hcs hrho acc g hacc
    unfold oddHeadLinFast_go
    simp only [SInterval.strict_eq, TM2Quad2.strict_eq, TM2Quad2.addF_eq, TM2Lin.smulIFast_eq]
    have hw := TM2Lin.mem_smulIF hS (hrho k' (Nat.lt_succ_self k')) (hcs k' (Nat.lt_succ_self k'))
    have hp0 : (Δ0I.addF (SInterval.ofInt S (k' : ℤ))).Mem S (Δ0 + (k' : ℝ)) := by
      rw [SInterval.addF_eq]; simpa using SInterval.mem_add hΔ0 (SInterval.mem_ofInt hS (k' : ℤ))
    have hpRng : ∀ t, 0 ≤ t → t ≤ hD →
        ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩).Mem S ((Δ0 + (k' : ℝ)) + t) :=
      fun t ht0 ht1 => by
        rw [SInterval.addF_eq]; exact SInterval.mem_add hp0 ⟨by simp [ht0], ht1.trans hhD.2⟩
    have hpI : ∀ t, 0 ≤ t → t ≤ hD →
        (ΔI.addF (SInterval.ofInt S (k' : ℤ))).Mem S (Δ0 + t + (k' : ℝ)) := fun t ht0 ht1 => by
      rw [SInterval.addF_eq]
      simpa using SInterval.mem_add (hΔI t ht0 ht1) (SInterval.mem_ofInt hS (k' : ℤ))
    have hstepQ2 : ∀ (W : WPolyQ2) (f : ℝ → ℝ → ℝ → ℝ → ℝ), WPolyQ2Encloses S L hs he W f →
        (tm2LinMulLinFast S hI h3I h4I hsSym heSym hδSym
          ((cs.getD k' TM2Lin.zero).smulIF S (rhoPows.getD k' SInterval.zero))
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.w00.collapseRevTM2 S L cPows) TM2.zero)
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.ws.collapseRevTM2 S L cPows) TM2.zero)
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.we.collapseRevTM2 S L cPows) TM2.zero)
          ((((SInterval.hornerFast_go S (ΔI.addF (SInterval.ofInt S (k' : ℤ)))
              (W.wss.collapseRevI S L cPowsI) SInterval.zero).mulFast S hs2I).addF
            ((SInterval.hornerFast_go S (ΔI.addF (SInterval.ofInt S (k' : ℤ)))
              (W.wse.collapseRevI S L cPowsI) SInterval.zero).mulFast S hseSym)).addF
            (((SInterval.hornerFast_go S (ΔI.addF (SInterval.ofInt S (k' : ℤ)))
              (W.wee.collapseRevI S L cPowsI) SInterval.zero).mulFast S he2I).addF
              (SInterval.hornerFast_go S (ΔI.addF (SInterval.ofInt S (k' : ℤ)))
                (W.wrem.collapseRevI S L cPowsI) SInterval.zero)))).Mem S hs he hD
          (fun ts te t => rhoCoord (1 / 2) ^ k' * cCoeff (te - ts) t k' *
            f ts te (cFun t) (Δ0 + t + (k' : ℝ))) := fun W f hW => by
      rcases hW with ⟨g00, gs, ge, gss, gse, gee, h00, hs', he', hss, hse', hee, hrem⟩
      refine tm2LinMulLinFast_mem hS hhD hh3 hh4 hhsSym hheSym hhδSym hw
        (WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng h00 hc)
        (WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng hs' hc)
        (WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng he' hc)
        (fun ts te t hts0 hts1 hte0 hte1 ht0 ht1 => ?_)
      have hpI' : (ΔI.add (SInterval.ofInt S (k' : ℤ))).Mem S (Δ0 + t + (k' : ℝ)) := by
        simpa [SInterval.addF_eq] using hpI t ht0 ht1
      simp only [SInterval.addF_eq, SInterval.mulFast_eq]
      have hm := SInterval.mem_add
        (SInterval.mem_add
          (SInterval.mem_mulF hS
            (WPolyEncloses.hornerRevI_mem hS (hcPI t ht0 ht1) hpI' hss)
            (hhs2 ts hts0 hts1))
          (SInterval.mem_mulF hS
            (WPolyEncloses.hornerRevI_mem hS (hcPI t ht0 ht1) hpI' hse')
            (hhse ts te hts0 hts1 hte0 hte1)))
        (SInterval.mem_add
          (SInterval.mem_mulF hS
            (WPolyEncloses.hornerRevI_mem hS (hcPI t ht0 ht1) hpI' hee)
            (hhe2 te hte0 hte1))
          (WPolyEncloses.hornerRevI_mem hS (hcPI t ht0 ht1) hpI'
            (hrem ts te hts0 hts1 hte0 hte1)))
      convert hm using 1
      have hadd : Δ0 + (k' : ℝ) + t = Δ0 + t + (k' : ℝ) := by ring
      rw [hadd]; ring
    by_cases hmod : (ℓ + k') % 2 = 0
    · simp only [hmod, ↓reduceIte]
      have hacc' := TM2Quad2.mem_add hacc (hstepQ2 pPosQ2 fPos hPos)
      have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
      convert hres using 1
      ext ts te t; rw [Finset.sum_range_succ]; simp only [hmod, ↓reduceIte]; ring
    · simp only [hmod, ↓reduceIte]
      have hacc' := TM2Quad2.mem_add hacc (hstepQ2 pNegQ2 fNeg hNeg)
      have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
      convert hres using 1
      ext ts te t; rw [Finset.sum_range_succ]; simp only [hmod, ↓reduceIte]; ring

/-- Fast `tm2LinMulQuad2Fast` using `TM2.mulFast` (`OddFastBox` `mode = 2, 5`). -/
def tm2LinMulQuad2Fast (S : ℕ) (hI h3I h4I hsSym heSym hs2I hseSym he2I hδSym : SInterval)
    (W : TM2Lin) (V : TM2Quad2) : TM2Quad2 :=
  W.strict fun W => V.strict fun V =>
    let m (x y : TM2) : TM2 := x.mulFast S hI h3I h4I y
    let c0 := m W.a0 V.c0
    let cs := (m W.a0 V.cs).subF (m W.a1 V.c0)
    let ce := (m W.a0 V.ce).addF (m W.a1 V.c0)
    let css := (m W.a0 V.css).subF (m W.a1 V.cs)
    let cse := (m W.a0 V.cse).addF (m W.a1 (V.cs.subF V.ce))
    let cee := (m W.a0 V.cee).addF (m W.a1 V.ce)
    (((V.css.smulIFast S hs2I).addF (V.cse.smulIFast S hseSym)).addF
      (V.cee.smulIFast S he2I)).strict fun vQuad =>
      let rDeg3 := m W.a1 (vQuad.smulIFast S hδSym)
      let rVr := m (W.a0.addF (W.a1.smulIFast S hδSym)) V.rem
      let vFull := ((((V.c0.addF (V.cs.smulIFast S hsSym)).addF (V.ce.smulIFast S heSym)).addF
        vQuad).addF V.rem)
      let rWr := m W.rem vFull
      (⟨c0, cs, ce, css, cse, cee, (rDeg3.addF rVr).addF rWr⟩ : TM2Quad2).strict fun r => r

private theorem tm2LinMulQuad2Fast_mem {S : ℕ} (hS : 0 < S) {hs he hD : ℝ}
    {hI h3I h4I hsSym heSym hs2I hseSym he2I hδSym : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhs2 : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2))
    (hhse : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te))
    (hhe2 : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2))
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    {W : TM2Lin} {wF : ℝ → ℝ → ℝ} (hW : W.Mem S (hs + he) hD wF)
    {V : TM2Quad2} {vF : ℝ → ℝ → ℝ → ℝ} (hV : V.Mem S hs he hD vF) :
    (tm2LinMulQuad2Fast S hI h3I h4I hsSym heSym hs2I hseSym he2I hδSym W V).Mem S hs he hD
      (fun ts te t => wF (te - ts) t * vF ts te t) := by
  unfold tm2LinMulQuad2Fast
  simp only [TM2.strict_eq, TM2Lin.strict_eq, TM2Quad2.strict_eq, TM2.addF_eq, TM2.subF_eq,
    TM2.smulIFast_eq]
  rcases hW with ⟨u0, u1, hu0, hu1, hure⟩
  rcases hV with ⟨f0, fs, fe, fss, fse, fee, hf0, hfs, hfe, hfss, hfse, hfee, hfre⟩
  refine ⟨fun t => u0 t * f0 t, fun t => u0 t * fs t - u1 t * f0 t,
    fun t => u0 t * fe t + u1 t * f0 t, fun t => u0 t * fss t - u1 t * fs t,
    fun t => u0 t * fse t + u1 t * (fs t - fe t), fun t => u0 t * fee t + u1 t * fe t,
    TM2.mem_mulFast hS hhD hh3 hh4 hu0 hf0,
    TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 hu0 hfs) (TM2.mem_mulFast hS hhD hh3 hh4 hu1 hf0),
    TM2.mem_add (TM2.mem_mulFast hS hhD hh3 hh4 hu0 hfe) (TM2.mem_mulFast hS hhD hh3 hh4 hu1 hf0),
    TM2.mem_sub (TM2.mem_mulFast hS hhD hh3 hh4 hu0 hfss) (TM2.mem_mulFast hS hhD hh3 hh4 hu1 hfs),
    TM2.mem_add (TM2.mem_mulFast hS hhD hh3 hh4 hu0 hfse)
      (TM2.mem_mulFast hS hhD hh3 hh4 hu1 (TM2.mem_sub hfs hfe)),
    TM2.mem_add (TM2.mem_mulFast hS hhD hh3 hh4 hu0 hfee) (TM2.mem_mulFast hS hhD hh3 hh4 hu1 hfe),
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hδ0 : -(hs + he) ≤ te - ts := by linarith
  have hδ1 : te - ts ≤ hs + he := by linarith
  have hvQ : (((V.css.smulIF S hs2I).add (V.cse.smulIF S hseSym)).add (V.cee.smulIF S he2I)).Mem S
      hD (fun t => ts ^ 2 * fss t + (ts * te) * fse t + te ^ 2 * fee t) :=
    TM2.mem_add (TM2.mem_add (TM2.mem_smulIF hS (hhs2 ts hts0 hts1) hfss)
      (TM2.mem_smulIF hS (hhse ts te hts0 hts1 hte0 hte1) hfse))
      (TM2.mem_smulIF hS (hhe2 te hte0 hte1) hfee)
  have hrDeg3 := TM2.mem_mulFast hS hhD hh3 hh4 hu1
    (TM2.mem_smulIF hS (hhδSym (te - ts) hδ0 hδ1) hvQ)
  have hfr := hfre ts te hts0 hts1 hte0 hte1
  have hrVr := TM2.mem_mulFast hS hhD hh3 hh4
    (TM2.mem_add hu0 (TM2.mem_smulIF hS (hhδSym (te - ts) hδ0 hδ1) hu1)) hfr
  have hvFull : (((((V.c0.add (V.cs.smulIF S hsSym)).add (V.ce.smulIF S heSym)).add
      (((V.css.smulIF S hs2I).add (V.cse.smulIF S hseSym)).add (V.cee.smulIF S he2I))).add
      V.rem)).Mem S hD (fun t => vF ts te t) := by
    have hm := TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add hf0
      (TM2.mem_smulIF hS (hhsSym ts hts0 hts1) hfs))
      (TM2.mem_smulIF hS (hheSym te hte0 hte1) hfe)) hvQ) hfr
    convert hm using 1; ext t; ring
  have hrWr := TM2.mem_mulFast hS hhD hh3 hh4 (hure (te - ts) hδ0 hδ1) hvFull
  have htot := TM2.mem_add (TM2.mem_add hrDeg3 hrVr) hrWr
  convert htot using 1; ext t; ring

/-- Fast full-`Q2` odd head loop (`k = 0..kt-1`, `mode = 2, 5`). -/
def oddHeadQ2Fast_go (S : ℕ) (hI h3I h4I Δ0I hsSym heSym hs2I hseSym he2I hδSym : SInterval)
    (ℓ : ℕ)
    (qP0 qPs qPe qPss qPse qPee qPr : List TM2)
    (qN0 qNs qNe qNss qNse qNee qNr : List TM2)
    (rhoPows : List SInterval) (cs : List TM2Lin) : ℕ → TM2Quad2 → TM2Quad2
  | 0, acc => acc
  | k' + 1, acc =>
    let w := (cs.getD k' TM2Lin.zero).smulIFast S (rhoPows.getD k' SInterval.zero)
    (Δ0I.addF (SInterval.ofInt S (k' : ℤ))).strict fun p0I =>
    (p0I.addF ⟨0, hI.hi⟩).strict fun pRng =>
    let ev (q : List TM2) : TM2 := TM2.hornerLinFast_go S h3I p0I pRng q TM2.zero
    let v : TM2Quad2 := if (ℓ + k') % 2 = 0 then
        ⟨ev qP0, ev qPs, ev qPe, ev qPss, ev qPse, ev qPee, ev qPr⟩
      else
        ⟨ev qN0, ev qNs, ev qNe, ev qNss, ev qNse, ev qNee, ev qNr⟩
    let term := tm2LinMulQuad2Fast S hI h3I h4I hsSym heSym hs2I hseSym he2I hδSym w v
    (acc.addF term).strict fun acc' =>
      oddHeadQ2Fast_go S hI h3I h4I Δ0I hsSym heSym hs2I hseSym he2I hδSym ℓ
        qP0 qPs qPe qPss qPse qPee qPr qN0 qNs qNe qNss qNse qNee qNr rhoPows cs k' acc'

private theorem oddHeadQ2Fast_go_mem {S L : ℕ} (hS : 0 < S) {Δ0 hs he hD : ℝ}
    {hI h3I h4I Δ0I hsSym heSym hs2I hseSym he2I hδSym : SInterval} (hhD : hI.Mem S hD)
    (hh3 : ∀ t, 0 ≤ t → t ≤ hD → h3I.Mem S (t ^ 3))
    (hh4 : ∀ t, 0 ≤ t → t ≤ hD → h4I.Mem S (t ^ 4))
    (hΔ0 : Δ0I.Mem S Δ0)
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhs2 : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2))
    (hhse : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te))
    (hhe2 : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2))
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S hD cFun)
    {pPosQ2 pNegQ2 : WPolyQ2} {fPos fNeg : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hPos : WPolyQ2Encloses S L hs he pPosQ2 fPos)
    (hNeg : WPolyQ2Encloses S L hs he pNegQ2 fNeg)
    {cs : List TM2Lin} {rhoPows : List SInterval} {cCoeff : ℝ → ℝ → ℕ → ℝ} (ℓ : ℕ) :
    let cPows := TM2.powListF S hI cTM (L / 2)
    ∀ (k : ℕ),
      (∀ j < k, (cs.getD j TM2Lin.zero).Mem S (hs + he) hD (fun tδ t => cCoeff tδ t j)) →
      (∀ j < k, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j)) →
      ∀ (acc : TM2Quad2) (g : ℝ → ℝ → ℝ → ℝ), acc.Mem S hs he hD g →
      (oddHeadQ2Fast_go S hI h3I h4I Δ0I hsSym heSym hs2I hseSym he2I hδSym ℓ
        (pPosQ2.w00.collapseRevTM2 S L cPows) (pPosQ2.ws.collapseRevTM2 S L cPows)
        (pPosQ2.we.collapseRevTM2 S L cPows) (pPosQ2.wss.collapseRevTM2 S L cPows)
        (pPosQ2.wse.collapseRevTM2 S L cPows) (pPosQ2.wee.collapseRevTM2 S L cPows)
        (pPosQ2.wrem.collapseRevTM2 S L cPows)
        (pNegQ2.w00.collapseRevTM2 S L cPows) (pNegQ2.ws.collapseRevTM2 S L cPows)
        (pNegQ2.we.collapseRevTM2 S L cPows) (pNegQ2.wss.collapseRevTM2 S L cPows)
        (pNegQ2.wse.collapseRevTM2 S L cPows) (pNegQ2.wee.collapseRevTM2 S L cPows)
        (pNegQ2.wrem.collapseRevTM2 S L cPows)
        rhoPows cs k acc).Mem S hs he hD
        (fun ts te t => g ts te t + ∑ j ∈ Finset.range k,
          cCoeff (te - ts) t j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then fPos ts te (cFun t) (Δ0 + t + (j : ℝ))
             else fNeg ts te (cFun t) (Δ0 + t + (j : ℝ)))) := by
  intro cPows k
  induction k with
  | zero => intro _ _ acc g hacc; simpa [oddHeadQ2Fast_go] using hacc
  | succ k' ih =>
    intro hcs hrho acc g hacc
    unfold oddHeadQ2Fast_go
    simp only [SInterval.strict_eq, TM2Quad2.strict_eq, TM2Quad2.addF_eq, TM2Lin.smulIFast_eq]
    have hw := TM2Lin.mem_smulIF hS (hrho k' (Nat.lt_succ_self k')) (hcs k' (Nat.lt_succ_self k'))
    have hp0 : (Δ0I.addF (SInterval.ofInt S (k' : ℤ))).Mem S (Δ0 + (k' : ℝ)) := by
      rw [SInterval.addF_eq]; simpa using SInterval.mem_add hΔ0 (SInterval.mem_ofInt hS (k' : ℤ))
    have hpRng : ∀ t, 0 ≤ t → t ≤ hD →
        ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩).Mem S ((Δ0 + (k' : ℝ)) + t) :=
      fun t ht0 ht1 => by
        rw [SInterval.addF_eq]; exact SInterval.mem_add hp0 ⟨by simp [ht0], ht1.trans hhD.2⟩
    have hevQ2 : ∀ (W : WPolyQ2) (f : ℝ → ℝ → ℝ → ℝ → ℝ), WPolyQ2Encloses S L hs he W f →
        (TM2Quad2.mk
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.w00.collapseRevTM2 S L cPows) TM2.zero)
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.ws.collapseRevTM2 S L cPows) TM2.zero)
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.we.collapseRevTM2 S L cPows) TM2.zero)
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.wss.collapseRevTM2 S L cPows) TM2.zero)
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.wse.collapseRevTM2 S L cPows) TM2.zero)
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.wee.collapseRevTM2 S L cPows) TM2.zero)
          (TM2.hornerLinFast_go S h3I (Δ0I.addF (SInterval.ofInt S (k' : ℤ)))
            ((Δ0I.addF (SInterval.ofInt S (k' : ℤ))).addF ⟨0, hI.hi⟩)
            (W.wrem.collapseRevTM2 S L cPows) TM2.zero)).Mem S hs he hD
          (fun ts te t => f ts te (cFun t) ((Δ0 + (k' : ℝ)) + t)) := fun W f hW => by
      rcases hW with ⟨g00, gs, ge, gss, gse, gee, h00, hs', he', hss, hse', hee, hrem⟩
      exact ⟨fun t => g00 (cFun t) ((Δ0 + (k' : ℝ)) + t),
        fun t => gs (cFun t) ((Δ0 + (k' : ℝ)) + t), fun t => ge (cFun t) ((Δ0 + (k' : ℝ)) + t),
        fun t => gss (cFun t) ((Δ0 + (k' : ℝ)) + t), fun t => gse (cFun t) ((Δ0 + (k' : ℝ)) + t),
        fun t => gee (cFun t) ((Δ0 + (k' : ℝ)) + t),
        WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng h00 hc,
        WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng hs' hc,
        WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng he' hc,
        WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng hss hc,
        WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng hse' hc,
        WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng hee hc,
        fun ts te hts0 hts1 hte0 hte1 =>
          WPolyEncloses.hornerLinFast_mem hS hhD hh3 hp0 hpRng (hrem ts te hts0 hts1 hte0 hte1) hc⟩
    by_cases hmod : (ℓ + k') % 2 = 0
    · simp only [hmod, ↓reduceIte]
      have hterm := tm2LinMulQuad2Fast_mem hS hhD hh3 hh4 hhsSym hheSym hhs2 hhse hhe2 hhδSym hw
        (hevQ2 pPosQ2 fPos hPos)
      have hacc' := TM2Quad2.mem_add hacc hterm
      have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
      convert hres using 1
      ext ts te t; rw [Finset.sum_range_succ]; simp only [hmod, ↓reduceIte]
      have hadd : Δ0 + (k' : ℝ) + t = Δ0 + t + (k' : ℝ) := by ring
      rw [hadd]; ring
    · simp only [hmod, ↓reduceIte]
      have hterm := tm2LinMulQuad2Fast_mem hS hhD hh3 hh4 hhsSym hheSym hhs2 hhse hhe2 hhδSym hw
        (hevQ2 pNegQ2 fNeg hNeg)
      have hacc' := TM2Quad2.mem_add hacc hterm
      have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
      convert hres using 1
      ext ts te t; rw [Finset.sum_range_succ]; simp only [hmod, ↓reduceIte]
      have hadd : Δ0 + (k' : ℝ) + t = Δ0 + t + (k' : ℝ) := by ring
      rw [hadd]; ring

private theorem qDel2TM2Quad2_mem_fk {S : ℕ} (hS : 0 < S) {hs he hD δ0 : ℝ}
    {p0I p1I : SInterval} (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2))) :
    (qDel2TM2Quad2 S p0I p1I).Mem S hs he hD (fun ts te _ => (δ0 + (te - ts)) ^ 2 / 4) := by
  unfold qDel2TM2Quad2
  refine ⟨fun _ => δ0 ^ 2 / 4, fun _ => -(δ0 / 2), fun _ => δ0 / 2,
    fun _ => 1 / 4, fun _ => -1 / 2, fun _ => 1 / 4,
    TM2.mem_const hD (by simpa using SInterval.mem_neg hp0), TM2.mem_const hD hp1,
    TM2.mem_const hD (by simpa using SInterval.mem_neg hp1),
    TM2.mem_const hD (by simpa using SInterval.mem_ofRat hS 1 (by decide : 0 < 4)),
    TM2.mem_const hD (by simpa using SInterval.mem_ofRat hS (-1) (by decide : 0 < 2)),
    TM2.mem_const hD (by simpa using SInterval.mem_ofRat hS 1 (by decide : 0 < 4)),
    fun ts te _ _ _ _ => by convert TM2.mem_zero S hD using 1; ext t; ring⟩

/-- Collapsed-`TM2` odd box checker (`mode = 0` or `3`). -/
def checkOddBoxFastCol (S L ℓ : ℕ) (pPosCol pNegCol : WPolyI)
    (hI h3I h4I Δ0I ΔI cI c4I pFullI : SInterval) (ΔTM cTM c4TM : TM2)
    (rhoPows : List SInterval) (cPows : List TM2) (box : OddFastBox) : Bool :=
  if box.mode == 0 then
    let kt := min (max box.K_tm (if box.isPole then 2 else 1)) box.K
    match oddRpDiagODECoeffsTM2Split S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I pFullI ℓ box.K box.K_tm
        box.isPole with
    | (csTM, csTail, ok) =>
      if !ok then false
      else
        TM2.strictList csTM fun csTM =>
        SInterval.strictList csTail fun csTail =>
        TM2.strictList (pPosCol.collapseRevTM2 S L cPows) fun qP =>
        TM2.strictList (pNegCol.collapseRevTM2 S L cPows) fun qN =>
        SInterval.strictList (qP.map (TM2.rangeFast S hI)) fun qPI =>
        SInterval.strictList (qN.map (TM2.rangeFast S hI)) fun qNI =>
        let head := oddHeadColTM2Fast_go S hI h3I h4I Δ0I ℓ qP qN rhoPows csTM kt TM2.zero
        let tail := oddTailIFast_go S ΔI ℓ qPI qNI rhoPows csTail kt (box.K - kt) SInterval.zero
        (head.addRemF tail).isNonnegF S hI
  else
    let kt := min (max box.K_tm 2) box.K
    match oddRpDiagODECoeffsTM2SplitU S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I pFullI ℓ box.K box.K_tm,
          oddRpDiagODECoeffsTM2SplitV S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I pFullI ℓ box.K
            box.K_tm with
    | (uTM, uTail, okU), (vTM, vTail, okV) =>
      if !(okU && okV) then false
      else
        TM2.strictList uTM fun uTM => SInterval.strictList uTail fun uTail =>
        TM2.strictList vTM fun vTM => SInterval.strictList vTail fun vTail =>
        TM2.strictList (pPosCol.collapseRevTM2 S L cPows) fun qP =>
        TM2.strictList (pNegCol.collapseRevTM2 S L cPows) fun qN =>
        SInterval.strictList (qP.map (TM2.rangeFast S hI)) fun qPI =>
        SInterval.strictList (qN.map (TM2.rangeFast S hI)) fun qNI =>
        ((oddHeadColTM2Fast_go S hI h3I h4I Δ0I ℓ qP qN rhoPows uTM kt TM2.zero).addRemF
          (oddTailIFast_go S ΔI ℓ qPI qNI rhoPows uTail kt (box.K - kt) SInterval.zero)).strict
          fun accU =>
        ((oddHeadColTM2Fast_go S hI h3I h4I Δ0I ℓ qP qN rhoPows vTM kt TM2.zero).addRemF
          (oddTailIFast_go S ΔI ℓ qPI qNI rhoPows vTail kt (box.K - kt) SInterval.zero)).strict
          fun accV =>
        (accU.isNonnegF S hI && accV.isNonnegF S hI) ||
          ((accU.mulFast S hI h3I h4I (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))).addF
            (accV.smulIFast S pFullI.negF)).isNonnegF S hI

/-- Linear-`(ts, te)` odd box checker (`mode = 1` or `4`). -/
def checkOddBoxFastLin (S L ℓ : ℕ) (pPosQ2 pNegQ2 : WPolyQ2)
    (hI h3I h4I Δ0I ΔI cI c4I hsI heI hsSym heSym hs2I hseSym he2I hδSym p0I p1I premI p1hδ2
      pFullI : SInterval) (ΔTM cTM c4TM : TM2)
    (rhoPows qPColI qNColI : List SInterval) (cPows : List TM2) (cPowsI : List SInterval)
    (box : OddFastBox) : Bool :=
  if box.mode == 1 then
    let kt := min (max box.K_tm (if box.isPole then 2 else 1)) box.K
    match oddRpDiagODECoeffsLinSplit S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm box.isPole with
    | (csTM, csTail, ok) =>
      if !ok then false
      else
        TM2Lin.strictList csTM fun csTM => SInterval.strictList csTail fun csTail =>
        TM2.strictList (pPosQ2.w00.collapseRevTM2 S L cPows) fun qP0 =>
        TM2.strictList (pPosQ2.ws.collapseRevTM2 S L cPows) fun qPs =>
        TM2.strictList (pPosQ2.we.collapseRevTM2 S L cPows) fun qPe =>
        SInterval.strictList (pPosQ2.wss.collapseRevI S L cPowsI) fun qPssI =>
        SInterval.strictList (pPosQ2.wse.collapseRevI S L cPowsI) fun qPseI =>
        SInterval.strictList (pPosQ2.wee.collapseRevI S L cPowsI) fun qPeeI =>
        SInterval.strictList (pPosQ2.wrem.collapseRevI S L cPowsI) fun qPrI =>
        TM2.strictList (pNegQ2.w00.collapseRevTM2 S L cPows) fun qN0 =>
        TM2.strictList (pNegQ2.ws.collapseRevTM2 S L cPows) fun qNs =>
        TM2.strictList (pNegQ2.we.collapseRevTM2 S L cPows) fun qNe =>
        SInterval.strictList (pNegQ2.wss.collapseRevI S L cPowsI) fun qNssI =>
        SInterval.strictList (pNegQ2.wse.collapseRevI S L cPowsI) fun qNseI =>
        SInterval.strictList (pNegQ2.wee.collapseRevI S L cPowsI) fun qNeeI =>
        SInterval.strictList (pNegQ2.wrem.collapseRevI S L cPowsI) fun qNrI =>
        let head := oddHeadLinFast_go S hI h3I h4I Δ0I ΔI hsSym heSym hs2I hseSym he2I hδSym ℓ
          qP0 qPs qPe qPssI qPseI qPeeI qPrI qN0 qNs qNe qNssI qNseI qNeeI qNrI rhoPows csTM kt
          TM2Quad2.zero
        let tail := oddTailIFast_go S ΔI ℓ qPColI qNColI rhoPows csTail kt (box.K - kt)
          SInterval.zero
        (head.addRemI tail).isNonnegBern S hI hsI heI
  else
    let kt := min (max box.K_tm 2) box.K
    match oddRpDiagODECoeffsLinSplitU S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
            ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm,
          oddRpDiagODECoeffsLinSplitV S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
            ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
    | (uTM, uTail, okU), (vTM, vTail, okV) =>
      if !(okU && okV) then false
      else
        TM2Lin.strictList uTM fun uTM => SInterval.strictList uTail fun uTail =>
        TM2Lin.strictList vTM fun vTM => SInterval.strictList vTail fun vTail =>
        TM2.strictList (pPosQ2.w00.collapseRevTM2 S L cPows) fun qP0 =>
        TM2.strictList (pPosQ2.ws.collapseRevTM2 S L cPows) fun qPs =>
        TM2.strictList (pPosQ2.we.collapseRevTM2 S L cPows) fun qPe =>
        SInterval.strictList (pPosQ2.wss.collapseRevI S L cPowsI) fun qPssI =>
        SInterval.strictList (pPosQ2.wse.collapseRevI S L cPowsI) fun qPseI =>
        SInterval.strictList (pPosQ2.wee.collapseRevI S L cPowsI) fun qPeeI =>
        SInterval.strictList (pPosQ2.wrem.collapseRevI S L cPowsI) fun qPrI =>
        TM2.strictList (pNegQ2.w00.collapseRevTM2 S L cPows) fun qN0 =>
        TM2.strictList (pNegQ2.ws.collapseRevTM2 S L cPows) fun qNs =>
        TM2.strictList (pNegQ2.we.collapseRevTM2 S L cPows) fun qNe =>
        SInterval.strictList (pNegQ2.wss.collapseRevI S L cPowsI) fun qNssI =>
        SInterval.strictList (pNegQ2.wse.collapseRevI S L cPowsI) fun qNseI =>
        SInterval.strictList (pNegQ2.wee.collapseRevI S L cPowsI) fun qNeeI =>
        SInterval.strictList (pNegQ2.wrem.collapseRevI S L cPowsI) fun qNrI =>
        ((oddHeadLinFast_go S hI h3I h4I Δ0I ΔI hsSym heSym hs2I hseSym he2I hδSym ℓ
          qP0 qPs qPe qPssI qPseI qPeeI qPrI qN0 qNs qNe qNssI qNseI qNeeI qNrI rhoPows uTM kt
          TM2Quad2.zero).addRemI
          (oddTailIFast_go S ΔI ℓ qPColI qNColI rhoPows uTail kt (box.K - kt)
            SInterval.zero)).strict
          fun accU =>
        ((oddHeadLinFast_go S hI h3I h4I Δ0I ΔI hsSym heSym hs2I hseSym he2I hδSym ℓ
          qP0 qPs qPe qPssI qPseI qPeeI qPrI qN0 qNs qNe qNssI qNseI qNeeI qNrI rhoPows vTM kt
          TM2Quad2.zero).addRemI
          (oddTailIFast_go S ΔI ℓ qPColI qNColI rhoPows vTail kt (box.K - kt)
            SInterval.zero)).strict
          fun accV =>
        (accU.isNonnegBern S hI hsI heI && accV.isNonnegBern S hI hsI heI) ||
          ((accU.smulTM2Fast S hI h3I h4I (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))).addF
            ((qDel2TM2Quad2 S p0I p1I).mulF S hI hsI heI accV)).isNonnegBern S hI hsI heI

/-- Full-`TM2Quad2` odd box checker (`mode = 2` or `5`). -/
def checkOddBoxFastQ2 (S L ℓ : ℕ) (pPosQ2 pNegQ2 : WPolyQ2)
    (hI h3I h4I Δ0I ΔI cI c4I hsI heI hsSym heSym hs2I hseSym he2I hδSym p0I p1I premI p1hδ2
      pFullI : SInterval) (ΔTM cTM c4TM : TM2)
    (rhoPows qPColI qNColI : List SInterval) (cPows : List TM2) (box : OddFastBox) : Bool :=
  if box.mode == 2 then
    let kt := min (max box.K_tm (if box.isPole then 2 else 1)) box.K
    match oddRpDiagODECoeffsLinSplit S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm box.isPole with
    | (csTM, csTail, ok) =>
      if !ok then false
      else
        TM2Lin.strictList csTM fun csTM => SInterval.strictList csTail fun csTail =>
        TM2.strictList (pPosQ2.w00.collapseRevTM2 S L cPows) fun qP0 =>
        TM2.strictList (pPosQ2.ws.collapseRevTM2 S L cPows) fun qPs =>
        TM2.strictList (pPosQ2.we.collapseRevTM2 S L cPows) fun qPe =>
        TM2.strictList (pPosQ2.wss.collapseRevTM2 S L cPows) fun qPss =>
        TM2.strictList (pPosQ2.wse.collapseRevTM2 S L cPows) fun qPse =>
        TM2.strictList (pPosQ2.wee.collapseRevTM2 S L cPows) fun qPee =>
        TM2.strictList (pPosQ2.wrem.collapseRevTM2 S L cPows) fun qPr =>
        TM2.strictList (pNegQ2.w00.collapseRevTM2 S L cPows) fun qN0 =>
        TM2.strictList (pNegQ2.ws.collapseRevTM2 S L cPows) fun qNs =>
        TM2.strictList (pNegQ2.we.collapseRevTM2 S L cPows) fun qNe =>
        TM2.strictList (pNegQ2.wss.collapseRevTM2 S L cPows) fun qNss =>
        TM2.strictList (pNegQ2.wse.collapseRevTM2 S L cPows) fun qNse =>
        TM2.strictList (pNegQ2.wee.collapseRevTM2 S L cPows) fun qNee =>
        TM2.strictList (pNegQ2.wrem.collapseRevTM2 S L cPows) fun qNr =>
        let head := oddHeadQ2Fast_go S hI h3I h4I Δ0I hsSym heSym hs2I hseSym he2I hδSym ℓ
          qP0 qPs qPe qPss qPse qPee qPr qN0 qNs qNe qNss qNse qNee qNr rhoPows csTM kt
          TM2Quad2.zero
        let tail := oddTailIFast_go S ΔI ℓ qPColI qNColI rhoPows csTail kt (box.K - kt)
          SInterval.zero
        (head.addRemI tail).isNonnegBern S hI hsI heI
  else
    let kt := min (max box.K_tm 2) box.K
    match oddRpDiagODECoeffsLinSplitU S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
            ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm,
          oddRpDiagODECoeffsLinSplitV S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
            ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
    | (uTM, uTail, okU), (vTM, vTail, okV) =>
      if !(okU && okV) then false
      else
        TM2Lin.strictList uTM fun uTM => SInterval.strictList uTail fun uTail =>
        TM2Lin.strictList vTM fun vTM => SInterval.strictList vTail fun vTail =>
        TM2.strictList (pPosQ2.w00.collapseRevTM2 S L cPows) fun qP0 =>
        TM2.strictList (pPosQ2.ws.collapseRevTM2 S L cPows) fun qPs =>
        TM2.strictList (pPosQ2.we.collapseRevTM2 S L cPows) fun qPe =>
        TM2.strictList (pPosQ2.wss.collapseRevTM2 S L cPows) fun qPss =>
        TM2.strictList (pPosQ2.wse.collapseRevTM2 S L cPows) fun qPse =>
        TM2.strictList (pPosQ2.wee.collapseRevTM2 S L cPows) fun qPee =>
        TM2.strictList (pPosQ2.wrem.collapseRevTM2 S L cPows) fun qPr =>
        TM2.strictList (pNegQ2.w00.collapseRevTM2 S L cPows) fun qN0 =>
        TM2.strictList (pNegQ2.ws.collapseRevTM2 S L cPows) fun qNs =>
        TM2.strictList (pNegQ2.we.collapseRevTM2 S L cPows) fun qNe =>
        TM2.strictList (pNegQ2.wss.collapseRevTM2 S L cPows) fun qNss =>
        TM2.strictList (pNegQ2.wse.collapseRevTM2 S L cPows) fun qNse =>
        TM2.strictList (pNegQ2.wee.collapseRevTM2 S L cPows) fun qNee =>
        TM2.strictList (pNegQ2.wrem.collapseRevTM2 S L cPows) fun qNr =>
        ((oddHeadQ2Fast_go S hI h3I h4I Δ0I hsSym heSym hs2I hseSym he2I hδSym ℓ
          qP0 qPs qPe qPss qPse qPee qPr qN0 qNs qNe qNss qNse qNee qNr rhoPows uTM kt
          TM2Quad2.zero).addRemI
          (oddTailIFast_go S ΔI ℓ qPColI qNColI rhoPows uTail kt (box.K - kt)
            SInterval.zero)).strict
          fun accU =>
        ((oddHeadQ2Fast_go S hI h3I h4I Δ0I hsSym heSym hs2I hseSym he2I hδSym ℓ
          qP0 qPs qPe qPss qPse qPee qPr qN0 qNs qNe qNss qNse qNee qNr rhoPows vTM kt
          TM2Quad2.zero).addRemI
          (oddTailIFast_go S ΔI ℓ qPColI qNColI rhoPows vTail kt (box.K - kt)
            SInterval.zero)).strict
          fun accV =>
        (accU.isNonnegBern S hI hsI heI && accV.isNonnegBern S hI hsI heI) ||
          ((accU.smulTM2Fast S hI h3I h4I (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))).addF
            ((qDel2TM2Quad2 S p0I p1I).mulF S hI hsI heI accV)).isNonnegBern S hI hsI heI

/-- Fast odd continuum box checker supporting all 6 modes (`0`: collapsed direct, `1`: linear-Q2
direct, `2`: full-Q2 direct, `3`: collapsed `(U, V)` pole, `4`: linear-Q2 `(U, V)` pole, `5`:
full-Q2 `(U, V)` pole) with split-tail `K_tm`. -/
def checkOddBoxFast (S L : ℕ) (sqrt2I : SInterval)
    (pPosQ2 pNegQ2 : WPolyQ2) (pPosCol pNegCol : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : OddFastBox) : Bool :=
  decide (0 < box.DΔ) && decide (box.loN ≤ box.hiN) &&
  decide (!box.isPole || (1 ≤ ℓ && ((ℓ + 1 : ℕ) : ℤ) * (box.DΔ : ℤ) ≤ box.loN)) &&
  decide (box.mode ≤ 2 || box.isPole) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  (SInterval.ofRat S box.loN box.DΔ).strict fun Δ0I =>
  (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).strict fun hI =>
  (hI.mulFast S hI).strict fun h2I =>
  (SInterval.mk 0 (h2I.mulFast S hI).hi).strict fun h3I =>
  (SInterval.mk 0 (h2I.mulFast S h2I).hi).strict fun h4I =>
  (TM2.var S Δ0I).strict fun ΔTM =>
  (casimir3dTM2F S hI ΔTM ℓ).strict fun cTM =>
  (((ΔTM.subF (TM2.ofInt S 1)).mulFast S hI h3I h4I (ΔTM.subF (TM2.ofInt S 2))).smulInt
    ((ℓ * (ℓ + 1) : ℕ) : ℤ)).strict fun c4TM =>
  (Δ0I.addF ⟨0, hI.hi⟩).strict fun ΔI =>
  (cTM.rangeFast S hI).strict fun cI =>
  (c4TM.rangeFast S hI).strict fun c4I =>
  (rectMidI S sLoN sHiN Dr).strict fun sMid =>
  (rectMidI S eLoN eHiN Dr).strict fun eMid =>
  (rectHalfI S sLoN sHiN Dr).strict fun hsI =>
  (rectHalfI S eLoN eHiN Dr).strict fun heI =>
  (eMid.subF sMid).strict fun δ0I =>
  (hsI.addF heI).strict fun hδI =>
  let hδSym : SInterval := ⟨-hδI.hi, hδI.hi⟩
  (SInterval.mk 0 (hδI.mulFast S hδI).hi).strict fun hδ2 =>
  (((δ0I.mulFast S δ0I).divNat 4).negF).strict fun p0I =>
  ((δ0I.divNat 2).negF).strict fun p1I =>
  ((hδ2.divNat 4).negF).strict fun premI =>
  (p1I.mulFast S hδ2).strict fun p1hδ2 =>
  ((p0I.addF (p1I.mulFast S hδSym)).addF premI).strict fun pFullI =>
  SInterval.strictList ((SInterval.rhoHalf S sqrt2I).powListF S box.K) fun rhoPows =>
  TM2.strictList (TM2.powListF S hI cTM (L / 2)) fun cPows =>
  if box.mode == 0 || box.mode == 3 then
    checkOddBoxFastCol S L ℓ pPosCol pNegCol hI h3I h4I Δ0I ΔI cI c4I pFullI ΔTM cTM c4TM rhoPows
      cPows box
  else
    let hsSym : SInterval := ⟨-hsI.hi, hsI.hi⟩
    let heSym : SInterval := ⟨-heI.hi, heI.hi⟩
    (SInterval.mk 0 (hsI.mulFast S hsI).hi).strict fun hs2I =>
    (SInterval.mk 0 (heI.mulFast S heI).hi).strict fun he2I =>
    (SInterval.mk (-(hsI.mulFast S heI).hi) (hsI.mulFast S heI).hi).strict fun hseSym =>
    SInterval.strictList (cI.powListF S (L / 2)) fun cPowsI =>
    SInterval.strictList (pPosCol.collapseRevI S L cPowsI) fun qPColI =>
    SInterval.strictList (pNegCol.collapseRevI S L cPowsI) fun qNColI =>
    if box.mode == 1 || box.mode == 4 then
      checkOddBoxFastLin S L ℓ pPosQ2 pNegQ2 hI h3I h4I Δ0I ΔI cI c4I hsI heI hsSym heSym hs2I
        hseSym he2I hδSym p0I p1I premI p1hδ2 pFullI ΔTM cTM c4TM rhoPows qPColI qNColI cPows
        cPowsI box
    else
      checkOddBoxFastQ2 S L ℓ pPosQ2 pNegQ2 hI h3I h4I Δ0I ΔI cI c4I hsI heI hsSym heSym hs2I
        hseSym he2I hδSym p0I p1I premI p1hδ2 pFullI ΔTM cTM c4TM rhoPows qPColI qNColI cPows box

/-- Box-chain checker for a single odd spin `ℓ` using `checkOddBoxFast`. -/
def checkOddSpinBoxesFast (S L : ℕ) (sqrt2I : SInterval)
    (pPosQ2 pNegQ2 : WPolyQ2) (pPosCol pNegCol : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (curN : ℤ) (curD : ℕ) :
    List OddFastBox → Bool
  | [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkOddBoxFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr ℓ p0N Dp box &&
    checkOddSpinBoxesFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr ℓ p0N Dp
      box.hiN box.DΔ rest

/-- All-odd-spins fast continuum checker (`ℓ = 0, 1, …, n - 1`). -/
def checkOddContinuumFast (S L : ℕ) (sqrt2I : SInterval)
    (pPosQ2 pNegQ2 : WPolyQ2) (pPosCol pNegCol : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ)
    (oddSpins : List (List OddFastBox)) : Bool :=
  decide (p0N ≤ ((oddSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range oddSpins.length).all fun ℓ =>
    let dMin : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    checkOddSpinBoxesFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp dMin 1 (oddSpins.getD ℓ [])

private theorem oddHead_UV_nonneg_fk {Δ δ : ℝ} {ℓ K : ℕ} {fPos fNeg : ℝ → ℝ → ℝ}
    {fU fV : ℝ} (hΔ_ge : (ℓ : ℝ) + 1 ≤ Δ)
    (hUV : (0 ≤ fU ∧ 0 ≤ fV) ∨ 0 ≤ (Δ - ((ℓ : ℝ) + 1)) * fU + (δ ^ 2 / 4) * fV)
    (hfU : fU = ∑ j ∈ Finset.range K, oddRpDiagODECoeffPoleU Δ ℓ δ j * rhoCoord (1 / 2) ^ j *
      (if (ℓ + j) % 2 = 0 then fPos (casimir3d Δ ℓ) (Δ + (j : ℝ))
       else fNeg (casimir3d Δ ℓ) (Δ + (j : ℝ))))
    (hfV : fV = ∑ j ∈ Finset.range K, oddRpDiagODECoeffPoleV Δ ℓ δ j * rhoCoord (1 / 2) ^ j *
      (if (ℓ + j) % 2 = 0 then fPos (casimir3d Δ ℓ) (Δ + (j : ℝ))
       else fNeg (casimir3d Δ ℓ) (Δ + (j : ℝ)))) :
    0 ≤ ∑ j ∈ Finset.range K, oddRpDiagODECoeffPole Δ ℓ δ j * rhoCoord (1 / 2) ^ j *
      (if (ℓ + j) % 2 = 0 then fPos (casimir3d Δ ℓ) (Δ + (j : ℝ))
       else fNeg (casimir3d Δ ℓ) (Δ + (j : ℝ))) := by
  have heq : ∑ j ∈ Finset.range K, oddRpDiagODECoeffPole Δ ℓ δ j * rhoCoord (1 / 2) ^ j *
      (if (ℓ + j) % 2 = 0 then fPos (casimir3d Δ ℓ) (Δ + (j : ℝ))
       else fNeg (casimir3d Δ ℓ) (Δ + (j : ℝ))) =
      (Δ - ((ℓ : ℝ) + 1)) * fU + (δ ^ 2 / 4) * fV := by
    rw [hfU, hfV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [oddRpDiagODECoeffPole_eq_UV]; ring
  rw [heq]
  rcases hUV with ⟨hU, hV⟩ | hC
  · exact add_nonneg (mul_nonneg (by linarith) hU) (mul_nonneg (by positivity) hV)
  · exact hC

private theorem oddBoxFast_col_nonneg {S L ℓ : ℕ} (hS : 0 < S)
    {pPosCol pNegCol : WPolyI} {fPos fNeg : ℝ → ℝ → ℝ}
    {Δ0 hD t Δ δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ hD) (hΔ_eq : Δ0 + t = Δ)
    {hI h3I h4I Δ0I ΔI cI c4I pFullI : SInterval} {ΔTM cTM c4TM : TM2}
    {rhoPows : List SInterval} {box : OddFastBox}
    (hhI : hI.Mem S hD)
    (hh3 : ∀ τ, 0 ≤ τ → τ ≤ hD → h3I.Mem S (τ ^ 3))
    (hh4 : ∀ τ, 0 ≤ τ → τ ≤ hD → h4I.Mem S (τ ^ 4))
    (hΔ0I : Δ0I.Mem S Δ0)
    (hΔTM : ΔTM.Mem S hD (fun τ => Δ0 + τ))
    (hcTM : cTM.Mem S hD (fun τ => casimir3d (Δ0 + τ) ℓ))
    (hc2TM : cTM.Mem S hD (fun τ => 2 * diagODEC2 (Δ0 + τ) ℓ))
    (hc4TM : c4TM.Mem S hD (fun τ => diagODEC4 (Δ0 + τ) ℓ))
    (hΔI_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → ΔI.Mem S (Δ0 + τ))
    (hc2I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → cI.Mem S (2 * diagODEC2 (Δ0 + τ) ℓ))
    (hc4I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → c4I.Mem S (diagODEC4 (Δ0 + τ) ℓ))
    (hpFullAt : pFullI.Mem S (-(δ ^ 2 / 4)))
    (hrhoP : ∀ j < box.K, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j))
    (hPosC : WPolyEncloses S L pPosCol fPos)
    (hNegC : WPolyEncloses S L pNegCol fNeg)
    (hmode_ok : box.mode = 0 ∨ box.isPole = true)
    (hpole_ge : box.isPole = true → (ℓ : ℝ) + 1 ≤ Δ)
    (hok : checkOddBoxFastCol S L ℓ pPosCol pNegCol hI h3I h4I Δ0I ΔI cI c4I pFullI ΔTM cTM c4TM
      rhoPows (TM2.powListF S hI cTM (L / 2)) box = true) :
    0 ≤ ∑ j ∈ Finset.range box.K,
      (if box.isPole then oddRpDiagODECoeffPole Δ ℓ δ j else oddRpDiagODECoeff Δ ℓ δ j) *
        rhoCoord (1 / 2) ^ j *
        (if (ℓ + j) % 2 = 0 then fPos (casimir3d Δ ℓ) (Δ + (j : ℝ))
         else fNeg (casimir3d Δ ℓ) (Δ + (j : ℝ))) := by
  unfold checkOddBoxFastCol at hok
  simp only [TM2.strict_eq, SInterval.strictList_eq, TM2.strictList_eq] at hok
  by_cases hm0 : (box.mode == 0) = true
  · simp only [hm0, ↓reduceIte] at hok
    set kt := min (max box.K_tm (if box.isPole then 2 else 1)) box.K
    have hktK : kt ≤ box.K := Nat.min_le_right _ _
    cases hsp : oddRpDiagODECoeffsTM2Split S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I pFullI ℓ box.K
        box.K_tm box.isPole with
    | mk csTM rest_sp =>
      rcases rest_sp with ⟨csTail, ok⟩
      rw [hsp] at hok; cases ok
      · simp at hok
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have hode_m : (∀ k < kt, (csTM.getD k TM2.zero).Mem S hD
            (fun τ => if box.isPole then oddRpDiagODECoeffPole (Δ0 + τ) ℓ δ k
              else oddRpDiagODECoeff (Δ0 + τ) ℓ δ k)) ∧
            (∀ k, kt ≤ k → k < box.K → ∀ τ, 0 ≤ τ → τ ≤ hD →
              (csTail.getD (k - kt) SInterval.zero).Mem S
                (if box.isPole then oddRpDiagODECoeffPole (Δ0 + τ) ℓ δ k
                 else oddRpDiagODECoeff (Δ0 + τ) ℓ δ k)) := by
          cases hbp : box.isPole
          · have hkt : kt = min (max box.K_tm 1) box.K := by simp [kt, hbp]
            simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hsp ⊢; rw [hkt]
            have hm := oddRpDiagODECoeffsTM2Split_mem hS hhI hh3 hh4 ℓ box.K box.K_tm hΔTM hc2TM
              hc4TM hΔI_mem hc2I_mem hc4I_mem hpFullAt (by rw [hsp])
            dsimp only at hm; rw [hsp] at hm; dsimp only at hm; exact hm
          · have hkt : kt = min (max box.K_tm 2) box.K := by simp [kt, hbp]
            simp only [hbp, ↓reduceIte] at hsp ⊢; rw [hkt]
            have hm := oddRpDiagODECoeffsTM2Split_pole_mem hS hhI hh3 hh4 ℓ box.K box.K_tm hΔTM
              hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem hpFullAt (by rw [hsp])
            dsimp only at hm; rw [hsp] at hm; dsimp only at hm; exact hm
        have hhead := oddHeadColTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hPosC hNegC ℓ kt
          hode_m.1 (fun j hj => hrhoP j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S hD)
        have htail : ∀ τ, 0 ≤ τ → τ ≤ hD →
            (oddTailIFast_go S ΔI ℓ
              ((pPosCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                (TM2.rangeFast S hI))
              ((pNegCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                (TM2.rangeFast S hI))
              rhoPows csTail kt (box.K - kt) SInterval.zero).Mem S
            (∑ r ∈ Finset.range (box.K - kt),
              (if box.isPole then oddRpDiagODECoeffPole (Δ0 + τ) ℓ δ (kt + r)
               else oddRpDiagODECoeff (Δ0 + τ) ℓ δ (kt + r)) *
              rhoCoord (1 / 2) ^ (kt + r) *
              (if (ℓ + (kt + r)) % 2 = 0 then fPos (casimir3d (Δ0 + τ) ℓ)
                  (Δ0 + τ + ((kt + r : ℕ) : ℝ))
               else fNeg (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + ((kt + r : ℕ) : ℝ)))) :=
          fun τ h0 h1 => by
            have hm := oddTailIFast_go_mem hS (hΔI_mem τ h0 h1)
              (fun pI p hp => WPolyEncloses.hornerRangeRevTM2_mem hS hhI hp hPosC hcTM h0 h1)
              (fun pI p hp => WPolyEncloses.hornerRangeRevTM2_mem hS hhI hp hNegC hcTM h0 h1)
              (cF := fun j => if box.isPole then oddRpDiagODECoeffPole (Δ0 + τ) ℓ δ j
                else oddRpDiagODECoeff (Δ0 + τ) ℓ δ j) ℓ kt (box.K - kt)
              (fun r hr => by
                have := hode_m.2 (kt + r) (by omega) (by omega) τ h0 h1
                simpa [Nat.add_sub_cancel_left] using this)
              (fun r hr => hrhoP (kt + r) (by omega)) SInterval.zero 0 (SInterval.mem_zero S)
            simpa only [zero_add] using hm
        have htot := TM2.mem_addRemF hhead htail
        have hnn := TM2.nonneg_of_isNonnegF hS hhI (ht0.trans ht1) htot hok ht0 ht1
        rw [zero_add, ← sum_range_split_kt _ box.K kt hktK, hΔ_eq] at hnn; exact hnn
  · have hm0f : (box.mode == 0) = false := Bool.eq_false_iff.mpr hm0
    simp only [hm0f, Bool.false_eq_true, ↓reduceIte] at hok
    have hpole : box.isPole = true := by
      rcases hmode_ok with h | h
      · simp [h] at hm0
      · exact h
    set kt := min (max box.K_tm 2) box.K
    have hktK : kt ≤ box.K := Nat.min_le_right _ _
    cases hU : oddRpDiagODECoeffsTM2SplitU S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I pFullI ℓ box.K
        box.K_tm with
    | mk uTM restU =>
      rcases restU with ⟨uTail, okU⟩
      cases hV : oddRpDiagODECoeffsTM2SplitV S hI h3I h4I ΔTM cTM c4TM ΔI cI c4I pFullI ℓ box.K
          box.K_tm with
      | mk vTM restV =>
        rcases restV with ⟨vTail, okV⟩
        rw [hU, hV] at hok
        cases okU
        · simp at hok
        · cases okV
          · simp at hok
          · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.or_eq_true, Bool.and_eq_true] at hok
            have hmU := oddRpDiagODECoeffsTM2SplitU_mem hS hhI hh3 hh4 ℓ box.K box.K_tm hΔTM hc2TM
              hc4TM hΔI_mem hc2I_mem hc4I_mem hpFullAt (by rw [hU])
            dsimp only at hmU; rw [hU] at hmU; dsimp only at hmU
            have hmV := oddRpDiagODECoeffsTM2SplitV_mem hS hhI hh3 hh4 ℓ box.K box.K_tm hΔTM hc2TM
              hc4TM hΔI_mem hc2I_mem hc4I_mem hpFullAt (by rw [hV])
            dsimp only at hmV; rw [hV] at hmV; dsimp only at hmV
            have hacc : ∀ (cTM' : List TM2) (cTail' : List SInterval) (cF : ℝ → ℕ → ℝ),
                (∀ k < kt, (cTM'.getD k TM2.zero).Mem S hD (fun τ => cF (Δ0 + τ) k)) →
                (∀ k, kt ≤ k → k < box.K → ∀ τ, 0 ≤ τ → τ ≤ hD →
                  (cTail'.getD (k - kt) SInterval.zero).Mem S (cF (Δ0 + τ) k)) →
                ((oddHeadColTM2Fast_go S hI h3I h4I Δ0I ℓ
                    (pPosCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2)))
                    (pNegCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2)))
                    rhoPows cTM' kt TM2.zero).addRemF
                  (oddTailIFast_go S ΔI ℓ
                    ((pPosCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                      (TM2.rangeFast S hI))
                    ((pNegCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                      (TM2.rangeFast S hI))
                    rhoPows cTail' kt (box.K - kt) SInterval.zero)).Mem S hD
                  (fun τ => ∑ j ∈ Finset.range box.K, cF (Δ0 + τ) j * rhoCoord (1 / 2) ^ j *
                    (if (ℓ + j) % 2 = 0 then fPos (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + (j : ℝ))
                     else fNeg (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + (j : ℝ)))) :=
              fun cTM' cTail' cF h1 h2' => by
                have hh1 := oddHeadColTM2Fast_go_mem hS hhI hh3 hh4 hΔ0I hcTM hPosC hNegC ℓ kt
                  h1 (fun j hj => hrhoP j (by omega)) TM2.zero (fun _ => 0) (TM2.mem_zero S hD)
                have ht1' : ∀ τ, 0 ≤ τ → τ ≤ hD →
                    (oddTailIFast_go S ΔI ℓ
                      ((pPosCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                        (TM2.rangeFast S hI))
                      ((pNegCol.collapseRevTM2 S L (TM2.powListF S hI cTM (L / 2))).map
                        (TM2.rangeFast S hI))
                      rhoPows cTail' kt (box.K - kt) SInterval.zero).Mem S
                    (∑ r ∈ Finset.range (box.K - kt),
                      cF (Δ0 + τ) (kt + r) * rhoCoord (1 / 2) ^ (kt + r) *
                        (if (ℓ + (kt + r)) % 2 = 0 then fPos (casimir3d (Δ0 + τ) ℓ)
                            (Δ0 + τ + ((kt + r : ℕ) : ℝ))
                         else fNeg (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + ((kt + r : ℕ) : ℝ)))) :=
                  fun τ h0 h1' => by
                    have hm := oddTailIFast_go_mem hS (hΔI_mem τ h0 h1')
                      (fun pI p hp =>
                        WPolyEncloses.hornerRangeRevTM2_mem hS hhI hp hPosC hcTM h0 h1')
                      (fun pI p hp =>
                        WPolyEncloses.hornerRangeRevTM2_mem hS hhI hp hNegC hcTM h0 h1')
                      (cF := fun j => cF (Δ0 + τ) j) ℓ kt (box.K - kt)
                      (fun r hr => by
                        have := h2' (kt + r) (by omega) (by omega) τ h0 h1'
                        simpa [Nat.add_sub_cancel_left] using this)
                      (fun r hr => hrhoP (kt + r) (by omega)) SInterval.zero 0
                      (SInterval.mem_zero S)
                    simpa only [zero_add] using hm
                have hm := TM2.mem_addRemF hh1 ht1'
                convert hm using 1; ext τ; rw [zero_add, ← sum_range_split_kt _ box.K kt hktK]
            have haccU := hacc uTM uTail (fun x => oddRpDiagODECoeffPoleU x ℓ δ) hmU.1 hmU.2
            have haccV := hacc vTM vTail (fun x => oddRpDiagODECoeffPoleV x ℓ δ) hmV.1 hmV.2
            simp only [hpole, ↓reduceIte]
            refine oddHead_UV_nonneg_fk (hpole_ge hpole) ?_ rfl rfl
            rcases hok with ⟨hUok, hVok⟩ | hCok
            · left
              have pU := TM2.nonneg_of_isNonnegF hS hhI (ht0.trans ht1) haccU hUok ht0 ht1
              have pV := TM2.nonneg_of_isNonnegF hS hhI (ht0.trans ht1) haccV hVok ht0 ht1
              rw [hΔ_eq] at pU pV; exact ⟨pU, pV⟩
            · right
              have hdiff : (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))).Mem S hD
                  (fun τ => (Δ0 + τ) - ((ℓ : ℝ) + 1)) := by
                rw [TM2.subF_eq]
                have hm := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hD ((ℓ + 1 : ℕ) : ℤ))
                convert hm using 1; ext τ; push_cast; ring
              have hpNeg : pFullI.negF.Mem S (δ ^ 2 / 4) := by
                rw [SInterval.negF_eq]; simpa using SInterval.mem_neg hpFullAt
              have hcomb := TM2.mem_add (TM2.mem_mulFast hS hhI hh3 hh4 haccU hdiff)
                (TM2.mem_smulIF hS hpNeg haccV)
              rw [← TM2.addF_eq, ← TM2.smulIFast_eq] at hcomb
              have pC := TM2.nonneg_of_isNonnegF hS hhI (ht0.trans ht1) hcomb hCok ht0 ht1
              rw [hΔ_eq] at pC; linarith

private theorem oddBoxFast_lin_nonneg {S L ℓ : ℕ} (hS : 0 < S)
    {pPosQ2 pNegQ2 : WPolyQ2} {fPosQ fNegQ : ℝ → ℝ → ℝ → ℝ → ℝ} {fPosC fNegC : ℝ → ℝ → ℝ}
    {Δ0 hD t Δ hs he ts0 te0 δ0 δ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ hD) (hΔ_eq : Δ0 + t = Δ)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    (hts0_lo : -hs ≤ ts0) (hts0_hi : ts0 ≤ hs) (hte0_lo : -he ≤ te0) (hte0_hi : te0 ≤ he)
    (hδ_eq : δ0 + (te0 - ts0) = δ)
    (hfPosAt : ∀ C p, fPosQ ts0 te0 C p = fPosC C p)
    (hfNegAt : ∀ C p, fNegQ ts0 te0 C p = fNegC C p)
    {hI h3I h4I Δ0I ΔI cI c4I hsI heI hsSym heSym hs2I hseSym he2I hδSym p0I p1I premI p1hδ2
      pFullI : SInterval} {ΔTM cTM c4TM : TM2}
    {rhoPows qPColI qNColI : List SInterval} {box : OddFastBox}
    (hhI : hI.Mem S hD)
    (hh3 : ∀ τ, 0 ≤ τ → τ ≤ hD → h3I.Mem S (τ ^ 3))
    (hh4 : ∀ τ, 0 ≤ τ → τ ≤ hD → h4I.Mem S (τ ^ 4))
    (hΔ0I : Δ0I.Mem S Δ0) (hhsI : hsI.Mem S hs) (hheI : heI.Mem S he)
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhs2 : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2))
    (hhse : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te))
    (hhe2 : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2))
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    (hp0I : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1I : p1I.Mem S (-(δ0 / 2)))
    (hpremI : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12I : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFullI : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hΔTM : ΔTM.Mem S hD (fun τ => Δ0 + τ))
    (hcTM : cTM.Mem S hD (fun τ => casimir3d (Δ0 + τ) ℓ))
    (hc2TM : cTM.Mem S hD (fun τ => 2 * diagODEC2 (Δ0 + τ) ℓ))
    (hc4TM : c4TM.Mem S hD (fun τ => diagODEC4 (Δ0 + τ) ℓ))
    (hΔI_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → ΔI.Mem S (Δ0 + τ))
    (hc2I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → cI.Mem S (2 * diagODEC2 (Δ0 + τ) ℓ))
    (hc4I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → c4I.Mem S (diagODEC4 (Δ0 + τ) ℓ))
    (hcPI : ∀ τ, 0 ≤ τ → τ ≤ hD → ∀ i ≤ L / 2,
      ((cI.powListF S (L / 2)).getD i SInterval.zero).Mem S (casimir3d (Δ0 + τ) ℓ ^ i))
    (hrhoP : ∀ j < box.K, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j))
    (hPos : WPolyQ2Encloses S L hs he pPosQ2 fPosQ)
    (hNeg : WPolyQ2Encloses S L hs he pNegQ2 fNegQ)
    (htailQ2 : ∀ (kt' : ℕ) (cTail' : List SInterval) (cF : ℝ → ℝ → ℕ → ℝ),
      kt' ≤ box.K →
      (∀ k, kt' ≤ k → k < box.K → ∀ tδ τ, -(hs + he) ≤ tδ → tδ ≤ hs + he → 0 ≤ τ → τ ≤ hD →
        (cTail'.getD (k - kt') SInterval.zero).Mem S (cF tδ τ k)) →
      ∀ ts te τ, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → 0 ≤ τ → τ ≤ hD →
        (oddTailIFast_go S ΔI ℓ qPColI qNColI rhoPows cTail' kt' (box.K - kt')
          SInterval.zero).Mem S
        (∑ r ∈ Finset.range (box.K - kt'),
          cF (te - ts) τ (kt' + r) * rhoCoord (1 / 2) ^ (kt' + r) *
            (if (ℓ + (kt' + r)) % 2 = 0 then fPosC (casimir3d (Δ0 + τ) ℓ)
                (Δ0 + τ + ((kt' + r : ℕ) : ℝ))
             else fNegC (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + ((kt' + r : ℕ) : ℝ)))))
    (hmode_ok : box.mode = 1 ∨ box.isPole = true)
    (hpole_ge : box.isPole = true → (ℓ : ℝ) + 1 ≤ Δ)
    (hok : checkOddBoxFastLin S L ℓ pPosQ2 pNegQ2 hI h3I h4I Δ0I ΔI cI c4I hsI heI hsSym heSym
      hs2I hseSym he2I hδSym p0I p1I premI p1hδ2 pFullI ΔTM cTM c4TM rhoPows qPColI qNColI
      (TM2.powListF S hI cTM (L / 2)) (cI.powListF S (L / 2)) box = true) :
    0 ≤ ∑ j ∈ Finset.range box.K,
      (if box.isPole then oddRpDiagODECoeffPole Δ ℓ δ j else oddRpDiagODECoeff Δ ℓ δ j) *
        rhoCoord (1 / 2) ^ j *
        (if (ℓ + j) % 2 = 0 then fPosC (casimir3d Δ ℓ) (Δ + (j : ℝ))
         else fNegC (casimir3d Δ ℓ) (Δ + (j : ℝ))) := by
  unfold checkOddBoxFastLin at hok
  simp only [SInterval.strictList_eq, TM2.strictList_eq, TM2Lin.strictList_eq,
    TM2Quad2.strict_eq] at hok
  by_cases hm1 : (box.mode == 1) = true
  · simp only [hm1, ↓reduceIte] at hok
    set kt := min (max box.K_tm (if box.isPole then 2 else 1)) box.K
    have hktK : kt ≤ box.K := Nat.min_le_right _ _
    cases hsp : oddRpDiagODECoeffsLinSplit S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm box.isPole with
    | mk csTM rest_sp =>
      rcases rest_sp with ⟨csTail, ok⟩
      rw [hsp] at hok; cases ok
      · simp at hok
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have hode_m : (∀ k < kt, (csTM.getD k TM2Lin.zero).Mem S (hs + he) hD
            (fun tδ τ => if box.isPole then oddRpDiagODECoeffPole (Δ0 + τ) ℓ (δ0 + tδ) k
              else oddRpDiagODECoeff (Δ0 + τ) ℓ (δ0 + tδ) k)) ∧
            (∀ k, kt ≤ k → k < box.K → ∀ tδ τ, -(hs + he) ≤ tδ → tδ ≤ hs + he → 0 ≤ τ → τ ≤ hD →
              (csTail.getD (k - kt) SInterval.zero).Mem S
                (if box.isPole then oddRpDiagODECoeffPole (Δ0 + τ) ℓ (δ0 + tδ) k
                 else oddRpDiagODECoeff (Δ0 + τ) ℓ (δ0 + tδ) k)) := by
          cases hbp : box.isPole
          · have hkt : kt = min (max box.K_tm 1) box.K := by simp [kt, hbp]
            simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hsp ⊢; rw [hkt]
            have hm := oddRpDiagODECoeffsLinSplit_mem hS hhI hh3 hh4 hp0I hp1I hpremI hp12I
              hpFullI hhδSym ℓ box.K box.K_tm hΔTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
              (by rw [hsp])
            dsimp only at hm; rw [hsp] at hm; dsimp only at hm; exact hm
          · have hkt : kt = min (max box.K_tm 2) box.K := by simp [kt, hbp]
            simp only [hbp, ↓reduceIte] at hsp ⊢; rw [hkt]
            have hm := oddRpDiagODECoeffsLinSplit_pole_mem hS hhI hh3 hh4 hp0I hp1I hpremI hp12I
              hpFullI hhδSym ℓ box.K box.K_tm hΔTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
              (by rw [hsp])
            dsimp only at hm; rw [hsp] at hm; dsimp only at hm; exact hm
        have hhead := oddHeadLinFast_go_mem hS hhI hh3 hh4 hΔ0I hΔI_mem hhsSym hheSym hhs2 hhse
          hhe2 hhδSym hcTM hcPI hPos hNeg ℓ kt hode_m.1 (fun j hj => hrhoP j (by omega))
          TM2Quad2.zero (fun _ _ _ => 0) (TM2Quad2.mem_zero S hs he hD)
        have htot := TM2Quad2.mem_addRemI hhead (htailQ2 kt csTail _ hktK hode_m.2)
        have hnn := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhsI hheI hhs_nn hhe_nn htot hok
          hts0_lo hts0_hi hte0_lo hte0_hi ht0 ht1
        simp only [zero_add, hfPosAt, hfNegAt, hδ_eq, hΔ_eq] at hnn
        rw [← sum_range_split_kt _ box.K kt hktK] at hnn; exact hnn
  · have hm1f : (box.mode == 1) = false := Bool.eq_false_iff.mpr hm1
    simp only [hm1f, Bool.false_eq_true, ↓reduceIte] at hok
    have hpole : box.isPole = true := by
      rcases hmode_ok with h | h
      · simp [h] at hm1
      · exact h
    set kt := min (max box.K_tm 2) box.K
    have hktK : kt ≤ box.K := Nat.min_le_right _ _
    cases hU : oddRpDiagODECoeffsLinSplitU S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
    | mk uTM restU =>
      rcases restU with ⟨uTail, okU⟩
      cases hV : oddRpDiagODECoeffsLinSplitV S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
          ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
      | mk vTM restV =>
        rcases restV with ⟨vTail, okV⟩
        rw [hU, hV] at hok
        cases okU
        · simp at hok
        · cases okV
          · simp at hok
          · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.or_eq_true, Bool.and_eq_true] at hok
            have hmU := oddRpDiagODECoeffsLinSplitU_mem hS hhI hh3 hh4 hp0I hp1I hpremI hp12I
              hpFullI hhδSym ℓ box.K box.K_tm hΔTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
              (by rw [hU])
            dsimp only at hmU; rw [hU] at hmU; dsimp only at hmU
            have hmV := oddRpDiagODECoeffsLinSplitV_mem hS hhI hh3 hh4 hp0I hp1I hpremI hp12I
              hpFullI hhδSym ℓ box.K box.K_tm hΔTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
              (by rw [hV])
            dsimp only at hmV; rw [hV] at hmV; dsimp only at hmV
            have haccU := TM2Quad2.mem_addRemI
              (oddHeadLinFast_go_mem hS hhI hh3 hh4 hΔ0I hΔI_mem hhsSym hheSym hhs2 hhse hhe2
                hhδSym hcTM hcPI hPos hNeg ℓ kt hmU.1 (fun j hj => hrhoP j (by omega))
                TM2Quad2.zero (fun _ _ _ => 0) (TM2Quad2.mem_zero S hs he hD))
              (htailQ2 kt uTail _ hktK hmU.2)
            have haccV := TM2Quad2.mem_addRemI
              (oddHeadLinFast_go_mem hS hhI hh3 hh4 hΔ0I hΔI_mem hhsSym hheSym hhs2 hhse hhe2
                hhδSym hcTM hcPI hPos hNeg ℓ kt hmV.1 (fun j hj => hrhoP j (by omega))
                TM2Quad2.zero (fun _ _ _ => 0) (TM2Quad2.mem_zero S hs he hD))
              (htailQ2 kt vTail _ hktK hmV.2)
            simp only [hpole, ↓reduceIte]
            refine oddHead_UV_nonneg_fk (hpole_ge hpole) ?_ rfl rfl
            rcases hok with ⟨hUok, hVok⟩ | hCok
            · left
              have pU := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhsI hheI hhs_nn hhe_nn haccU hUok
                hts0_lo hts0_hi hte0_lo hte0_hi ht0 ht1
              have pV := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhsI hheI hhs_nn hhe_nn haccV hVok
                hts0_lo hts0_hi hte0_lo hte0_hi ht0 ht1
              simp only [zero_add, hfPosAt, hfNegAt, hδ_eq, hΔ_eq] at pU pV
              rw [← sum_range_split_kt _ box.K kt hktK] at pU pV; exact ⟨pU, pV⟩
            · right
              have hdiff : (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))).Mem S hD
                  (fun τ => (Δ0 + τ) - ((ℓ : ℝ) + 1)) := by
                rw [TM2.subF_eq]
                have hm := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hD ((ℓ + 1 : ℕ) : ℤ))
                convert hm using 1; ext τ; push_cast; ring
              have hcomb := TM2Quad2.mem_add
                (TM2Quad2.mem_smulTM2Fast hS hhI hh3 hh4 hdiff haccU)
                (TM2Quad2.mem_mulF hS hhI hhsI hheI (qDel2TM2Quad2_mem_fk hS hp0I hp1I) haccV)
              rw [← TM2Quad2.addF_eq] at hcomb
              have pC := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhsI hheI hhs_nn hhe_nn hcomb hCok
                hts0_lo hts0_hi hte0_lo hte0_hi ht0 ht1
              simp only [zero_add, hfPosAt, hfNegAt, hδ_eq, hΔ_eq] at pC
              rw [← sum_range_split_kt _ box.K kt hktK,
                ← sum_range_split_kt _ box.K kt hktK] at pC
              exact pC

private theorem oddBoxFast_q2_nonneg {S L ℓ : ℕ} (hS : 0 < S)
    {pPosQ2 pNegQ2 : WPolyQ2} {fPosQ fNegQ : ℝ → ℝ → ℝ → ℝ → ℝ} {fPosC fNegC : ℝ → ℝ → ℝ}
    {Δ0 hD t Δ hs he ts0 te0 δ0 δ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ hD) (hΔ_eq : Δ0 + t = Δ)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    (hts0_lo : -hs ≤ ts0) (hts0_hi : ts0 ≤ hs) (hte0_lo : -he ≤ te0) (hte0_hi : te0 ≤ he)
    (hδ_eq : δ0 + (te0 - ts0) = δ)
    (hfPosAt : ∀ C p, fPosQ ts0 te0 C p = fPosC C p)
    (hfNegAt : ∀ C p, fNegQ ts0 te0 C p = fNegC C p)
    {hI h3I h4I Δ0I ΔI cI c4I hsI heI hsSym heSym hs2I hseSym he2I hδSym p0I p1I premI p1hδ2
      pFullI : SInterval} {ΔTM cTM c4TM : TM2}
    {rhoPows qPColI qNColI : List SInterval} {box : OddFastBox}
    (hhI : hI.Mem S hD)
    (hh3 : ∀ τ, 0 ≤ τ → τ ≤ hD → h3I.Mem S (τ ^ 3))
    (hh4 : ∀ τ, 0 ≤ τ → τ ≤ hD → h4I.Mem S (τ ^ 4))
    (hΔ0I : Δ0I.Mem S Δ0) (hhsI : hsI.Mem S hs) (hheI : heI.Mem S he)
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhs2 : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2))
    (hhse : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te))
    (hhe2 : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2))
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    (hp0I : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1I : p1I.Mem S (-(δ0 / 2)))
    (hpremI : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12I : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFullI : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hΔTM : ΔTM.Mem S hD (fun τ => Δ0 + τ))
    (hcTM : cTM.Mem S hD (fun τ => casimir3d (Δ0 + τ) ℓ))
    (hc2TM : cTM.Mem S hD (fun τ => 2 * diagODEC2 (Δ0 + τ) ℓ))
    (hc4TM : c4TM.Mem S hD (fun τ => diagODEC4 (Δ0 + τ) ℓ))
    (hΔI_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → ΔI.Mem S (Δ0 + τ))
    (hc2I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → cI.Mem S (2 * diagODEC2 (Δ0 + τ) ℓ))
    (hc4I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → c4I.Mem S (diagODEC4 (Δ0 + τ) ℓ))
    (hrhoP : ∀ j < box.K, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j))
    (hPos : WPolyQ2Encloses S L hs he pPosQ2 fPosQ)
    (hNeg : WPolyQ2Encloses S L hs he pNegQ2 fNegQ)
    (htailQ2 : ∀ (kt' : ℕ) (cTail' : List SInterval) (cF : ℝ → ℝ → ℕ → ℝ),
      kt' ≤ box.K →
      (∀ k, kt' ≤ k → k < box.K → ∀ tδ τ, -(hs + he) ≤ tδ → tδ ≤ hs + he → 0 ≤ τ → τ ≤ hD →
        (cTail'.getD (k - kt') SInterval.zero).Mem S (cF tδ τ k)) →
      ∀ ts te τ, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → 0 ≤ τ → τ ≤ hD →
        (oddTailIFast_go S ΔI ℓ qPColI qNColI rhoPows cTail' kt' (box.K - kt')
          SInterval.zero).Mem S
        (∑ r ∈ Finset.range (box.K - kt'),
          cF (te - ts) τ (kt' + r) * rhoCoord (1 / 2) ^ (kt' + r) *
            (if (ℓ + (kt' + r)) % 2 = 0 then fPosC (casimir3d (Δ0 + τ) ℓ)
                (Δ0 + τ + ((kt' + r : ℕ) : ℝ))
             else fNegC (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + ((kt' + r : ℕ) : ℝ)))))
    (hmode_ok : box.mode = 2 ∨ box.isPole = true)
    (hpole_ge : box.isPole = true → (ℓ : ℝ) + 1 ≤ Δ)
    (hok : checkOddBoxFastQ2 S L ℓ pPosQ2 pNegQ2 hI h3I h4I Δ0I ΔI cI c4I hsI heI hsSym heSym
      hs2I hseSym he2I hδSym p0I p1I premI p1hδ2 pFullI ΔTM cTM c4TM rhoPows qPColI qNColI
      (TM2.powListF S hI cTM (L / 2)) box = true) :
    0 ≤ ∑ j ∈ Finset.range box.K,
      (if box.isPole then oddRpDiagODECoeffPole Δ ℓ δ j else oddRpDiagODECoeff Δ ℓ δ j) *
        rhoCoord (1 / 2) ^ j *
        (if (ℓ + j) % 2 = 0 then fPosC (casimir3d Δ ℓ) (Δ + (j : ℝ))
         else fNegC (casimir3d Δ ℓ) (Δ + (j : ℝ))) := by
  unfold checkOddBoxFastQ2 at hok
  simp only [SInterval.strictList_eq, TM2.strictList_eq, TM2Lin.strictList_eq,
    TM2Quad2.strict_eq] at hok
  by_cases hm2 : (box.mode == 2) = true
  · simp only [hm2, ↓reduceIte] at hok
    set kt := min (max box.K_tm (if box.isPole then 2 else 1)) box.K
    have hktK : kt ≤ box.K := Nat.min_le_right _ _
    cases hsp : oddRpDiagODECoeffsLinSplit S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm box.isPole with
    | mk csTM rest_sp =>
      rcases rest_sp with ⟨csTail, ok⟩
      rw [hsp] at hok; cases ok
      · simp at hok
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have hode_m : (∀ k < kt, (csTM.getD k TM2Lin.zero).Mem S (hs + he) hD
            (fun tδ τ => if box.isPole then oddRpDiagODECoeffPole (Δ0 + τ) ℓ (δ0 + tδ) k
              else oddRpDiagODECoeff (Δ0 + τ) ℓ (δ0 + tδ) k)) ∧
            (∀ k, kt ≤ k → k < box.K → ∀ tδ τ, -(hs + he) ≤ tδ → tδ ≤ hs + he → 0 ≤ τ → τ ≤ hD →
              (csTail.getD (k - kt) SInterval.zero).Mem S
                (if box.isPole then oddRpDiagODECoeffPole (Δ0 + τ) ℓ (δ0 + tδ) k
                 else oddRpDiagODECoeff (Δ0 + τ) ℓ (δ0 + tδ) k)) := by
          cases hbp : box.isPole
          · have hkt : kt = min (max box.K_tm 1) box.K := by simp [kt, hbp]
            simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hsp ⊢; rw [hkt]
            have hm := oddRpDiagODECoeffsLinSplit_mem hS hhI hh3 hh4 hp0I hp1I hpremI hp12I
              hpFullI hhδSym ℓ box.K box.K_tm hΔTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
              (by rw [hsp])
            dsimp only at hm; rw [hsp] at hm; dsimp only at hm; exact hm
          · have hkt : kt = min (max box.K_tm 2) box.K := by simp [kt, hbp]
            simp only [hbp, ↓reduceIte] at hsp ⊢; rw [hkt]
            have hm := oddRpDiagODECoeffsLinSplit_pole_mem hS hhI hh3 hh4 hp0I hp1I hpremI hp12I
              hpFullI hhδSym ℓ box.K box.K_tm hΔTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
              (by rw [hsp])
            dsimp only at hm; rw [hsp] at hm; dsimp only at hm; exact hm
        have hhead := oddHeadQ2Fast_go_mem hS hhI hh3 hh4 hΔ0I hhsSym hheSym hhs2 hhse hhe2 hhδSym
          hcTM hPos hNeg ℓ kt hode_m.1 (fun j hj => hrhoP j (by omega)) TM2Quad2.zero
          (fun _ _ _ => 0) (TM2Quad2.mem_zero S hs he hD)
        have htot := TM2Quad2.mem_addRemI hhead (htailQ2 kt csTail _ hktK hode_m.2)
        have hnn := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhsI hheI hhs_nn hhe_nn htot hok
          hts0_lo hts0_hi hte0_lo hte0_hi ht0 ht1
        simp only [zero_add, hfPosAt, hfNegAt, hδ_eq, hΔ_eq] at hnn
        rw [← sum_range_split_kt _ box.K kt hktK] at hnn; exact hnn
  · have hm2f : (box.mode == 2) = false := Bool.eq_false_iff.mpr hm2
    simp only [hm2f, Bool.false_eq_true, ↓reduceIte] at hok
    have hpole : box.isPole = true := by
      rcases hmode_ok with h | h
      · simp [h] at hm2
      · exact h
    set kt := min (max box.K_tm 2) box.K
    have hktK : kt ≤ box.K := Nat.min_le_right _ _
    cases hU : oddRpDiagODECoeffsLinSplitU S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
        ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
    | mk uTM restU =>
      rcases restU with ⟨uTail, okU⟩
      cases hV : oddRpDiagODECoeffsLinSplitV S hI h3I h4I p0I p1I premI p1hδ2 pFullI hδSym
          ΔTM cTM c4TM ΔI cI c4I ℓ box.K box.K_tm with
      | mk vTM restV =>
        rcases restV with ⟨vTail, okV⟩
        rw [hU, hV] at hok
        cases okU
        · simp at hok
        · cases okV
          · simp at hok
          · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.or_eq_true, Bool.and_eq_true] at hok
            have hmU := oddRpDiagODECoeffsLinSplitU_mem hS hhI hh3 hh4 hp0I hp1I hpremI hp12I
              hpFullI hhδSym ℓ box.K box.K_tm hΔTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
              (by rw [hU])
            dsimp only at hmU; rw [hU] at hmU; dsimp only at hmU
            have hmV := oddRpDiagODECoeffsLinSplitV_mem hS hhI hh3 hh4 hp0I hp1I hpremI hp12I
              hpFullI hhδSym ℓ box.K box.K_tm hΔTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
              (by rw [hV])
            dsimp only at hmV; rw [hV] at hmV; dsimp only at hmV
            have haccU := TM2Quad2.mem_addRemI
              (oddHeadQ2Fast_go_mem hS hhI hh3 hh4 hΔ0I hhsSym hheSym hhs2 hhse hhe2 hhδSym hcTM
                hPos hNeg ℓ kt hmU.1 (fun j hj => hrhoP j (by omega)) TM2Quad2.zero (fun _ _ _ => 0)
                (TM2Quad2.mem_zero S hs he hD))
              (htailQ2 kt uTail _ hktK hmU.2)
            have haccV := TM2Quad2.mem_addRemI
              (oddHeadQ2Fast_go_mem hS hhI hh3 hh4 hΔ0I hhsSym hheSym hhs2 hhse hhe2 hhδSym hcTM
                hPos hNeg ℓ kt hmV.1 (fun j hj => hrhoP j (by omega)) TM2Quad2.zero (fun _ _ _ => 0)
                (TM2Quad2.mem_zero S hs he hD))
              (htailQ2 kt vTail _ hktK hmV.2)
            simp only [hpole, ↓reduceIte]
            refine oddHead_UV_nonneg_fk (hpole_ge hpole) ?_ rfl rfl
            rcases hok with ⟨hUok, hVok⟩ | hCok
            · left
              have pU := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhsI hheI hhs_nn hhe_nn haccU hUok
                hts0_lo hts0_hi hte0_lo hte0_hi ht0 ht1
              have pV := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhsI hheI hhs_nn hhe_nn haccV hVok
                hts0_lo hts0_hi hte0_lo hte0_hi ht0 ht1
              simp only [zero_add, hfPosAt, hfNegAt, hδ_eq, hΔ_eq] at pU pV
              rw [← sum_range_split_kt _ box.K kt hktK] at pU pV; exact ⟨pU, pV⟩
            · right
              have hdiff : (ΔTM.subF (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))).Mem S hD
                  (fun τ => (Δ0 + τ) - ((ℓ : ℝ) + 1)) := by
                rw [TM2.subF_eq]
                have hm := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hD ((ℓ + 1 : ℕ) : ℤ))
                convert hm using 1; ext τ; push_cast; ring
              have hcomb := TM2Quad2.mem_add
                (TM2Quad2.mem_smulTM2Fast hS hhI hh3 hh4 hdiff haccU)
                (TM2Quad2.mem_mulF hS hhI hhsI hheI (qDel2TM2Quad2_mem_fk hS hp0I hp1I) haccV)
              rw [← TM2Quad2.addF_eq] at hcomb
              have pC := TM2Quad2.nonneg_of_isNonnegBern hS hhI hhsI hheI hhs_nn hhe_nn hcomb hCok
                hts0_lo hts0_hi hte0_lo hte0_hi ht0 ht1
              simp only [zero_add, hfPosAt, hfNegAt, hδ_eq, hΔ_eq] at pC
              rw [← sum_range_split_kt _ box.K kt hktK,
                ← sum_range_split_kt _ box.K kt hktK] at pC
              exact pC

private theorem SInterval.of_strict_let {x : SInterval} {f : SInterval → Bool} {P : Prop}
    (h : x.strict f = true) (k : ∀ y : SInterval, y = x → f y = true → P) : P :=
  k x rfl (by rwa [SInterval.strict_eq] at h)

private theorem TM2.of_strict_let {x : TM2} {f : TM2 → Bool} {P : Prop}
    (h : x.strict f = true) (k : ∀ y : TM2, y = x → f y = true → P) : P :=
  k x rfl (by rwa [TM2.strict_eq] at h)

private theorem SInterval.of_strictList_let {x : List SInterval} {f : List SInterval → Bool}
    {P : Prop} (h : SInterval.strictList x f = true)
    (k : ∀ y : List SInterval, y = x → f y = true → P) : P :=
  k x rfl (by rwa [SInterval.strictList_eq] at h)

private theorem TM2.of_strictList {x : List TM2} {f : List TM2 → Bool}
    (h : TM2.strictList x f = true) : f x = true := by rwa [TM2.strictList_eq] at h

private theorem box_shift_le_fk {loN hiN : ℤ} {D : ℕ} {Δ : ℝ}
    (hΔhi : Δ ≤ (hiN : ℝ) / (D : ℝ)) :
    Δ - (loN : ℝ) / (D : ℝ) ≤ ((hiN - loN : ℤ) : ℝ) / (D : ℝ) := by
  have h : (loN : ℝ) / (D : ℝ) + ((hiN - loN : ℤ) : ℝ) / (D : ℝ) = (hiN : ℝ) / (D : ℝ) := by
    rw [← add_div]; push_cast; ring
  linarith

private theorem rect_bounds_fk {a b : ℤ} {D : ℕ} {x : ℝ}
    (hx0 : (a : ℝ) / (D : ℝ) ≤ x) (hx1 : x ≤ (b : ℝ) / (D : ℝ)) :
    -(((b - a : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ)) ≤ x - ((a + b : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) ∧
    x - ((a + b : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) ≤ ((b - a : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) := by
  have hlo : ((a + b : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) - ((b - a : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) =
      (a : ℝ) / (D : ℝ) := by
    rw [← sub_div]; push_cast; rw [show (a : ℝ) + (b : ℝ) - ((b : ℝ) - (a : ℝ)) = 2 * (a : ℝ) by
      ring, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hhi : ((a + b : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) + ((b - a : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) =
      (b : ℝ) / (D : ℝ) := by
    rw [← add_div]; push_cast; rw [show (a : ℝ) + (b : ℝ) + ((b : ℝ) - (a : ℝ)) = 2 * (b : ℝ) by
      ring, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact ⟨by linarith, by linarith⟩

private theorem oddBoxFast_c4_mem_fk {S ℓ : ℕ} (hS : 0 < S) {Δ0 hD : ℝ}
    {hI h3I h4I : SInterval} {ΔTM c4TM : TM2}
    (hhI : hI.Mem S hD)
    (hh3 : ∀ τ, 0 ≤ τ → τ ≤ hD → h3I.Mem S (τ ^ 3))
    (hh4 : ∀ τ, 0 ≤ τ → τ ≤ hD → h4I.Mem S (τ ^ 4))
    (hΔTM : ΔTM.Mem S hD (fun τ => Δ0 + τ))
    (ec4TM : c4TM = ((ΔTM.subF (TM2.ofInt S 1)).mulFast S hI h3I h4I
      (ΔTM.subF (TM2.ofInt S 2))).smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ)) :
    c4TM.Mem S hD (fun τ => diagODEC4 (Δ0 + τ) ℓ) := by
  rw [ec4TM]; simp only [TM2.subF_eq]
  have hm := TM2.mem_smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ)
    (TM2.mem_mulFast hS hhI hh3 hh4 (TM2.mem_sub hΔTM (TM2.mem_ofInt hS hD 1))
      (TM2.mem_sub hΔTM (TM2.mem_ofInt hS hD 2)))
  convert hm using 1; ext τ; unfold diagODEC4; push_cast; ring

private theorem oddBoxFast_pFull_mem_fk {S : ℕ} (hS : 0 < S) {s0 e0 hs he : ℝ}
    {sMid eMid hsI heI δ0I hδI hδ2 p0I p1I premI p1hδ2 pFullI : SInterval}
    (hsMidM : sMid.Mem S s0) (heMidM : eMid.Mem S e0)
    (hhsI : hsI.Mem S hs) (hheI : heI.Mem S he)
    (eδ0I : δ0I = eMid.subF sMid) (ehδI : hδI = hsI.addF heI)
    (ehδ2 : hδ2 = ⟨0, (hδI.mulFast S hδI).hi⟩)
    (ep0I : p0I = ((δ0I.mulFast S δ0I).divNat 4).negF)
    (ep1I : p1I = (δ0I.divNat 2).negF)
    (epremI : premI = (hδ2.divNat 4).negF)
    (ep1hδ2 : p1hδ2 = p1I.mulFast S hδ2)
    (epFullI : pFullI = (p0I.addF (p1I.mulFast S ⟨-hδI.hi, hδI.hi⟩)).addF premI) :
    (∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → (SInterval.mk (-hδI.hi) hδI.hi).Mem S tδ) ∧
    p0I.Mem S (-((e0 - s0) ^ 2 / 4)) ∧
    p1I.Mem S (-((e0 - s0) / 2)) ∧
    (∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → premI.Mem S (-(tδ ^ 2 / 4))) ∧
    (∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → p1hδ2.Mem S (-((e0 - s0) / 2) * tδ ^ 2)) ∧
    (∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → pFullI.Mem S (-(((e0 - s0) + tδ) ^ 2 / 4))) := by
  have hδ0I : δ0I.Mem S (e0 - s0) := by
    rw [eδ0I, SInterval.subF_eq]; exact SInterval.mem_sub heMidM hsMidM
  have hhδI : hδI.Mem S (hs + he) := by
    rw [ehδI, SInterval.addF_eq]; exact SInterval.mem_add hhsI hheI
  have hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → (SInterval.mk (-hδI.hi) hδI.hi).Mem S tδ :=
    fun tδ h0 h1 => SInterval.mem_symHalf hS hhδI h0 h1
  have hhδ2 : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδ2.Mem S (tδ ^ 2) := fun tδ h0 h1 => by
    rw [ehδ2, SInterval.mulFast_eq]; exact SInterval.mem_sqHalf hS hhδI h0 h1
  have hp0I : p0I.Mem S (-((e0 - s0) ^ 2 / 4)) := by
    rw [ep0I, SInterval.negF_eq, SInterval.mulFast_eq]
    simpa [sq] using SInterval.mem_neg (SInterval.mem_divNat hS (SInterval.mem_mulF hS hδ0I hδ0I)
      (by decide : 0 < 4))
  have hp1I : p1I.Mem S (-((e0 - s0) / 2)) := by
    rw [ep1I, SInterval.negF_eq]
    simpa using SInterval.mem_neg (SInterval.mem_divNat hS hδ0I (by decide : 0 < 2))
  have hpremI : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → premI.Mem S (-(tδ ^ 2 / 4)) :=
    fun tδ h0 h1 => by
      rw [epremI, SInterval.negF_eq]
      simpa using SInterval.mem_neg (SInterval.mem_divNat hS (hhδ2 tδ h0 h1) (by decide : 0 < 4))
  have hp12I : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → p1hδ2.Mem S (-((e0 - s0) / 2) * tδ ^ 2) :=
    fun tδ h0 h1 => by
      rw [ep1hδ2, SInterval.mulFast_eq]; exact SInterval.mem_mulF hS hp1I (hhδ2 tδ h0 h1)
  have hpFullI : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he →
      pFullI.Mem S (-(((e0 - s0) + tδ) ^ 2 / 4)) := fun tδ h0 h1 => by
    rw [epFullI]; simp only [SInterval.addF_eq, SInterval.mulFast_eq]
    have hm := SInterval.mem_add
      (SInterval.mem_add hp0I (SInterval.mem_mulF hS hp1I (hhδSym tδ h0 h1))) (hpremI tδ h0 h1)
    convert hm using 1; ring
  exact ⟨hhδSym, hp0I, hp1I, hpremI, hp12I, hpFullI⟩

private theorem oddBoxFast_quad_nonneg {S L ℓ : ℕ} (hS : 0 < S)
    {pPosQ2 pNegQ2 : WPolyQ2} {pPosCol pNegCol : WPolyI}
    {fPosQ fNegQ : ℝ → ℝ → ℝ → ℝ → ℝ} {fPosC fNegC : ℝ → ℝ → ℝ}
    {Δ0 hD t Δ hs he ts0 te0 δ0 δ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ hD) (hΔ_eq : Δ0 + t = Δ)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    (hts0_lo : -hs ≤ ts0) (hts0_hi : ts0 ≤ hs) (hte0_lo : -he ≤ te0) (hte0_hi : te0 ≤ he)
    (hδ_eq : δ0 + (te0 - ts0) = δ)
    (hfPosAt : ∀ C p, fPosQ ts0 te0 C p = fPosC C p)
    (hfNegAt : ∀ C p, fNegQ ts0 te0 C p = fNegC C p)
    {hI h3I h4I Δ0I ΔI cI c4I hsI heI hδSym p0I p1I premI p1hδ2 pFullI : SInterval}
    {ΔTM cTM c4TM : TM2} {rhoPows : List SInterval} {box : OddFastBox}
    (hhI : hI.Mem S hD)
    (hh3 : ∀ τ, 0 ≤ τ → τ ≤ hD → h3I.Mem S (τ ^ 3))
    (hh4 : ∀ τ, 0 ≤ τ → τ ≤ hD → h4I.Mem S (τ ^ 4))
    (hΔ0I : Δ0I.Mem S Δ0) (hhsI : hsI.Mem S hs) (hheI : heI.Mem S he)
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    (hp0I : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1I : p1I.Mem S (-(δ0 / 2)))
    (hpremI : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12I : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFullI : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hΔTM : ΔTM.Mem S hD (fun τ => Δ0 + τ))
    (hcTM : cTM.Mem S hD (fun τ => casimir3d (Δ0 + τ) ℓ))
    (hc2TM : cTM.Mem S hD (fun τ => 2 * diagODEC2 (Δ0 + τ) ℓ))
    (hc4TM : c4TM.Mem S hD (fun τ => diagODEC4 (Δ0 + τ) ℓ))
    (hΔI_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → ΔI.Mem S (Δ0 + τ))
    (hcI_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → cI.Mem S (casimir3d (Δ0 + τ) ℓ))
    (hc2I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → cI.Mem S (2 * diagODEC2 (Δ0 + τ) ℓ))
    (hc4I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → c4I.Mem S (diagODEC4 (Δ0 + τ) ℓ))
    (hrhoP : ∀ j < box.K, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j))
    (hPos : WPolyQ2Encloses S L hs he pPosQ2 fPosQ)
    (hNeg : WPolyQ2Encloses S L hs he pNegQ2 fNegQ)
    (hPosC : WPolyEncloses S L pPosCol fPosC)
    (hNegC : WPolyEncloses S L pNegCol fNegC)
    (hmode_ok : box.mode ≤ 2 ∨ box.isPole = true)
    (h03f : (box.mode == 0 || box.mode == 3) = false)
    (hpole_ge : box.isPole = true → (ℓ : ℝ) + 1 ≤ Δ)
    (hrest : ((SInterval.mk 0 (hsI.mulFast S hsI).hi).strict fun hs2I =>
      (SInterval.mk 0 (heI.mulFast S heI).hi).strict fun he2I =>
      (SInterval.mk (-(hsI.mulFast S heI).hi) (hsI.mulFast S heI).hi).strict fun hseSym =>
      SInterval.strictList (cI.powListF S (L / 2)) fun cPowsI =>
      SInterval.strictList (pPosCol.collapseRevI S L cPowsI) fun qPColI =>
      SInterval.strictList (pNegCol.collapseRevI S L cPowsI) fun qNColI =>
      if box.mode == 1 || box.mode == 4 then
        checkOddBoxFastLin S L ℓ pPosQ2 pNegQ2 hI h3I h4I Δ0I ΔI cI c4I hsI heI
          ⟨-hsI.hi, hsI.hi⟩ ⟨-heI.hi, heI.hi⟩ hs2I hseSym he2I hδSym p0I p1I premI p1hδ2
          pFullI ΔTM cTM c4TM rhoPows qPColI qNColI (TM2.powListF S hI cTM (L / 2)) cPowsI box
      else
        checkOddBoxFastQ2 S L ℓ pPosQ2 pNegQ2 hI h3I h4I Δ0I ΔI cI c4I hsI heI
          ⟨-hsI.hi, hsI.hi⟩ ⟨-heI.hi, heI.hi⟩ hs2I hseSym he2I hδSym p0I p1I premI p1hδ2
          pFullI ΔTM cTM c4TM rhoPows qPColI qNColI (TM2.powListF S hI cTM (L / 2)) box) = true) :
    0 ≤ ∑ j ∈ Finset.range box.K,
      (if box.isPole then oddRpDiagODECoeffPole Δ ℓ δ j else oddRpDiagODECoeff Δ ℓ δ j) *
        rhoCoord (1 / 2) ^ j *
        (if (ℓ + j) % 2 = 0 then fPosC (casimir3d Δ ℓ) (Δ + (j : ℝ))
         else fNegC (casimir3d Δ ℓ) (Δ + (j : ℝ))) := by
  refine SInterval.of_strict_let hrest fun hs2I ehs2I hrest => ?_
  refine SInterval.of_strict_let hrest fun he2I ehe2I hrest => ?_
  refine SInterval.of_strict_let hrest fun hseSym ehseSym hrest => ?_
  refine SInterval.of_strictList_let hrest fun cPowsI ecPowsI hrest => ?_
  refine SInterval.of_strictList_let hrest fun qPColI eqPColI hrest => ?_
  refine SInterval.of_strictList_let hrest fun qNColI eqNColI hrest => ?_
  have hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → (SInterval.mk (-hsI.hi) hsI.hi).Mem S ts :=
    fun ts h0 h1 => SInterval.mem_symHalf hS hhsI h0 h1
  have hheSym : ∀ te, -he ≤ te → te ≤ he → (SInterval.mk (-heI.hi) heI.hi).Mem S te :=
    fun te h0 h1 => SInterval.mem_symHalf hS hheI h0 h1
  have hhs2 : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2) := fun ts h0 h1 => by
    rw [ehs2I, SInterval.mulFast_eq]; exact SInterval.mem_sqHalf hS hhsI h0 h1
  have hhe2 : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2) := fun te h0 h1 => by
    rw [ehe2I, SInterval.mulFast_eq]; exact SInterval.mem_sqHalf hS hheI h0 h1
  have hhse : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te) :=
    fun ts te h0 h1 h2' h3' => by
      rw [ehseSym, SInterval.mulFast_eq]
      have hm := SInterval.mem_mulF hS hhsI hheI
      have habs : |ts * te| ≤ hs * he := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨h0, h1⟩) (abs_le.mpr ⟨h2', h3'⟩) (abs_nonneg _) hhs_nn
      have hle := abs_le.mp habs
      exact ⟨by simp only [Int.cast_neg, neg_div]; linarith [hm.2, hle.1], hle.2.trans hm.2⟩
  have hcPI : ∀ τ, 0 ≤ τ → τ ≤ hD → ∀ i ≤ L / 2,
      ((cI.powListF S (L / 2)).getD i SInterval.zero).Mem S (casimir3d (Δ0 + τ) ℓ ^ i) :=
    fun τ h0 h1 i hi => by
      have hsp := SInterval.powListF_spec hS (hcI_mem τ h0 h1) (L / 2)
      exact hsp.2 i (by rw [hsp.1]; omega)
  have htailQ2 : ∀ (kt' : ℕ) (cTail' : List SInterval) (cF : ℝ → ℝ → ℕ → ℝ),
      kt' ≤ box.K →
      (∀ k, kt' ≤ k → k < box.K → ∀ tδ τ, -(hs + he) ≤ tδ → tδ ≤ hs + he → 0 ≤ τ → τ ≤ hD →
        (cTail'.getD (k - kt') SInterval.zero).Mem S (cF tδ τ k)) →
      ∀ ts te τ, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → 0 ≤ τ → τ ≤ hD →
        (oddTailIFast_go S ΔI ℓ qPColI qNColI
          rhoPows cTail' kt' (box.K - kt') SInterval.zero).Mem S
        (∑ r ∈ Finset.range (box.K - kt'),
          cF (te - ts) τ (kt' + r) * rhoCoord (1 / 2) ^ (kt' + r) *
            (if (ℓ + (kt' + r)) % 2 = 0 then fPosC (casimir3d (Δ0 + τ) ℓ)
                (Δ0 + τ + ((kt' + r : ℕ) : ℝ))
             else fNegC (casimir3d (Δ0 + τ) ℓ) (Δ0 + τ + ((kt' + r : ℕ) : ℝ)))) :=
    fun kt' cTail' cF hkt' hct ts te τ hts0' hts1' hte0' hte1' h0 h1 => by
      rw [eqPColI, eqNColI, ecPowsI]
      have hm := oddTailIFast_go_mem hS (hΔI_mem τ h0 h1)
        (fun pI p hp => WPolyEncloses.hornerRevI_mem hS (hcPI τ h0 h1) hp hPosC)
        (fun pI p hp => WPolyEncloses.hornerRevI_mem hS (hcPI τ h0 h1) hp hNegC)
        (cF := fun j => cF (te - ts) τ j) ℓ kt' (box.K - kt')
        (fun r hr => by
          have := hct (kt' + r) (by omega) (by omega) (te - ts) τ (by linarith) (by linarith)
            h0 h1
          simpa [Nat.add_sub_cancel_left] using this)
        (fun r hr => hrhoP (kt' + r) (by omega)) SInterval.zero 0 (SInterval.mem_zero S)
      simpa only [zero_add] using hm
  by_cases h14 : (box.mode == 1 || box.mode == 4) = true
  · simp only [h14, ↓reduceIte] at hrest
    have hm14 : box.mode = 1 ∨ box.isPole = true := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h14
      rcases h14 with h | h
      · exact Or.inl h
      · rcases hmode_ok with hle | hp
        · omega
        · exact Or.inr hp
    rw [ecPowsI] at hrest
    have h := oddBoxFast_lin_nonneg hS ht0 ht1 hΔ_eq hhs_nn hhe_nn hts0_lo hts0_hi hte0_lo hte0_hi
      hδ_eq hfPosAt hfNegAt hhI hh3 hh4 hΔ0I hhsI hheI hhsSym hheSym hhs2 hhse hhe2 hhδSym
      hp0I hp1I hpremI hp12I hpFullI hΔTM hcTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem hcPI
      hrhoP hPos hNeg htailQ2 hm14 hpole_ge hrest
    exact h
  · have h14f : (box.mode == 1 || box.mode == 4) = false := Bool.eq_false_iff.mpr h14
    simp only [h14f, Bool.false_eq_true, ↓reduceIte] at hrest
    have hm25 : box.mode = 2 ∨ box.isPole = true := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h03f h14f
      rcases hmode_ok with hle | hp
      · left; omega
      · exact Or.inr hp
    have h := oddBoxFast_q2_nonneg hS ht0 ht1 hΔ_eq hhs_nn hhe_nn hts0_lo hts0_hi hte0_lo hte0_hi
      hδ_eq hfPosAt hfNegAt hhI hh3 hh4 hΔ0I hhsI hheI hhsSym hheSym hhs2 hhse hhe2 hhδSym
      hp0I hp1I hpremI hp12I hpFullI hΔTM hcTM hc2TM hc4TM hΔI_mem hc2I_mem hc4I_mem
      hrhoP hPos hNeg htailQ2 hm25 hpole_ge hrest
    exact h

private theorem oddBoxFast_finish_fk {L : ℕ} (hL : Odd L) {Dα : ℕ} (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) {ds de Δ : ℝ} {p0N : ℤ} {Dp ℓ : ℕ} (hDp : 0 < Dp)
    {box : OddFastBox} (hDΔ : 0 < box.DΔ)
    (hpole_ok : (!box.isPole || (1 ≤ ℓ && ((ℓ + 1 : ℕ) : ℤ) * (box.DΔ : ℤ) ≤ box.loN)) = true)
    (hcut : p0N * (box.DΔ : ℤ) ≤ (box.loN + (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ))
    (hΔlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ)
    (hgap : ℓ = 0 → 3 ≤ Δ)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    (B : MixedOddBlockDataL L hL ds de Δ ℓ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n))
    (hhead_nonneg : 0 ≤ ∑ j ∈ Finset.range box.K,
      (if box.isPole then oddRpDiagODECoeffPole Δ ℓ (de - ds) j
       else oddRpDiagODECoeff Δ ℓ (de - ds) j) * rhoCoord (1 / 2) ^ j *
        (if (ℓ + j) % 2 = 0 then (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
            (casimir3d Δ ℓ) 1 (Δ + (j : ℝ))
         else (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
            (casimir3d Δ ℓ) (-1) (Δ + (j : ℝ)))) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hpiv : ∀ n : ℕ, 1 ≤ n →
      diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0 := by
    intro n hn
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
    · exact (oddDiagODEPivot_pos (Or.inl ⟨rfl, hgap rfl⟩) hn).ne'
    · exact (oddDiagODEPivot_pos (Or.inr ⟨hℓ1, hΔu⟩) hn).ne'
  refine B.pair_nonneg_of_diagODE hode hpiv (mixedVecOfIntList L Dα αList) box.K ?_ ?_
  · have hsign : ∀ j : ℕ,
        (if (ℓ + j) % 2 = 0 then (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
            (casimir3d Δ ℓ) 1 (Δ + (j : ℝ))
         else (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
            (casimir3d Δ ℓ) (-1) (Δ + (j : ℝ))) =
        (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
          ((-1) ^ (ℓ + j)) (Δ + (j : ℝ)) := fun j => by
      rcases Nat.even_or_odd (ℓ + j) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : (ℓ + j) % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]
        rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
      · have hmod : ¬ (ℓ + j) % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]
        rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    cases hbp : box.isPole
    · refine nonneg_of_mul_nonneg_right ?_ hDαR
      rw [Finset.mul_sum]
      have heq : ∑ j ∈ Finset.range box.K, (Dα : ℝ) * (oddRpDiagODECoeff Δ ℓ (de - ds) j *
          rhoCoord (1 / 2) ^ j * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
            ((-1) ^ (ℓ + j)) (Δ + (j : ℝ))) =
          ∑ j ∈ Finset.range box.K, (if box.isPole then oddRpDiagODECoeffPole Δ ℓ (de - ds) j
            else oddRpDiagODECoeff Δ ℓ (de - ds) j) * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
                (casimir3d Δ ℓ) 1 (Δ + (j : ℝ))
             else (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
                (casimir3d Δ ℓ) (-1) (Δ + (j : ℝ))) :=
        Finset.sum_congr rfl fun j _ => by
          simp only [hbp, Bool.false_eq_true, ↓reduceIte, hsign]; ring
      rw [heq]; exact hhead_nonneg
    · have hp1 : 1 ≤ ℓ ∧ ((ℓ + 1 : ℕ) : ℤ) * (box.DΔ : ℤ) ≤ box.loN := by
        simpa only [hbp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] using
          hpole_ok
      have hΔ_gt : (ℓ : ℝ) + 1 < Δ := by
        rcases B.hunit with ⟨h0, _⟩ | ⟨_, hΔu⟩
        · omega
        · exact hΔu
      have hpos : (0 : ℝ) < (Δ - ((ℓ : ℝ) + 1)) * (Dα : ℝ) := mul_pos (by linarith) hDαR
      refine nonneg_of_mul_nonneg_right ?_ hpos
      rw [Finset.mul_sum]
      have heq : ∑ j ∈ Finset.range box.K,
          (Δ - ((ℓ : ℝ) + 1)) * (Dα : ℝ) * (oddRpDiagODECoeff Δ ℓ (de - ds) j *
            rhoCoord (1 / 2) ^ j * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
              (casimir3d Δ ℓ) ((-1) ^ (ℓ + j)) (Δ + (j : ℝ))) =
          ∑ j ∈ Finset.range box.K, (if box.isPole then oddRpDiagODECoeffPole Δ ℓ (de - ds) j
            else oddRpDiagODECoeff Δ ℓ (de - ds) j) * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
                (casimir3d Δ ℓ) 1 (Δ + (j : ℝ))
             else (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
                (casimir3d Δ ℓ) (-1) (Δ + (j : ℝ))) :=
        Finset.sum_congr rfl fun j _ => by
          simp only [hbp, ↓reduceIte, hsign]
          have hmul : (Δ - ((ℓ : ℝ) + 1)) * oddRpDiagODECoeff Δ ℓ (de - ds) j =
              oddRpDiagODECoeffPole Δ ℓ (de - ds) j :=
            (oddRpDiagODECoeffPole_eq hp1.1 hΔ_gt (de - ds) j).symm
          calc (Δ - ((ℓ : ℝ) + 1)) * (Dα : ℝ) * (oddRpDiagODECoeff Δ ℓ (de - ds) j *
                  rhoCoord (1 / 2) ^ j * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de
                    (casimir3d Δ ℓ) ((-1) ^ (ℓ + j)) (Δ + (j : ℝ)))
              = ((Δ - ((ℓ : ℝ) + 1)) * oddRpDiagODECoeff Δ ℓ (de - ds) j) *
                  rhoCoord (1 / 2) ^ j * ((Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList)
                    ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + j)) (Δ + (j : ℝ))) := by ring
            _ = _ := by rw [hmul]
      rw [heq]; exact hhead_nonneg
  · intro k hk
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + (k : ℝ) := by
      have h1 : (p0N : ℝ) / (Dp : ℝ) ≤
          ((box.loN : ℝ) + (box.K : ℝ) * (box.DΔ : ℝ)) / (box.DΔ : ℝ) := by
        rw [div_le_div_iff₀ hDpR hDΔR]; exact_mod_cast hcut
      have h2 : ((box.loN : ℝ) + (box.K : ℝ) * (box.DΔ : ℝ)) / (box.DΔ : ℝ) =
          (box.loN : ℝ) / (box.DΔ : ℝ) + (box.K : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hDΔR.ne']
      have hk' : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hC_bounds : 0 ≤ casimir3d Δ ℓ ∧ casimir3d Δ ℓ ≤ 2 * (Δ + (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
      · unfold casimir3d; simp; constructor <;> nlinarith [hgap rfl]
      · have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
        unfold casimir3d; constructor <;> nlinarith
    have hc := hconeO (casimir3d Δ ℓ) (Δ + (k : ℝ)) hp_ge hC_bounds.1 hC_bounds.2
    rcases Nat.even_or_odd (ℓ + k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
    · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2

private theorem oddBoxFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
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
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    {ℓ : ℕ} {box : OddFastBox}
    (hbox : checkOddBoxFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp box = true)
    {Δ : ℝ} (hΔlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ)
    (hΔhi : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (hgap : ℓ = 0 → 3 ≤ Δ)
    (B : MixedOddBlockDataL L hL ds de Δ ℓ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n)) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  unfold checkOddBoxFast at hbox
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox
  rcases hbox with ⟨⟨⟨⟨⟨hDΔ, _⟩, hpole_ok⟩, hmode_ok⟩, hcut⟩, hrest⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hmode_ok
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDr2 : 0 < 2 * Dr := by omega
  set Δ0 : ℝ := (box.loN : ℝ) / (box.DΔ : ℝ)
  set hD : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  set t : ℝ := Δ - Δ0
  have ht0 : 0 ≤ t := sub_nonneg.mpr hΔlo
  have ht1 : t ≤ hD := box_shift_le_fk hΔhi
  have hΔ_eq : Δ0 + t = Δ := add_sub_cancel _ _
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set ts0 : ℝ := ds - s0
  set te0 : ℝ := de - e0
  have hhs_nn : 0 ≤ hs := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hsle) (by positivity)
  have hhe_nn : 0 ≤ he := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hele) (by positivity)
  obtain ⟨hts0_lo, hts0_hi⟩ := rect_bounds_fk hs0 hs1
  obtain ⟨hte0_lo, hte0_hi⟩ := rect_bounds_fk he0 he1
  have hs_eq : s0 + ts0 = ds := add_sub_cancel _ _
  have he_eq : e0 + te0 = de := add_sub_cancel _ _
  have hδ_eq : (e0 - s0) + (te0 - ts0) = de - ds := by dsimp only [ts0, te0]; ring
  refine SInterval.of_strict_let hrest fun Δ0I eΔ0I hrest => ?_
  refine SInterval.of_strict_let hrest fun hI ehI hrest => ?_
  refine SInterval.of_strict_let hrest fun h2I eh2I hrest => ?_
  refine SInterval.of_strict_let hrest fun h3I eh3I hrest => ?_
  refine SInterval.of_strict_let hrest fun h4I eh4I hrest => ?_
  refine TM2.of_strict_let hrest fun ΔTM eΔTM hrest => ?_
  refine TM2.of_strict_let hrest fun cTM ecTM hrest => ?_
  refine TM2.of_strict_let hrest fun c4TM ec4TM hrest => ?_
  refine SInterval.of_strict_let hrest fun ΔI eΔI hrest => ?_
  refine SInterval.of_strict_let hrest fun cI ecI hrest => ?_
  refine SInterval.of_strict_let hrest fun c4I ec4I hrest => ?_
  refine SInterval.of_strict_let hrest fun sMid esMid hrest => ?_
  refine SInterval.of_strict_let hrest fun eMid eeMid hrest => ?_
  refine SInterval.of_strict_let hrest fun hsI ehsI hrest => ?_
  refine SInterval.of_strict_let hrest fun heI eheI hrest => ?_
  refine SInterval.of_strict_let hrest fun δ0I eδ0I hrest => ?_
  refine SInterval.of_strict_let hrest fun hδI ehδI hrest => ?_
  refine SInterval.of_strict_let hrest fun hδ2 ehδ2 hrest => ?_
  refine SInterval.of_strict_let hrest fun p0I ep0I hrest => ?_
  refine SInterval.of_strict_let hrest fun p1I ep1I hrest => ?_
  refine SInterval.of_strict_let hrest fun premI epremI hrest => ?_
  refine SInterval.of_strict_let hrest fun p1hδ2 ep1hδ2 hrest => ?_
  refine SInterval.of_strict_let hrest fun pFullI epFullI hrest => ?_
  refine SInterval.of_strictList_let hrest fun rhoPows erhoPows hrest => ?_
  replace hrest := TM2.of_strictList hrest
  have hΔ0I : Δ0I.Mem S Δ0 := eΔ0I ▸ SInterval.mem_ofRat hS _ hDΔ
  have hhI : hI.Mem S hD := ehI ▸ SInterval.mem_ofRat hS _ hDΔ
  have hh3 : ∀ τ, 0 ≤ τ → τ ≤ hD → h3I.Mem S (τ ^ 3) := fun τ h0 h1 => by
    rw [eh3I, eh2I]; exact mem_h3I hS hhI h0 h1
  have hh4 : ∀ τ, 0 ≤ τ → τ ≤ hD → h4I.Mem S (τ ^ 4) := fun τ h0 h1 => by
    rw [eh4I, eh2I]; exact mem_h4I hS hhI h0 h1
  have hΔTM : ΔTM.Mem S hD (fun τ => Δ0 + τ) := eΔTM ▸ TM2.mem_var hS hD hΔ0I
  have hcTM : cTM.Mem S hD (fun τ => casimir3d (Δ0 + τ) ℓ) := ecTM ▸ casimir3dTM2F_mem hS hhI hΔTM ℓ
  have hc2TM : cTM.Mem S hD (fun τ => 2 * diagODEC2 (Δ0 + τ) ℓ) := by
    convert hcTM using 1; ext τ; unfold diagODEC2; ring
  have hc4TM := oddBoxFast_c4_mem_fk hS hhI hh3 hh4 hΔTM ec4TM
  have hΔI_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → ΔI.Mem S (Δ0 + τ) := fun τ h0 h1 => by
    rw [eΔI, SInterval.addF_eq]; exact SInterval.mem_add hΔ0I ⟨by simp [h0], h1.trans hhI.2⟩
  have hcI_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → cI.Mem S (casimir3d (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    rw [ecI, TM2.rangeFast_eq]; exact TM2.mem_rangeF hS hhI hcTM h0 h1
  have hc2I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → cI.Mem S (2 * diagODEC2 (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    convert hcI_mem τ h0 h1 using 1; unfold diagODEC2; ring
  have hc4I_mem : ∀ τ, 0 ≤ τ → τ ≤ hD → c4I.Mem S (diagODEC4 (Δ0 + τ) ℓ) := fun τ h0 h1 => by
    rw [ec4I, TM2.rangeFast_eq]; exact TM2.mem_rangeF hS hhI hc4TM h0 h1
  have hhsI : hsI.Mem S hs := ehsI ▸ SInterval.mem_ofRat hS _ hDr2
  have hheI : heI.Mem S he := eheI ▸ SInterval.mem_ofRat hS _ hDr2
  have hsMidM : sMid.Mem S s0 := esMid ▸ SInterval.mem_ofRat hS _ hDr2
  have heMidM : eMid.Mem S e0 := eeMid ▸ SInterval.mem_ofRat hS _ hDr2
  obtain ⟨hhδSym, hp0I, hp1I, hpremI, hp12I, hpFullI⟩ := oddBoxFast_pFull_mem_fk hS
    hsMidM heMidM hhsI hheI eδ0I ehδI ehδ2 ep0I ep1I epremI ep1hδ2 epFullI
  have hpFullAt : pFullI.Mem S (-((de - ds) ^ 2 / 4)) := by
    rw [← hδ_eq]; exact hpFullI (te0 - ts0) (by linarith) (by linarith)
  have hrhoP : ∀ j < box.K, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j) :=
    fun j hj => by
      rw [erhoPows]
      have hsp := SInterval.powListF_spec hS (SInterval.mem_rhoHalf hS h2) box.K
      exact hsp.2 j (by rw [hsp.1]; omega)
  have hpole_ge : box.isPole = true → (ℓ : ℝ) + 1 ≤ Δ := fun hp => by
    have hp1 : 1 ≤ ℓ ∧ ((ℓ + 1 : ℕ) : ℤ) * (box.DΔ : ℤ) ≤ box.loN := by
      simpa only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] using
        hpole_ok
    have h1 : (ℓ : ℝ) + 1 ≤ (box.loN : ℝ) / (box.DΔ : ℝ) := by
      rw [le_div_iff₀ hDΔR]; exact_mod_cast hp1.2
    linarith
  refine oddBoxFast_finish_fk hL hDα αList hDp hDΔ hpole_ok hcut hΔlo hgap hconeO B hode ?_
  by_cases h03 : (box.mode == 0 || box.mode == 3) = true
  · simp only [h03, ↓reduceIte] at hrest
    have hm03 : box.mode = 0 ∨ box.isPole = true := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h03
      rcases h03 with h | h
      · exact Or.inl h
      · rcases hmode_ok with hle | hp
        · omega
        · exact Or.inr hp
    have h := oddBoxFast_col_nonneg hS ht0 ht1 hΔ_eq hhI hh3 hh4 hΔ0I hΔTM hcTM hc2TM hc4TM
      hΔI_mem hc2I_mem hc4I_mem hpFullAt hrhoP hPosC hNegC hm03 hpole_ge hrest
    exact h
  · have h03f : (box.mode == 0 || box.mode == 3) = false := Bool.eq_false_iff.mpr h03
    simp only [h03f, Bool.false_eq_true, ↓reduceIte] at hrest
    have h := oddBoxFast_quad_nonneg hS ht0 ht1 hΔ_eq hhs_nn hhe_nn hts0_lo hts0_hi hte0_lo hte0_hi
      hδ_eq (fun _ _ => by rw [hs_eq, he_eq]) (fun _ _ => by rw [hs_eq, he_eq])
      hhI hh3 hh4 hΔ0I hhsI hheI hhδSym hp0I hp1I hpremI hp12I hpFullI
      hΔTM hcTM hc2TM hc4TM hΔI_mem hcI_mem hc2I_mem hc4I_mem hrhoP
      hPos hNeg hPosC hNegC hmode_ok h03f hpole_ge hrest
    exact h

theorem oddSpinBoxesBiFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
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
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    {ℓ : ℕ} (boxes : List OddFastBox) :
    ∀ (curN : ℤ) (curD : ℕ), 0 < curD →
      checkOddSpinBoxesFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
        ℓ p0N Dp curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ → (ℓ = 0 → 3 ≤ Δ) →
      ∀ (B : MixedOddBlockDataL L hL ds de Δ ℓ),
        OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n) →
        0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ hΔ hgap B hode
    unfold checkOddSpinBoxesFast at hok; simp only [decide_eq_true_eq] at hok
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have h1 : (p0N : ℝ) / (Dp : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
        rw [div_le_div_iff₀ hDpR hcurDR]; exact_mod_cast hok
      exact h1.trans hΔ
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
  | cons box rest ih =>
    intro curN curD hcurD hok Δ hΔ hgap B hode
    unfold checkOddSpinBoxesFast at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    have hlo_le : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
      rw [div_le_div_iff₀ hDΔR hcurDR]; exact_mod_cast hlink
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · exact oddBoxFast_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg hPosC
        hNegC hDp hconeO hbox (hlo_le.trans hΔ) hle hgap B hode
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hle) hgap B hode

theorem oddContinuumBiFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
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
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) (oddSpins : List (List OddFastBox))
    (hO : checkOddContinuumFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockDataL L hL ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n)) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  unfold checkOddContinuumFast at hO
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hO
  rcases hO with ⟨hcut, hspins⟩
  by_cases hℓ : ℓ < oddSpins.length
  · have hsp := hspins ℓ hℓ
    let dMin : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    have hΔ0 : (dMin : ℝ) / ((1 : ℕ) : ℝ) ≤ Δ := by
      dsimp only [dMin]; simp only [Nat.cast_one, div_one]
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔ⟩
      · simp only [↓reduceIte, Int.cast_ofNat]; exact hgap rfl
      · have hne : ℓ ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; push_cast; exact hΔ.le
    exact oddSpinBoxesBiFast_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg
      hPosC hNegC hDp hconeO (oddSpins.getD ℓ []) dMin 1 (by decide) hsp hΔ0 hgap B hode
  · have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hcutR : (p0N : ℝ) ≤ ((oddSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by exact_mod_cast hcut
    have hΔ_ge : ((oddSpins.length + 1 : ℕ) : ℝ) ≤ Δ := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨_, hΔ⟩
      · have : oddSpins.length = 0 := by omega
        rw [this]; simp only [zero_add, Nat.cast_one]; linarith [hgap rfl]
      · have h1 : ((oddSpins.length + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) + 1 := by
          exact_mod_cast (show oddSpins.length + 1 ≤ ℓ + 1 by omega)
        linarith
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by rw [div_le_iff₀ hDpR]; nlinarith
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

private theorem exists_subgrid_idx_fk {lo hi x : ℝ} {n : ℕ} (hn : 0 < n)
    (h0 : lo ≤ x) (h1 : x ≤ hi) :
    ∃ i < n, lo + (i : ℝ) * (hi - lo) / (n : ℝ) ≤ x ∧
      x ≤ lo + ((i + 1 : ℕ) : ℝ) * (hi - lo) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  suffices ∀ k ≤ n, x ≤ lo + (k : ℝ) * (hi - lo) / (n : ℝ) → 0 < k →
      ∃ i < k, lo + (i : ℝ) * (hi - lo) / (n : ℝ) ≤ x ∧
        x ≤ lo + ((i + 1 : ℕ) : ℝ) * (hi - lo) / (n : ℝ) by
    refine this n le_rfl ?_ hn
    have : lo + (n : ℝ) * (hi - lo) / (n : ℝ) = hi := by field_simp [hnR.ne']; ring
    linarith
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro hkn hx _
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨0, Nat.zero_lt_one, by simpa using h0, hx⟩
    · by_cases hmid : x ≤ lo + (k : ℝ) * (hi - lo) / (n : ℝ)
      · obtain ⟨i, hik, ha, hb⟩ := ih (by omega) hmid (by omega)
        exact ⟨i, Nat.lt_succ_of_lt hik, ha, hb⟩
      · exact ⟨k, Nat.lt_succ_self k, le_of_not_ge hmid, hx⟩

/-- **Master Fast Bi-Centered 2D-Rectangle Exclusion Theorem (`P46-C2b-7`):**
proves `¬ isingMixedODE L hL ds de` uniformly across `[sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`
using split-tail & mode-tiered `checkEvenContinuumFast` / `checkOddContinuumFast` and pre-collapsed
`WPolyI`s. -/
theorem not_isingMixedODE_on_rect_bi_fast.{u, v} (S L M : ℕ) (hL : Odd L) (hS : 0 < S)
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
    (Keps Ksig nS nE : ℕ)
    (evenSpins : List (List EvenFastBox)) (oddSpins : List (List OddFastBox))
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
    (hiso : checkIsoQuad2SubGrid S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE = true)
    (hE : checkEvenContinuumFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col
      sLoN sHiN eLoN eHiN Dr p0N Dp evenSpins = true)
    (hO : checkOddContinuumFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol
      sLoN sHiN eLoN eHiN Dr p0N Dp oddSpins = true)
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
    unfold checkIsoQuad2SubGrid at hiso
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hiso
    rcases hiso with ⟨⟨hnS, hnE⟩, hcells⟩
    obtain ⟨i, hi, his0, his1⟩ := exists_subgrid_idx_fk hnS hs0 hs1
    obtain ⟨j, hj, hje0, hje1⟩ := exists_subgrid_idx_fk hnE he0 he1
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
    exact isoQuad2Cell_nonneg hL hS h2 hroots hDα αList hDr hDr_sub hDw hDp hp0 hbound hcell
      hs0' hs1' he0' he1' hm11 hm12 hm22 hquad hPos hNeg hconeE_ext hconeO_ext Sol x y
  · intro i x y
    clear hmat hpsi hconeE hconePos hconeNeg hid hiso hO hquad_all
      heqT hpmT hrpT hPos hNeg hPosC hNegC hconeO_ext hconeO_phys hhead hlast hwEnd
      hm11Col hm12Col hm22Col hpPosCol hpNegCol
    unfold checkEvenContinuumFast at hE
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hE
    rcases hE with ⟨hcut, hspins⟩
    have hev : Even (Sol.ℓE i) := by
      rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, h, _⟩
      · rw [h0]; exact Even.zero
      · exact h
    obtain ⟨idx, hℓeq⟩ : ∃ idx, Sol.ℓE i = 2 * idx := by obtain ⟨m, hm⟩ := hev; exact ⟨m, by omega⟩
    by_cases hidx : idx < evenSpins.length
    · have hsp := hspins idx hidx
      rw [← hℓeq] at hsp
      let dMin : ℤ := if Sol.ℓE i = 0 then 3 else ((Sol.ℓE i + 1 : ℕ) : ℤ)
      have hΔ0 : (dMin : ℝ) / ((1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        dsimp only [dMin]; simp only [Nat.cast_one, div_one]
        split_ifs with h0
        · norm_cast; exact Sol.gapE i h0
        · rcases (Sol.blockE i).hunit with ⟨h0', _⟩ | ⟨_, _, hΔ⟩
          · exact absurd h0' h0
          · push_cast; exact hΔ
      have hm12' : WPolyC3Encloses S L ((hs + he) / 2) m12C3 f12 := by rwa [← hhσ_eq]
      have hhσI' : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S
          ((hs + he) / 2) := by rwa [← hhσ_eq]
      exact evenSpinBoxesBiFast_nonneg hL hS h2 hDα αList hhsI hhσI' hheI hhs_nn hhe_nn hm11 hm12'
        hm22 hδs0 hδs1 hδe0 hδe1 hσ0_eq hm11C hm12C hm22C hquad hDw hDp hp0 hbound hconeE_ext
        (evenSpins.getD idx []) dMin 1 (by decide) hsp hΔ0 (Sol.blockE i) (Sol.hE_ode i) x y
    · clear hspins hhsI hheI hhσI hm11 hm12 hm22 hm11C hm12C hm22C hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1
        hquad h2 hroots hDr hDr2 hDr4 hDrR hs0 hs1 he0 he1 hDαR
      have hcutR : (p0N : ℝ) ≤ ((2 * evenSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
        exact_mod_cast hcut
      have hΔ_ge : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, _, hΔ⟩
        · have : evenSpins.length = 0 := by omega
          have h3 := Sol.gapE i h0; rw [this]; norm_num; linarith
        · have h1 : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ (Sol.ℓE i : ℝ) + 1 := by
            exact_mod_cast (show 2 * evenSpins.length + 1 ≤ Sol.ℓE i + 1 by omega)
          linarith
      have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Sol.ΔE i := by rw [div_le_iff₀ hDpR]; nlinarith
      refine (Sol.blockE i).pair_nonneg_of_diagODE (Sol.hE_ode i)
        (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
      intro k _
      have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      have hC0 : 0 ≤ casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨hℓ2, _, hΔ⟩
        · rw [h0]; unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Sol.gapE i h0]
        · have hℓR : (2 : ℝ) ≤ (Sol.ℓE i : ℝ) := by exact_mod_cast hℓ2
          unfold casimir3d; nlinarith
      have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤
          casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
        have hnp : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
            (sq_nonneg _)
        linarith
      have hC_hi : casimir3d (Sol.ΔE i) (Sol.ℓE i) ≤ 2 * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨hℓ2, _, hΔ⟩
        · rw [h0]; unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Sol.gapE i h0]
        · have hℓR : (2 : ℝ) ≤ (Sol.ℓE i : ℝ) := by exact_mod_cast hℓ2
          unfold casimir3d; nlinarith
      exact hconeE_ext (casimir3d (Sol.ΔE i) (Sol.ℓE i)) (Sol.ΔE i + 2 * (k : ℝ))
        (by linarith) hC_lo hC_hi x y
  · intro k
    exact oddContinuumBiFast_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg
      hPosC hNegC hDp oddSpins hO hconeO_phys (Sol.blockO k) (Sol.gapO k) (Sol.hO_ode k)

/-- **Master Fast Bi-Centered `Δ = 1/2` Pole-Cancelled 2D-Rectangle Exclusion Theorem:**
identical to `not_isingMixedODE_on_rect_bi_fast`, using `checkIsoQuad2HalfPoleSubGrid` for
rectangles touching `Δ_ε = 1/2` or `Δ_σ = 1/2`. -/
theorem not_isingMixedODE_on_rect_bi_fast_halfpole.{u, v} (S L M : ℕ) (hL : Odd L) (hS : 0 < S)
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
    (evenSpins : List (List EvenFastBox)) (oddSpins : List (List OddFastBox))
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
    (hiso : checkIsoQuad2HalfPoleSubGrid S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE poleEps poleSig = true)
    (hE : checkEvenContinuumFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col
      sLoN sHiN eLoN eHiN Dr p0N Dp evenSpins = true)
    (hO : checkOddContinuumFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol
      sLoN sHiN eLoN eHiN Dr p0N Dp oddSpins = true)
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
    unfold checkIsoQuad2HalfPoleSubGrid at hiso
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hiso
    rcases hiso with ⟨⟨hnS, hnE⟩, hcells⟩
    obtain ⟨i, hi, his0, his1⟩ := exists_subgrid_idx_fk hnS hs0 hs1
    obtain ⟨j, hj, hje0, hje1⟩ := exists_subgrid_idx_fk hnE he0 he1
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
    exact isoQuad2HalfPoleCell_nonneg hL hS h2 hroots hDα αList hDr hDr_sub hDw hDp hp0 hbound
      hcell hs0' hs1' he0' he1' hm11 hm12 hm22 hquad hPos hNeg hconeE_ext hconeO_ext Sol x y
  · intro i x y
    clear hmat hpsi hconeE hconePos hconeNeg hid hiso hO hquad_all
      heqT hpmT hrpT hPos hNeg hPosC hNegC hconeO_ext hconeO_phys hhead hlast hwEnd
      hm11Col hm12Col hm22Col hpPosCol hpNegCol
    unfold checkEvenContinuumFast at hE
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hE
    rcases hE with ⟨hcut, hspins⟩
    have hev : Even (Sol.ℓE i) := by
      rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, h, _⟩
      · rw [h0]; exact Even.zero
      · exact h
    obtain ⟨idx, hℓeq⟩ : ∃ idx, Sol.ℓE i = 2 * idx := by obtain ⟨m, hm⟩ := hev; exact ⟨m, by omega⟩
    by_cases hidx : idx < evenSpins.length
    · have hsp := hspins idx hidx
      rw [← hℓeq] at hsp
      let dMin : ℤ := if Sol.ℓE i = 0 then 3 else ((Sol.ℓE i + 1 : ℕ) : ℤ)
      have hΔ0 : (dMin : ℝ) / ((1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        dsimp only [dMin]; simp only [Nat.cast_one, div_one]
        split_ifs with h0
        · norm_cast; exact Sol.gapE i h0
        · rcases (Sol.blockE i).hunit with ⟨h0', _⟩ | ⟨_, _, hΔ⟩
          · exact absurd h0' h0
          · push_cast; exact hΔ
      have hm12' : WPolyC3Encloses S L ((hs + he) / 2) m12C3 f12 := by rwa [← hhσ_eq]
      have hhσI' : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S
          ((hs + he) / 2) := by rwa [← hhσ_eq]
      exact evenSpinBoxesBiFast_nonneg hL hS h2 hDα αList hhsI hhσI' hheI hhs_nn hhe_nn hm11 hm12'
        hm22 hδs0 hδs1 hδe0 hδe1 hσ0_eq hm11C hm12C hm22C hquad hDw hDp hp0 hbound hconeE_ext
        (evenSpins.getD idx []) dMin 1 (by decide) hsp hΔ0 (Sol.blockE i) (Sol.hE_ode i) x y
    · clear hspins hhsI hheI hhσI hm11 hm12 hm22 hm11C hm12C hm22C hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1
        hquad h2 hroots hDr hDr2 hDr4 hDrR hs0 hs1 he0 he1 hDαR
      have hcutR : (p0N : ℝ) ≤ ((2 * evenSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
        exact_mod_cast hcut
      have hΔ_ge : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, _, hΔ⟩
        · have : evenSpins.length = 0 := by omega
          have h3 := Sol.gapE i h0; rw [this]; norm_num; linarith
        · have h1 : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ (Sol.ℓE i : ℝ) + 1 := by
            exact_mod_cast (show 2 * evenSpins.length + 1 ≤ Sol.ℓE i + 1 by omega)
          linarith
      have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Sol.ΔE i := by rw [div_le_iff₀ hDpR]; nlinarith
      refine (Sol.blockE i).pair_nonneg_of_diagODE (Sol.hE_ode i)
        (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
      intro k _
      have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      have hC0 : 0 ≤ casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨hℓ2, _, hΔ⟩
        · rw [h0]; unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Sol.gapE i h0]
        · have hℓR : (2 : ℝ) ≤ (Sol.ℓE i : ℝ) := by exact_mod_cast hℓ2
          unfold casimir3d; nlinarith
      have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤
          casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
        have hnp : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
            (sq_nonneg _)
        linarith
      have hC_hi : casimir3d (Sol.ΔE i) (Sol.ℓE i) ≤ 2 * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨hℓ2, _, hΔ⟩
        · rw [h0]; unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Sol.gapE i h0]
        · have hℓR : (2 : ℝ) ≤ (Sol.ℓE i : ℝ) := by exact_mod_cast hℓ2
          unfold casimir3d; nlinarith
      exact hconeE_ext (casimir3d (Sol.ΔE i) (Sol.ℓE i)) (Sol.ΔE i + 2 * (k : ℝ))
        (by linarith) hC_lo hC_hi x y
  · intro k
    exact oddContinuumBiFast_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg
      hPosC hNegC hDp oddSpins hO hconeO_phys (Sol.blockO k) (Sol.gapO k) (Sol.hO_ode k)

/-! ### Kernel-Splitting Combinators for `FastSingleCert` & `FastMixedCert` -/

theorem checkSingleSpinBoxesFast_nil {S L : ℕ} {sqrt2I : SInterval} {m11C3 : WPolyC3}
    {m11Col : WPolyI} {hsI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    (h : p0N * (curD : ℤ) ≤ curN * (Dp : ℤ)) :
    checkSingleSpinBoxesFast S L sqrt2I m11C3 m11Col hsI ℓ p0N Dp curN curD [] = true := by
  simp [checkSingleSpinBoxesFast, h]

theorem checkSingleSpinBoxesFast_cons {S L : ℕ} {sqrt2I : SInterval} {m11C3 : WPolyC3}
    {m11Col : WPolyI} {hsI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : EvenFastBox} {rest : List EvenFastBox}
    (hD : 0 < box.DΔ) (hlink : box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))
    (hb : checkSingleBoxFast S L sqrt2I m11C3 m11Col hsI ℓ p0N Dp box = true)
    (hr : checkSingleSpinBoxesFast S L sqrt2I m11C3 m11Col hsI ℓ p0N Dp box.hiN box.DΔ rest =
      true) :
    checkSingleSpinBoxesFast S L sqrt2I m11C3 m11Col hsI ℓ p0N Dp curN curD (box :: rest) = true :=
  by simp [checkSingleSpinBoxesFast, hD, hlink, hb, hr]

theorem checkEvenSpinBoxesFast_nil {S L : ℕ} {sqrt2I : SInterval}
    {m11C3 m12C3 m22C3 : WPolyC3} {m11Col m12Col m22Col : WPolyI}
    {hsI hσI heI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    (h : p0N * (curD : ℤ) ≤ curN * (Dp : ℤ)) :
    checkEvenSpinBoxesFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp curN curD [] = true := by
  simp [checkEvenSpinBoxesFast, h]

theorem checkEvenSpinBoxesFast_cons {S L : ℕ} {sqrt2I : SInterval}
    {m11C3 m12C3 m22C3 : WPolyC3} {m11Col m12Col m22Col : WPolyI}
    {hsI hσI heI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : EvenFastBox} {rest : List EvenFastBox}
    (hD : 0 < box.DΔ) (hlink : box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))
    (hb : checkEvenBoxFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp box = true)
    (hr : checkEvenSpinBoxesFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp box.hiN box.DΔ rest = true) :
    checkEvenSpinBoxesFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col hsI hσI heI
      ℓ p0N Dp curN curD (box :: rest) = true := by
  simp [checkEvenSpinBoxesFast, hD, hlink, hb, hr]

theorem checkEvenContinuumFast_of_spins {S L : ℕ} {sqrt2I : SInterval}
    {m11C3 m12C3 m22C3 : WPolyC3} {m11Col m12Col m22Col : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp : ℕ}
    {evenSpins : List (List EvenFastBox)}
    (hcut : p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ))
    (hsp : ∀ idx < evenSpins.length,
      checkEvenSpinBoxesFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col
        (rectHalfI S sLoN sHiN Dr)
        (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))
        (rectHalfI S eLoN eHiN Dr) (2 * idx) p0N Dp
        (if 2 * idx = 0 then 3 else ((2 * idx + 1 : ℕ) : ℤ)) 1
        (evenSpins.getD idx []) = true) :
    checkEvenContinuumFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col
      sLoN sHiN eLoN eHiN Dr p0N Dp evenSpins = true := by
  unfold checkEvenContinuumFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨hcut, hsp⟩

theorem checkOddSpinBoxesFast_nil {S L : ℕ} {sqrt2I : SInterval}
    {pPosQ2 pNegQ2 : WPolyQ2} {pPosCol pNegCol : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    (h : p0N * (curD : ℤ) ≤ curN * (Dp : ℤ)) :
    checkOddSpinBoxesFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp curN curD [] = true := by
  simp [checkOddSpinBoxesFast, h]

theorem checkOddSpinBoxesFast_cons {S L : ℕ} {sqrt2I : SInterval}
    {pPosQ2 pNegQ2 : WPolyQ2} {pPosCol pNegCol : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : OddFastBox} {rest : List OddFastBox}
    (hD : 0 < box.DΔ) (hlink : box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))
    (hb : checkOddBoxFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp box = true)
    (hr : checkOddSpinBoxesFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp box.hiN box.DΔ rest = true) :
    checkOddSpinBoxesFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp curN curD (box :: rest) = true := by
  simp [checkOddSpinBoxesFast, hD, hlink, hb, hr]

theorem checkOddContinuumFast_of_spins {S L : ℕ} {sqrt2I : SInterval}
    {pPosQ2 pNegQ2 : WPolyQ2} {pPosCol pNegCol : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp : ℕ}
    {oddSpins : List (List OddFastBox)}
    (hcut : p0N ≤ ((oddSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ))
    (hsp : ∀ ℓ < oddSpins.length,
      checkOddSpinBoxesFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
        ℓ p0N Dp (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 (oddSpins.getD ℓ []) = true) :
    checkOddContinuumFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true := by
  unfold checkOddContinuumFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨hcut, hsp⟩

end FastMixedCert

end Bootstrap3D
end Criticality
end Ising
end StatMech
