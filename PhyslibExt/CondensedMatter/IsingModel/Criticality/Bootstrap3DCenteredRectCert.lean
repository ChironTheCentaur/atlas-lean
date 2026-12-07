/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert

/-!
# Centered Cubic-Taylor Macroscopic Strip & Rectangle Certifier (`P46-C2b-6`)

Eliminates interval-dependency overestimation (`~5.4 × 10⁶×` tighter remainder on macroscopic
width `0.0014` slabs!) when certifying `Λ`-arbitrary 3D Ising single-correlator strips and
5-correlator mixed rectangles `[sLo, sHi] × [eLo, eHi]`:

1. **Section A (`SPoly3`):** Centered cubic Taylor model `a₀ + a₁ δ + a₂ δ² + rem` on `δ ∈ [-h, h]`
   with pure-`Nat` fast multiplication `SPoly3.mulF`.
2. **Section B (`WPolyC3`):** Centered `vPowTaylorC3` precomputation and scalar-first contraction
   `channelPairC3` producing 4 exact-midpoint/remainder `WPolyI`s `(w0, w1, w2, wrem)`, preserving
   all `j = 0, …, nComp - 1` derivative cancellation before multiplying by `[-h, h]`.
3. **Section C (`CenteredSingleStrip`):** Single-correlator radial head evaluator
   `evenHeadC3FastTM2` (summing `k = 0, …, K - 1` on `(w0, w1, w2, wrem)` separately before
   collapsing `δ ∈ [-h, h]`), `checkSingleStripC3`, and `not_isingMixedODE_on_strip_single_c3`.
4. **Section D (`CenteredMixedRect`):** Centered 5-channel 2D rectangle verifier
   `not_isingMixedODE_on_rect_fast_c3` with general `isoKappaGenI` (supporting both `ds ≤ de` and
   `de ≤ ds`) and `Δ = 1/2` unitarity-pole cancellation for boundary boxes.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. Centered Cubic Taylor Model `SPoly3` on `δ ∈ [-h, h]` -/

section CenteredSPoly3

/-- Centered cubic Taylor model enclosing `f(δ)` for `δ ∈ [-h, h]`:
`f(δ) = a₀ + a₁ δ + a₂ δ² + r(δ)` with `aᵢ ∈ cᵢ` and `r(δ) ∈ rem`. -/
structure SPoly3 where
  c0 : SInterval
  c1 : SInterval
  c2 : SInterval
  rem : SInterval
deriving Repr, DecidableEq

/-- Strict evaluation helper forcing all four `SInterval` fields to kernel literals. -/
def SPoly3.strict {α : Type*} (P : SPoly3) (k : SPoly3 → α) : α :=
  match P with
  | ⟨c0, c1, c2, rem⟩ =>
    c0.strict fun c0' => c1.strict fun c1' => c2.strict fun c2' => rem.strict fun rem' =>
      k ⟨c0', c1', c2', rem'⟩

@[simp] theorem SPoly3.strict_eq {α : Type*} (P : SPoly3) (k : SPoly3 → α) :
    P.strict k = k P := by
  cases P; simp only [SPoly3.strict, SInterval.strict_eq]

/-- Forces every `SPoly3` in a list to kernel literals before passing to `k`. -/
def SPoly3.strictList {α : Type*} : List SPoly3 → (List SPoly3 → α) → α
  | [], k => k []
  | p :: ps, k => p.strict fun p' => SPoly3.strictList ps fun ps' => k (p' :: ps')

@[simp] theorem SPoly3.strictList_eq {α : Type*} (l : List SPoly3) (k : List SPoly3 → α) :
    SPoly3.strictList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons p ps ih => simp only [SPoly3.strictList, SPoly3.strict_eq, ih]

/-- Forces every `SPoly3` in a 2D table to kernel literals before passing to `k`. -/
def SPoly3.strictTable {α : Type*} : List (List SPoly3) → (List (List SPoly3) → α) → α
  | [], k => k []
  | r :: rs, k => SPoly3.strictList r fun r' => SPoly3.strictTable rs fun rs' => k (r' :: rs')

@[simp] theorem SPoly3.strictTable_eq {α : Type*} (t : List (List SPoly3))
    (k : List (List SPoly3) → α) : SPoly3.strictTable t k = k t := by
  induction t generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [SPoly3.strictTable, SPoly3.strictList_eq, ih]

/-- Semantics of `SPoly3`: `P.Mem S h f` holds iff `f(δ)` is enclosed on `[-h, h]`. -/
def SPoly3.Mem (S : ℕ) (h : ℝ) (P : SPoly3) (f : ℝ → ℝ) : Prop :=
  ∃ a0 a1 a2 : ℝ, P.c0.Mem S a0 ∧ P.c1.Mem S a1 ∧ P.c2.Mem S a2 ∧
    ∀ δ : ℝ, -h ≤ δ → δ ≤ h → P.rem.Mem S (f δ - (a0 + a1 * δ + a2 * δ ^ 2))

def SPoly3.zero : SPoly3 :=
  ⟨SInterval.zero, SInterval.zero, SInterval.zero, SInterval.zero⟩

def SPoly3.const (I : SInterval) : SPoly3 :=
  ⟨I, SInterval.zero, SInterval.zero, SInterval.zero⟩

def SPoly3.ofInt (S : ℕ) (z : ℤ) : SPoly3 :=
  SPoly3.const (SInterval.ofInt S z)

def SPoly3.var (S : ℕ) (a0I : SInterval) (slope : ℤ) : SPoly3 :=
  ⟨a0I, SInterval.ofInt S slope, SInterval.zero, SInterval.zero⟩

def SPoly3.add (A B : SPoly3) : SPoly3 :=
  ⟨A.c0.add B.c0, A.c1.add B.c1, A.c2.add B.c2, A.rem.add B.rem⟩

def SPoly3.sub (A B : SPoly3) : SPoly3 :=
  ⟨A.c0.sub B.c0, A.c1.sub B.c1, A.c2.sub B.c2, A.rem.sub B.rem⟩

def SPoly3.neg (A : SPoly3) : SPoly3 :=
  ⟨A.c0.neg, A.c1.neg, A.c2.neg, A.rem.neg⟩

def SPoly3.smulInt (c : ℤ) (A : SPoly3) : SPoly3 :=
  ⟨A.c0.smulInt c, A.c1.smulInt c, A.c2.smulInt c, A.rem.smulInt c⟩

/-- Pure-`Nat` outward-rounded division of an `SInterval` by a positive natural `d`. -/
def SInterval.divNatF (I : SInterval) (d : ℕ) : SInterval :=
  ⟨floorDivF d I.lo, ceilDivF d I.hi⟩

theorem SInterval.mem_divNatF {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) {d : ℕ} (hd : 0 < d) :
    (I.divNatF d).Mem S (x / (d : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlo := floorDivF_le_div hd I.lo
  have hhi := div_le_ceilDivF hd I.hi
  unfold SInterval.divNatF SInterval.Mem; dsimp only
  constructor
  · have h1 : (I.lo : ℝ) / (d : ℝ) ≤ x / (d : ℝ) * (S : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right ((div_le_iff₀ hSR).mp hx.1) hdR.le
    rw [div_le_iff₀ hSR]; linarith
  · have h1 : x / (d : ℝ) * (S : ℝ) ≤ (I.hi : ℝ) / (d : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right ((le_div_iff₀ hSR).mp hx.2) hdR.le
    rw [le_div_iff₀ hSR]; linarith

/-- Linear `O(n)` tail-recursive power list `[1, I, I², …, I^n]` using `SInterval.mulF`
(avoids the `2^n` call-by-name blowup of `SInterval.powList`). -/
def SInterval.powListF_go (S : ℕ) (I : SInterval) :
    ℕ → SInterval → List SInterval → List SInterval
  | 0, _, acc => acc.reverse
  | k + 1, cur, acc =>
    let nxt := cur.mulF S I
    nxt.strict fun nxt => SInterval.powListF_go S I k nxt (nxt :: acc)

def SInterval.powListF (S : ℕ) (I : SInterval) (n : ℕ) : List SInterval :=
  I.strict fun I =>
    let one := SInterval.ofInt S 1
    SInterval.powListF_go S I n one [one]

private theorem SInterval.powListF_go_spec {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) :
    ∀ (k : ℕ) (cur : SInterval) (acc : List SInterval) (m : ℕ),
      acc.length = m + 1 →
      cur.Mem S (x ^ m) →
      (∀ i ≤ m, (acc.getD (m - i) SInterval.zero).Mem S (x ^ i)) →
      (SInterval.powListF_go S I k cur acc).length = m + k + 1 ∧
      ∀ i ≤ m + k, ((SInterval.powListF_go S I k cur acc).getD i SInterval.zero).Mem S (x ^ i) :=
  by
  intro k
  induction k with
  | zero =>
    intro cur acc m hlen _ hacc
    refine ⟨by simp [SInterval.powListF_go, hlen], fun i hi => ?_⟩
    unfold SInterval.powListF_go
    have hget : acc.reverse.getD i SInterval.zero = acc.getD (m - i) SInterval.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen]; omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.getElem_reverse, hlen, Nat.add_sub_cancel]
    rw [hget]; exact hacc i hi
  | succ k ih =>
    intro cur acc m hlen hcur hacc
    unfold SInterval.powListF_go; simp only [SInterval.strict_eq]
    have hnxt : (cur.mulF S I).Mem S (x ^ (m + 1)) := by
      simpa [pow_succ] using SInterval.mem_mulF hS hcur hx
    have hres := ih (cur.mulF S I) (cur.mulF S I :: acc) (m + 1) (by simp [hlen]) hnxt fun i hi =>
      by
        by_cases heq : i = m + 1
        · subst heq; simpa using hnxt
        · have hlt : i ≤ m := by omega
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [hsub]; simpa using hacc i hlt
    exact ⟨by omega, fun i hi => hres.2 i (by omega)⟩

theorem SInterval.powListF_spec {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) (n : ℕ) :
    (I.powListF S n).length = n + 1 ∧
    ∀ k < (I.powListF S n).length, ((I.powListF S n).getD k SInterval.zero).Mem S (x ^ k) := by
  unfold SInterval.powListF; simp only [SInterval.strict_eq]
  have h1 : (SInterval.ofInt S 1).Mem S (x ^ 0) := by simpa using SInterval.mem_ofInt hS 1
  have hres := SInterval.powListF_go_spec hS hx n (SInterval.ofInt S 1) [SInterval.ofInt S 1] 0
    rfl h1 fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; simpa using h1
  refine ⟨by simpa using hres.1, fun k hk => hres.2 k (by omega)⟩

theorem SInterval.mem_powListF {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) {n k : ℕ} (hk : k ≤ n) :
    ((I.powListF S n).getD k SInterval.zero).Mem S (x ^ k) := by
  have hspec := SInterval.powListF_spec hS hx n
  exact hspec.2 k (by omega)

def SPoly3.divNat (A : SPoly3) (q : ℕ) : SPoly3 :=
  A.strict fun A => ⟨A.c0.divNatF q, A.c1.divNatF q, A.c2.divNatF q, A.rem.divNatF q⟩

/-- Symmetric interval `[-h, h]` enclosing `δ ∈ [-h, h]` when `hI.Mem S h` and `0 ≤ h`. -/
def SInterval.symHalf (hI : SInterval) : SInterval :=
  ⟨-hI.hi, hI.hi⟩

/-- Nonnegative square interval `[0, h²]` enclosing `δ²` for `δ ∈ [-h, h]`. -/
def SInterval.sqHalf (S : ℕ) (hI : SInterval) : SInterval :=
  ⟨0, (hI.mulF S hI).hi⟩

theorem SInterval.mem_symHalf {S : ℕ} (_ : 0 < S) {hI : SInterval} {h δ : ℝ}
    (hh : hI.Mem S h) (hlo : -h ≤ δ) (hhi : δ ≤ h) :
    hI.symHalf.Mem S δ := by
  have hh2 : h ≤ (hI.hi : ℝ) / (S : ℝ) := hh.2
  unfold SInterval.symHalf SInterval.Mem
  dsimp only
  refine ⟨?_, le_trans hhi hh2⟩
  rw [Int.cast_neg, neg_div]
  linarith

theorem SInterval.mem_sqHalf {S : ℕ} (hS : 0 < S) {hI : SInterval} {h δ : ℝ}
    (hh : hI.Mem S h) (hlo : -h ≤ δ) (hhi : δ ≤ h) :
    (hI.sqHalf S).Mem S (δ ^ 2) := by
  have h2 := SInterval.mem_mulF hS hh hh
  have hsq : δ ^ 2 ≤ h * h := by nlinarith
  unfold SInterval.sqHalf SInterval.Mem
  dsimp only
  refine ⟨?_, le_trans hsq h2.2⟩
  rw [Int.cast_zero, zero_div]
  exact sq_nonneg δ

/-- Fast multiplication of two centered cubic Taylor models on `[-h, h]`. -/
def SPoly3.mulF (S : ℕ) (hI : SInterval) (A B : SPoly3) : SPoly3 :=
  hI.strict fun hI => A.strict fun A => B.strict fun B =>
    let symH := hI.symHalf
    (hI.mulF S hI).strict fun h2 =>
      let sqH : SInterval := ⟨0, h2.hi⟩
      (h2.mulF S hI).strict fun h3 =>
        let cubH : SInterval := ⟨-h3.hi, h3.hi⟩
        (h2.mulF S h2).strict fun h4 =>
          let q4H : SInterval := ⟨0, h4.hi⟩
          let c0 := A.c0.mulF S B.c0
          let c1 := (A.c0.mulF S B.c1).add (A.c1.mulF S B.c0)
          let c2 := ((A.c0.mulF S B.c2).add (A.c1.mulF S B.c1)).add (A.c2.mulF S B.c0)
          let t3 := ((A.c1.mulF S B.c2).add (A.c2.mulF S B.c1)).mulF S cubH
          let t4 := (A.c2.mulF S B.c2).mulF S q4H
          let rA := A.c0.add ((A.c1.mulF S symH).add (A.c2.mulF S sqH))
          let rB := B.c0.add ((B.c1.mulF S symH).add (B.c2.mulF S sqH))
          let tr := ((rA.mulF S B.rem).add (A.rem.mulF S rB)).add (A.rem.mulF S B.rem)
          (⟨c0, c1, c2, (t3.add t4).add tr⟩ : SPoly3).strict fun r => r

/-- Uniform `SInterval` enclosure of `P` over all `δ ∈ [-h, h]`. -/
def SPoly3.evalBound (S : ℕ) (hI : SInterval) (P : SPoly3) : SInterval :=
  let symH := hI.symHalf
  let sqH := hI.sqHalf S
  P.c0.add ((P.c1.mulF S symH).add ((P.c2.mulF S sqH).add P.rem))

theorem SPoly3.mem_zero (S : ℕ) (h : ℝ) : SPoly3.zero.Mem S h (fun _ => 0) :=
  ⟨0, 0, 0, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S, fun δ _ _ => by
    have hz : (0 : ℝ) - (0 + 0 * δ + 0 * δ ^ 2) = 0 := by ring
    rw [hz]; exact SInterval.mem_zero S⟩

theorem SPoly3.mem_const (S : ℕ) (h : ℝ) {I : SInterval} {c : ℝ} (hc : I.Mem S c) :
    (SPoly3.const I).Mem S h (fun _ => c) :=
  ⟨c, 0, 0, hc, SInterval.mem_zero S, SInterval.mem_zero S, fun δ _ _ => by
    have hz : c - (c + 0 * δ + 0 * δ ^ 2) = 0 := by ring
    rw [hz]; exact SInterval.mem_zero S⟩

theorem SPoly3.mem_ofInt {S : ℕ} (hS : 0 < S) (h : ℝ) (z : ℤ) :
    (SPoly3.ofInt S z).Mem S h (fun _ => (z : ℝ)) :=
  SPoly3.mem_const S h (SInterval.mem_ofInt hS z)

theorem SPoly3.mem_var {S : ℕ} (hS : 0 < S) (h : ℝ) {a0I : SInterval} {a0 : ℝ}
    (ha : a0I.Mem S a0) (slope : ℤ) :
    (SPoly3.var S a0I slope).Mem S h (fun δ => a0 + (slope : ℝ) * δ) :=
  ⟨a0, (slope : ℝ), 0, ha, SInterval.mem_ofInt hS slope, SInterval.mem_zero S, fun δ _ _ => by
    have : a0 + (slope : ℝ) * δ - (a0 + (slope : ℝ) * δ + 0 * δ ^ 2) = 0 := by ring
    rw [this]; exact SInterval.mem_zero S⟩

theorem SPoly3.mem_add {S : ℕ} {h : ℝ} {A B : SPoly3} {f g : ℝ → ℝ}
    (hA : A.Mem S h f) (hB : B.Mem S h g) :
    (A.add B).Mem S h (fun δ => f δ + g δ) := by
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  rcases hB with ⟨b0, b1, b2, hb0, hb1, hb2, hbr⟩
  refine ⟨a0 + b0, a1 + b1, a2 + b2, SInterval.mem_add ha0 hb0, SInterval.mem_add ha1 hb1,
    SInterval.mem_add ha2 hb2, fun δ hlo hhi => ?_⟩
  have hsum := SInterval.mem_add (har δ hlo hhi) (hbr δ hlo hhi)
  have heq : f δ + g δ - (a0 + b0 + (a1 + b1) * δ + (a2 + b2) * δ ^ 2) =
      (f δ - (a0 + a1 * δ + a2 * δ ^ 2)) + (g δ - (b0 + b1 * δ + b2 * δ ^ 2)) := by ring
  rw [heq]; exact hsum

theorem SPoly3.mem_sub {S : ℕ} {h : ℝ} {A B : SPoly3} {f g : ℝ → ℝ}
    (hA : A.Mem S h f) (hB : B.Mem S h g) :
    (A.sub B).Mem S h (fun δ => f δ - g δ) := by
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  rcases hB with ⟨b0, b1, b2, hb0, hb1, hb2, hbr⟩
  refine ⟨a0 - b0, a1 - b1, a2 - b2, SInterval.mem_sub ha0 hb0, SInterval.mem_sub ha1 hb1,
    SInterval.mem_sub ha2 hb2, fun δ hlo hhi => ?_⟩
  have hdif := SInterval.mem_sub (har δ hlo hhi) (hbr δ hlo hhi)
  have heq : f δ - g δ - (a0 - b0 + (a1 - b1) * δ + (a2 - b2) * δ ^ 2) =
      (f δ - (a0 + a1 * δ + a2 * δ ^ 2)) - (g δ - (b0 + b1 * δ + b2 * δ ^ 2)) := by ring
  rw [heq]; exact hdif

theorem SPoly3.mem_neg {S : ℕ} {h : ℝ} {A : SPoly3} {f : ℝ → ℝ} (hA : A.Mem S h f) :
    A.neg.Mem S h (fun δ => -f δ) := by
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  refine ⟨-a0, -a1, -a2, SInterval.mem_neg ha0, SInterval.mem_neg ha1, SInterval.mem_neg ha2,
    fun δ hlo hhi => ?_⟩
  have hn := SInterval.mem_neg (har δ hlo hhi)
  have heq : -f δ - (-a0 + -a1 * δ + -a2 * δ ^ 2) = -(f δ - (a0 + a1 * δ + a2 * δ ^ 2)) := by ring
  rw [heq]; exact hn

theorem SPoly3.mem_smulInt {S : ℕ} {h : ℝ} (c : ℤ) {A : SPoly3} {f : ℝ → ℝ}
    (hA : A.Mem S h f) :
    (A.smulInt c).Mem S h (fun δ => (c : ℝ) * f δ) := by
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  refine ⟨(c : ℝ) * a0, (c : ℝ) * a1, (c : ℝ) * a2, SInterval.mem_smulInt c ha0,
    SInterval.mem_smulInt c ha1, SInterval.mem_smulInt c ha2, fun δ hlo hhi => ?_⟩
  have hm := SInterval.mem_smulInt c (har δ hlo hhi)
  have heq : (c : ℝ) * f δ - ((c : ℝ) * a0 + (c : ℝ) * a1 * δ + (c : ℝ) * a2 * δ ^ 2) =
      (c : ℝ) * (f δ - (a0 + a1 * δ + a2 * δ ^ 2)) := by ring
  rw [heq]; exact hm

theorem SPoly3.mem_divNat {S : ℕ} (hS : 0 < S) {h : ℝ} {A : SPoly3} {f : ℝ → ℝ}
    (hA : A.Mem S h f) {q : ℕ} (hq : 0 < q) :
    (A.divNat q).Mem S h (fun δ => f δ / (q : ℝ)) := by
  unfold SPoly3.divNat; simp only [SPoly3.strict_eq]
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  refine ⟨a0 / (q : ℝ), a1 / (q : ℝ), a2 / (q : ℝ), SInterval.mem_divNatF hS ha0 hq,
    SInterval.mem_divNatF hS ha1 hq, SInterval.mem_divNatF hS ha2 hq, fun δ hlo hhi => ?_⟩
  have hd := SInterval.mem_divNatF hS (har δ hlo hhi) hq
  have heq : f δ / (q : ℝ) - (a0 / (q : ℝ) + a1 / (q : ℝ) * δ + a2 / (q : ℝ) * δ ^ 2) =
      (f δ - (a0 + a1 * δ + a2 * δ ^ 2)) / (q : ℝ) := by ring
  rw [heq]; exact hd

theorem SPoly3.mem_mulF {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {A B : SPoly3} {f g : ℝ → ℝ} (hA : A.Mem S h f) (hB : B.Mem S h g) :
    (A.mulF S hI B).Mem S h (fun δ => f δ * g δ) := by
  unfold SPoly3.mulF
  simp only [SInterval.strict_eq, SPoly3.strict_eq]
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  rcases hB with ⟨b0, b1, b2, hb0, hb1, hb2, hbr⟩
  refine ⟨a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0,
    SInterval.mem_mulF hS ha0 hb0,
    SInterval.mem_add (SInterval.mem_mulF hS ha0 hb1) (SInterval.mem_mulF hS ha1 hb0),
    SInterval.mem_add
      (SInterval.mem_add (SInterval.mem_mulF hS ha0 hb2) (SInterval.mem_mulF hS ha1 hb1))
      (SInterval.mem_mulF hS ha2 hb0),
    fun δ hlo hhi => ?_⟩
  have hsym : hI.symHalf.Mem S δ := SInterval.mem_symHalf hS hh hlo hhi
  have hsq : (⟨0, (hI.mulF S hI).hi⟩ : SInterval).Mem S (δ ^ 2) :=
    SInterval.mem_sqHalf hS hh hlo hhi
  have hh2 := SInterval.mem_mulF hS hh hh
  have hh3 := SInterval.mem_mulF hS hh2 hh
  have hh4 := SInterval.mem_mulF hS hh2 hh2
  have hcub : (⟨-((hI.mulF S hI).mulF S hI).hi,
      ((hI.mulF S hI).mulF S hI).hi⟩ : SInterval).Mem S (δ ^ 3) := by
    have hle : δ ^ 2 ≤ h * h := by nlinarith
    have h3lo : -(h * h * h) ≤ δ ^ 3 := by
      have : -h * (δ ^ 2) ≤ δ * (δ ^ 2) := mul_le_mul_of_nonneg_right hlo (sq_nonneg δ)
      nlinarith
    have h3hi : δ ^ 3 ≤ h * h * h := by
      have : δ * (δ ^ 2) ≤ h * (δ ^ 2) := mul_le_mul_of_nonneg_right hhi (sq_nonneg δ)
      nlinarith
    refine ⟨?_, le_trans h3hi hh3.2⟩
    simp only [Int.cast_neg, neg_div]
    linarith [hh3.2]
  have hq4 : (⟨0, ((hI.mulF S hI).mulF S (hI.mulF S hI)).hi⟩ : SInterval).Mem S (δ ^ 4) := by
    have hle : δ ^ 2 ≤ h * h := by nlinarith
    have h4hi : δ ^ 4 ≤ (h * h) * (h * h) := by nlinarith [sq_nonneg δ]
    refine ⟨?_, le_trans h4hi hh4.2⟩
    simp only [Int.cast_zero, zero_div]
    positivity
  have ht3 := SInterval.mem_mulF hS
    (SInterval.mem_add (SInterval.mem_mulF hS ha1 hb2) (SInterval.mem_mulF hS ha2 hb1)) hcub
  have ht4 := SInterval.mem_mulF hS (SInterval.mem_mulF hS ha2 hb2) hq4
  have hrA := SInterval.mem_add ha0
    (SInterval.mem_add (SInterval.mem_mulF hS ha1 hsym) (SInterval.mem_mulF hS ha2 hsq))
  have hrB := SInterval.mem_add hb0
    (SInterval.mem_add (SInterval.mem_mulF hS hb1 hsym) (SInterval.mem_mulF hS hb2 hsq))
  have hr1 := har δ hlo hhi
  have hr2 := hbr δ hlo hhi
  have htr := SInterval.mem_add
    (SInterval.mem_add (SInterval.mem_mulF hS hrA hr2) (SInterval.mem_mulF hS hr1 hrB))
    (SInterval.mem_mulF hS hr1 hr2)
  have htot := SInterval.mem_add (SInterval.mem_add ht3 ht4) htr
  have heq : f δ * g δ -
      (a0 * b0 + (a0 * b1 + a1 * b0) * δ + (a0 * b2 + a1 * b1 + a2 * b0) * δ ^ 2) =
      ((a1 * b2 + a2 * b1) * δ ^ 3 + a2 * b2 * δ ^ 4) +
        (((a0 + (a1 * δ + a2 * δ ^ 2)) * (g δ - (b0 + b1 * δ + b2 * δ ^ 2)) +
          (f δ - (a0 + a1 * δ + a2 * δ ^ 2)) * (b0 + (b1 * δ + b2 * δ ^ 2))) +
          (f δ - (a0 + a1 * δ + a2 * δ ^ 2)) * (g δ - (b0 + b1 * δ + b2 * δ ^ 2))) := by ring
  rw [heq]; exact htot

theorem SPoly3.mem_evalBound {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {P : SPoly3} {f : ℝ → ℝ} (hP : P.Mem S h f) {δ : ℝ} (hlo : -h ≤ δ) (hhi : δ ≤ h) :
    (P.evalBound S hI).Mem S (f δ) := by
  rcases hP with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  have hsym := SInterval.mem_symHalf hS hh hlo hhi
  have hsq := SInterval.mem_sqHalf hS hh hlo hhi
  have htot := SInterval.mem_add ha0
    (SInterval.mem_add (SInterval.mem_mulF hS ha1 hsym)
      (SInterval.mem_add (SInterval.mem_mulF hS ha2 hsq) (har δ hlo hhi)))
  have heq : f δ = a0 + (a1 * δ + (a2 * δ ^ 2 + (f δ - (a0 + a1 * δ + a2 * δ ^ 2)))) := by ring
  rw [heq]; exact htot

end CenteredSPoly3

/-! ## B. Centered `vPowTaylorC3`, `WPolyC3`, and Fast Scalar-First Contraction -/

section CenteredWPolyC3

/-- Centered cubic Taylor model for descending Pochhammer `(a₀ + δ)_(k)`. -/
def descPochC3 (S : ℕ) (hI : SInterval) (aC3 : SPoly3) : ℕ → SPoly3
  | 0 => SPoly3.ofInt S 1
  | k + 1 =>
    ((descPochC3 S hI aC3 k).mulF S hI (aC3.sub (SPoly3.ofInt S (k : ℤ)))).strict fun r => r

theorem descPochC3_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {aC3 : SPoly3} {aFun : ℝ → ℝ} (ha : aC3.Mem S h aFun) (k : ℕ) :
    (descPochC3 S hI aC3 k).Mem S h (fun δ => descPochReal (aFun δ) k) := by
  induction k with
  | zero => simpa [descPochC3, descPochReal] using SPoly3.mem_ofInt hS h 1
  | succ m ih =>
    unfold descPochC3
    rw [SPoly3.strict_eq]
    have hmul := SPoly3.mem_mulF hS hh ih (SPoly3.mem_sub ha (SPoly3.mem_ofInt hS h (m : ℤ)))
    simpa [descPochReal] using hmul

/-- Centered cubic Taylor model for `vPowTaylor (a₀ + δ) n m` on `δ ∈ [-h, h]`. -/
def vPowTaylorC3 (S : ℕ) (a0I hI : SInterval) (n m : ℕ) : SPoly3 :=
  (SPoly3.var S a0I 1).strict fun aC3 =>
  (((descPochC3 S hI aC3 n).divNat n.factorial).smulInt ((-4 : ℤ) ^ n)).strict fun t1 =>
  ((SPoly3.var S (a0I.smulInt 2) 2).sub (SPoly3.ofInt S (2 * n : ℤ))).strict fun a2 =>
  (((descPochC3 S hI a2 m).divNat m.factorial).smulInt ((-2 : ℤ) ^ m)).strict fun t2 =>
  (t1.mulF S hI t2).strict fun r => r

theorem vPowTaylorC3_mem {S : ℕ} (hS : 0 < S) {a0 h : ℝ} {a0I hI : SInterval}
    (ha0 : a0I.Mem S a0) (hh : hI.Mem S h) (n m : ℕ) :
    (vPowTaylorC3 S a0I hI n m).Mem S h (fun δ => vPowTaylor (a0 + δ) n m) := by
  unfold vPowTaylorC3
  simp only [SPoly3.strict_eq]
  have haC3 : (SPoly3.var S a0I 1).Mem S h (fun δ => a0 + δ) := by
    simpa using SPoly3.mem_var hS h ha0 1
  have ht1 := SPoly3.mem_smulInt ((-4 : ℤ) ^ n)
    (SPoly3.mem_divNat hS (descPochC3_mem hS hh haC3 n) (Nat.factorial_pos n))
  have ha2 : ((SPoly3.var S (a0I.smulInt 2) 2).sub (SPoly3.ofInt S (2 * n : ℤ))).Mem S h
      (fun δ => 2 * (a0 + δ) - 2 * (n : ℝ)) := by
    have h1 := SPoly3.mem_sub (SPoly3.mem_var hS h (SInterval.mem_smulInt 2 ha0) 2)
      (SPoly3.mem_ofInt hS h (2 * n : ℤ))
    convert h1 using 1; ext δ; push_cast; ring
  have ht2 := SPoly3.mem_smulInt ((-2 : ℤ) ^ m)
    (SPoly3.mem_divNat hS (descPochC3_mem hS hh ha2 m) (Nat.factorial_pos m))
  have hmul := SPoly3.mem_mulF hS hh ht1 ht2
  convert hmul using 1
  ext δ
  unfold vPowTaylor
  push_cast
  ring

/-- Memoized 2D table of `vPowTaylorC3 S a0I hI n m` for `2 * n + m ≤ L`. -/
def vPowTableC3 (S L : ℕ) (a0I hI : SInterval) : List (List SPoly3) :=
  (List.range (L / 2 + 1)).map fun n =>
    (List.range (L - 2 * n + 1)).map fun m => vPowTaylorC3 S a0I hI n m

theorem vPowTableC3_mem {S L : ℕ} (hS : 0 < S) {a0 h : ℝ} {a0I hI : SInterval}
    (ha0 : a0I.Mem S a0) (hh : hI.Mem S h) {n m : ℕ} (hnm : 2 * n + m ≤ L) :
    (((vPowTableC3 S L a0I hI).getD n []).getD m SPoly3.zero).Mem S h
      (fun δ => vPowTaylor (a0 + δ) n m) := by
  have hn : n < L / 2 + 1 := by omega
  have hm : m < L - 2 * n + 1 := by omega
  simp only [vPowTableC3, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hn, List.getElem?_range hm, Option.map_some, Option.getD_some]
  exact vPowTaylorC3_mem hS ha0 hh n m

theorem SInterval.mulF_zero_right (S : ℕ) (I : SInterval) :
    I.mulF S SInterval.zero = SInterval.zero := by
  rcases I with ⟨lo, hi⟩
  have hdiv : Nat.div 0 S = 0 := Nat.zero_div S
  cases lo <;> cases hi <;>
    simp [SInterval.mulF, SInterval.mulF_pos, SInterval.mulF_neg, SInterval.mulF_mix,
      SInterval.mulF_fallback, SInterval.zero, floorDivF, ceilDivF, intMinF, intMaxF, hdiv]

/-- Pure-`Nat` coefficientwise division of `WPolyI` by `d`. -/
def WPolyI.divNatF (L : ℕ) (P : WPolyI) (d : ℕ) : WPolyI :=
  WPolyI.ofFn L fun i j => (P.coeff i j).divNatF d

theorem WPolyEncloses.divNatF {S L : ℕ} (hS : 0 < S) {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L P f) {d : ℕ} (hd : 0 < d) :
    WPolyEncloses S L (WPolyI.divNatF L P d) (fun C p => f C p / (d : ℝ)) := by
  rcases hP with ⟨hz, a, ha, hf⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij, fun i j => a i j / (d : ℝ),
    fun i j hij => ?_, fun C p => ?_⟩
  · rw [WPolyI.divNatF, WPolyI.ofFn_coeff_of_le L _ hij]
    exact SInterval.mem_divNatF hS (ha i j hij) hd
  · dsimp only; rw [hf C p]; unfold evalWeightedPolyR
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

/-- Fast pure-`Nat` scalar-interval multiplication of `WPolyI` using `SInterval.mulF`. -/
def WPolyI.smulIF (S L : ℕ) (c : SInterval) (P : WPolyI) : WPolyI :=
  c.strict fun c => WPolyI.ofFn L fun i j =>
    let v := P.coeff i j
    if v.lo == 0 && v.hi == 0 then SInterval.zero else c.mulF S v

theorem WPolyEncloses.smulIF {S L : ℕ} (hS : 0 < S) {c : SInterval} {cR : ℝ} (hc : c.Mem S cR)
    {P : WPolyI} {f : ℝ → ℝ → ℝ} (hP : WPolyEncloses S L P f) :
    WPolyEncloses S L (WPolyI.smulIF S L c P) (fun C p => cR * f C p) := by
  unfold WPolyI.smulIF; rw [SInterval.strict_eq]
  rcases hP with ⟨hz, a, ha, hf⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij, fun i j => cR * a i j,
    fun i j hij => ?_, fun C p => ?_⟩
  · rw [WPolyI.ofFn_coeff_of_le L _ hij]
    dsimp only
    have hmul := SInterval.mem_mulF hS hc (ha i j hij)
    split_ifs with h0
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      have hzv : P.coeff i j = SInterval.zero := by
        cases hcv : P.coeff i j; simp only [hcv] at h0; cases h0.1; cases h0.2; rfl
      rw [hzv, SInterval.mulF_zero_right] at hmul
      exact hmul
    · exact hmul
  · dsimp only; rw [hf C p]; unfold evalWeightedPolyR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

/-- Forces only the scalar `SInterval` coefficients in a `List (SInterval × WPolyI)` to literals
once, avoiding repeated evaluation of `terms` inside `WPolyI.ofFn`. -/
def WPolyI.strictCoeffTerms {α : Type*} :
    List (SInterval × WPolyI) → (List (SInterval × WPolyI) → α) → α
  | [], k => k []
  | (c, P) :: ts, k =>
    c.strict fun c' => WPolyI.strictCoeffTerms ts fun ts' => k ((c', P) :: ts')

@[simp] theorem WPolyI.strictCoeffTerms_eq {α : Type*} (l : List (SInterval × WPolyI))
    (k : List (SInterval × WPolyI) → α) : WPolyI.strictCoeffTerms l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, P⟩
    simp only [WPolyI.strictCoeffTerms, SInterval.strict_eq, ih]

/-- Short-circuiting pure-`Nat` interval multiplication skipping zero operands in `O(1)`. -/
def SInterval.mulF0 (S : ℕ) (I J : SInterval) : SInterval :=
  if I.lo == 0 && I.hi == 0 then SInterval.zero
  else if J.lo == 0 && J.hi == 0 then SInterval.zero
  else I.mulF S J

theorem SInterval.mem_mulF0 {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) : (I.mulF0 S J).Mem S (x * y) := by
  unfold SInterval.mulF0
  split_ifs with hI hJ
  · simp only [Bool.and_eq_true, beq_iff_eq] at hI
    have hx0 : x = 0 := by
      have h1 := hx.1; have h2 := hx.2; rw [hI.1] at h1; rw [hI.2] at h2
      simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    rw [hx0, zero_mul]; exact SInterval.mem_zero S
  · simp only [Bool.and_eq_true, beq_iff_eq] at hJ
    have hy0 : y = 0 := by
      have h1 := hy.1; have h2 := hy.2; rw [hJ.1] at h1; rw [hJ.2] at h2
      simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    rw [hy0, mul_zero]; exact SInterval.mem_zero S
  · exact SInterval.mem_mulF hS hx hy

/-- Accumulates `acc + c * v` in `SInterval` using pure-`Nat` `mulF`, skipping `c = 0` or `v = 0`
in `O(1)` without evaluating `v` when `c = 0`. -/
def addMulFSkipZero (S : ℕ) (acc c v : SInterval) : SInterval :=
  if c.lo == 0 && c.hi == 0 then acc
  else if v.lo == 0 && v.hi == 0 then acc
  else (acc.add (c.mulF S v)).strict fun r => r

private theorem addMulFSkipZero_mem {S : ℕ} (hS : 0 < S) {acc c v : SInterval} {a cR vR : ℝ}
    (ha : acc.Mem S a) (hc : c.Mem S cR) (hv : v.Mem S vR) :
    (addMulFSkipZero S acc c v).Mem S (a + cR * vR) := by
  unfold addMulFSkipZero
  split_ifs with hc0 hv0
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc0
    have hc_zero : cR = 0 := by
      have h1 := hc.1; have h2 := hc.2; rw [hc0.1] at h1; rw [hc0.2] at h2
      simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    simpa [hc_zero] using ha
  · simp only [Bool.and_eq_true, beq_iff_eq] at hv0
    have hv_zero : vR = 0 := by
      have h1 := hv.1; have h2 := hv.2; rw [hv0.1] at h1; rw [hv0.2] at h2
      simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    simpa [hv_zero] using ha
  · rw [SInterval.strict_eq]
    exact SInterval.mem_add ha (SInterval.mem_mulF hS hc hv)

/-- Fast pure-`Nat` single-`ofFn` linear combination of `WPolyI`s using `SInterval.mulF`, forcing
all scalar coefficients once and skipping zero entries in `O(1)`. -/
def WPolyI.linearCombF (S L : ℕ) (terms : List (SInterval × WPolyI)) : WPolyI :=
  WPolyI.strictCoeffTerms terms fun terms' =>
    WPolyI.ofFn L fun i j =>
      terms'.foldl (fun acc t => addMulFSkipZero S acc t.1 (t.2.coeff i j)) SInterval.zero

private theorem foldl_addMulFSkipZero_mem {S : ℕ} (hS : 0 < S) (i j : ℕ) :
    ∀ (terms : List (SInterval × WPolyI)) (vals : List (ℝ × ℝ))
      (hlen : terms.length = vals.length),
      (∀ k (hk : k < terms.length),
        (terms[k]'hk).1.Mem S (vals[k]'(by omega)).1 ∧
        ((terms[k]'hk).2.coeff i j).Mem S (vals[k]'(by omega)).2) →
      ∀ (acc : SInterval) (a : ℝ), acc.Mem S a →
      (terms.foldl (fun acc t => addMulFSkipZero S acc t.1 (t.2.coeff i j)) acc).Mem S
        (a + (vals.map fun p => p.1 * p.2).sum) := by
  intro terms
  induction terms with
  | nil =>
    intro vals hlen _ acc a ha
    cases vals with
    | nil => simpa using ha
    | cons _ _ => simp at hlen
  | cons hd tl ih =>
    intro vals hlen hmem acc a ha
    cases vals with
    | nil => simp at hlen
    | cons vhd vtl =>
      have h0 := hmem 0 (by simp)
      have hacc' := addMulFSkipZero_mem hS ha h0.1 h0.2
      have htl := ih vtl (by simpa using hlen) (fun k hk => by
        simpa [List.getElem_cons_succ] using hmem (k + 1) (Nat.succ_lt_succ hk)) _ _ hacc'
      simpa [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using htl

theorem WPolyEncloses.linearCombF {S L d : ℕ} (hS : 0 < S) (hd : d ≤ L) (n : ℕ)
    (cI : ℕ → SInterval) (cR : ℕ → ℝ) (P : ℕ → WPolyI) (f : ℕ → ℝ → ℝ → ℝ)
    (hc : ∀ k < n, (cI k).Mem S (cR k))
    (hP : ∀ k < n, WPolyEncloses S d (P k) (f k)) :
    WPolyEncloses S d (WPolyI.linearCombF S L ((List.range n).map fun k => (cI k, P k)))
      (fun C p => ∑ k ∈ Finset.range n, cR k * f k C p) := by
  unfold WPolyI.linearCombF; rw [WPolyI.strictCoeffTerms_eq]
  choose a ha hf using fun k (hk : k < n) => (hP k hk).2
  have hz : ∀ k < n, ∀ i j, ¬ 2 * i + j ≤ d → (P k).coeff i j = SInterval.zero :=
    fun k hk => (hP k hk).1
  refine ⟨fun i j hij => ?_, fun i j => ∑ k ∈ Finset.range n,
      if hk : k < n then cR k * a k hk i j else 0, fun i j hij => ?_, fun C p => ?_⟩
  · by_cases hijL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hijL]
      suffices ∀ (l : List (SInterval × WPolyI)),
          (∀ t ∈ l, t.2.coeff i j = SInterval.zero) →
          l.foldl (fun acc t => addMulFSkipZero S acc t.1 (t.2.coeff i j)) SInterval.zero =
            SInterval.zero by
        refine this _ fun t ht => ?_
        rw [List.mem_map] at ht
        rcases ht with ⟨k, hk, rfl⟩
        exact hz k (List.mem_range.mp hk) i j hij
      intro l hl
      induction l with
      | nil => rfl
      | cons hd' tl' ih' =>
        simp only [List.foldl_cons]
        have h0 : hd'.2.coeff i j = SInterval.zero := hl hd' List.mem_cons_self
        have hstep : addMulFSkipZero S SInterval.zero hd'.1 (hd'.2.coeff i j) = SInterval.zero := by
          rw [h0]; unfold addMulFSkipZero
          split_ifs with h1 h2
          · rfl
          · rfl
          · simp [SInterval.zero] at h2
        rw [hstep]
        exact ih' fun t ht => hl t (List.mem_cons_of_mem _ ht)
    · exact WPolyI.ofFn_coeff_of_gt L _ hijL
  · rw [WPolyI.ofFn_coeff_of_le L _ (le_trans hij hd)]
    let vals : List (ℝ × ℝ) := (List.range n).map fun k =>
      (cR k, if hk : k < n then a k hk i j else 0)
    have hm := foldl_addMulFSkipZero_mem hS i j
      ((List.range n).map fun k => (cI k, P k)) vals (by simp [vals])
      (fun k hk => by
        have hkn : k < n := by simpa using hk
        simp only [List.getElem_map, List.getElem_range, vals, hkn, ↓reduceDIte]
        exact ⟨hc k hkn, ha k hkn i j hij⟩) SInterval.zero 0 (SInterval.mem_zero S)
    have hsum : (0 : ℝ) + (vals.map fun p => p.1 * p.2).sum =
        ∑ k ∈ Finset.range n, if hk : k < n then cR k * a k hk i j else 0 := by
      simp only [zero_add, vals, List.map_map]
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp [hkn]
    rwa [hsum] at hm
  · dsimp only; unfold evalWeightedPolyR
    have hfk : ∀ k ∈ Finset.range n, cR k * f k C p =
        ∑ i : Fin (d / 2 + 1), ∑ j : Fin (d + 1),
          if 2 * i.1 + j.1 ≤ d then
            (if hk : k < n then cR k * a k hk i.1 j.1 else 0) * (C ^ i.1 * p ^ j.1)
          else 0 := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      rw [hf k hkn C p]; unfold evalWeightedPolyR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hkn, ↓reduceDIte]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hfk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hle
    · rw [Finset.sum_mul]
    · simp

theorem WPolyEncloses.linearCombF_list {S L : ℕ} (hS : 0 < S)
    (terms : List (SInterval × WPolyI)) (vals : List (ℝ × (ℝ → ℝ → ℝ)))
    (hlen : terms.length = vals.length)
    (hmem : ∀ k (hk : k < terms.length),
      (terms[k]'hk).1.Mem S (vals[k]'(by omega)).1 ∧
      WPolyEncloses S L (terms[k]'hk).2 (vals[k]'(by omega)).2) :
    WPolyEncloses S L (WPolyI.linearCombF S L terms)
      (fun C p => (vals.map fun vf => vf.1 * vf.2 C p).sum) := by
  let cI : ℕ → SInterval := fun k => (terms.getD k (SInterval.zero, WPolyI.zero)).1
  let P : ℕ → WPolyI := fun k => (terms.getD k (SInterval.zero, WPolyI.zero)).2
  let cR : ℕ → ℝ := fun k => (vals.getD k (0, fun _ _ => 0)).1
  let f : ℕ → ℝ → ℝ → ℝ := fun k => (vals.getD k (0, fun _ _ => 0)).2
  have hmap : (List.range terms.length).map (fun k => (cI k, P k)) = terms := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range, cI, P, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some, Prod.mk.eta]
  have hlc := WPolyEncloses.linearCombF hS le_rfl terms.length cI cR P f
    (fun k hk => by
      have hm := (hmem k hk).1
      simpa [cI, cR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (by omega : k < vals.length)] using hm)
    (fun k hk => by
      have hm := (hmem k hk).2
      simpa [P, f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (by omega : k < vals.length)] using hm)
  rw [hmap] at hlc
  convert hlc using 1
  ext C p
  have hval : vals.map (fun vf => vf.1 * vf.2 C p) =
      (List.range terms.length).map (fun k => cR k * f k C p) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    have hiV : i < vals.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, cR, f, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiV, Option.getD_some]
  rw [hval, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- Accumulates `acc + c * v` via `SInterval.smulInt`, skipping `c = 0` or `v = 0` in `O(1)`. -/
def addSmulIntSkipZero (acc : SInterval) (c : ℤ) (v : SInterval) : SInterval :=
  if c == 0 then acc
  else if v.lo == 0 && v.hi == 0 then acc
  else (acc.add (v.smulInt c)).strict fun r => r

private theorem addSmulIntSkipZero_mem {S : ℕ} {acc v : SInterval} {a vR : ℝ} (c : ℤ)
    (ha : acc.Mem S a) (hv : v.Mem S vR) :
    (addSmulIntSkipZero acc c v).Mem S (a + (c : ℝ) * vR) := by
  unfold addSmulIntSkipZero
  split_ifs with hc0 hv0
  · have hc : c = 0 := beq_iff_eq.mp hc0
    simpa [hc] using ha
  · simp only [Bool.and_eq_true, beq_iff_eq] at hv0
    have hv_zero : vR = 0 := by
      have h1 := hv.1; have h2 := hv.2; rw [hv0.1] at h1; rw [hv0.2] at h2
      simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    simpa [hv_zero] using ha
  · rw [SInterval.strict_eq]
    exact SInterval.mem_add ha (SInterval.mem_smulInt c hv)

/-- Single-`ofFn` integer linear combination of `WPolyI`s (zero `SInterval.mulF` calls!). -/
def WPolyI.linearCombInt (L : ℕ) (terms : List (ℤ × WPolyI)) : WPolyI :=
  WPolyI.ofFn L fun i j =>
    terms.foldl (fun acc t => addSmulIntSkipZero acc t.1 (t.2.coeff i j)) SInterval.zero

private theorem foldl_addSmulIntSkipZero_mem {S : ℕ} (i j : ℕ) :
    ∀ (terms : List (ℤ × WPolyI)) (vals : List ℝ)
      (hlen : terms.length = vals.length),
      (∀ k (hk : k < terms.length), ((terms[k]'hk).2.coeff i j).Mem S (vals[k]'(by omega))) →
      ∀ (acc : SInterval) (a : ℝ), acc.Mem S a →
      (terms.foldl (fun acc t => addSmulIntSkipZero acc t.1 (t.2.coeff i j)) acc).Mem S
        (a + (List.zipWith (fun t v => (t.1 : ℝ) * v) terms vals).sum) := by
  intro terms
  induction terms with
  | nil =>
    intro vals hlen _ acc a ha
    cases vals with
    | nil => simpa using ha
    | cons _ _ => simp at hlen
  | cons hd tl ih =>
    intro vals hlen hmem acc a ha
    cases vals with
    | nil => simp at hlen
    | cons vhd vtl =>
      have h0 := hmem 0 (by simp)
      have hacc' := addSmulIntSkipZero_mem hd.1 ha h0
      have htl := ih vtl (by simpa using hlen) (fun k hk => by
        simpa [List.getElem_cons_succ] using hmem (k + 1) (Nat.succ_lt_succ hk)) _ _ hacc'
      simpa [List.foldl_cons, List.zipWith_cons_cons, List.sum_cons, add_assoc] using htl

theorem WPolyEncloses.linearCombInt_list {S L : ℕ}
    (terms : List (ℤ × WPolyI)) (fs : List (ℝ → ℝ → ℝ))
    (hlen : terms.length = fs.length)
    (hmem : ∀ k (hk : k < terms.length), WPolyEncloses S L (terms[k]'hk).2 (fs[k]'(by omega))) :
    WPolyEncloses S L (WPolyI.linearCombInt L terms)
      (fun C p => (List.zipWith (fun t f => (t.1 : ℝ) * f C p) terms fs).sum) := by
  let n := terms.length
  choose a ha hf using fun k (hk : k < n) => (hmem k hk).2
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij,
    fun i j => ∑ k ∈ Finset.range n,
      if hk : k < n then ((terms[k]'hk).1 : ℝ) * a k hk i j else 0,
    fun i j hij => ?_, fun C p => ?_⟩
  · unfold WPolyI.linearCombInt
    rw [WPolyI.ofFn_coeff_of_le L _ hij]
    let vals : List ℝ := (List.range n).map fun k => if hk : k < n then a k hk i j else 0
    have hm := foldl_addSmulIntSkipZero_mem i j terms vals (by simp [vals, n])
      (fun k hk => by
        have hkn : k < n := hk
        simp only [vals, List.getElem_map, List.getElem_range, hkn, ↓reduceDIte]
        exact ha k hkn i j hij) SInterval.zero 0 (SInterval.mem_zero S)
    have hzip : List.zipWith (fun t v => (t.1 : ℝ) * v) terms vals =
        (List.range n).map fun k =>
          if hk : k < n then ((terms[k]'hk).1 : ℝ) * a k hk i j else 0 := by
      refine List.ext_getElem (by simp [vals, n]) fun k hk1 hk2 => ?_
      have hkn : k < n := by simpa [n] using hk2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, vals, hkn, ↓reduceDIte]
    rw [hzip, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hm
    exact hm
  · dsimp only; unfold evalWeightedPolyR
    have hzip : List.zipWith (fun t f => (t.1 : ℝ) * f C p) terms fs =
        (List.range n).map fun k =>
          if hk : k < n then ((terms[k]'hk).1 : ℝ) * (fs[k]'(by omega)) C p else 0 := by
      refine List.ext_getElem (by simp [hlen, n]) fun k hk1 hk2 => ?_
      have hkn : k < n := by simpa [n] using hk2
      simp only [List.getElem_zipWith, List.getElem_map]
      have hrg : (List.range n)[k]'(by simpa using hk2) = k := List.getElem_range _
      generalize (List.range n)[k]'(by simpa using hk2) = m at hrg ⊢
      subst hrg
      simp only [hkn, ↓reduceDIte]
    rw [hzip, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    have hfk : ∀ k ∈ Finset.range n,
        (if hk : k < n then ((terms[k]'hk).1 : ℝ) * (fs[k]'(by omega)) C p else 0) =
        ∑ i : Fin (L / 2 + 1), ∑ j : Fin (L + 1),
          if 2 * i.1 + j.1 ≤ L then
            (if hk : k < n then ((terms[k]'hk).1 : ℝ) * a k hk i.1 j.1 else 0) *
              (C ^ i.1 * p ^ j.1)
          else 0 := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      simp only [hkn, ↓reduceDIte]
      rw [hf k hkn C p]; unfold evalWeightedPolyR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hfk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hle
    · rw [Finset.sum_mul]
    · simp

/-- Centered cubic-in-`δ` weighted polynomial in `(C, p)`: 4 `WPolyI`s `(w0, w1, w2, wrem)`. -/
structure WPolyC3 where
  w0 : WPolyI
  w1 : WPolyI
  w2 : WPolyI
  wrem : WPolyI
deriving Repr, DecidableEq

/-- Forces all four `WPolyI` tables of a `WPolyC3` to kernel literals before passing to `k`. -/
def WPolyC3.strict {α : Type*} (P : WPolyC3) (k : WPolyC3 → α) : α :=
  match P with
  | ⟨w0, w1, w2, wrem⟩ =>
    SInterval.strictTable w0 fun w0' => SInterval.strictTable w1 fun w1' =>
    SInterval.strictTable w2 fun w2' => SInterval.strictTable wrem fun wrem' =>
      k ⟨w0', w1', w2', wrem'⟩

@[simp] theorem WPolyC3.strict_eq {α : Type*} (P : WPolyC3) (k : WPolyC3 → α) :
    P.strict k = k P := by
  cases P; simp only [WPolyC3.strict, SInterval.strictTable_eq]

def WPolyC3.zero : WPolyC3 :=
  ⟨WPolyI.zero, WPolyI.zero, WPolyI.zero, WPolyI.zero⟩

/-- Componentwise `WPolyI.checkEncloses` for a pre-tightened `WPolyC3` witness. -/
def WPolyC3.checkEncloses (L : ℕ) (P Q : WPolyC3) : Bool :=
  P.strict fun P =>
    WPolyI.checkEncloses L P.w0 Q.w0 &&
    WPolyI.checkEncloses L P.w1 Q.w1 &&
    WPolyI.checkEncloses L P.w2 Q.w2 &&
    WPolyI.checkEncloses L P.wrem Q.wrem

/-- Componentwise addition of two `WPolyC3`s (e.g. channels 3 and 4 for `m12`). -/
def WPolyC3.add (L : ℕ) (P Q : WPolyC3) : WPolyC3 :=
  P.strict fun P => Q.strict fun Q =>
    ⟨WPolyI.add L P.w0 Q.w0, WPolyI.add L P.w1 Q.w1, WPolyI.add L P.w2 Q.w2,
      WPolyI.add L P.wrem Q.wrem⟩

/-- Componentwise division by a positive natural (e.g. `/ 2` for `m12`). -/
def WPolyC3.divNat (L : ℕ) (P : WPolyC3) (q : ℕ) : WPolyC3 :=
  P.strict fun P =>
    ⟨WPolyI.divNatF L P.w0 q, WPolyI.divNatF L P.w1 q, WPolyI.divNatF L P.w2 q,
      WPolyI.divNatF L P.wrem q⟩

/-- Collapses a `WPolyC3` over `δ ∈ [-h, h]` into a single `WPolyI` (preserving all `j`-sum
cancellation in `w0, w1, w2` for cone positivity checks!). -/
def WPolyC3.collapse (S L : ℕ) (hI : SInterval) (W : WPolyC3) : WPolyI :=
  hI.strict fun hI => W.strict fun W =>
    let oneI := SInterval.ofInt S 1
    let symH := hI.symHalf
    let sqH := hI.sqHalf S
    WPolyI.linearCombF S L [(oneI, W.w0), (symH, W.w1), (sqH, W.w2), (oneI, W.wrem)]

/-- Semantics of `WPolyC3`: `f(δ, C, p) = f₀(C, p) + δ f₁(C, p) + δ² f₂(C, p) + r(δ, C, p)` with
`fᵢ` enclosed by `wᵢ` and `r(δ, ·, ·)` enclosed by `wrem` uniformly for `δ ∈ [-h, h]`. -/
def WPolyC3Encloses (S L : ℕ) (h : ℝ) (W : WPolyC3) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ f0 f1 f2 : ℝ → ℝ → ℝ,
    WPolyEncloses S L W.w0 f0 ∧
    WPolyEncloses S L W.w1 f1 ∧
    WPolyEncloses S L W.w2 f2 ∧
    ∀ δ : ℝ, -h ≤ δ → δ ≤ h →
      WPolyEncloses S L W.wrem (fun C p => f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p))

theorem WPolyC3Encloses.of_checkEncloses {S L : ℕ} (hS : 0 < S) {h : ℝ} {P Q : WPolyC3}
    {f : ℝ → ℝ → ℝ → ℝ} (hP : WPolyC3Encloses S L h P f)
    (hchk : WPolyC3.checkEncloses L P Q = true) :
    WPolyC3Encloses S L h Q f := by
  unfold WPolyC3.checkEncloses at hchk
  simp only [WPolyC3.strict_eq, Bool.and_eq_true] at hchk
  rcases hP with ⟨f0, f1, f2, h0, h1, h2, hrem⟩
  exact ⟨f0, f1, f2, h0.of_checkEncloses hS hchk.1.1.1, h1.of_checkEncloses hS hchk.1.1.2,
    h2.of_checkEncloses hS hchk.1.2, fun δ hlo hhi => (hrem δ hlo hhi).of_checkEncloses hS hchk.2⟩

theorem WPolyC3Encloses.add {S L : ℕ} {h : ℝ} {P Q : WPolyC3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hP : WPolyC3Encloses S L h P f) (hQ : WPolyC3Encloses S L h Q g) :
    WPolyC3Encloses S L h (WPolyC3.add L P Q) (fun δ C p => f δ C p + g δ C p) := by
  unfold WPolyC3.add; simp only [WPolyC3.strict_eq]
  rcases hP with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  rcases hQ with ⟨g0, g1, g2, hg0, hg1, hg2, hgr⟩
  refine ⟨fun C p => f0 C p + g0 C p, fun C p => f1 C p + g1 C p, fun C p => f2 C p + g2 C p,
    WPolyEncloses.add hf0 hg0, WPolyEncloses.add hf1 hg1, WPolyEncloses.add hf2 hg2,
    fun δ hlo hhi => ?_⟩
  have hsum := WPolyEncloses.add (hfr δ hlo hhi) (hgr δ hlo hhi)
  have heq : (fun C p => f δ C p + g δ C p -
      (f0 C p + g0 C p + δ * (f1 C p + g1 C p) + δ ^ 2 * (f2 C p + g2 C p))) =
      (fun C p => (f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p)) +
        (g δ C p - (g0 C p + δ * g1 C p + δ ^ 2 * g2 C p))) := by
    ext C p; ring
  rw [heq]; exact hsum

theorem WPolyC3Encloses.divNat {S L : ℕ} (hS : 0 < S) {h : ℝ} {P : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ}
    (hP : WPolyC3Encloses S L h P f) {q : ℕ} (hq : 0 < q) :
    WPolyC3Encloses S L h (WPolyC3.divNat L P q) (fun δ C p => f δ C p / (q : ℝ)) := by
  unfold WPolyC3.divNat; simp only [WPolyC3.strict_eq]
  rcases hP with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  refine ⟨fun C p => f0 C p / (q : ℝ), fun C p => f1 C p / (q : ℝ), fun C p => f2 C p / (q : ℝ),
    WPolyEncloses.divNatF hS hf0 hq, WPolyEncloses.divNatF hS hf1 hq,
    WPolyEncloses.divNatF hS hf2 hq, fun δ hlo hhi => ?_⟩
  have hdiv := WPolyEncloses.divNatF hS (hfr δ hlo hhi) hq
  have heq : (fun C p => f δ C p / (q : ℝ) -
      (f0 C p / (q : ℝ) + δ * (f1 C p / (q : ℝ)) + δ ^ 2 * (f2 C p / (q : ℝ)))) =
      (fun C p => (f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p)) / (q : ℝ)) := by
    ext C p; ring
  rw [heq]; exact hdiv

theorem WPolyC3Encloses.collapse_encloses {S L : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hW : WPolyC3Encloses S L h W f)
    {δ : ℝ} (hlo : -h ≤ δ) (hhi : δ ≤ h) :
    WPolyEncloses S L (W.collapse S L hI) (fun C p => f δ C p) := by
  rcases hW with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  let oneI := SInterval.ofInt S 1
  let symH := hI.symHalf
  let sqH := hI.sqHalf S
  let cI : ℕ → SInterval := fun k =>
    match k with
    | 0 => oneI
    | 1 => symH
    | 2 => sqH
    | _ => oneI
  let cR : ℕ → ℝ := fun k =>
    match k with
    | 0 => 1
    | 1 => δ
    | 2 => δ ^ 2
    | _ => 1
  let P : ℕ → WPolyI := fun k =>
    match k with
    | 0 => W.w0
    | 1 => W.w1
    | 2 => W.w2
    | _ => W.wrem
  let g : ℕ → ℝ → ℝ → ℝ := fun k =>
    match k with
    | 0 => f0
    | 1 => f1
    | 2 => f2
    | _ => fun C p => f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p)
  have hcomb := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl 4 cI cR P g
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · simpa [cI, cR, oneI] using SInterval.mem_ofInt hS 1
      · exact SInterval.mem_symHalf hS hh hlo hhi
      · exact SInterval.mem_sqHalf hS hh hlo hhi
      · simpa [cI, cR, oneI] using SInterval.mem_ofInt hS 1)
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · exact hf0
      · exact hf1
      · exact hf2
      · exact hfr δ hlo hhi)
  have hlist : (List.range 4).map (fun k => (cI k, P k)) =
      [(oneI, W.w0), (symH, W.w1), (sqH, W.w2), (oneI, W.wrem)] := by rfl
  unfold WPolyC3.collapse
  simp only [SInterval.strict_eq, WPolyC3.strict_eq]
  rw [← hlist]
  have heq : (fun C p => f δ C p) =
      (fun C p => ∑ k ∈ Finset.range 4, cR k * g k C p) := by
    ext C p
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cR, g]
    ring
  rw [heq]; exact hcomb

/-- Canonical list of all `(n', m')` pairs with `2 * n' + m' ≤ L`. -/
def allPairsW (L : ℕ) : List (ℕ × ℕ) :=
  (List.range (L / 2 + 1)).flatMap fun n =>
    (List.range (L - 2 * n + 1)).map fun m => (n, m)

theorem allPairsW_mem_iff {L : ℕ} {nm : ℕ × ℕ} :
    nm ∈ allPairsW L ↔ 2 * nm.1 + nm.2 ≤ L := by
  unfold allPairsW
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨n, hn, m, hm, rfl⟩; omega
  · intro hnm; exact ⟨nm.1, by omega, nm.2, by omega, rfl⟩

theorem allPairsW_nodup (L : ℕ) : (allPairsW L).Nodup := by
  unfold allPairsW
  rw [List.nodup_flatMap]
  refine ⟨fun n _ => List.Nodup.map (fun _ _ h => by simpa using h) (List.nodup_range), ?_⟩
  refine List.Pairwise.imp_of_mem (fun {n₁ n₂} _ _ hne => ?_) (List.nodup_range)
  intro x hx₁ hx₂
  simp only [List.mem_map] at hx₁ hx₂
  rcases hx₁ with ⟨m₁, _, rfl⟩
  rcases hx₂ with ⟨m₂, _, h⟩
  exact hne (congrArg Prod.fst h).symm

/-- Scalar `SPoly3` coefficient multiplying `G[n'][m']` in `∑_j α_j crossingDeriv (a₀ + δ) G nm_j`.
-/
def channelWeightC3_go (keys : List (ℕ × ℕ)) (αRow : List ℤ) (vpTab : List (List SPoly3))
    (n' m' : ℕ) : ℕ → SPoly3 → SPoly3
  | 0, acc => acc
  | j + 1, acc =>
    let nm := keys.getD j (0, 0)
    let c := αRow.getD j 0
    if c ≠ 0 ∧ n' ≤ nm.1 ∧ m' ≤ nm.2 then
      let fac : ℤ := ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ)
      let vp := (vpTab.getD (nm.1 - n') []).getD (nm.2 - m') SPoly3.zero
      (acc.add (vp.smulInt (c * fac))).strict fun acc' =>
        channelWeightC3_go keys αRow vpTab n' m' j acc'
    else
      channelWeightC3_go keys αRow vpTab n' m' j acc

def channelWeightC3 (keys : List (ℕ × ℕ)) (αRow : List ℤ) (vpTab : List (List SPoly3))
    (n' m' : ℕ) : SPoly3 :=
  channelWeightC3_go keys αRow vpTab n' m' keys.length SPoly3.zero

private theorem channelWeightC3_go_mem {S L : ℕ} (hS : 0 < S) {a0 h : ℝ} {a0I hI : SInterval}
    (ha0 : a0I.Mem S a0) (hh : hI.Mem S h)
    (keys : List (ℕ × ℕ)) (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L)
    (αRow : List ℤ) (n' m' : ℕ) :
    ∀ k ≤ keys.length, ∀ (acc : SPoly3) (g : ℝ → ℝ), acc.Mem S h g →
      (channelWeightC3_go keys αRow (vPowTableC3 S L a0I hI) n' m' k acc).Mem S h
        (fun δ => g δ + ∑ j ∈ Finset.range k,
          let nm := keys.getD j (0, 0)
          if n' ≤ nm.1 ∧ m' ≤ nm.2 then
            ((αRow.getD j 0 : ℤ) : ℝ) *
              ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
              vPowTaylor (a0 + δ) (nm.1 - n') (nm.2 - m')
          else 0) := by
  intro k
  induction k with
  | zero =>
    intro _ acc g hacc
    simpa [channelWeightC3_go] using hacc
  | succ j ih =>
    intro hj acc g hacc
    unfold channelWeightC3_go
    have hj_lt : j < keys.length := by omega
    have hget : keys.getD j (0, 0) = keys[j]'hj_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    have hle : 2 * (keys.getD j (0, 0)).1 + (keys.getD j (0, 0)).2 ≤ L := by
      rw [hget]; exact hkeys _ (List.getElem_mem hj_lt)
    dsimp only
    split_ifs with hcond
    · rw [SPoly3.strict_eq]
      have hsub_le : 2 * ((keys.getD j (0, 0)).1 - n') + ((keys.getD j (0, 0)).2 - m') ≤ L := by
        have h1 : (keys.getD j (0, 0)).1 - n' ≤ (keys.getD j (0, 0)).1 := Nat.sub_le _ _
        have h2 : (keys.getD j (0, 0)).2 - m' ≤ (keys.getD j (0, 0)).2 := Nat.sub_le _ _
        omega
      have hvp := vPowTableC3_mem hS ha0 hh hsub_le
      have hterm := SPoly3.mem_smulInt
        ((αRow.getD j 0) * (((keys.getD j (0, 0)).2.factorial *
          (2 * (keys.getD j (0, 0)).1).factorial : ℕ) : ℤ)) hvp
      have hacc' := SPoly3.mem_add hacc hterm
      have hres := ih (by omega) _ _ hacc'
      have heq : (fun δ => g δ + ∑ j' ∈ Finset.range (j + 1),
            let nm := keys.getD j' (0, 0)
            if n' ≤ nm.1 ∧ m' ≤ nm.2 then
              ((αRow.getD j' 0 : ℤ) : ℝ) *
                ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
                vPowTaylor (a0 + δ) (nm.1 - n') (nm.2 - m')
            else 0) =
          (fun δ => (g δ +
            (((αRow.getD j 0) * (((keys.getD j (0, 0)).2.factorial *
              (2 * (keys.getD j (0, 0)).1).factorial : ℕ) : ℤ) : ℤ) : ℝ) *
              vPowTaylor (a0 + δ) ((keys.getD j (0, 0)).1 - n') ((keys.getD j (0, 0)).2 - m')) +
            ∑ j' ∈ Finset.range j,
              let nm := keys.getD j' (0, 0)
              if n' ≤ nm.1 ∧ m' ≤ nm.2 then
                ((αRow.getD j' 0 : ℤ) : ℝ) *
                  ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
                  vPowTaylor (a0 + δ) (nm.1 - n') (nm.2 - m')
              else 0) := by
        ext δ
        rw [Finset.sum_range_succ]
        dsimp only
        simp only [hcond.2, and_self, ↓reduceIte]
        push_cast; ring
      rw [heq]; exact hres
    · have hres := ih (by omega) acc g hacc
      have heq : (fun δ => g δ + ∑ j' ∈ Finset.range (j + 1),
            let nm := keys.getD j' (0, 0)
            if n' ≤ nm.1 ∧ m' ≤ nm.2 then
              ((αRow.getD j' 0 : ℤ) : ℝ) *
                ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
                vPowTaylor (a0 + δ) (nm.1 - n') (nm.2 - m')
            else 0) =
          (fun δ => g δ + ∑ j' ∈ Finset.range j,
            let nm := keys.getD j' (0, 0)
            if n' ≤ nm.1 ∧ m' ≤ nm.2 then
              ((αRow.getD j' 0 : ℤ) : ℝ) *
                ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
                vPowTaylor (a0 + δ) (nm.1 - n') (nm.2 - m')
            else 0) := by
        ext δ
        rw [Finset.sum_range_succ]
        dsimp only
        by_cases hnm : n' ≤ (keys.getD j (0, 0)).1 ∧ m' ≤ (keys.getD j (0, 0)).2
        · have hc0 : αRow.getD j 0 = 0 := by tauto
          simp only [hnm, and_self, ↓reduceIte, hc0, Int.cast_zero, zero_mul, add_zero]
        · simp only [hnm, ↓reduceIte, add_zero]
      rw [heq]; exact hres

/-- Forces the `SPoly3` weights in `List (SPoly3 × WPolyI)` once before 4 `linearCombF` passes. -/
def strictSPoly3WPolyPairs {α : Type*} :
    List (SPoly3 × WPolyI) → (List (SPoly3 × WPolyI) → α) → α
  | [], k => k []
  | (w, P) :: ts, k =>
    w.strict fun w' => strictSPoly3WPolyPairs ts fun ts' => k ((w', P) :: ts')

@[simp] theorem strictSPoly3WPolyPairs_eq {α : Type*} (l : List (SPoly3 × WPolyI))
    (k : List (SPoly3 × WPolyI) → α) : strictSPoly3WPolyPairs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, P⟩
    simp only [strictSPoly3WPolyPairs, SPoly3.strict_eq, ih]

/-- Fast scalar-first centered channel contraction `channelPairC3`: contracts all
`j = 0, …, nComp - 1` weights into one `SPoly3` per `(n', m')` in `allPairsW L`, then calls
`WPolyI.linearCombF` 4 times. -/
def channelPairC3 (S L : ℕ) (keys : List (ℕ × ℕ)) (αRow : List ℤ) (a0I hI : SInterval)
    (G : List (List WPolyI)) : WPolyC3 :=
  a0I.strict fun a0I => hI.strict fun hI =>
    SPoly3.strictTable (vPowTableC3 S L a0I hI) fun vpTab =>
      let pairs := allPairsW L
      let weighted := pairs.map fun nm =>
        (channelWeightC3 keys αRow vpTab nm.1 nm.2, (G.getD nm.1 []).getD nm.2 WPolyI.zero)
      strictSPoly3WPolyPairs weighted fun weighted =>
        ⟨WPolyI.linearCombF S L (weighted.map fun p => (p.1.c0, p.2)),
         WPolyI.linearCombF S L (weighted.map fun p => (p.1.c1, p.2)),
         WPolyI.linearCombF S L (weighted.map fun p => (p.1.c2, p.2)),
         WPolyI.linearCombF S L (weighted.map fun p => (p.1.rem, p.2))⟩

private theorem list_sum_map_eq_sum_range {α : Type*} (l : List α) (d : α) (f : α → ℝ) :
    (l.map f).sum = ∑ idx ∈ Finset.range l.length, f (l.getD idx d) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih, add_comm]
    rfl

private theorem crossingDeriv_reindex_sum {L : ℕ} (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    (a : ℝ) (GR : ℕ → ℕ → ℝ) :
    (∑ j : Fin keys.length,
      ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a GR (keys.get j).1 (keys.get j).2) =
    ∑ idx ∈ Finset.range (allPairsW L).length,
      (∑ j ∈ Finset.range keys.length,
        let nm := keys.getD j (0, 0)
        let nm' := (allPairsW L).getD idx (0, 0)
        if nm'.1 ≤ nm.1 ∧ nm'.2 ≤ nm.2 then
          ((αRow.getD j 0 : ℤ) : ℝ) *
            ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
            vPowTaylor a (nm.1 - nm'.1) (nm.2 - nm'.2)
        else 0) * GR ((allPairsW L).getD idx (0, 0)).1 ((allPairsW L).getD idx (0, 0)).2 := by
  have hL_sum : ∀ (nm : ℕ × ℕ), 2 * nm.1 + nm.2 ≤ L →
      mul2DTaylor (vPowTaylor a) GR nm.1 nm.2 =
      ∑ idx ∈ Finset.range (allPairsW L).length,
        let nm' := (allPairsW L).getD idx (0, 0)
        (if nm'.1 ≤ nm.1 ∧ nm'.2 ≤ nm.2 then
          vPowTaylor a (nm.1 - nm'.1) (nm.2 - nm'.2) else 0) * GR nm'.1 nm'.2 := by
    intro nm hnm
    unfold mul2DTaylor
    have href : ∑ n1 ∈ Finset.range (nm.1 + 1), ∑ m1 ∈ Finset.range (nm.2 + 1),
        vPowTaylor a n1 m1 * GR (nm.1 - n1) (nm.2 - m1) =
        ∑ n' ∈ Finset.range (nm.1 + 1), ∑ m' ∈ Finset.range (nm.2 + 1),
          vPowTaylor a (nm.1 - n') (nm.2 - m') * GR n' m' := by
      rw [← Finset.sum_range_reflect (fun n1 => ∑ m1 ∈ Finset.range (nm.2 + 1),
        vPowTaylor a n1 m1 * GR (nm.1 - n1) (nm.2 - m1)) (nm.1 + 1)]
      refine Finset.sum_congr rfl fun n' hn' => ?_
      have hn'le : n' ≤ nm.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
      have hsub1 : nm.1 + 1 - 1 - n' = nm.1 - n' := by omega
      have hsub2 : nm.1 - (nm.1 - n') = n' := by omega
      rw [hsub1, hsub2]
      rw [← Finset.sum_range_reflect (fun m1 =>
        vPowTaylor a (nm.1 - n') m1 * GR n' (nm.2 - m1)) (nm.2 + 1)]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'le : m' ≤ nm.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')
      have hm1 : nm.2 + 1 - 1 - m' = nm.2 - m' := by omega
      have hm2 : nm.2 - (nm.2 - m') = m' := by omega
      rw [hm1, hm2]
    rw [href, ← Finset.sum_product']
    have hidx : (∑ idx ∈ Finset.range (allPairsW L).length,
          let nm' := (allPairsW L).getD idx (0, 0)
          (if nm'.1 ≤ nm.1 ∧ nm'.2 ≤ nm.2 then
            vPowTaylor a (nm.1 - nm'.1) (nm.2 - nm'.2) else 0) * GR nm'.1 nm'.2) =
        ∑ nm' ∈ (allPairsW L).toFinset,
          (if nm'.1 ≤ nm.1 ∧ nm'.2 ≤ nm.2 then
            vPowTaylor a (nm.1 - nm'.1) (nm.2 - nm'.2) else 0) * GR nm'.1 nm'.2 := by
      symm
      rw [List.sum_toFinset _ (allPairsW_nodup L)]
      exact list_sum_map_eq_sum_range (allPairsW L) (0, 0)
        (fun nm' => (if nm'.1 ≤ nm.1 ∧ nm'.2 ≤ nm.2 then
          vPowTaylor a (nm.1 - nm'.1) (nm.2 - nm'.2) else 0) * GR nm'.1 nm'.2)
    rw [hidx]
    refine Finset.sum_subset_zero_on_sdiff
      (s₁ := Finset.range (nm.1 + 1) ×ˢ Finset.range (nm.2 + 1)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      rw [List.mem_toFinset, allPairsW_mem_iff]
      omega
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      have hnot : ¬ (x.1 ≤ nm.1 ∧ x.2 ≤ nm.2) := by omega
      simp [hnot]
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      have hok : x.1 ≤ nm.1 ∧ x.2 ≤ nm.2 := by omega
      simp [hok]
  have h1 : (∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a GR (keys.get j).1 (keys.get j).2) =
      ∑ j ∈ Finset.range keys.length,
        let nm := keys.getD j (0, 0)
        ((αRow.getD j 0 : ℤ) : ℝ) *
          ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
          mul2DTaylor (vPowTaylor a) GR nm.1 nm.2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      let nm := keys.getD j (0, 0)
      ((αRow.getD j 0 : ℤ) : ℝ) *
        ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
        mul2DTaylor (vPowTaylor a) GR nm.1 nm.2) keys.length]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : keys.get j = keys.getD j.1 (0, 0) := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget]; unfold crossingDeriv; push_cast; ring
  rw [h1]
  have h2 : (∑ j ∈ Finset.range keys.length,
        let nm := keys.getD j (0, 0)
        ((αRow.getD j 0 : ℤ) : ℝ) *
          ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
          mul2DTaylor (vPowTaylor a) GR nm.1 nm.2) =
      ∑ j ∈ Finset.range keys.length,
        ∑ idx ∈ Finset.range (allPairsW L).length,
          (let nm := keys.getD j (0, 0)
           let nm' := (allPairsW L).getD idx (0, 0)
           if nm'.1 ≤ nm.1 ∧ nm'.2 ≤ nm.2 then
             ((αRow.getD j 0 : ℤ) : ℝ) *
               ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
               vPowTaylor a (nm.1 - nm'.1) (nm.2 - nm'.2)
           else 0) * GR ((allPairsW L).getD idx (0, 0)).1 ((allPairsW L).getD idx (0, 0)).2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < keys.length := Finset.mem_range.mp hj
    have hget : keys.getD j (0, 0) = keys[j]'hj_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    have hle : 2 * (keys.getD j (0, 0)).1 + (keys.getD j (0, 0)).2 ≤ L := by
      rw [hget]; exact hkeys _ (List.getElem_mem hj_lt)
    dsimp only
    rw [hL_sum _ hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    dsimp only
    split_ifs <;> ring
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Finset.sum_mul]

/-- Soundness of fast scalar-first centered contraction `channelPairC3`. -/
theorem channelPairC3_encloses {S L : ℕ} (hS : 0 < S) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    {a0 h : ℝ} {a0I hI : SInterval} (ha0 : a0I.Mem S a0) (hh : hI.Mem S h)
    {G : List (List WPolyI)} {GR : ℝ → ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((G.getD n []).getD m WPolyI.zero) (fun C p => GR C p n m)) :
    WPolyC3Encloses S L h (channelPairC3 S L keys αRow a0I hI G)
      (fun δ C p => ∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv (a0 + δ) (GR C p) (keys.get j).1 (keys.get j).2) := by
  let vpTab := vPowTableC3 S L a0I hI
  let pairs := allPairsW L
  let N := pairs.length
  let wP : ℕ → SPoly3 := fun idx =>
    let nm := pairs.getD idx (0, 0)
    channelWeightC3 keys αRow vpTab nm.1 nm.2
  let wFun : ℕ → ℝ → ℝ := fun idx δ =>
    let nm' := pairs.getD idx (0, 0)
    ∑ j ∈ Finset.range keys.length,
      let nm := keys.getD j (0, 0)
      if nm'.1 ≤ nm.1 ∧ nm'.2 ≤ nm.2 then
        ((αRow.getD j 0 : ℤ) : ℝ) *
          ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
          vPowTaylor (a0 + δ) (nm.1 - nm'.1) (nm.2 - nm'.2)
      else 0
  have hwMem : ∀ idx < N, (wP idx).Mem S h (wFun idx) := fun idx _ => by
    have h0 := channelWeightC3_go_mem hS ha0 hh keys hkeys αRow
      (pairs.getD idx (0, 0)).1 (pairs.getD idx (0, 0)).2 keys.length le_rfl
      SPoly3.zero (fun _ => 0) (SPoly3.mem_zero S h)
    simpa [wP, wFun, channelWeightC3, zero_add] using h0
  choose a0f a1f a2f ha0f ha1f ha2f hremf using fun idx (hidx : idx < N) => hwMem idx hidx
  let a0v : ℕ → ℝ := fun idx => if hidx : idx < N then a0f idx hidx else 0
  let a1v : ℕ → ℝ := fun idx => if hidx : idx < N then a1f idx hidx else 0
  let a2v : ℕ → ℝ := fun idx => if hidx : idx < N then a2f idx hidx else 0
  let GP : ℕ → WPolyI := fun idx =>
    let nm := pairs.getD idx (0, 0)
    (G.getD nm.1 []).getD nm.2 WPolyI.zero
  let GRidx : ℕ → ℝ → ℝ → ℝ := fun idx C p =>
    let nm := pairs.getD idx (0, 0)
    GR C p nm.1 nm.2
  have hGP : ∀ idx < N, WPolyEncloses S L (GP idx) (GRidx idx) := by
    intro idx hidx
    have hget : pairs.getD idx (0, 0) = pairs[idx]'hidx := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    have hle : 2 * (pairs.getD idx (0, 0)).1 + (pairs.getD idx (0, 0)).2 ≤ L := by
      rw [hget]; exact allPairsW_mem_iff.mp (List.getElem_mem hidx)
    exact (hG _ _ hle).mono hle
  have hmap : ∀ (proj : SPoly3 → SInterval),
      (pairs.map fun nm =>
        (channelWeightC3 keys αRow vpTab nm.1 nm.2,
          (G.getD nm.1 []).getD nm.2 WPolyI.zero)).map (fun p => (proj p.1, p.2)) =
      (List.range N).map (fun idx => (proj (wP idx), GP idx)) := by
    intro proj
    rw [List.map_map]
    refine List.ext_getElem (by simp [N]) fun idx h1 h2 => ?_
    have hidx : idx < N := by simpa [N] using h1
    have hget : pairs.getD idx (0, 0) = pairs[idx]'hidx := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, wP, GP, hget]
  have hW0 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl N
    (fun idx => (wP idx).c0) a0v GP GRidx
    (fun idx hidx => by simpa [a0v, hidx] using ha0f idx hidx) hGP
  have hW1 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl N
    (fun idx => (wP idx).c1) a1v GP GRidx
    (fun idx hidx => by simpa [a1v, hidx] using ha1f idx hidx) hGP
  have hW2 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl N
    (fun idx => (wP idx).c2) a2v GP GRidx
    (fun idx hidx => by simpa [a2v, hidx] using ha2f idx hidx) hGP
  refine ⟨fun C p => ∑ k ∈ Finset.range N, a0v k * GRidx k C p,
    fun C p => ∑ k ∈ Finset.range N, a1v k * GRidx k C p,
    fun C p => ∑ k ∈ Finset.range N, a2v k * GRidx k C p,
    ?_, ?_, ?_, fun δ hlo hhi => ?_⟩
  · unfold channelPairC3
    simp only [SInterval.strict_eq, SPoly3.strictTable_eq, strictSPoly3WPolyPairs_eq]
    rw [hmap SPoly3.c0]; exact hW0
  · unfold channelPairC3
    simp only [SInterval.strict_eq, SPoly3.strictTable_eq, strictSPoly3WPolyPairs_eq]
    rw [hmap SPoly3.c1]; exact hW1
  · unfold channelPairC3
    simp only [SInterval.strict_eq, SPoly3.strictTable_eq, strictSPoly3WPolyPairs_eq]
    rw [hmap SPoly3.c2]; exact hW2
  · have hWrem := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl N
      (fun idx => (wP idx).rem)
      (fun idx => wFun idx δ - (a0v idx + a1v idx * δ + a2v idx * δ ^ 2)) GP GRidx
      (fun idx hidx => by simpa [a0v, a1v, a2v, hidx] using hremf idx hidx δ hlo hhi) hGP
    unfold channelPairC3
    simp only [SInterval.strict_eq, SPoly3.strictTable_eq, strictSPoly3WPolyPairs_eq]
    rw [hmap SPoly3.rem]
    have heq : (fun C p => (∑ j : Fin keys.length,
          ((αRow.getD j.1 0 : ℤ) : ℝ) *
            crossingDeriv (a0 + δ) (GR C p) (keys.get j).1 (keys.get j).2) -
          ((∑ idx ∈ Finset.range N, a0v idx * GRidx idx C p) +
            δ * (∑ idx ∈ Finset.range N, a1v idx * GRidx idx C p) +
            δ ^ 2 * (∑ idx ∈ Finset.range N, a2v idx * GRidx idx C p))) =
        (fun C p => ∑ idx ∈ Finset.range N,
          (wFun idx δ - (a0v idx + a1v idx * δ + a2v idx * δ ^ 2)) * GRidx idx C p) := by
      ext C p
      rw [crossingDeriv_reindex_sum keys hkeys αRow (a0 + δ) (GR C p)]
      dsimp only [wFun, GRidx, N, pairs]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      ring
    rw [heq]; exact hWrem

/-- Half-width `SInterval` for `[loN / Dr, hiN / Dr]` (`(hiN - loN) / (2 * Dr)`). -/
def rectHalfI (S : ℕ) (loN hiN : ℤ) (Dr : ℕ) : SInterval :=
  SInterval.ofRat S (hiN - loN) (2 * Dr)

/-- Centered identity positivity check for a single-correlator channel-0 functional on
`[sLoN / Dr, sHiN / Dr]`. -/
def checkSingleIdC3 (S L : ℕ) (α0 : List ℤ) (sLoN sHiN : ℤ) (Dr : ℕ) : Bool :=
  decide (0 < Dr) && decide (sLoN ≤ sHiN) &&
  let a0I := rectMidI S sLoN sHiN Dr
  let hI := rectHalfI S sLoN sHiN Dr
  let vpTab := vPowTableC3 S L a0I hI
  let vId := channelWeightC3 (derivKeysOdd L) α0 vpTab 0 0
  decide (0 < (vId.evalBound S hI).lo)

private theorem derivKeysOdd_le_c3 (L : ℕ) : ∀ nm ∈ derivKeysOdd L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysOdd at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, _, m, ⟨_, _⟩, rfl⟩
  omega

private theorem derivKeysEven_le_c3 (L : ℕ) : ∀ nm ∈ derivKeysEven L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysEven at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, _, m, ⟨_, _⟩, rfl⟩
  omega

theorem singleId_pos_of_checkSingleIdC3 {S L : ℕ} (hS : 0 < S) {Dα : ℕ} (hDα : 0 < Dα)
    (α0 : List ℤ) {sLoN sHiN : ℤ} {Dr : ℕ}
    (hid : checkSingleIdC3 S L α0 sLoN sHiN Dr = true)
    {ds : ℝ} (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ)) :
    0 < ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
      oddCrossingVecL L ds unitTaylor j := by
  unfold checkSingleIdC3 at hid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hid
  rcases hid with ⟨⟨hDr, hsle⟩, hlo_pos⟩
  have hDr2 : 0 < 2 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set δ : ℝ := ds - s0
  have ha0 : (rectMidI S sLoN sHiN Dr).Mem S s0 := SInterval.mem_ofRat hS _ hDr2
  have hh : (rectHalfI S sLoN sHiN Dr).Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hδlo : -hs ≤ δ := by
    have : s0 - hs = (sLoN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδhi : δ ≤ hs := by
    have : s0 + hs = (sHiN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hds_eq : s0 + δ = ds := by simp [δ]
  have hwt := channelWeightC3_go_mem hS ha0 hh (derivKeysOdd L) (derivKeysOdd_le_c3 L) α0 0 0
    (derivKeysOdd L).length le_rfl SPoly3.zero (fun _ => 0) (SPoly3.mem_zero S hs)
  have hev := SPoly3.mem_evalBound hS hh hwt hδlo hδhi
  have hval_pos : 0 < 0 + ∑ j ∈ Finset.range (derivKeysOdd L).length,
      let nm := (derivKeysOdd L).getD j (0, 0)
      if 0 ≤ nm.1 ∧ 0 ≤ nm.2 then
        ((α0.getD j 0 : ℤ) : ℝ) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
          vPowTaylor (s0 + δ) (nm.1 - 0) (nm.2 - 0)
      else 0 := by
    have h1 : (0 : ℝ) < (((channelWeightC3 (derivKeysOdd L) α0
        (vPowTableC3 S L (rectMidI S sLoN sHiN Dr) (rectHalfI S sLoN sHiN Dr)) 0 0).evalBound S
        (rectHalfI S sLoN sHiN Dr)).lo : ℝ) / (S : ℝ) :=
      div_pos (by exact_mod_cast hlo_pos) hSR
    exact lt_of_lt_of_le h1 hev.1
  have hsum_eq : (Dα : ℝ) * ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
      oddCrossingVecL L ds unitTaylor j =
      0 + ∑ j ∈ Finset.range (derivKeysOdd L).length,
        let nm := (derivKeysOdd L).getD j (0, 0)
        if 0 ≤ nm.1 ∧ 0 ≤ nm.2 then
          ((α0.getD j 0 : ℤ) : ℝ) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
            vPowTaylor (s0 + δ) (nm.1 - 0) (nm.2 - 0)
        else 0 := by
    rw [zero_add, Finset.mul_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      let nm := (derivKeysOdd L).getD j (0, 0)
      if 0 ≤ nm.1 ∧ 0 ≤ nm.2 then
        ((α0.getD j 0 : ℤ) : ℝ) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
          vPowTaylor (s0 + δ) (nm.1 - 0) (nm.2 - 0)
      else 0) (nCompL L)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (derivKeysOdd L).get j = (derivKeysOdd L).getD j.1 (0, 0) := by
      simp [List.getD_eq_getElem?_getD]
    have hunit : ∀ n m : ℕ, mul2DTaylor (vPowTaylor ds) unitTaylor n m = vPowTaylor ds n m := by
      intro n m
      unfold mul2DTaylor unitTaylor
      rw [Finset.sum_eq_single n]
      · rw [Finset.sum_eq_single m]
        · simp
        · intro m1 hm1 hne
          have hm1' : m1 < m + 1 := Finset.mem_range.mp hm1
          have : m - m1 ≠ 0 := by omega
          simp [this]
        · intro hnm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnm
      · intro n1 hn1 hne
        have hn1' : n1 < n + 1 := Finset.mem_range.mp hn1
        refine Finset.sum_eq_zero fun m1 _ => ?_
        have : n - n1 ≠ 0 := by omega
        simp [this]
      · intro hnn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnn
    unfold oddCrossingVecL crossingDeriv
    dsimp only
    rw [hget, hunit, hds_eq]
    simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero]
    field_simp [hDαR.ne']
    push_cast; ring
  have hmul : 0 < (Dα : ℝ) * ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
      oddCrossingVecL L ds unitTaylor j := by
    rw [hsum_eq]; exact hval_pos
  exact pos_of_mul_pos_right hmul hDαR.le

end CenteredWPolyC3

/-! ## C. Centered Fast Single-Correlator Strip Verifier (`not_isingMixedODE_on_strip_single_c3`) -/

section CenteredSingleStrip

/-- Fast 5-mul `TM2` multiplication by linear `p₀ + t` (`z3` encloses `[0, h³]`, `pRng` encloses
`p₀ + [0, h]`). -/
def TM2.mulLin1F (S : ℕ) (z3 p0I pRng : SInterval) (A : TM2) : TM2 :=
  A.strict fun A =>
    ⟨A.c0.mulF0 S p0I,
     (A.c1.mulF0 S p0I).add A.c0,
     (A.c2.mulF0 S p0I).add A.c1,
     (A.c2.mulF0 S z3).add (A.rem.mulF0 S pRng)⟩

private theorem TM2.mem_mulLin1F {S : ℕ} (hS : 0 < S) {h p0 : ℝ} {z3 p0I pRng : SInterval}
    (hz3 : ∀ t, 0 ≤ t → t ≤ h → z3.Mem S (t ^ 3))
    (hp0 : p0I.Mem S p0)
    (hpRng : ∀ t, 0 ≤ t → t ≤ h → pRng.Mem S (p0 + t))
    {A : TM2} {f : ℝ → ℝ} (hA : A.Mem S h f) :
    (TM2.mulLin1F S z3 p0I pRng A).Mem S h (fun t => f t * (p0 + t)) := by
  unfold TM2.mulLin1F; rw [TM2.strict_eq]
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  refine ⟨a0 * p0, a1 * p0 + a0, a2 * p0 + a1,
    SInterval.mem_mulF0 hS ha0 hp0,
    SInterval.mem_add (SInterval.mem_mulF0 hS ha1 hp0) ha0,
    SInterval.mem_add (SInterval.mem_mulF0 hS ha2 hp0) ha1,
    fun t ht0 ht1 => ?_⟩
  have htot := SInterval.mem_add (SInterval.mem_mulF0 hS ha2 (hz3 t ht0 ht1))
    (SInterval.mem_mulF0 hS (har t ht0 ht1) (hpRng t ht0 ht1))
  convert htot using 1; ring

def TM2.hornerLinF_go (S : ℕ) (z3 p0I pRng : SInterval) : List TM2 → TM2 → TM2
  | [], acc => acc
  | q :: rest, acc =>
    ((TM2.mulLin1F S z3 p0I pRng acc).add q).strict fun acc' =>
      TM2.hornerLinF_go S z3 p0I pRng rest acc'

private theorem TM2.hornerLinF_go_mem {S : ℕ} (hS : 0 < S) {h p0 : ℝ} {z3 p0I pRng : SInterval}
    (hz3 : ∀ t, 0 ≤ t → t ≤ h → z3.Mem S (t ^ 3))
    (hp0 : p0I.Mem S p0)
    (hpRng : ∀ t, 0 ≤ t → t ≤ h → pRng.Mem S (p0 + t)) :
    ∀ (l : List TM2) (fs : ℕ → ℝ → ℝ),
      (∀ k < l.length, (l.getD k TM2.zero).Mem S h (fs k)) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (TM2.hornerLinF_go S z3 p0I pRng l acc).Mem S h
        (fun t => g t * (p0 + t) ^ l.length +
          ∑ k ∈ Finset.range l.length, fs k t * (p0 + t) ^ (l.length - 1 - k)) := by
  intro l
  induction l with
  | nil =>
    intro _ _ acc g hacc
    simpa [TM2.hornerLinF_go] using hacc
  | cons q rest ih =>
    intro fs hfs acc g hacc
    unfold TM2.hornerLinF_go; rw [TM2.strict_eq]
    have hq0 : q.Mem S h (fs 0) := by simpa using hfs 0 (by simp)
    have hacc' := TM2.mem_add (TM2.mem_mulLin1F hS hz3 hp0 hpRng hacc) hq0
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

/-- Drop-in `TM2.hornerF` replacement that uses the 5-mul linear fast-path `TM2.hornerLinF_go`
whenever `pTM` is `⟨p0, 1, 0, 0⟩` (i.e. `ΔTM + k` in every continuum box!). -/
def TM2.hornerF_fast (S : ℕ) (hI : SInterval) (qs : List TM2) (pTM : TM2) : TM2 :=
  pTM.strict fun pTM =>
    if pTM.c1.lo == (S : ℤ) && pTM.c1.hi == (S : ℤ) &&
        pTM.c2.lo == 0 && pTM.c2.hi == 0 &&
        pTM.rem.lo == 0 && pTM.rem.hi == 0 then
      hI.strict fun hI =>
      (⟨0, ((hI.mulF S hI).mulF S hI).hi⟩ : SInterval).strict fun z3 =>
      (pTM.c0.add ⟨0, hI.hi⟩).strict fun pRng =>
        TM2.hornerLinF_go S z3 pTM.c0 pRng qs.reverse TM2.zero
    else
      TM2.hornerF S hI qs pTM

private theorem TM2.hornerF_go_mem_local {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {pTM : TM2} {pFun : ℝ → ℝ} (hp : pTM.Mem S h pFun) :
    ∀ (l : List TM2) (fs : ℕ → ℝ → ℝ),
      (∀ k < l.length, (l.getD k TM2.zero).Mem S h (fs k)) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (TM2.hornerF.go S hI pTM l acc).Mem S h
        (fun t => g t * pFun t ^ l.length +
          ∑ k ∈ Finset.range l.length, fs k t * pFun t ^ (l.length - 1 - k)) := by
  intro l
  induction l with
  | nil =>
    intro fs _ acc g hacc
    simpa [TM2.hornerF.go] using hacc
  | cons q rest ih =>
    intro fs hfs acc g hacc
    unfold TM2.hornerF.go
    simp only [TM2.strict_eq]
    have hq : q.Mem S h (fs 0) := by simpa using hfs 0 (Nat.zero_lt_succ _)
    have hacc' := TM2.mem_add (TM2.mem_mulF hS hh hacc hp) hq
    have hrest : ∀ k < rest.length, (rest.getD k TM2.zero).Mem S h (fun t => fs (k + 1) t) :=
      fun k hk => by simpa using hfs (k + 1) (Nat.succ_lt_succ hk)
    have hrec := ih (fun k => fs (k + 1)) hrest _ _ hacc'
    convert hrec using 1
    ext t
    simp only [List.length_cons, Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_cancel]
    have hpow : (g t * pFun t + fs 0 t) * pFun t ^ rest.length =
        g t * pFun t ^ (rest.length + 1) + fs 0 t * pFun t ^ rest.length := by
      rw [pow_succ]; ring
    rw [hpow]
    have hsum : ∑ k ∈ Finset.range rest.length,
        fs (k + 1) t * pFun t ^ (rest.length - (k + 1)) =
        ∑ k ∈ Finset.range rest.length,
        fs (k + 1) t * pFun t ^ (rest.length - 1 - k) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.sub_sub, add_comm]
    rw [hsum]; ring

theorem TM2.hornerF_fast_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {qs : List TM2} {fs : ℕ → ℝ → ℝ}
    (hqs : ∀ k < qs.length, (qs.getD k TM2.zero).Mem S h (fs k))
    {pTM : TM2} {pFun : ℝ → ℝ} (hp : pTM.Mem S h pFun) :
    (TM2.hornerF_fast S hI qs pTM).Mem S h
      (fun t => ∑ k ∈ Finset.range qs.length, fs k t * pFun t ^ k) := by
  have hrev : ∀ k < qs.reverse.length,
      (qs.reverse.getD k TM2.zero).Mem S h (fs (qs.length - 1 - k)) := fun k hk => by
    have hlt : k < qs.length := by simpa using hk
    have hget : qs.reverse.getD k TM2.zero = qs.getD (qs.length - 1 - k) TM2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (by omega : qs.length - 1 - k < qs.length)]
      simp only [Option.getD_some, List.getElem_reverse]
    rw [hget]; exact hqs (qs.length - 1 - k) (by omega)
  unfold TM2.hornerF_fast; simp only [TM2.strict_eq]
  split_ifs with hlin
  · simp only [SInterval.strict_eq]
    simp only [Bool.and_eq_true, beq_iff_eq] at hlin
    rcases hlin with ⟨⟨⟨⟨⟨h1l, h1h⟩, h2l⟩, h2h⟩, hrl⟩, hrh⟩
    rcases hp with ⟨p0, p1, p2, hp0, hp1, hp2, hpr⟩
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hp1_eq : p1 = 1 := by
      have ha := hp1.1; have hb := hp1.2; rw [h1l] at ha; rw [h1h] at hb
      push_cast at ha hb; rw [div_self hSR.ne'] at ha hb; linarith
    have hp2_eq : p2 = 0 := by
      have ha := hp2.1; have hb := hp2.2; rw [h2l] at ha; rw [h2h] at hb
      simp only [Int.cast_zero, zero_div] at ha hb; linarith
    have hpFun_eq : ∀ t, 0 ≤ t → t ≤ h → pFun t = p0 + t := fun t ht0 ht1 => by
      have hr := hpr t ht0 ht1
      have ha := hr.1; have hb := hr.2; rw [hrl] at ha; rw [hrh] at hb
      simp only [Int.cast_zero, zero_div, hp1_eq, hp2_eq] at ha hb; linarith
    have hh2 := SInterval.mem_mulF hS hh hh
    have hh3 := SInterval.mem_mulF hS hh2 hh
    have hz3 : ∀ t, 0 ≤ t → t ≤ h →
        (⟨0, ((hI.mulF S hI).mulF S hI).hi⟩ : SInterval).Mem S (t ^ 3) := fun t ht0 ht1 => by
      refine ⟨by simp only [Int.cast_zero, zero_div]; positivity, ?_⟩
      have h3 : t ^ 3 ≤ h * h * h := by
        have hsq : t ^ 2 ≤ h * h := by nlinarith
        nlinarith
      exact le_trans h3 hh3.2
    have hpRng : ∀ t, 0 ≤ t → t ≤ h → (pTM.c0.add ⟨0, hI.hi⟩).Mem S (p0 + t) := fun t ht0 ht1 =>
      SInterval.mem_add hp0 ⟨by simp only [Int.cast_zero, zero_div]; exact ht0, le_trans ht1 hh.2⟩
    have hgo := TM2.hornerLinF_go_mem hS hz3 hp0 hpRng qs.reverse
      (fun k => fs (qs.length - 1 - k)) hrev TM2.zero (fun _ => 0) (TM2.mem_zero S h)
    rcases hgo with ⟨a0, a1, a2, ha0, ha1, ha2, hrem⟩
    refine ⟨a0, a1, a2, ha0, ha1, ha2, fun t ht0 ht1 => ?_⟩
    have hrt := hrem t ht0 ht1
    convert hrt using 2
    simp only [List.length_reverse, zero_mul, zero_add]
    rw [← Finset.sum_range_reflect (fun k => fs k t * pFun t ^ k) qs.length]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hpFun_eq t ht0 ht1]
  · unfold TM2.hornerF
    have hgo := TM2.hornerF_go_mem_local hS hh hp qs.reverse
      (fun k => fs (qs.length - 1 - k)) hrev TM2.zero (fun _ => 0) (TM2.mem_zero S h)
    convert hgo using 1
    ext t
    simp only [List.length_reverse, zero_mul, zero_add]
    rw [← Finset.sum_range_reflect (fun k => fs k t * pFun t ^ k) qs.length]

/-- Fast single-channel radial-head loop sharing precomputed `cPows`, `rho2Pows`, `cs`. -/
def evenHeadScalarFastTM2_go (S : ℕ) (hI : SInterval) (ΔTM : TM2) (q : List TM2)
    (rho2Pows : List SInterval) (cs : List TM2) : ℕ → TM2 → TM2
  | 0, acc => acc
  | k' + 1, acc =>
    let w := (cs.getD k' TM2.zero).smulIF S (rho2Pows.getD k' SInterval.zero)
    let pTM := ΔTM.add (TM2.ofInt S ((2 * k' : ℕ) : ℤ))
    let v := TM2.hornerF_fast S hI q pTM
    (acc.add (w.mulF S hI v)).strict fun acc' =>
      evenHeadScalarFastTM2_go S hI ΔTM q rho2Pows cs k' acc'

theorem evenHeadScalarFastTM2_go_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔFun)
    {q : List TM2} {f : ℝ → ℝ → ℝ} {cFun : ℝ → ℝ}
    (hq : ∀ pTM pF, pTM.Mem S h pF →
      (TM2.hornerF_fast S hI q pTM).Mem S h (fun t => f (cFun t) (pF t)))
    {cs : List TM2} {rho2Pows : List SInterval} (ℓ : ℕ) :
    ∀ (k : ℕ),
      (∀ j < k, (cs.getD j TM2.zero).Mem S h (fun t => evenDiagODECoeff (ΔFun t) ℓ j)) →
      (∀ j < k, (rho2Pows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j))) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (evenHeadScalarFastTM2_go S hI ΔTM q rho2Pows cs k acc).Mem S h
        (fun t => g t + ∑ j ∈ Finset.range k,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f (cFun t) (ΔFun t + 2 * (j : ℝ))) := by
  intro k
  induction k with
  | zero =>
    intro _ _ acc g hacc
    simpa [evenHeadScalarFastTM2_go] using hacc
  | succ k' ih =>
    intro hcs hrho acc g hacc
    unfold evenHeadScalarFastTM2_go
    rw [TM2.strict_eq]
    have hw := TM2.mem_smulIF hS (hrho k' (Nat.lt_succ_self k')) (hcs k' (Nat.lt_succ_self k'))
    have hp : (ΔTM.add (TM2.ofInt S ((2 * k' : ℕ) : ℤ))).Mem S h
        (fun t => ΔFun t + 2 * (k' : ℝ)) := by
      have h1 := TM2.mem_add hΔ (TM2.mem_ofInt hS h ((2 * k' : ℕ) : ℤ))
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
    have hv := hq _ _ hp
    have hacc' := TM2.mem_add hacc (TM2.mem_mulF hS hh hw hv)
    have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
    convert hres using 1
    ext t
    rw [Finset.sum_range_succ]
    ring

/-- Collapses a `WPolyI` in `C` using already-precomputed `cPows = [1, C, …, C^{L/2}]`. -/
def WPolyI.collapseWithCPows (S L : ℕ) (W : WPolyI) (cPows : List TM2) : List TM2 :=
  (List.range (L + 1)).map fun j => W.collapseRowC_TM2 S L cPows j

private theorem WPolyI.collapseRowC_go_mem_local {S L : ℕ} (hS : 0 < S) {h : ℝ} {W : WPolyI}
    {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 2 * i + j ≤ L → (W.coeff i j).Mem S (a i j))
    {cPows : List TM2} {cFun : ℝ → ℝ}
    (hc : ∀ i ≤ L / 2, (cPows.getD i TM2.zero).Mem S h (fun t => cFun t ^ i))
    {j : ℕ} (_ : j ≤ L) :
    ∀ k : ℕ, 2 * k + j ≤ L → ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (WPolyI.collapseRowC_TM2.go S W cPows j k acc).Mem S h
        (fun t => g t + ∑ i ∈ Finset.range (k + 1), a i j * cFun t ^ i) := by
  intro k
  induction k with
  | zero =>
    intro hkj acc g hacc
    unfold WPolyI.collapseRowC_TM2.go
    simp only [TM2.strict_eq]
    have h0 := TM2.mem_smulIF hS (ha 0 j hkj) (hc 0 (Nat.zero_le _))
    simpa using TM2.mem_add hacc h0
  | succ k ih =>
    intro hkj acc g hacc
    unfold WPolyI.collapseRowC_TM2.go
    simp only [TM2.strict_eq]
    have hterm := TM2.mem_smulIF hS (ha (k + 1) j hkj) (hc (k + 1) (by omega))
    have hrec := ih (by omega) _ _ (TM2.mem_add hacc hterm)
    convert hrec using 1
    ext t
    rw [Finset.sum_range_succ]; ring

theorem WPolyEncloses.evalWithCPows_mem {S L : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {W : WPolyI} {f : ℝ → ℝ → ℝ} (hW : WPolyEncloses S L W f)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S h cFun)
    {pTM : TM2} {pFun : ℝ → ℝ} (hp : pTM.Mem S h pFun) :
    (TM2.hornerF_fast S hI (W.collapseWithCPows S L (TM2.powListF S hI cTM (L / 2))) pTM).Mem S h
      (fun t => f (cFun t) (pFun t)) := by
  rcases hW with ⟨_, a, ha, hf⟩
  set cPows := TM2.powListF S hI cTM (L / 2)
  set qs := W.collapseWithCPows S L cPows
  have hcP := TM2.powListF_spec hS hh hc (L / 2)
  have hlen : qs.length = L + 1 := by simp [qs, WPolyI.collapseWithCPows]
  have hqs : ∀ j < qs.length, (qs.getD j TM2.zero).Mem S h
      (fun t => ∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) := by
    intro j hj
    have hjL : j < L + 1 := by omega
    have hget : qs.getD j TM2.zero = W.collapseRowC_TM2 S L cPows j := by
      simp [qs, WPolyI.collapseWithCPows, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hjL] : j < ((List.range (L + 1)).map _).length)]
    rw [hget]; unfold WPolyI.collapseRowC_TM2
    have hgo := WPolyI.collapseRowC_go_mem_local (L := L) hS ha hcP.2 (j := j) (by omega)
      ((L - j) / 2) (by omega) TM2.zero (fun _ => 0) (TM2.mem_zero S h)
    simpa using hgo
  have hfast := TM2.hornerF_fast_mem hS hh hqs hp
  convert hfast using 1
  ext t
  rw [hf (cFun t) (pFun t), hlen]
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if 2 * i + j.1 ≤ L then a i j.1 * (cFun t ^ i * pFun t ^ j.1) else 0)]
  conv_lhs =>
    arg 2; ext i
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * i + j ≤ L then a i j * (cFun t ^ i * pFun t ^ j) else 0)]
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

/-- Evaluates a centered `WPolyC3` on a radial head sum `k = 0, …, K - 1` by summing `(w0, w1, w2,
wrem)` separately BEFORE collapsing `δ ∈ [-h, h]`! -/
def evenHeadC3FastTM2 (S L : ℕ) (hΔI symH sqH : SInterval) (ΔTM : TM2) (cPows : List TM2)
    (rho2Pows : List SInterval) (cs : List TM2) (K : ℕ) (W : WPolyC3) : TM2 :=
  let eval1 (P : WPolyI) : TM2 :=
    TM2.strictList (P.collapseWithCPows S L cPows) fun q =>
      evenHeadScalarFastTM2_go S hΔI ΔTM q rho2Pows cs K TM2.zero
  let e0 := eval1 W.w0
  let e1 := eval1 W.w1
  let e2 := eval1 W.w2
  let er := eval1 W.wrem
  e0.add ((e1.smulIF S symH).add ((e2.smulIF S sqH).add er))

theorem evenHeadC3FastTM2_mem {S L : ℕ} (hS : 0 < S) {hΔ hδ : ℝ} {hΔI hδI : SInterval}
    (hhΔ : hΔI.Mem S hΔ) (hhδ : hδI.Mem S hδ)
    {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔM : ΔTM.Mem S hΔ ΔFun)
    {cTM : TM2} {cFun : ℝ → ℝ} (hcTM : cTM.Mem S hΔ cFun)
    {cs : List TM2} {rho2Pows : List SInterval} (ℓ K : ℕ)
    (hcs : ∀ j < K, (cs.getD j TM2.zero).Mem S hΔ (fun t => evenDiagODECoeff (ΔFun t) ℓ j))
    (hrho : ∀ j < K, (rho2Pows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)))
    {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hW : WPolyC3Encloses S L hδ W f)
    {δ : ℝ} (hlo : -hδ ≤ δ) (hhi : δ ≤ hδ) :
    (evenHeadC3FastTM2 S L hΔI hδI.symHalf (hδI.sqHalf S) ΔTM
      (TM2.powListF S hΔI cTM (L / 2)) rho2Pows cs K W).Mem S hΔ
      (fun t => ∑ j ∈ Finset.range K,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f δ (cFun t) (ΔFun t + 2 * (j : ℝ))) := by
  rcases hW with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  unfold evenHeadC3FastTM2
  dsimp only
  simp only [TM2.strictList_eq]
  have he0 := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
    (fun pTM pF hp => hf0.evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
    TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
  have he1 := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
    (fun pTM pF hp => hf1.evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
    TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
  have he2 := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
    (fun pTM pF hp => hf2.evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
    TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
  have her := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
    (f := fun C p => f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p)) (cFun := cFun)
    (fun pTM pF hp => (hfr δ hlo hhi).evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
    TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
  have hsym := SInterval.mem_symHalf hS hhδ hlo hhi
  have hsq := SInterval.mem_sqHalf hS hhδ hlo hhi
  have hcomb := TM2.mem_add he0
    (TM2.mem_add (TM2.mem_smulIF hS hsym he1)
      (TM2.mem_add (TM2.mem_smulIF hS hsq he2) her))
  have heq : (fun t => ∑ j ∈ Finset.range K,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f δ (cFun t) (ΔFun t + 2 * (j : ℝ))) =
      (fun t => (0 + ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f0 (cFun t) (ΔFun t + 2 * (j : ℝ))) +
        (δ * (0 + ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f1 (cFun t) (ΔFun t + 2 * (j : ℝ))) +
        (δ ^ 2 * (0 + ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f2 (cFun t) (ΔFun t + 2 * (j : ℝ))) +
        (0 + ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            (f δ (cFun t) (ΔFun t + 2 * (j : ℝ)) -
              (f0 (cFun t) (ΔFun t + 2 * (j : ℝ)) + δ * f1 (cFun t) (ΔFun t + 2 * (j : ℝ)) +
                δ ^ 2 * f2 (cFun t) (ΔFun t + 2 * (j : ℝ)))))))) := by
    ext t
    simp only [zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]; exact hcomb

/-- Fast centered single-correlator even box checker using `evenHeadC3FastTM2`. -/
def checkSingleBoxFastC3 (S L : ℕ) (sqrt2I : SInterval) (m11C3 : WPolyC3)
    (hδI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : EvenHeadBox) : Bool :=
  decide (0 < box.DΔ) &&
  decide (box.loN ≤ box.hiN) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + 2 * (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).strict fun hΔI =>
  (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).strict fun ΔTM =>
  (casimir3dTM2F S hΔI ΔTM ℓ).strict fun CTM =>
  (diagODEC4TM2 S hΔI ΔTM ℓ).strict fun c4TM =>
  TM2.strictList (TM2.powListF S hΔI CTM (L / 2)) fun cPows =>
  SInterval.strictList (((SInterval.rhoHalf S sqrt2I).mulF S
      (SInterval.rhoHalf S sqrt2I)).powListF S box.K) fun rho2Pows =>
  match evenDiagODECoeffsTM2 S hΔI ΔTM CTM c4TM ℓ box.K with
  | (cs, ok) =>
    if !ok then false
    else
      let eTot := evenHeadC3FastTM2 S L hΔI hδI.symHalf (hδI.sqHalf S) ΔTM cPows
        rho2Pows cs box.K m11C3
      eTot.isNonnegF S hΔI

/-- Covers `[curN / curD, p0N / Dp]` for a single even spin `ℓ` using `checkSingleBoxFastC3`. -/
def checkSingleSpinBoxesFastC3 (S L : ℕ) (sqrt2I : SInterval) (m11C3 : WPolyC3)
    (hδI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ)
    (curN : ℤ) (curD : ℕ) : List EvenHeadBox → Bool
  | [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkSingleBoxFastC3 S L sqrt2I m11C3 hδI ℓ p0N Dp box &&
    checkSingleSpinBoxesFastC3 S L sqrt2I m11C3 hδI ℓ p0N Dp box.hiN box.DΔ rest

theorem checkSingleSpinBoxesFastC3_nil {S L : ℕ} {sqrt2I : SInterval} {m11C3 : WPolyC3}
    {hδI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    (h : decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ)) = true) :
    checkSingleSpinBoxesFastC3 S L sqrt2I m11C3 hδI ℓ p0N Dp curN curD [] = true := h

theorem checkSingleSpinBoxesFastC3_cons {S L : ℕ} {sqrt2I : SInterval} {m11C3 : WPolyC3}
    {hδI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : EvenHeadBox} {rest : List EvenHeadBox}
    (hmeta : (decide (0 < box.DΔ) &&
      decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))) = true)
    (hbox : checkSingleBoxFastC3 S L sqrt2I m11C3 hδI ℓ p0N Dp box = true)
    (hrest : checkSingleSpinBoxesFastC3 S L sqrt2I m11C3 hδI ℓ p0N Dp
      box.hiN box.DΔ rest = true) :
    checkSingleSpinBoxesFastC3 S L sqrt2I m11C3 hδI ℓ p0N Dp curN curD
      (box :: rest) = true := by
  unfold checkSingleSpinBoxesFastC3
  rw [hmeta, hbox, hrest]
  rfl

private theorem singleBoxFastC3_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (α0 : List ℤ)
    {s0 hδ : ℝ} {hδI : SInterval} (hhδ : hδI.Mem S hδ)
    {m11C3 : WPolyC3}
    (hm11 : WPolyC3Encloses S L hδ m11C3 (fun δ C p =>
      ∑ j : Fin (derivKeysOdd L).length,
        ((α0.getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv (s0 + δ) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2))
    {δ ds de : ℝ} (hlo : -hδ ≤ δ) (hhi : δ ≤ hδ) (hds : s0 + δ = ds)
    {ℓ : ℕ} {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    {box : EvenHeadBox}
    (hbox : checkSingleBoxFastC3 S L sqrt2I m11C3 hδI ℓ p0N Dp box = true)
    {Δ : ℝ} (hΔ0 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ)
    (hΔ1 : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)))
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j)
    (x y : ℝ) :
    0 ≤ mixedPairL (embedSingleVecL (fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)))
      (B.vec x y) := by
  let α₀ : Fin (nCompL L) → ℝ := fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)
  unfold checkSingleBoxFastC3 at hbox
  simp only [Bool.and_eq_true, decide_eq_true_eq, SInterval.strict_eq, TM2.strict_eq,
    TM2.strictList_eq, SInterval.strictList_eq] at hbox
  rcases hbox with ⟨⟨⟨hDΔ, hle⟩, hcut⟩, hval_ok⟩
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have htail : ∀ k : ℕ, box.K ≤ k →
      0 ≤ evenQuadL hL (embedSingleVecL α₀) ds de (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) x y := by
    intro k hk
    rw [evenQuadL_embedSingleVecL]
    refine mul_nonneg (sq_nonneg x) ?_
    have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by
      have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
          ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcut
      have h1 : (box.loN : ℝ) ≤ Δ * (box.DΔ : ℝ) := (div_le_iff₀ hDΔR).mp hΔ0
      have h2' : (box.K : ℝ) * (box.DΔ : ℝ) ≤ (k : ℝ) * (box.DΔ : ℝ) :=
        mul_le_mul_of_nonneg_right hkR hDΔR.le
      rw [div_le_iff₀ hDpR]
      have h3 : ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) ≤
          (Δ * (box.DΔ : ℝ) + 2 * ((k : ℝ) * (box.DΔ : ℝ))) * (Dp : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hDpR.le
      have h4 : (p0N : ℝ) * (box.DΔ : ℝ) ≤ ((Δ + 2 * (k : ℝ)) * (Dp : ℝ)) * (box.DΔ : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_right h4 hDΔR
    have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      have hp0_le : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := hp_ge
      have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ (Δ + 2 * (k : ℝ)) ^ 2 :=
        sq_le_sq' (by nlinarith [div_pos hp0R hDpR]) hp0_le
      have h1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonpos_left hsq
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
        have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
          rw [div_pow]
          have hpos : (0 : ℝ) < (Dw : ℝ) * (Dp : ℝ) ^ 2 := mul_pos hDwR (sq_pos_of_pos hDpR)
          have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) ^ 2 / (Dp : ℝ) ^ 2) =
              (2 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / ((Dw : ℝ) * (Dp : ℝ) ^ 2) := by ring
          rw [this, div_le_iff₀ hpos]; linarith
        linarith
      have h2' : -(9 / 4 : ℝ) ≤ casimir3d Δ ℓ := by
        unfold casimir3d
        have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg (Δ - 3 / 2)]
      linarith
    have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, hΔu⟩ | ⟨hℓ2, _, hΔu⟩
      · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hcone (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_ge hC_lo hC_hi
  refine B.pair_nonneg_of_diagODE hode (embedSingleVecL α₀) box.K x y ?_ htail
  set hΔ : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  have hhΔ_nn : 0 ≤ hΔ :=
    div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ box.hiN - box.loN by omega)) hDΔR.le
  set hΔI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  have hhΔI : hΔI.Mem S hΔ := SInterval.mem_ofRat hS _ hDΔ
  set t : ℝ := Δ - (box.loN : ℝ) / (box.DΔ : ℝ)
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ hΔ := by
    have : hΔ = (box.hiN : ℝ) / (box.DΔ : ℝ) - (box.loN : ℝ) / (box.DΔ : ℝ) := by
      simp only [hΔ, Int.cast_sub]; ring
    linarith
  have hΔ_eq : (box.loN : ℝ) / (box.DΔ : ℝ) + t = Δ := by simp [t]
  have hΔTM : (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).Mem S hΔ
      (fun u => (box.loN : ℝ) / (box.DΔ : ℝ) + u) :=
    TM2.mem_var hS hΔ (SInterval.mem_ofRat hS box.loN hDΔ)
  have hCTM := casimir3dTM2F_mem hS hhΔI hΔTM ℓ
  have hc4TM := diagODEC4TM2_mem hS hhΔI hΔTM ℓ
  have hCTM2 : (casimir3dTM2F S hΔI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ).Mem S hΔ
      (fun u => 2 * diagODEC2 ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ) := by
    convert hCTM using 1; ext u; unfold diagODEC2; ring
  have hrhoI := SInterval.mem_rhoHalf hS h2
  have hrho2 : ((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).Mem S
      (rhoCoord (1 / 2) ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hrhoI hrhoI
  have hrho2P : ∀ j < box.K,
      ((((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powListF S box.K).getD
        j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)) := fun j hj => by
    simpa [pow_mul] using SInterval.mem_powListF hS hrho2 (by omega : j ≤ box.K)
  cases hodeC : evenDiagODECoeffsTM2 S hΔI (TM2.var S (SInterval.ofRat S box.loN box.DΔ))
      (casimir3dTM2F S hΔI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ)
      (diagODEC4TM2 S hΔI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ) ℓ box.K with
  | mk cs ok =>
    rw [hodeC] at hval_ok
    cases ok
    · simp at hval_ok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval_ok
      have hcs : ∀ j < box.K, (cs.getD j TM2.zero).Mem S hΔ
          (fun u => evenDiagODECoeff ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ j) := by
        have h := evenDiagODECoeffsTM2_mem hS hhΔI ℓ box.K hΔTM hCTM2 hc4TM (by rw [hodeC])
        simpa [hodeC] using h
      have hhead := evenHeadC3FastTM2_mem hS hhΔI hhδ hΔTM hCTM ℓ box.K hcs hrho2P hm11 hlo hhi
      have hnn := TM2.nonneg_of_isNonnegF hS hhΔI hhΔ_nn hhead hval_ok ht0 ht1
      simp only [hΔ_eq, hds] at hnn
      have hmul : 0 ≤ (Dα : ℝ) * ∑ k ∈ Finset.range box.K,
          evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
            evenQuadL hL (embedSingleVecL α₀) ds de (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) x y := by
        have heq : (Dα : ℝ) * ∑ k ∈ Finset.range box.K,
            evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
              evenQuadL hL (embedSingleVecL α₀) ds de (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) x y =
            x ^ 2 * ∑ k ∈ Finset.range box.K,
              evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
                  crossingDeriv ds (eqBlockTaylor (casimir3d Δ ℓ)
                    (fun m => radialPowTaylorRec m (Δ + 2 * (k : ℝ))))
                    ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [evenQuadL_embedSingleVecL]
          have hinner : (Dα : ℝ) * ∑ j : Fin (nCompL L), α₀ j *
              oddCrossingVecL L ds (eqBlockTaylor (casimir3d Δ ℓ)
                (fun m => radialPowTaylorRec m (Δ + 2 * (k : ℝ)))) j =
              ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
                crossingDeriv ds (eqBlockTaylor (casimir3d Δ ℓ)
                  (fun m => radialPowTaylorRec m (Δ + 2 * (k : ℝ))))
                  ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
            dsimp only [nCompL, α₀, oddCrossingVecL]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp [hDαR.ne']
          calc (Dα : ℝ) * (evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                (x ^ 2 * ∑ j : Fin (nCompL L), α₀ j *
                  oddCrossingVecL L ds (eqBlockTaylor (casimir3d Δ ℓ)
                    (fun m => radialPowTaylorRec m (Δ + 2 * (k : ℝ)))) j))
              = x ^ 2 * (evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                ((Dα : ℝ) * ∑ j : Fin (nCompL L), α₀ j *
                  oddCrossingVecL L ds (eqBlockTaylor (casimir3d Δ ℓ)
                    (fun m => radialPowTaylorRec m (Δ + 2 * (k : ℝ)))) j)) := by ring
            _ = _ := by rw [hinner]
        rw [heq]
        exact mul_nonneg (sq_nonneg x) hnn
      exact nonneg_of_mul_nonneg_right hmul hDαR

private theorem singleSpinBoxesFastC3_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (α0 : List ℤ)
    {s0 hδ : ℝ} {hδI : SInterval} (hhδ : hδI.Mem S hδ)
    {m11C3 : WPolyC3}
    (hm11 : WPolyC3Encloses S L hδ m11C3 (fun δ C p =>
      ∑ j : Fin (derivKeysOdd L).length,
        ((α0.getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv (s0 + δ) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2))
    {δ ds de : ℝ} (hlo : -hδ ≤ δ) (hhi : δ ≤ hδ) (hds : s0 + δ = ds)
    {ℓ : ℕ} {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j) :
    ∀ (boxes : List EvenHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      checkSingleSpinBoxesFastC3 S L sqrt2I m11C3 hδI ℓ p0N Dp curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ,
          0 ≤ mixedPairL (embedSingleVecL (fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)))
            (B.vec x y) := by
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hchk Δ hΔ B hode x y
    unfold checkSingleSpinBoxesFastC3 at hchk
    simp only [decide_eq_true_eq] at hchk
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
    have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have h1 : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by exact_mod_cast hchk
      have h2' : (p0N : ℝ) / (Dp : ℝ) ≤ (curN : ℝ) / (curD : ℝ) :=
        (div_le_div_iff₀ hDpR hcurDR).mpr h1
      linarith
    have hw_nonpos : (wStart : ℝ) ≤ 0 := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      by_contra hpos; push Not at hpos
      have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
      have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
        nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
      linarith
    refine B.pair_nonneg_of_diagODE hode _ 0 x y (by simp) ?_
    intro k _
    rw [evenQuadL_embedSingleVecL]
    refine mul_nonneg (sq_nonneg x) ?_
    have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    have hp_k : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by linarith
    have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ (Δ + 2 * (k : ℝ)) ^ 2 :=
        sq_le_sq' (by nlinarith [div_pos hp0R hDpR]) hp_k
      have h1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonpos_left hsq
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
        have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
          rw [div_pow]
          have hpos : (0 : ℝ) < (Dw : ℝ) * (Dp : ℝ) ^ 2 := mul_pos hDwR (sq_pos_of_pos hDpR)
          have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) ^ 2 / (Dp : ℝ) ^ 2) =
              (2 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / ((Dw : ℝ) * (Dp : ℝ) ^ 2) := by ring
          rw [this, div_le_iff₀ hpos]; linarith
        linarith
      have h2' : -(9 / 4 : ℝ) ≤ casimir3d Δ ℓ := by
        unfold casimir3d
        have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg (Δ - 3 / 2)]
      linarith
    have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ2, _, _⟩
      · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hcone (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_k hC_lo hC_hi
  | cons box rest ih =>
    intro curN curD hcurD hchk Δ hΔ B hode x y
    unfold checkSingleSpinBoxesFastC3 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    have hlo_le : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) :=
      (div_le_div_iff₀ hDΔR hcurDR).mpr (by exact_mod_cast hlink)
    by_cases hhiΔ : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · exact singleBoxFastC3_nonneg hL hS h2 hDα α0 hhδ hm11 hlo hhi hds hDw hDp hp0 hbound hbox
        (hlo_le.trans hΔ) hhiΔ B hode hcone x y
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hhiΔ) B hode x y

/-- **Master Centered Single-Correlator Vertical-Strip Exclusion Theorem (`P46-C2b-6`):**
certifies `¬ isingMixedODE L hL ds de` on an entire macroscopic vertical strip
`[sLoN / Dr, sHiN / Dr] × [eCutN / De, ∞)` in ONE certificate using `WPolyC3` centered Taylor
expansion in `ds` (`~5.4 × 10⁶×` tighter remainder than naive interval evaluation!). -/
theorem not_isingMixedODE_on_strip_single_c3.{u, v} (S L : ℕ) (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    (Dα : ℕ) (hDα : 0 < Dα) (α0 : List ℤ)
    (eqTableW : List (List WPolyI)) (m11C3 : WPolyC3)
    (sLoN sHiN eCutN : ℤ) (Dr De : ℕ) (hDr : 0 < Dr) (hDe : 0 < De)
    (_ : sLoN ≤ sHiN) (heCut3 : eCutN ≤ 3 * (De : ℤ))
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hwEnd : (wEnd : ℝ) / (Dw : ℝ) = 1)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (scalarBoxes : List EvenHeadBox) (spinEvenSpins : List (List EvenHeadBox))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (hmat : WPolyC3.checkEncloses L
      (channelPairC3 S L (derivKeysOdd L) α0 (rectMidI S sLoN sHiN Dr) (rectHalfI S sLoN sHiN Dr)
        eqTableW) m11C3 = true)
    (hcone : allNonnegConePartitionI L (m11C3.collapse S L (rectHalfI S sLoN sHiN Dr))
      p0N Dw Dp ws = true)
    (hid : checkSingleIdC3 S L α0 sLoN sHiN Dr = true)
    (hSc : checkSingleSpinBoxesFastC3 S L sqrt2I m11C3 (rectHalfI S sLoN sHiN Dr) 0 p0N Dp
      eCutN De scalarBoxes = true)
    (hSp : decide (p0N ≤ ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hSpBoxes : (List.range spinEvenSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFastC3 S L sqrt2I m11C3 (rectHalfI S sLoN sHiN Dr) ℓ p0N Dp
        ((ℓ + 1 : ℕ) : ℤ) 1 (spinEvenSpins.getD idx [])) = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eCutN : ℝ) / (De : ℝ) ≤ de) :
    ¬ isingMixedODE.{u, v} L hL ds de := by
  have hDr2 : 0 < 2 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDeR : (0 : ℝ) < (De : ℝ) := by exact_mod_cast hDe
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set δ : ℝ := ds - s0
  have ha0 : (rectMidI S sLoN sHiN Dr).Mem S s0 := SInterval.mem_ofRat hS _ hDr2
  have hh : (rectHalfI S sLoN sHiN Dr).Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hδlo : -hs ≤ δ := by
    have : s0 - hs = (sLoN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδhi : δ ≤ hs := by
    have : s0 + hs = (sHiN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hds_eq : s0 + δ = ds := by simp [δ]
  have hm11 := (channelPairC3_encloses hS (derivKeysOdd L) (derivKeysOdd_le_c3 L) α0 ha0 hh heqT)
    |>.of_checkEncloses hS hmat
  have hcoll := hm11.collapse_encloses hS hh hδlo hδhi
  let α₀ : Fin (nCompL L) → ℝ := fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)
  have hcone_fn : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ ∑ j : Fin (nCompL L), α₀ j *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j := by
    intro C p hp hC0 hC1
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    have hnn := hcoll.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hcone
      hp hp_pos hC0 hC1'
    rw [hds_eq] at hnn
    have hmul : (Dα : ℝ) * ∑ j : Fin (nCompL L), α₀ j *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j =
        ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
      dsimp only [nCompL, α₀, oddCrossingVecL]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hDαR.ne']
    exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact hnn) hDαR
  have heCut3R : (eCutN : ℝ) / (De : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hDeR]; exact_mod_cast heCut3
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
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
    exact singleSpinBoxesFastC3_nonneg hL hS h2 hDα α0 hh hm11 hδlo hδhi hds_eq hDw hDp hp0
      hbound hcone_fn scalarBoxes eCutN De hDe hSc he0 Sol.epsBlock Sol.heps_ode x y
  · intro i x y
    rcases (Sol.blockE i).hunit with ⟨hℓ0, _⟩ | ⟨hℓ2, hev, hΔ⟩
    · have hgap : 3 ≤ Sol.ΔE i := Sol.gapE i hℓ0
      have hres : ∀ (ℓ : ℕ) (_ : ℓ = 0) (B : MixedEvenBlockDataL L hL ds de (Sol.ΔE i) ℓ),
          EvenDiagODE (Sol.ΔE i) ℓ (fun k => B.F.levelSum (2 * k)) →
          0 ≤ mixedPairL (embedSingleVecL α₀) (B.vec x y) := by
        rintro _ rfl B hode
        exact singleSpinBoxesFastC3_nonneg hL hS h2 hDα α0 hh hm11 hδlo hδhi hds_eq hDw hDp hp0
          hbound hcone_fn scalarBoxes eCutN De hDe hSc (heCut3R.trans hgap) B hode x y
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
        exact singleSpinBoxesFastC3_nonneg hL hS h2 hDα α0 hh hm11 hδlo hδhi hds_eq hDw hDp hp0
          hbound hcone_fn (spinEvenSpins.getD idx []) _ 1 (by decide) hsp hΔ0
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
        have hC0 : 0 ≤ casimir3d (Sol.ΔE i) (Sol.ℓE i) := by unfold casimir3d; nlinarith
        have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤
            casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
          have hnp : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
                (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
              (sq_nonneg _)
          linarith
        have hC_hi : casimir3d (Sol.ΔE i) (Sol.ℓE i) ≤ 2 * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 := by
          unfold casimir3d; nlinarith
        exact hcone_fn (casimir3d (Sol.ΔE i) (Sol.ℓE i)) (Sol.ΔE i + 2 * (k : ℝ))
          (by linarith) hC_lo hC_hi
  · intro k
    obtain ⟨_, heq⟩ := mixedPairL_tsum (embedSingleVecL α₀)
      (fun n => (Sol.blockO k).F.rpCoeff n * radialPow (Sol.ΔO k + n) 0)
      (fun n => oddTermVecL L hL ds de (casimir3d (Sol.ΔO k) (Sol.ℓO k))
        ((-1) ^ (Sol.ℓO k + n)) (Sol.ΔO k + n))
      (Sol.blockO k).hsumm
    rw [show mixedPairL (embedSingleVecL α₀) (Sol.blockO k).vec = _ from heq]
    simp [mixedPairL_embedSingleVecL_oddTermVecL]

end CenteredSingleStrip

/-! ## D. Centered Fast 5-Channel 2D-Rectangle Verifier (`not_isingMixedODE_on_rect_fast_c3`) -/

section CenteredMixedRect

/-- Generalized `evenHeadC3FastTM2` soundness for ANY intervals `(dI, d2I)` enclosing `(δ, δ²)`
with `δ ∈ [-hδ, hδ]` — enables cell-local isolated subgrid accuracy sharing one global `WPolyC3`!
-/
theorem evenHeadC3FastTM2_mem_gen {S L : ℕ} (hS : 0 < S) {hΔ hδ : ℝ} {hΔI dI d2I : SInterval}
    (hhΔ : hΔI.Mem S hΔ)
    {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔM : ΔTM.Mem S hΔ ΔFun)
    {cTM : TM2} {cFun : ℝ → ℝ} (hcTM : cTM.Mem S hΔ cFun)
    {cs : List TM2} {rho2Pows : List SInterval} (ℓ K : ℕ)
    (hcs : ∀ j < K, (cs.getD j TM2.zero).Mem S hΔ (fun t => evenDiagODECoeff (ΔFun t) ℓ j))
    (hrho : ∀ j < K, (rho2Pows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)))
    {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hW : WPolyC3Encloses S L hδ W f)
    {δ : ℝ} (hlo : -hδ ≤ δ) (hhi : δ ≤ hδ) (hd : dI.Mem S δ) (hd2 : d2I.Mem S (δ ^ 2)) :
    (evenHeadC3FastTM2 S L hΔI dI d2I ΔTM
      (TM2.powListF S hΔI cTM (L / 2)) rho2Pows cs K W).Mem S hΔ
      (fun t => ∑ j ∈ Finset.range K,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f δ (cFun t) (ΔFun t + 2 * (j : ℝ))) := by
  rcases hW with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  unfold evenHeadC3FastTM2
  dsimp only
  simp only [TM2.strictList_eq]
  have he0 := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
    (fun pTM pF hp => hf0.evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
    TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
  have he1 := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
    (fun pTM pF hp => hf1.evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
    TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
  have he2 := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
    (fun pTM pF hp => hf2.evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
    TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
  have her := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
    (f := fun C p => f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p)) (cFun := cFun)
    (fun pTM pF hp => (hfr δ hlo hhi).evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
    TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
  have hcomb := TM2.mem_add he0
    (TM2.mem_add (TM2.mem_smulIF hS hd he1)
      (TM2.mem_add (TM2.mem_smulIF hS hd2 he2) her))
  have heq : (fun t => ∑ j ∈ Finset.range K,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f δ (cFun t) (ΔFun t + 2 * (j : ℝ))) =
      (fun t => (0 + ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f0 (cFun t) (ΔFun t + 2 * (j : ℝ))) +
        (δ * (0 + ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f1 (cFun t) (ΔFun t + 2 * (j : ℝ))) +
        (δ ^ 2 * (0 + ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f2 (cFun t) (ΔFun t + 2 * (j : ℝ))) +
        (0 + ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            (f δ (cFun t) (ΔFun t + 2 * (j : ℝ)) -
              (f0 (cFun t) (ΔFun t + 2 * (j : ℝ)) + δ * f1 (cFun t) (ΔFun t + 2 * (j : ℝ)) +
                δ ^ 2 * f2 (cFun t) (ΔFun t + 2 * (j : ℝ)))))))) := by
    ext t
    simp only [zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]; exact hcomb

/-- Lower bound interval for `isoBase ^ (num / Dr)` for ANY signed integer `num : ℤ`. -/
def isoBasePowLoI (S M : ℕ) (roots : List SInterval) (num : ℤ) (Dr : ℕ) : SInterval × Bool :=
  let p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
  if 0 ≤ num then
    let mLo := (num * p2).ediv (Dr : ℤ)
    (dyadicPowI S M roots mLo.toNat, true)
  else
    let mHi := ((-num) * p2 + (Dr : ℤ) - 1).ediv (Dr : ℤ)
    let J := dyadicPowI S M roots mHi.toNat
    if decide (0 < J.lo) then ((SInterval.ofInt S 1).divPosF S J, true)
    else (SInterval.zero, false)

/-- Upper bound interval for `isoBase ^ (num / Dr)` for ANY signed integer `num : ℤ`. -/
def isoBasePowHiI (S M : ℕ) (roots : List SInterval) (num : ℤ) (Dr : ℕ) : SInterval × Bool :=
  let p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
  if 0 ≤ num then
    let mHi := (num * p2 + (Dr : ℤ) - 1).ediv (Dr : ℤ)
    (dyadicPowI S M roots mHi.toNat, true)
  else
    let mLo := ((-num) * p2).ediv (Dr : ℤ)
    let J := dyadicPowI S M roots mLo.toNat
    if decide (0 < J.lo) then ((SInterval.ofInt S 1).divPosF S J, true)
    else (SInterval.zero, false)

/-- General enclosure of `(4 * rhoCoord (1 / 2)) ^ (ds - de)` for ANY order of `ds` and `de`
(supports `ds ≤ de`, `de ≤ ds`, and overlapping rectangles!). -/
def isoKappaGenI (S M : ℕ) (roots : List SInterval) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) :
    SInterval × Bool :=
  match isoBasePowLoI S M roots (eLoN - sHiN) Dr, isoBasePowHiI S M roots (eHiN - sLoN) Dr with
  | (loI, ok1), (hiI, ok2) => (⟨loI.lo, hiI.hi⟩, ok1 && ok2)

private theorem ediv_le_div_pos_c3 (a b : ℤ) (hb : 0 < b) :
    ((a.ediv b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmod : 0 ≤ a.emod b := Int.emod_nonneg a hb.ne'
  have hmul : b * (a.ediv b) ≤ a := by
    have h : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    omega
  have hmulR : (b : ℝ) * ((a.ediv b : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  rw [le_div_iff₀ hbR]; linarith

private theorem div_le_ediv_ceil_pos_c3 (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1).ediv b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set c := a + b - 1
  have hmod : c.emod b < b := Int.emod_lt_of_pos c hb
  have hmul : a ≤ b * (c.ediv b) := by
    have h : b * (c.ediv b) + c.emod b = c := Int.mul_ediv_add_emod c b
    omega
  have hmulR : (a : ℝ) ≤ (b : ℝ) * ((c.ediv b : ℤ) : ℝ) := by exact_mod_cast hmul
  rw [div_le_iff₀ hbR]; linarith

private theorem isoBasePowLoI_le {S M : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {num : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    (hok : (isoBasePowLoI S M roots num Dr).2 = true) :
    (((isoBasePowLoI S M roots num Dr).1.lo : ℤ) : ℝ) / (S : ℝ) ≤
      isoBase ^ ((num : ℝ) / (Dr : ℝ)) := by
  have hrt := checkDyadicRoots_mem hS h2 hroots
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hp2_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hb_pos : 0 < isoBase := lt_trans zero_lt_one one_lt_isoBase
  unfold isoBasePowLoI at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with hnn hpos
  · set p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
    set mLo := (num * p2).ediv (Dr : ℤ)
    have hmLo_nn : 0 ≤ mLo := Int.ediv_nonneg (mul_nonneg hnn (by positivity)) (by omega)
    have hmLo_cast : ((mLo.toNat : ℕ) : ℝ) = (mLo : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hmLo_nn
    have hexp : ((mLo.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M ≤ (num : ℝ) / (Dr : ℝ) := by
      rw [hmLo_cast, div_le_div_iff₀ hp2_pos hDrR]
      have h1 := (le_div_iff₀ hDrR).mp (ediv_le_div_pos_c3 (num * p2) (Dr : ℤ) (by omega))
      have hp2R : ((num * p2 : ℤ) : ℝ) = (num : ℝ) * (2 : ℝ) ^ M := by
        dsimp only [p2]; push_cast; ring
      linarith
    have hpow := dyadicPowI_mem hS hrt mLo.toNat
    exact le_trans hpow.1 (Real.rpow_le_rpow_of_exponent_le one_lt_isoBase.le hexp)
  · simp only [decide_eq_true_eq] at hpos
    set p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
    set mHi := ((-num) * p2 + (Dr : ℤ) - 1).ediv (Dr : ℤ)
    have hmHi_nn : 0 ≤ mHi := Int.ediv_nonneg (by
      have h1 : 0 ≤ (-num) * p2 := mul_nonneg (by omega) (by positivity)
      omega) (by omega)
    have hmHi_cast : ((mHi.toNat : ℕ) : ℝ) = (mHi : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hmHi_nn
    have hexp : ((-num : ℤ) : ℝ) / (Dr : ℝ) ≤ ((mHi.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      rw [hmHi_cast, div_le_div_iff₀ hDrR hp2_pos]
      have h1 := (div_le_iff₀ hDrR).mp
        (div_le_ediv_ceil_pos_c3 ((-num) * p2) (Dr : ℤ) (by omega))
      have hp2R : (((-num) * p2 : ℤ) : ℝ) = ((-num : ℤ) : ℝ) * (2 : ℝ) ^ M := by
        dsimp only [p2]; push_cast; ring
      linarith
    have hpow := dyadicPowI_mem hS hrt mHi.toNat
    have hdiv := SInterval.mem_divPosF hS (SInterval.mem_ofInt hS 1) hpow hpos
    have hmono : isoBase ^ (-((mHi.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M) ≤
        isoBase ^ ((num : ℝ) / (Dr : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_lt_isoBase.le ?_
      have hneg : ((-num : ℤ) : ℝ) / (Dr : ℝ) = -((num : ℝ) / (Dr : ℝ)) := by push_cast; ring
      rw [neg_div]; linarith
    have hinv : (1 : ℝ) / isoBase ^ (((mHi.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M) =
        isoBase ^ (-((mHi.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
      rw [one_div, ← Real.rpow_neg hb_pos.le, neg_div]
    have hlo : (((SInterval.ofInt S 1).divPosF S
        (dyadicPowI S M roots mHi.toNat)).lo : ℝ) / (S : ℝ) ≤
        (1 : ℝ) / isoBase ^ (((mHi.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
      simpa using hdiv.1
    linarith

private theorem isoBasePowHiI_ge {S M : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {num : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    (hok : (isoBasePowHiI S M roots num Dr).2 = true) :
    isoBase ^ ((num : ℝ) / (Dr : ℝ)) ≤
      (((isoBasePowHiI S M roots num Dr).1.hi : ℤ) : ℝ) / (S : ℝ) := by
  have hrt := checkDyadicRoots_mem hS h2 hroots
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hp2_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hb_pos : 0 < isoBase := lt_trans zero_lt_one one_lt_isoBase
  unfold isoBasePowHiI at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with hnn hpos
  · set p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
    set mHi := (num * p2 + (Dr : ℤ) - 1).ediv (Dr : ℤ)
    have hmHi_nn : 0 ≤ mHi := Int.ediv_nonneg (by
      have h1 : 0 ≤ num * p2 := mul_nonneg hnn (by positivity)
      omega) (by omega)
    have hmHi_cast : ((mHi.toNat : ℕ) : ℝ) = (mHi : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hmHi_nn
    have hexp : (num : ℝ) / (Dr : ℝ) ≤ ((mHi.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      rw [hmHi_cast, div_le_div_iff₀ hDrR hp2_pos]
      have h1 := (div_le_iff₀ hDrR).mp
        (div_le_ediv_ceil_pos_c3 (num * p2) (Dr : ℤ) (by omega))
      have hp2R : ((num * p2 : ℤ) : ℝ) = (num : ℝ) * (2 : ℝ) ^ M := by
        dsimp only [p2]; push_cast; ring
      linarith
    have hpow := dyadicPowI_mem hS hrt mHi.toNat
    exact le_trans (Real.rpow_le_rpow_of_exponent_le one_lt_isoBase.le hexp) hpow.2
  · simp only [decide_eq_true_eq] at hpos
    set p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
    set mLo := ((-num) * p2).ediv (Dr : ℤ)
    have hmLo_nn : 0 ≤ mLo := Int.ediv_nonneg (mul_nonneg (by omega) (by positivity)) (by omega)
    have hmLo_cast : ((mLo.toNat : ℕ) : ℝ) = (mLo : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hmLo_nn
    have hexp : ((mLo.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M ≤ ((-num : ℤ) : ℝ) / (Dr : ℝ) := by
      rw [hmLo_cast, div_le_div_iff₀ hp2_pos hDrR]
      have h1 := (le_div_iff₀ hDrR).mp
        (ediv_le_div_pos_c3 ((-num) * p2) (Dr : ℤ) (by omega))
      have hp2R : (((-num) * p2 : ℤ) : ℝ) = ((-num : ℤ) : ℝ) * (2 : ℝ) ^ M := by
        dsimp only [p2]; push_cast; ring
      linarith
    have hpow := dyadicPowI_mem hS hrt mLo.toNat
    have hdiv := SInterval.mem_divPosF hS (SInterval.mem_ofInt hS 1) hpow hpos
    have hmono : isoBase ^ ((num : ℝ) / (Dr : ℝ)) ≤
        isoBase ^ (-((mLo.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
      refine Real.rpow_le_rpow_of_exponent_le one_lt_isoBase.le ?_
      have hneg : ((-num : ℤ) : ℝ) / (Dr : ℝ) = -((num : ℝ) / (Dr : ℝ)) := by push_cast; ring
      rw [neg_div]; linarith
    have hinv : (1 : ℝ) / isoBase ^ (((mLo.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M) =
        isoBase ^ (-((mLo.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
      rw [one_div, ← Real.rpow_neg hb_pos.le, neg_div]
    have hhi : (1 : ℝ) / isoBase ^ (((mLo.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M) ≤
        (((SInterval.ofInt S 1).divPosF S
          (dyadicPowI S M roots mLo.toNat)).hi : ℝ) / (S : ℝ) := by
      simpa using hdiv.2
    linarith

theorem isoKappaGenI_mem {S M : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    (hok : (isoKappaGenI S M roots sLoN sHiN eLoN eHiN Dr).2 = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    (isoKappaGenI S M roots sLoN sHiN eLoN eHiN Dr).1.Mem S
      ((4 * rhoCoord (1 / 2)) ^ (ds - de)) := by
  have hbase_eq : (4 * rhoCoord (1 / 2)) ^ (ds - de) = isoBase ^ (de - ds) := by
    rw [isoBase_eq_inv, Real.inv_rpow four_rhoCoord_half_pos.le, ← Real.rpow_neg
      four_rhoCoord_half_pos.le]
    congr 1; ring
  rw [hbase_eq]
  unfold isoKappaGenI at hok ⊢
  cases h1 : isoBasePowLoI S M roots (eLoN - sHiN) Dr with
  | mk loI ok1 =>
    cases h2' : isoBasePowHiI S M roots (eHiN - sLoN) Dr with
    | mk hiI ok2 =>
      dsimp only at hok ⊢
      simp only [Bool.and_eq_true] at hok
      have hlo := isoBasePowLoI_le hS h2 hroots hDr hok.1
      have hhi := isoBasePowHiI_ge hS h2 hroots hDr hok.2
      rw [h1] at hlo; rw [h2'] at hhi; dsimp only at hlo hhi
      have hlo_e : ((eLoN - sHiN : ℤ) : ℝ) / (Dr : ℝ) ≤ de - ds := by
        rw [Int.cast_sub, sub_div]; linarith
      have hhi_e : de - ds ≤ ((eHiN - sLoN : ℤ) : ℝ) / (Dr : ℝ) := by
        rw [Int.cast_sub, sub_div]; linarith
      exact ⟨le_trans hlo (Real.rpow_le_rpow_of_exponent_le one_lt_isoBase.le hlo_e),
        le_trans (Real.rpow_le_rpow_of_exponent_le one_lt_isoBase.le hhi_e) hhi⟩

/-- Centered 5-channel identity positivity check `checkIdRectC3` on `[sLo, sHi] × [eLo, eHi]`. -/
def checkIdRectC3 (S L : ℕ) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) : Bool :=
  decide (0 < Dr) && decide (sLoN ≤ sHiN) && decide (eLoN ≤ eHiN) &&
  let hsI := rectHalfI S sLoN sHiN Dr
  let heI := rectHalfI S eLoN eHiN Dr
  let σMidI := SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)
  let hσI := SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)
  let vpS := vPowTableC3 S L (rectMidI S sLoN sHiN Dr) hsI
  let vpE := vPowTableC3 S L (rectMidI S eLoN eHiN Dr) heI
  let vpσ := vPowTableC3 S L σMidI hσI
  let v0 := (channelWeightC3 (derivKeysOdd L) (αList 0) vpS 0 0).evalBound S hsI
  let v1 := (channelWeightC3 (derivKeysOdd L) (αList 1) vpE 0 0).evalBound S heI
  let v3 := (channelWeightC3 (derivKeysOdd L) (αList 3) vpσ 0 0).evalBound S hσI
  let v4 := (channelWeightC3 (derivKeysEven L) (αList 4) vpσ 0 0).evalBound S hσI
  decide (0 < (v0.add (v1.add (v3.add v4))).lo)

private theorem unitTaylor_mul2D (a : ℝ) (n m : ℕ) :
    mul2DTaylor (vPowTaylor a) unitTaylor n m = vPowTaylor a n m := by
  unfold mul2DTaylor unitTaylor
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m1 hm1 hne
      have hm1' : m1 < m + 1 := Finset.mem_range.mp hm1
      have : m - m1 ≠ 0 := by omega
      simp [this]
    · intro hnm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnm
  · intro n1 hn1 hne
    have hn1' : n1 < n + 1 := Finset.mem_range.mp hn1
    refine Finset.sum_eq_zero fun m1 _ => ?_
    have : n - n1 ≠ 0 := by omega
    simp [this]
  · intro hnn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnn

private theorem channelWeightC3_id_mem {S L : ℕ} (hS : 0 < S) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    {a0 h δ : ℝ} {a0I hI : SInterval} (ha0 : a0I.Mem S a0) (hh : hI.Mem S h)
    (hlo : -h ≤ δ) (hhi : δ ≤ h) :
    ((channelWeightC3 keys αRow (vPowTableC3 S L a0I hI) 0 0).evalBound S hI).Mem S
      (∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (a0 + δ) unitTaylor (keys.get j).1 (keys.get j).2) := by
  have hwt := channelWeightC3_go_mem hS ha0 hh keys hkeys αRow 0 0 keys.length le_rfl
    SPoly3.zero (fun _ => 0) (SPoly3.mem_zero S h)
  have hev := SPoly3.mem_evalBound hS hh hwt hlo hhi
  have heq : (∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (a0 + δ) unitTaylor (keys.get j).1 (keys.get j).2) =
      0 + ∑ j ∈ Finset.range keys.length,
        let nm := keys.getD j (0, 0)
        if 0 ≤ nm.1 ∧ 0 ≤ nm.2 then
          ((αRow.getD j 0 : ℤ) : ℝ) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
            vPowTaylor (a0 + δ) (nm.1 - 0) (nm.2 - 0)
        else 0 := by
    rw [zero_add, ← Fin.sum_univ_eq_sum_range (fun j =>
      let nm := keys.getD j (0, 0)
      if 0 ≤ nm.1 ∧ 0 ≤ nm.2 then
        ((αRow.getD j 0 : ℤ) : ℝ) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
          vPowTaylor (a0 + δ) (nm.1 - 0) (nm.2 - 0)
      else 0) keys.length]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : keys.get j = keys.getD j.1 (0, 0) := by simp [List.getD_eq_getElem?_getD]
    dsimp only
    rw [hget, crossingDeriv, unitTaylor_mul2D]
    simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero]
    push_cast; ring
  rw [heq]; exact hev

theorem mixedId_pos_of_checkIdRectC3 {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ}
    (hid : checkIdRectC3 S L αList sLoN sHiN eLoN eHiN Dr = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    0 < mixedPairL (mixedVecOfIntList L Dα αList) (mixedIdentityVecL L hL ds de) := by
  unfold checkIdRectC3 at hid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hid
  rcases hid with ⟨⟨⟨hDr, _⟩, _⟩, hlo_pos⟩
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  set hσ : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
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
  have hδσ0 : -hσ ≤ (ds + de) / 2 - σ0 := by
    have : σ0 - hσ = ((sLoN : ℝ) / (Dr : ℝ) + (eLoN : ℝ) / (Dr : ℝ)) / 2 := by
      simp only [σ0, hσ, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδσ1 : (ds + de) / 2 - σ0 ≤ hσ := by
    have : σ0 + hσ = ((sHiN : ℝ) / (Dr : ℝ) + (eHiN : ℝ) / (Dr : ℝ)) / 2 := by
      simp only [σ0, hσ, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hv0 := channelWeightC3_id_mem hS (derivKeysOdd L) (derivKeysOdd_le_c3 L) (αList 0)
    (SInterval.mem_ofRat hS (sLoN + sHiN) hDr2) (SInterval.mem_ofRat hS (sHiN - sLoN) hDr2)
    hδs0 hδs1
  have hv1 := channelWeightC3_id_mem hS (derivKeysOdd L) (derivKeysOdd_le_c3 L) (αList 1)
    (SInterval.mem_ofRat hS (eLoN + eHiN) hDr2) (SInterval.mem_ofRat hS (eHiN - eLoN) hDr2)
    hδe0 hδe1
  have hv3 := channelWeightC3_id_mem hS (derivKeysOdd L) (derivKeysOdd_le_c3 L) (αList 3)
    (SInterval.mem_ofRat hS (sLoN + sHiN + eLoN + eHiN) hDr4)
    (SInterval.mem_ofRat hS (sHiN - sLoN + (eHiN - eLoN)) hDr4) hδσ0 hδσ1
  have hv4 := channelWeightC3_id_mem hS (derivKeysEven L) (derivKeysEven_le_c3 L) (αList 4)
    (SInterval.mem_ofRat hS (sLoN + sHiN + eLoN + eHiN) hDr4)
    (SInterval.mem_ofRat hS (sHiN - sLoN + (eHiN - eLoN)) hDr4) hδσ0 hδσ1
  have htot := SInterval.mem_add hv0 (SInterval.mem_add hv1 (SInterval.mem_add hv3 hv4))
  have hpos_sum : 0 < (∑ j : Fin (derivKeysOdd L).length, (((αList 0).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ds unitTaylor ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
      ((∑ j : Fin (derivKeysOdd L).length, (((αList 1).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv de unitTaylor ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
       ((∑ j : Fin (derivKeysOdd L).length, (((αList 3).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2) unitTaylor
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
        (∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2) unitTaylor
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2))) := by
    have h1 : (0 : ℝ) < (((_ : SInterval).lo : ℤ) : ℝ) / (S : ℝ) :=
      div_pos (by exact_mod_cast hlo_pos) hSR
    have h2' := lt_of_lt_of_le h1 htot.1
    simpa [s0, e0, σ0, add_sub_cancel] using h2'
  have hmul : (Dα : ℝ) * mixedPairL (mixedVecOfIntList L Dα αList)
      (mixedIdentityVecL L hL ds de) =
      (∑ j : Fin (derivKeysOdd L).length, (((αList 0).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ds unitTaylor ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
      ((∑ j : Fin (derivKeysOdd L).length, (((αList 1).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv de unitTaylor ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
       ((∑ j : Fin (derivKeysOdd L).length, (((αList 3).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2) unitTaylor
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
        (∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2) unitTaylor
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2))) := by
    unfold mixedPairL mixedVecOfIntList mixedIdentityVecL oddCrossingVecL evenCrossingVecL
    simp only [Fin.sum_univ_five, mul_zero, Finset.sum_const_zero, add_zero]
    have hdiv : ∀ (s : List ℤ) (g : Fin (nCompL L) → ℝ),
        (Dα : ℝ) * ∑ j : Fin (nCompL L), (((s.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) * g j =
          ∑ j : Fin (nCompL L), ((s.getD j.1 0 : ℤ) : ℝ) * g j := by
      intro s g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hDαR.ne']
    have hsum4 : (∑ j : Fin (nCompL L), (((αList 4).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2) unitTaylor
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) =
        ∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2) unitTaylor
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2 :=
      Finset.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) (by simp) (fun _ _ => rfl)
    rw [mul_add, mul_add, mul_add, hdiv, hdiv, hdiv, hdiv, hsum4]
    dsimp only [nCompL]; ring
  exact pos_of_mul_pos_right (by rw [hmul]; exact hpos_sum) hDαR.le

/-- Centered witness checker for `(m11C3, m12C3, m22C3)` from a shared `eqTableW`. -/
def checkEvenMatC3 (S L : ℕ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (αList : Fin 5 → List ℤ) (eqTableW : List (List WPolyI))
    (m11C3 m12C3 m22C3 : WPolyC3) : Bool :=
  (rectMidI S sLoN sHiN Dr).strict fun sMidI =>
  (rectHalfI S sLoN sHiN Dr).strict fun hsI =>
  (rectMidI S eLoN eHiN Dr).strict fun eMidI =>
  (rectHalfI S eLoN eHiN Dr).strict fun heI =>
  (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)).strict fun σMidI =>
  (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).strict fun hσI =>
    let c11 := channelPairC3 S L (derivKeysOdd L) (αList 0) sMidI hsI eqTableW
    let c22 := channelPairC3 S L (derivKeysOdd L) (αList 1) eMidI heI eqTableW
    let c3 := channelPairC3 S L (derivKeysOdd L) (αList 3) σMidI hσI eqTableW
    let c4 := channelPairC3 S L (derivKeysEven L) (αList 4) σMidI hσI eqTableW
    let c12 := WPolyC3.divNat L (WPolyC3.add L c3 c4) 2
    WPolyC3.checkEncloses L c11 m11C3 &&
    WPolyC3.checkEncloses L c12 m12C3 &&
    WPolyC3.checkEncloses L c22 m22C3

theorem checkEvenMatC3_encloses {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (m11C3 m12C3 m22C3 : WPolyC3)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    (hmat : checkEvenMatC3 S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11C3 m12C3 m22C3 = true) :
    let s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
    let hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
    let e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
    let he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
    let σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
    let hσ : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
    ∃ f11 f12 f22 : ℝ → ℝ → ℝ → ℝ,
      WPolyC3Encloses S L hs m11C3 f11 ∧
      WPolyC3Encloses S L hσ m12C3 f12 ∧
      WPolyC3Encloses S L he m22C3 f22 ∧
      ∀ ds de C p x y : ℝ,
        (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
          f11 (ds - s0) C p * x ^ 2 +
          2 * f12 ((ds + de) / 2 - σ0) C p * x * y +
          f22 (de - e0) C p * y ^ 2 := by
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDα_ne : (Dα : ℝ) ≠ 0 := by exact_mod_cast hDα.ne'
  dsimp only
  unfold checkEvenMatC3 at hmat
  simp only [SInterval.strict_eq, Bool.and_eq_true] at hmat
  have hm11 := (channelPairC3_encloses hS (derivKeysOdd L) (derivKeysOdd_le_c3 L) (αList 0)
    (SInterval.mem_ofRat hS (sLoN + sHiN) hDr2) (SInterval.mem_ofRat hS (sHiN - sLoN) hDr2)
    heqT).of_checkEncloses hS hmat.1.1
  have hm22 := (channelPairC3_encloses hS (derivKeysOdd L) (derivKeysOdd_le_c3 L) (αList 1)
    (SInterval.mem_ofRat hS (eLoN + eHiN) hDr2) (SInterval.mem_ofRat hS (eHiN - eLoN) hDr2)
    heqT).of_checkEncloses hS hmat.2
  have hc3 := channelPairC3_encloses hS (derivKeysOdd L) (derivKeysOdd_le_c3 L) (αList 3)
    (SInterval.mem_ofRat hS (sLoN + sHiN + eLoN + eHiN) hDr4)
    (SInterval.mem_ofRat hS (sHiN - sLoN + (eHiN - eLoN)) hDr4) heqT
  have hc4 := channelPairC3_encloses hS (derivKeysEven L) (derivKeysEven_le_c3 L) (αList 4)
    (SInterval.mem_ofRat hS (sLoN + sHiN + eLoN + eHiN) hDr4)
    (SInterval.mem_ofRat hS (sHiN - sLoN + (eHiN - eLoN)) hDr4) heqT
  have hm12 := (WPolyC3Encloses.divNat hS (WPolyC3Encloses.add hc3 hc4) (by decide : 0 < 2))
    |>.of_checkEncloses hS hmat.1.2
  refine ⟨_, _, _, hm11, hm12, hm22, fun ds de C p x y => ?_⟩
  unfold evenQuadL mixedPairL evenTermVecL mixedVecOfIntList oddCrossingVecL evenCrossingVecL
  simp only [Fin.sum_univ_five, mul_zero, Finset.sum_const_zero, add_zero]
  have hdiv : ∀ (s : List ℤ) (g : Fin (nCompL L) → ℝ) (c : ℝ),
      (Dα : ℝ) * ∑ j : Fin (nCompL L), (((s.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) * (c * g j) =
        c * ∑ j : Fin (nCompL L), ((s.getD j.1 0 : ℤ) : ℝ) * g j := by
    intro s g c; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hDα_ne]
  have hsum4 : (∑ j : Fin (nCompL L), (((αList 4).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) =
      ∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2 :=
    Finset.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) (by simp) (fun _ _ => rfl)
  rw [mul_add, mul_add, mul_add, hdiv, hdiv, hdiv, hdiv, hsum4]
  simp only [add_sub_cancel]
  dsimp only [nCompL]
  ring

/-- Fast centered `2 × 2` even head-box checker sharing `cPows`, `rho2Pows`, `cs` across all 3
entries `(m11C3, m12C3, m22C3)`. -/
def checkEvenBoxFastC3 (S L : ℕ) (sqrt2I : SInterval) (m11C3 m12C3 m22C3 : WPolyC3)
    (hsI hσI heI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : EvenHeadBox) : Bool :=
  decide (0 < box.DΔ) &&
  decide (box.loN ≤ box.hiN) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + 2 * (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).strict fun hΔI =>
  (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).strict fun ΔTM =>
  (casimir3dTM2F S hΔI ΔTM ℓ).strict fun CTM =>
  (diagODEC4TM2 S hΔI ΔTM ℓ).strict fun c4TM =>
  TM2.strictList (TM2.powListF S hΔI CTM (L / 2)) fun cPows =>
  SInterval.strictList (((SInterval.rhoHalf S sqrt2I).mulF S
      (SInterval.rhoHalf S sqrt2I)).powListF S box.K) fun rho2Pows =>
  match evenDiagODECoeffsTM2 S hΔI ΔTM CTM c4TM ℓ box.K with
  | (cs, ok) =>
    if !ok then false
    else
      let e11 := evenHeadC3FastTM2 S L hΔI hsI.symHalf (hsI.sqHalf S) ΔTM cPows
        rho2Pows cs box.K m11C3
      let e12 := evenHeadC3FastTM2 S L hΔI hσI.symHalf (hσI.sqHalf S) ΔTM cPows
        rho2Pows cs box.K m12C3
      let e22 := evenHeadC3FastTM2 S L hΔI heI.symHalf (heI.sqHalf S) ΔTM cPows
        rho2Pows cs box.K m22C3
      TM2.isPsdF S hΔI e11 e12 e22

/-- Covers `[curN / curD, p0N / Dp]` for a single even spin `ℓ` using `checkEvenBoxFastC3`. -/
def checkEvenSpinBoxesFastC3 (S L : ℕ) (sqrt2I : SInterval) (m11C3 m12C3 m22C3 : WPolyC3)
    (hsI hσI heI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ)
    (curN : ℤ) (curD : ℕ) : List EvenHeadBox → Bool
  | [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkEvenBoxFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp box &&
    checkEvenSpinBoxesFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp
      box.hiN box.DΔ rest

theorem checkEvenSpinBoxesFastC3_nil {S L : ℕ} {sqrt2I : SInterval} {m11C3 m12C3 m22C3 : WPolyC3}
    {hsI hσI heI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    (h : decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ)) = true) :
    checkEvenSpinBoxesFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp
      curN curD [] = true := h

theorem checkEvenSpinBoxesFastC3_cons {S L : ℕ} {sqrt2I : SInterval} {m11C3 m12C3 m22C3 : WPolyC3}
    {hsI hσI heI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : EvenHeadBox} {rest : List EvenHeadBox}
    (hmeta : (decide (0 < box.DΔ) &&
      decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))) = true)
    (hbox : checkEvenBoxFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp box = true)
    (hrest : checkEvenSpinBoxesFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp
      box.hiN box.DΔ rest = true) :
    checkEvenSpinBoxesFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp
      curN curD (box :: rest) = true := by
  unfold checkEvenSpinBoxesFastC3
  rw [hmeta, hbox, hrest]
  rfl

/-- All-even-spins centered fast continuum checker. -/
def checkEvenContinuumFastC3 (S L : ℕ) (sqrt2I : SInterval) (m11C3 m12C3 m22C3 : WPolyC3)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ)
    (evenSpins : List (List EvenHeadBox)) : Bool :=
  let hsI := rectHalfI S sLoN sHiN Dr
  let heI := rectHalfI S eLoN eHiN Dr
  let hσI := SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)
  decide (p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range evenSpins.length).all fun idx =>
    let ℓ := 2 * idx
    let dMin : ℤ := if ℓ = 0 then 3 else (ℓ + 1 : ℕ)
    checkEvenSpinBoxesFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp dMin 1
      (evenSpins.getD idx [])

theorem checkEvenContinuumFastC3_of_spins {S L : ℕ} {sqrt2I : SInterval}
    {m11C3 m12C3 m22C3 : WPolyC3} {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp : ℕ}
    {evenSpins : List (List EvenHeadBox)}
    (hcut : decide (p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hspins : ∀ idx < evenSpins.length,
      let ℓ := 2 * idx
      let dMin : ℤ := if ℓ = 0 then 3 else (ℓ + 1 : ℕ)
      checkEvenSpinBoxesFastC3 S L sqrt2I m11C3 m12C3 m22C3
        (rectHalfI S sLoN sHiN Dr) (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))
        (rectHalfI S eLoN eHiN Dr) ℓ p0N Dp dMin 1 (evenSpins.getD idx []) = true) :
    checkEvenContinuumFastC3 S L sqrt2I m11C3 m12C3 m22C3 sLoN sHiN eLoN eHiN Dr
      p0N Dp evenSpins = true := by
  unfold checkEvenContinuumFastC3
  simp only [hcut, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hspins

/-- Cell-local isolated `(ε, σ)` `2 × 2` PSD checker on
`[csLo/DrC, csHi/DrC] × [ceLo/DrC, ceHi/DrC]` inside parent box
`[sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`, using cell-local deviations `(dS, dσ, dE)` on the
global `(m11C3, m12C3, m22C3)` and arbitrary-sign `isoKappaGenI`! -/
def checkIsoFastCellC3 (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (csLo csHi ceLo ceHi : ℤ) (DrC : ℕ) (p0N : ℤ) (Dp Keps Ksig : ℕ) : Bool :=
  decide (DrC < 2 * csLo) &&
  decide (csHi < DrC) &&
  decide (DrC < 2 * ceLo) &&
  decide (p0N * (DrC : ℤ) ≤ (ceLo + 2 * (Keps : ℤ) * (DrC : ℤ)) * (Dp : ℤ)) &&
  decide (p0N * (DrC : ℤ) ≤ (csLo + (Ksig : ℤ) * (DrC : ℤ)) * (Dp : ℤ)) &&
  match isoKappaGenI S M roots csLo csHi ceLo ceHi DrC with
  | (kapI, okK) =>
    if !okK then false
    else
      let hZero : SInterval := SInterval.zero
      let dsI := rectSideI S csLo csHi DrC
      let deI := rectSideI S ceLo ceHi DrC
      let sMidI := rectMidI S sLoN sHiN Dr
      let eMidI := rectMidI S eLoN eHiN Dr
      let σMidI := SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)
      let dSI := dsI.sub sMidI
      let dEI := deI.sub eMidI
      let dσI := ((dsI.add deI).divNat 2).sub σMidI
      let dS2I := dSI.mulF S dSI
      let dE2I := dEI.mulF S dEI
      let dσ2I := dσI.mulF S dσI
      let dsTM := TM2.const dsI
      let deTM := TM2.const deI
      let cEpsTM := casimir3dTM2F S hZero deTM 0
      let cSigTM := casimir3dTM2F S hZero dsTM 0
      let z4 := TM2.zero
      let δI := deI.sub dsI
      let pValI := ((δI.mulF S δI).divNat 4).neg
      let PTM := TM2.const pValI
      let rhoI := SInterval.rhoHalf S sqrt2I
      let rho2Pows := (rhoI.mulF S rhoI).powListF S Keps
      let rhoPows := rhoI.powListF S Ksig
      let cPowsE := TM2.powListF S hZero cEpsTM (L / 2)
      let qPos := pPosW.collapseC_TM2 S L hZero cSigTM
      let qNeg := pNegW.collapseC_TM2 S L hZero cSigTM
      match evenDiagODECoeffsTM2 S hZero deTM cEpsTM z4 0 Keps,
            oddRpDiagODECoeffsTM2 S hZero dsTM cSigTM z4 PTM 0 Ksig false with
      | (csE, okE), (csS, okS) =>
        if !(okE && okS) then false
        else
          let e11 := evenHeadC3FastTM2 S L hZero dSI dS2I deTM cPowsE rho2Pows csE Keps m11C3
          let e12 := evenHeadC3FastTM2 S L hZero dσI dσ2I deTM cPowsE rho2Pows csE Keps m12C3
          let e22 := evenHeadC3FastTM2 S L hZero dEI dE2I deTM cPowsE rho2Pows csE Keps m22C3
          let sVal := oddHeadValFastTM2_go S hZero dsTM 0 qPos qNeg rhoPows csS Ksig TM2.zero
          let a11 := e11.add (sVal.smulIF S kapI)
          TM2.isPsdF S hZero a11 e12 e22

/-- `nS × nE` subgrid isolated checker reusing one global `(m11C3, m12C3, m22C3, pPosW, pNegW)`. -/
def checkIsoFastSubGridC3 (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp Keps Ksig nS nE : ℕ) : Bool :=
  decide (0 < nS) && decide (0 < nE) &&
  (List.range nS).all fun i =>
    let s0 := sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)
    let s1 := sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)
    (List.range nE).all fun j =>
      let e0 := eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)
      let e1 := eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)
      checkIsoFastCellC3 S L M sqrt2I roots m11C3 m12C3 m22C3 pPosW pNegW
        sLoN sHiN eLoN eHiN Dr
        (s0 * (nE : ℤ)) (s1 * (nE : ℤ)) (e0 * (nS : ℤ)) (e1 * (nS : ℤ))
        (Dr * nS * nE) p0N Dp Keps Ksig

private theorem evenBoxFastC3_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {hs hσ he : ℝ} {hsI hσI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhσ : hσI.Mem S hσ) (hhe : heI.Mem S he)
    {m11C3 m12C3 m22C3 : WPolyC3} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (hm11 : WPolyC3Encloses S L hs m11C3 f11)
    (hm12 : WPolyC3Encloses S L hσ m12C3 f12)
    (hm22 : WPolyC3Encloses S L he m22C3 f22)
    {ds de δs δσ δe : ℝ}
    (hδs0 : -hs ≤ δs) (hδs1 : δs ≤ hs)
    (hδσ0 : -hσ ≤ δσ) (hδσ1 : δσ ≤ hσ)
    (hδe0 : -he ≤ δe) (hδe1 : δe ≤ he)
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 δs C p * x ^ 2 + 2 * f12 δσ C p * x * y + f22 δe C p * y ^ 2)
    {ℓ : ℕ} {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    {box : EvenHeadBox}
    (hbox : checkEvenBoxFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp box = true)
    {Δ : ℝ} (hΔ0 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ)
    (hΔ1 : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)))
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  unfold checkEvenBoxFastC3 at hbox
  simp only [Bool.and_eq_true, decide_eq_true_eq, SInterval.strict_eq, TM2.strict_eq,
    TM2.strictList_eq, SInterval.strictList_eq] at hbox
  rcases hbox with ⟨⟨⟨hDΔ, hle⟩, hcut⟩, hmat_ok⟩
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have htail : ∀ k : ℕ, box.K ≤ k →
      0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
        (Δ + 2 * (k : ℝ)) x y := by
    intro k hk
    have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by
      have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
          ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcut
      have h1 : (box.loN : ℝ) ≤ Δ * (box.DΔ : ℝ) := (div_le_iff₀ hDΔR).mp hΔ0
      have h2' : (box.K : ℝ) * (box.DΔ : ℝ) ≤ (k : ℝ) * (box.DΔ : ℝ) :=
        mul_le_mul_of_nonneg_right hkR hDΔR.le
      rw [div_le_iff₀ hDpR]
      have h3 : ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) ≤
          (Δ * (box.DΔ : ℝ) + 2 * ((k : ℝ) * (box.DΔ : ℝ))) * (Dp : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hDpR.le
      have h4 : (p0N : ℝ) * (box.DΔ : ℝ) ≤ ((Δ + 2 * (k : ℝ)) * (Dp : ℝ)) * (box.DΔ : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_right h4 hDΔR
    have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ (Δ + 2 * (k : ℝ)) ^ 2 :=
        sq_le_sq' (by nlinarith [div_pos hp0R hDpR]) hp_ge
      have h1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonpos_left hsq
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
        have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
          rw [div_pow]
          have hpos : (0 : ℝ) < (Dw : ℝ) * (Dp : ℝ) ^ 2 := mul_pos hDwR (sq_pos_of_pos hDpR)
          have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) ^ 2 / (Dp : ℝ) ^ 2) =
              (2 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / ((Dw : ℝ) * (Dp : ℝ) ^ 2) := by ring
          rw [this, div_le_iff₀ hpos]; linarith
        linarith
      have h2' : -(9 / 4 : ℝ) ≤ casimir3d Δ ℓ := by
        unfold casimir3d
        have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg (Δ - 3 / 2)]
      linarith
    have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ2, _, _⟩
      · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hconeE (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_ge hC_lo hC_hi x y
  refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) box.K x y ?_ htail
  set hΔ : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  have hhΔ_nn : 0 ≤ hΔ :=
    div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ box.hiN - box.loN by omega)) hDΔR.le
  set hΔI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  have hhΔI : hΔI.Mem S hΔ := SInterval.mem_ofRat hS _ hDΔ
  set t : ℝ := Δ - (box.loN : ℝ) / (box.DΔ : ℝ)
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ hΔ := by
    have : hΔ = (box.hiN : ℝ) / (box.DΔ : ℝ) - (box.loN : ℝ) / (box.DΔ : ℝ) := by
      simp only [hΔ, Int.cast_sub]; ring
    linarith
  have hΔ_eq : (box.loN : ℝ) / (box.DΔ : ℝ) + t = Δ := by simp [t]
  have hΔTM : (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).Mem S hΔ
      (fun u => (box.loN : ℝ) / (box.DΔ : ℝ) + u) :=
    TM2.mem_var hS hΔ (SInterval.mem_ofRat hS box.loN hDΔ)
  have hCTM := casimir3dTM2F_mem hS hhΔI hΔTM ℓ
  have hc4TM := diagODEC4TM2_mem hS hhΔI hΔTM ℓ
  have hCTM2 : (casimir3dTM2F S hΔI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ).Mem S hΔ
      (fun u => 2 * diagODEC2 ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ) := by
    convert hCTM using 1; ext u; unfold diagODEC2; ring
  have hrhoI := SInterval.mem_rhoHalf hS h2
  have hrho2 : ((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).Mem S
      (rhoCoord (1 / 2) ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hrhoI hrhoI
  have hrho2P : ∀ j < box.K,
      ((((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powListF S box.K).getD
        j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)) := fun j hj => by
    simpa [pow_mul] using SInterval.mem_powListF hS hrho2 (by omega : j ≤ box.K)
  cases hodeC : evenDiagODECoeffsTM2 S hΔI (TM2.var S (SInterval.ofRat S box.loN box.DΔ))
      (casimir3dTM2F S hΔI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ)
      (diagODEC4TM2 S hΔI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ) ℓ box.K with
  | mk cs ok =>
    rw [hodeC] at hmat_ok
    cases ok
    · simp at hmat_ok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmat_ok
      have hcs : ∀ j < box.K, (cs.getD j TM2.zero).Mem S hΔ
          (fun u => evenDiagODECoeff ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ j) := by
        have h := evenDiagODECoeffsTM2_mem hS hhΔI ℓ box.K hΔTM hCTM2 hc4TM (by rw [hodeC])
        simpa [hodeC] using h
      have he11 := evenHeadC3FastTM2_mem hS hhΔI hhs hΔTM hCTM ℓ box.K hcs hrho2P hm11 hδs0 hδs1
      have he12 := evenHeadC3FastTM2_mem hS hhΔI hhσ hΔTM hCTM ℓ box.K hcs hrho2P hm12 hδσ0 hδσ1
      have he22 := evenHeadC3FastTM2_mem hS hhΔI hhe hΔTM hCTM ℓ box.K hcs hrho2P hm22 hδe0 hδe1
      have hpsd := TM2.quadForm_nonneg_of_isPsdF hS hhΔI hhΔ_nn he11 he12 he22 hmat_ok ht0 ht1 x y
      simp only [hΔ_eq] at hpsd
      have hmul : 0 ≤ (Dα : ℝ) * ∑ k ∈ Finset.range box.K,
          evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
            evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
              (Δ + 2 * (k : ℝ)) x y := by
        have heq : (Dα : ℝ) * ∑ k ∈ Finset.range box.K,
            evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
              evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                (Δ + 2 * (k : ℝ)) x y =
            (∑ k ∈ Finset.range box.K, evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
              f11 δs (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))) * x ^ 2 +
            (2 * ∑ k ∈ Finset.range box.K, evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
              f12 δσ (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))) * x * y +
            (∑ k ∈ Finset.range box.K, evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
              f22 δe (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))) * y ^ 2 := by
          rw [Finset.mul_sum]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hq := hquad (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) x y
          calc (Dα : ℝ) * (evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                  (Δ + 2 * (k : ℝ)) x y)
              = evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                ((Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                  (Δ + 2 * (k : ℝ)) x y) := by ring
            _ = evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                (f11 δs (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) * x ^ 2 +
                  2 * f12 δσ (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) * x * y +
                  f22 δe (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) * y ^ 2) := by rw [hq]
            _ = _ := by ring
        rw [heq]; exact hpsd
      exact nonneg_of_mul_nonneg_right hmul hDαR

theorem evenSpinBoxesFastC3_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {hs hσ he : ℝ} {hsI hσI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhσ : hσI.Mem S hσ) (hhe : heI.Mem S he)
    {m11C3 m12C3 m22C3 : WPolyC3} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (hm11 : WPolyC3Encloses S L hs m11C3 f11)
    (hm12 : WPolyC3Encloses S L hσ m12C3 f12)
    (hm22 : WPolyC3Encloses S L he m22C3 f22)
    {ds de δs δσ δe : ℝ}
    (hδs0 : -hs ≤ δs) (hδs1 : δs ≤ hs)
    (hδσ0 : -hσ ≤ δσ) (hδσ1 : δσ ≤ hσ)
    (hδe0 : -he ≤ δe) (hδe1 : δe ≤ he)
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 δs C p * x ^ 2 + 2 * f12 δσ C p * x * y + f22 δe C p * y ^ 2)
    {ℓ : ℕ} {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y) :
    ∀ (boxes : List EvenHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      checkEvenSpinBoxesFastC3 S L sqrt2I m11C3 m12C3 m22C3 hsI hσI heI ℓ p0N Dp
        curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ, 0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hchk Δ hΔ B hode x y
    unfold checkEvenSpinBoxesFastC3 at hchk
    simp only [decide_eq_true_eq] at hchk
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
    have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have h1 : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by exact_mod_cast hchk
      have h2' : (p0N : ℝ) / (Dp : ℝ) ≤ (curN : ℝ) / (curD : ℝ) :=
        (div_le_div_iff₀ hDpR hcurDR).mpr h1
      linarith
    have hw_nonpos : (wStart : ℝ) ≤ 0 := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      by_contra hpos; push Not at hpos
      have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
      have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
        nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
      linarith
    refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
    intro k _
    have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    have hp_k : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by linarith
    have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ (Δ + 2 * (k : ℝ)) ^ 2 :=
        sq_le_sq' (by nlinarith [div_pos hp0R hDpR]) hp_k
      have h1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonpos_left hsq
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
        have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
          rw [div_pow]
          have hpos : (0 : ℝ) < (Dw : ℝ) * (Dp : ℝ) ^ 2 := mul_pos hDwR (sq_pos_of_pos hDpR)
          have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) ^ 2 / (Dp : ℝ) ^ 2) =
              (2 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / ((Dw : ℝ) * (Dp : ℝ) ^ 2) := by ring
          rw [this, div_le_iff₀ hpos]; linarith
        linarith
      have h2' : -(9 / 4 : ℝ) ≤ casimir3d Δ ℓ := by
        unfold casimir3d
        have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg (Δ - 3 / 2)]
      linarith
    have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ2, _, _⟩
      · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hconeE (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_k hC_lo hC_hi x y
  | cons box rest ih =>
    intro curN curD hcurD hchk Δ hΔ B hode x y
    unfold checkEvenSpinBoxesFastC3 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    have hlo_le : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) :=
      (div_le_div_iff₀ hDΔR hcurDR).mpr (by exact_mod_cast hlink)
    by_cases hhiΔ : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · exact evenBoxFastC3_nonneg hL hS h2 hDα αList hhs hhσ hhe hm11 hm12 hm22
        hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1 hquad hDw hDp hp0 hbound hbox
        (hlo_le.trans hΔ) hhiΔ B hode hconeE x y
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hhiΔ) B hode x y

private theorem oddHeadValFastTM2_go_mem_c3 {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔFun)
    {qPos qNeg : List TM2} {fPos fNeg : ℝ → ℝ → ℝ} {cFun : ℝ → ℝ}
    (hqPos : ∀ pTM pF, pTM.Mem S h pF →
      (TM2.hornerF S hI qPos pTM).Mem S h (fun t => fPos (cFun t) (pF t)))
    (hqNeg : ∀ pTM pF, pTM.Mem S h pF →
      (TM2.hornerF S hI qNeg pTM).Mem S h (fun t => fNeg (cFun t) (pF t)))
    {cs : List TM2} {rhoPows : List SInterval} {cCoeff : ℝ → ℕ → ℝ} (ℓ : ℕ) :
    ∀ (k : ℕ),
      (∀ j < k, (cs.getD j TM2.zero).Mem S h (fun t => cCoeff t j)) →
      (∀ j < k, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j)) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (oddHeadValFastTM2_go S hI ΔTM ℓ qPos qNeg rhoPows cs k acc).Mem S h
        (fun t => g t + ∑ j ∈ Finset.range k,
          cCoeff t j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then fPos (cFun t) (ΔFun t + (j : ℝ))
             else fNeg (cFun t) (ΔFun t + (j : ℝ)))) := by
  intro k
  induction k with
  | zero =>
    intro _ _ acc g hacc; simpa [oddHeadValFastTM2_go] using hacc
  | succ k' ih =>
    intro hcs hrho acc g hacc
    unfold oddHeadValFastTM2_go
    rw [TM2.strict_eq]
    have hw := TM2.mem_smulIF hS (hrho k' (Nat.lt_succ_self k')) (hcs k' (Nat.lt_succ_self k'))
    have hp : (ΔTM.add (TM2.ofInt S (k' : ℤ))).Mem S h (fun t => ΔFun t + (k' : ℝ)) := by
      simpa using TM2.mem_add hΔ (TM2.mem_ofInt hS h (k' : ℤ))
    have hv : (if (ℓ + k') % 2 = 0 then TM2.hornerF S hI qPos (ΔTM.add (TM2.ofInt S (k' : ℤ)))
        else TM2.hornerF S hI qNeg (ΔTM.add (TM2.ofInt S (k' : ℤ)))).Mem S h
        (fun t => if (ℓ + k') % 2 = 0 then fPos (cFun t) (ΔFun t + (k' : ℝ))
          else fNeg (cFun t) (ΔFun t + (k' : ℝ))) := by
      by_cases hp2 : (ℓ + k') % 2 = 0
      · simp only [hp2, ↓reduceIte]; exact hqPos _ _ hp
      · simp only [hp2, ↓reduceIte]; exact hqNeg _ _ hp
    have hacc' := TM2.mem_add hacc (TM2.mem_mulF hS hh hw hv)
    have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
    have heq : (fun t => g t + ∑ j ∈ Finset.range (k' + 1),
        cCoeff t j * rhoCoord (1 / 2) ^ j *
          (if (ℓ + j) % 2 = 0 then fPos (cFun t) (ΔFun t + (j : ℝ))
           else fNeg (cFun t) (ΔFun t + (j : ℝ)))) =
        (fun t => (g t + rhoCoord (1 / 2) ^ k' * cCoeff t k' *
          (if (ℓ + k') % 2 = 0 then fPos (cFun t) (ΔFun t + (k' : ℝ))
           else fNeg (cFun t) (ΔFun t + (k' : ℝ)))) +
          ∑ j ∈ Finset.range k', cCoeff t j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then fPos (cFun t) (ΔFun t + (j : ℝ))
             else fNeg (cFun t) (ΔFun t + (j : ℝ)))) := by
      ext t; rw [Finset.sum_range_succ]; ring
    rw [heq]; exact hres

private theorem isoFastCellC3_nonneg.{u, v} {S L M : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {csLo csHi ceLo ceHi : ℤ} {DrC : ℕ} (hDrC : 0 < DrC)
    {m11C3 m12C3 m22C3 : WPolyC3} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    {pPosW pNegW : WPolyI}
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    {Keps Ksig : ℕ}
    (hiso : checkIsoFastCellC3 S L M sqrt2I roots m11C3 m12C3 m22C3 pPosW pNegW
      sLoN sHiN eLoN eHiN Dr csLo csHi ceLo ceHi DrC p0N Dp Keps Ksig = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hcs0 : (csLo : ℝ) / (DrC : ℝ) ≤ ds) (hcs1 : ds ≤ (csHi : ℝ) / (DrC : ℝ))
    (hce0 : (ceLo : ℝ) / (DrC : ℝ) ≤ de) (hce1 : de ≤ (ceHi : ℝ) / (DrC : ℝ))
    (hm11 : WPolyC3Encloses S L (((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) m11C3 f11)
    (hm12 : WPolyC3Encloses S L
      (((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)) m12C3 f12)
    (hm22 : WPolyC3Encloses S L (((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) m22C3 f22)
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 (ds - ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) C p * x ^ 2 +
        2 * f12 ((ds + de) / 2 - ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ))
          C p * x * y +
        f22 (de - ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) C p * y ^ 2)
    (hPos : WPolyEncloses S L pPosW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p))
    (hNeg : WPolyEncloses S L pNegW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p))
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    (Sol : MixedCorrelator3DSolutionODE.{u, v} L hL ds de) (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (Sol.epsBlock.vec x y) +
        x ^ 2 * mixedPairL (mixedVecOfIntList L Dα αList) Sol.sigBlock.vec := by
  let α := mixedVecOfIntList L Dα αList
  unfold checkIsoFastCellC3 at hiso
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiso
  rcases hiso with ⟨⟨⟨⟨⟨hs_half, hs_one⟩, he_half⟩, hcutE⟩, hcutS⟩, hkap_ok⟩
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDrCR : (0 : ℝ) < (DrC : ℝ) := by exact_mod_cast hDrC
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hds_gt : 1 / 2 < ds := by
    have h1 : (DrC : ℝ) < 2 * (csLo : ℝ) := by exact_mod_cast hs_half
    have h2' : (1 / 2 : ℝ) < (csLo : ℝ) / (DrC : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hDrCR]; linarith
    linarith
  have hds_lt : ds < 1 := by
    have h1 : (csHi : ℝ) < (DrC : ℝ) := by exact_mod_cast hs_one
    have h2' : (csHi : ℝ) / (DrC : ℝ) < 1 := (div_lt_one hDrCR).mpr h1
    linarith
  have hde_gt : 1 / 2 < de := by
    have h1 : (DrC : ℝ) < 2 * (ceLo : ℝ) := by exact_mod_cast he_half
    have h2' : (1 / 2 : ℝ) < (ceLo : ℝ) / (DrC : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hDrCR]; linarith
    linarith
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hC0_le : ∀ Δ p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ casimir3d Δ 0 := by
    intro Δ p hp
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ p ^ 2 :=
      sq_le_sq' (by nlinarith [div_pos hp0R hDpR]) hp
    have h1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ -(9 / 4 : ℝ) := by
      have hmul := mul_le_mul_of_nonpos_left hsq
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
          (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
      have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
        rw [div_pow]
        have hpos : (0 : ℝ) < (Dw : ℝ) * (Dp : ℝ) ^ 2 := mul_pos hDwR (sq_pos_of_pos hDpR)
        have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) ^ 2 / (Dp : ℝ) ^ 2) =
            (2 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / ((Dw : ℝ) * (Dp : ℝ) ^ 2) := by ring
        rw [this, div_le_iff₀ hpos]; linarith
      linarith
    have h2' : -(9 / 4 : ℝ) ≤ casimir3d Δ 0 := by
      unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [sq_nonneg (Δ - 3 / 2)]
    linarith
  have hrho_pos : 0 < rhoCoord (1 / 2) := by have := four_rhoCoord_half_pos; linarith
  cases hkg : isoKappaGenI S M roots csLo csHi ceLo ceHi DrC with
  | mk kapI okK =>
    rw [hkg] at hkap_ok
    cases okK
    · simp at hkap_ok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hkap_ok
      have hkapI : kapI.Mem S ((4 * rhoCoord (1 / 2)) ^ (ds - de)) := by
        have h := isoKappaGenI_mem hS h2 hroots hDrC (by rw [hkg]) hcs0 hcs1 hce0 hce1
        simpa [hkg] using h
      have hh0 : SInterval.zero.Mem S 0 := SInterval.mem_zero S
      have hdsI : (rectSideI S csLo csHi DrC).Mem S ds :=
        SInterval.mem_ofRat_bounds hS csLo csHi hDrC hcs0 hcs1
      have hdeI : (rectSideI S ceLo ceHi DrC).Mem S de :=
        SInterval.mem_ofRat_bounds hS ceLo ceHi hDrC hce0 hce1
      have hdsTM : (TM2.const (rectSideI S csLo csHi DrC)).Mem S 0 (fun _ => ds) :=
        TM2.mem_const 0 hdsI
      have hdeTM : (TM2.const (rectSideI S ceLo ceHi DrC)).Mem S 0 (fun _ => de) :=
        TM2.mem_const 0 hdeI
      have hcEps := casimir3dTM2F_mem hS hh0 hdeTM 0
      have hcSig := casimir3dTM2F_mem hS hh0 hdsTM 0
      have hcEps2 : (casimir3dTM2F S SInterval.zero (TM2.const (rectSideI S ceLo ceHi DrC)) 0).Mem
          S 0 (fun _ => 2 * diagODEC2 de 0) := by
        convert hcEps using 1; ext _; unfold diagODEC2; ring
      have hcSig2 : (casimir3dTM2F S SInterval.zero (TM2.const (rectSideI S csLo csHi DrC)) 0).Mem
          S 0 (fun _ => 2 * diagODEC2 ds 0) := by
        convert hcSig using 1; ext _; unfold diagODEC2; ring
      have hz4E : TM2.zero.Mem S 0 (fun _ => diagODEC4 de 0) := by
        simpa [diagODEC4] using TM2.mem_zero S 0
      have hz4S : TM2.zero.Mem S 0 (fun _ => diagODEC4 ds 0) := by
        simpa [diagODEC4] using TM2.mem_zero S 0
      have hδI : ((rectSideI S ceLo ceHi DrC).sub (rectSideI S csLo csHi DrC)).Mem S (de - ds) :=
        SInterval.mem_sub hdeI hdsI
      have hPI : ((((rectSideI S ceLo ceHi DrC).sub (rectSideI S csLo csHi DrC)).mulF S
          ((rectSideI S ceLo ceHi DrC).sub (rectSideI S csLo csHi DrC))).divNat 4).neg.Mem S
          (-((de - ds) ^ 2 / 4)) := by
        have hsq : (((rectSideI S ceLo ceHi DrC).sub (rectSideI S csLo csHi DrC)).mulF S
            ((rectSideI S ceLo ceHi DrC).sub (rectSideI S csLo csHi DrC))).Mem S ((de - ds) ^ 2) :=
          by simpa [sq] using SInterval.mem_mulF hS hδI hδI
        have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
        simpa [h4] using SInterval.mem_neg (SInterval.mem_divNat hS hsq (by decide : 0 < 4))
      have hPTM : (TM2.const _).Mem S 0 (fun _ => -((de - ds) ^ 2 / 4)) := TM2.mem_const 0 hPI
      have hrhoI := SInterval.mem_rhoHalf hS h2
      have hrho2 : ((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).Mem S
          (rhoCoord (1 / 2) ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hrhoI hrhoI
      set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
      set hσ : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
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
      have hδσ0 : -hσ ≤ (ds + de) / 2 - σ0 := by
        have : σ0 - hσ = ((sLoN : ℝ) / (Dr : ℝ) + (eLoN : ℝ) / (Dr : ℝ)) / 2 := by
          simp only [σ0, hσ, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hDrR.ne']; ring
        linarith
      have hδσ1 : (ds + de) / 2 - σ0 ≤ hσ := by
        have : σ0 + hσ = ((sHiN : ℝ) / (Dr : ℝ) + (eHiN : ℝ) / (Dr : ℝ)) / 2 := by
          simp only [σ0, hσ, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hDrR.ne']; ring
        linarith
      have hdSI : ((rectSideI S csLo csHi DrC).sub (rectMidI S sLoN sHiN Dr)).Mem S (ds - s0) :=
        SInterval.mem_sub hdsI (SInterval.mem_ofRat hS _ hDr2)
      have hdEI : ((rectSideI S ceLo ceHi DrC).sub (rectMidI S eLoN eHiN Dr)).Mem S (de - e0) :=
        SInterval.mem_sub hdeI (SInterval.mem_ofRat hS _ hDr2)
      have hdσI : ((((rectSideI S csLo csHi DrC).add (rectSideI S ceLo ceHi DrC)).divNat 2).sub
          (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr))).Mem S
          ((ds + de) / 2 - σ0) :=
        SInterval.mem_sub
          (by simpa using SInterval.mem_divNat hS (SInterval.mem_add hdsI hdeI) (by decide : 0 < 2))
          (SInterval.mem_ofRat hS _ hDr4)
      have hdS2I : (SInterval.mulF S ((rectSideI S csLo csHi DrC).sub (rectMidI S sLoN sHiN Dr))
          ((rectSideI S csLo csHi DrC).sub (rectMidI S sLoN sHiN Dr))).Mem S ((ds - s0) ^ 2) := by
        rw [sq]; exact SInterval.mem_mulF hS hdSI hdSI
      have hdE2I : (SInterval.mulF S ((rectSideI S ceLo ceHi DrC).sub (rectMidI S eLoN eHiN Dr))
          ((rectSideI S ceLo ceHi DrC).sub (rectMidI S eLoN eHiN Dr))).Mem S ((de - e0) ^ 2) := by
        rw [sq]; exact SInterval.mem_mulF hS hdEI hdEI
      have hdσ2I : (SInterval.mulF S
          ((((rectSideI S csLo csHi DrC).add (rectSideI S ceLo ceHi DrC)).divNat 2).sub
            (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)))
          ((((rectSideI S csLo csHi DrC).add (rectSideI S ceLo ceHi DrC)).divNat 2).sub
            (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)))).Mem S
          (((ds + de) / 2 - σ0) ^ 2) := by
        rw [sq]; exact SInterval.mem_mulF hS hdσI hdσI
      cases heC : evenDiagODECoeffsTM2 S SInterval.zero (TM2.const (rectSideI S ceLo ceHi DrC))
          (casimir3dTM2F S SInterval.zero (TM2.const (rectSideI S ceLo ceHi DrC)) 0)
          TM2.zero 0 Keps with
      | mk csE okE =>
        cases hsC : oddRpDiagODECoeffsTM2 S SInterval.zero (TM2.const (rectSideI S csLo csHi DrC))
            (casimir3dTM2F S SInterval.zero (TM2.const (rectSideI S csLo csHi DrC)) 0)
            TM2.zero (TM2.const _) 0 Ksig false with
        | mk csS okS =>
          rw [heC, hsC] at hkap_ok
          dsimp only at hkap_ok
          have hoks : okE = true ∧ okS = true := by
            cases okE <;> cases okS <;> simp_all
          rcases hoks with ⟨rfl, rfl⟩
          simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hkap_ok
          have hcsE : ∀ j < Keps, (csE.getD j TM2.zero).Mem S 0
              (fun _ => evenDiagODECoeff de 0 j) := by
            have h := evenDiagODECoeffsTM2_mem hS hh0 0 Keps hdeTM hcEps2 hz4E (by rw [heC])
            simpa [heC] using h
          have hcsS : ∀ j < Ksig, (csS.getD j TM2.zero).Mem S 0
              (fun _ => oddRpDiagODECoeff ds 0 (de - ds) j) := by
            have h := oddRpDiagODECoeffsTM2_mem hS hh0 0 Ksig hdsTM hcSig2 hz4S hPTM (by rw [hsC])
            simpa [hsC] using h
          have hrho2P : ∀ j < Keps,
              ((((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powListF S
                Keps).getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)) := fun j hj => by
            simpa [pow_mul] using SInterval.mem_powListF hS hrho2 (by omega : j ≤ Keps)
          have hrhoP : ∀ j < Ksig,
              (((SInterval.rhoHalf S sqrt2I).powListF S Ksig).getD j SInterval.zero).Mem S
                (rhoCoord (1 / 2) ^ j) := fun j hj =>
            SInterval.mem_powListF hS hrhoI (by omega : j ≤ Ksig)
          have he11 := evenHeadC3FastTM2_mem_gen hS hh0 hdeTM hcEps 0 Keps hcsE hrho2P hm11
            hδs0 hδs1 hdSI hdS2I
          have he12 := evenHeadC3FastTM2_mem_gen hS hh0 hdeTM hcEps 0 Keps hcsE hrho2P hm12
            hδσ0 hδσ1 hdσI hdσ2I
          have he22 := evenHeadC3FastTM2_mem_gen hS hh0 hdeTM hcEps 0 Keps hcsE hrho2P hm22
            hδe0 hδe1 hdEI hdE2I
          have hgoS := oddHeadValFastTM2_go_mem_c3 hS hh0 hdsTM
            (fPos := fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p)
            (fNeg := fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
            (cFun := fun _ => casimir3d ds 0)
            (fun pTM pF hp => hPos.evalCollapsed_mem hS hh0 hcSig hp)
            (fun pTM pF hp => hNeg.evalCollapsed_mem hS hh0 hcSig hp)
            0 Ksig hcsS hrhoP TM2.zero (fun _ => 0) (TM2.mem_zero S 0)
          have ha11 := TM2.mem_add he11 (TM2.mem_smulIF hS hkapI hgoS)
          have hpsd := TM2.quadForm_nonneg_of_isPsdF hS hh0 le_rfl ha11 he12 he22 hkap_ok
            le_rfl le_rfl x y
          simp only [zero_add] at hpsd
          clear hkap_ok he11 he12 he22 hgoS ha11 heC hsC hcsE hcsS hrho2P hrhoP
            hdSI hdEI hdσI hdS2I hdE2I hdσ2I hkapI hkg hdsI hdeI hdsTM hdeTM
            hcEps hcSig hcEps2 hcSig2 hz4E hz4S hδI hPI hPTM hrhoI hrho2
            hδs0 hδs1 hδe0 hδe1 hδσ0 hδσ1 hm11 hm12 hm22 hPos hNeg h2 hroots
            hs0 hs1 he0 he1 hcs1 hce1 hs_half hs_one he_half hDr hDr2 hDr4 hDrR
          set fE : ℕ → ℝ := fun k => Sol.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * k) 0 *
            evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y
          obtain ⟨hsfE, heqE⟩ := mixedPairL_tsum α
            (fun k => Sol.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * k) 0)
            (fun k => evenTermVecL L hL ds de (casimir3d de 0) (de + 2 * k) x y)
            (Sol.epsBlock.hsumm x y)
          set fS : ℕ → ℝ := fun k => Sol.sigBlock.F.rpCoeff k * radialPow (ds + k) 0 *
            oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)
          obtain ⟨hsfS, heqS⟩ := mixedPairL_tsum α
            (fun k => Sol.sigBlock.F.rpCoeff k * radialPow (ds + k) 0)
            (fun k => oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))
            Sol.sigBlock.hsumm
          rw [show mixedPairL α (Sol.epsBlock.vec x y) = ∑' k, fE k from heqE,
            show mixedPairL α Sol.sigBlock.vec = ∑' k, fS k from heqS,
            ← (show Summable fE from hsfE).sum_add_tsum_nat_add Keps,
            ← (show Summable fS from hsfS).sum_add_tsum_nat_add Ksig]
          have htailE : 0 ≤ ∑' k, fE (k + Keps) := tsum_nonneg fun k => by
            refine mul_nonneg (mul_nonneg (Sol.epsBlock.hc_nonneg _) (radialPow_zero_pos _).le) ?_
            have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ de + 2 * ((k + Keps : ℕ) : ℝ) := by
              have hcutR : (p0N : ℝ) * (DrC : ℝ) ≤
                  ((ceLo : ℝ) + 2 * (Keps : ℝ) * (DrC : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcutE
              have h1 : (ceLo : ℝ) ≤ de * (DrC : ℝ) := (div_le_iff₀ hDrCR).mp hce0
              have hkR : (Keps : ℝ) ≤ ((k + Keps : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_add_left Keps k
              have h2' : (Keps : ℝ) * (DrC : ℝ) ≤ ((k + Keps : ℕ) : ℝ) * (DrC : ℝ) :=
                mul_le_mul_of_nonneg_right hkR hDrCR.le
              rw [div_le_iff₀ hDpR]
              have h3 : ((ceLo : ℝ) + 2 * (Keps : ℝ) * (DrC : ℝ)) * (Dp : ℝ) ≤
                  (de * (DrC : ℝ) + 2 * (((k + Keps : ℕ) : ℝ) * (DrC : ℝ))) * (Dp : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) hDpR.le
              have h4 : (p0N : ℝ) * (DrC : ℝ) ≤
                  ((de + 2 * ((k + Keps : ℕ) : ℝ)) * (Dp : ℝ)) * (DrC : ℝ) :=
                le_trans hcutR (by convert h3 using 1; ring)
              exact le_of_mul_le_mul_right h4 hDrCR
            exact hconeE (casimir3d de 0) _ hp_ge (hC0_le de _ hp_ge)
              (by unfold casimir3d; simp only [Nat.cast_zero]
                  nlinarith [hde_gt, Nat.cast_nonneg (α := ℝ) (k + Keps)]) x y
          have htailS : 0 ≤ ∑' k, fS (k + Ksig) := tsum_nonneg fun k => by
            refine mul_nonneg (mul_nonneg (Sol.sigBlock.hc_nonneg _) (radialPow_zero_pos _).le) ?_
            have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ ds + ((k + Ksig : ℕ) : ℝ) := by
              have hcutR : (p0N : ℝ) * (DrC : ℝ) ≤
                  ((csLo : ℝ) + (Ksig : ℝ) * (DrC : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcutS
              have h1 : (csLo : ℝ) ≤ ds * (DrC : ℝ) := (div_le_iff₀ hDrCR).mp hcs0
              have hkR : (Ksig : ℝ) ≤ ((k + Ksig : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_add_left Ksig k
              have h2' : (Ksig : ℝ) * (DrC : ℝ) ≤ ((k + Ksig : ℕ) : ℝ) * (DrC : ℝ) :=
                mul_le_mul_of_nonneg_right hkR hDrCR.le
              rw [div_le_iff₀ hDpR]
              have h3 : ((csLo : ℝ) + (Ksig : ℝ) * (DrC : ℝ)) * (Dp : ℝ) ≤
                  (ds * (DrC : ℝ) + ((k + Ksig : ℕ) : ℝ) * (DrC : ℝ)) * (Dp : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) hDpR.le
              have h4 : (p0N : ℝ) * (DrC : ℝ) ≤
                  ((ds + ((k + Ksig : ℕ) : ℝ)) * (Dp : ℝ)) * (DrC : ℝ) :=
                le_trans hcutR (by convert h3 using 1; ring)
              exact le_of_mul_le_mul_right h4 hDrCR
            have hc := hconeO (casimir3d ds 0) _ hp_ge (hC0_le ds _ hp_ge)
              (by unfold casimir3d; simp only [Nat.cast_zero]
                  nlinarith [hds_gt, Nat.cast_nonneg (α := ℝ) (k + Ksig)])
            rcases Nat.even_or_odd (0 + (k + Ksig)) with ⟨m, hm⟩ | ⟨m, hm⟩
            · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
            · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2
          have h4r_pos : 0 < 4 * rhoCoord (1 / 2) := four_rhoCoord_half_pos
          have hprefE : Sol.epsBlock.F.levelSum 0 * radialPow de 0 =
              (4 * rhoCoord (1 / 2)) ^ de := by
            rw [Sol.heps_norm]; unfold radialPow; simp only [add_zero]
            rw [Real.mul_rpow (by positivity) hrho_pos.le]
          have hprefS : Sol.sigBlock.F.rpCoeff 0 * radialPow ds 0 =
              (4 * rhoCoord (1 / 2)) ^ de * (4 * rhoCoord (1 / 2)) ^ (ds - de) := by
            rw [Sol.hsig_norm]; unfold radialPow; simp only [add_zero]
            rw [← Real.mul_rpow (by positivity) hrho_pos.le, ← Real.rpow_add h4r_pos,
              add_sub_cancel]
          have hratE := Sol.heps_ode.eq_mul_coeff
            (fun k hk => (evenDiagODEPivot_pos (Or.inl ⟨rfl, hde_gt⟩) hk).ne')
          have hratS := Sol.hsig_ode.eq_mul_coeff
            (fun n hn => oddDiagODEPivot_ne_zero_sig hds_gt hds_lt hn)
          have hheadE : ∑ k ∈ Finset.range Keps, fE k =
              (4 * rhoCoord (1 / 2)) ^ de * ∑ k ∈ Finset.range Keps,
                evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                  evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y := by
            rw [← hprefE, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hpow : radialPow (de + 2 * k) 0 = radialPow de 0 * rhoCoord (1 / 2) ^ (2 * k) := by
              simp only [radialPow, add_zero]
              rw [Real.rpow_add hrho_pos,
                show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]
            simp only [fE, hratE k, hpow]; ring
          have hheadS : ∑ k ∈ Finset.range Ksig, fS k =
              (4 * rhoCoord (1 / 2)) ^ de * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                ∑ k ∈ Finset.range Ksig,
                  oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                    oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)) := by
            rw [← mul_assoc, ← hprefS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hpow : radialPow (ds + k) 0 = radialPow ds 0 * rhoCoord (1 / 2) ^ k := by
              simp only [radialPow, add_zero]
              rw [Real.rpow_add hrho_pos, Real.rpow_natCast]
            simp only [fS, hratS k, hpow]; ring
          have hhead_comb : 0 ≤ (Dα : ℝ) * (∑ k ∈ Finset.range Keps,
                evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                  evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
              x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
                oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                  oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) := by
            have heq : (Dα : ℝ) * (∑ k ∈ Finset.range Keps,
                  evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                    evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
                x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
                  oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                    oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) =
                ((∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    f11 (ds - s0) (casimir3d de 0) (de + 2 * j)) +
                  (4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ j ∈ Finset.range Ksig,
                    oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                      (if (0 + j) % 2 = 0 then
                        (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
                       else
                        (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j))) * x ^ 2 +
                2 * (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    f12 ((ds + de) / 2 - σ0) (casimir3d de 0) (de + 2 * j)) * x * y +
                (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    f22 (de - e0) (casimir3d de 0) (de + 2 * j)) * y ^ 2 := by
              have hE_sum : (Dα : ℝ) * ∑ j ∈ Finset.range Keps,
                    evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                      evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y =
                  (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    f11 (ds - s0) (casimir3d de 0) (de + 2 * j)) * x ^ 2 +
                  2 * (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j *
                    rhoCoord (1 / 2) ^ (2 * j) *
                    f12 ((ds + de) / 2 - σ0) (casimir3d de 0) (de + 2 * j)) * x * y +
                  (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    f22 (de - e0) (casimir3d de 0) (de + 2 * j)) * y ^ 2 := by
                rw [Finset.mul_sum]
                simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hq := hquad (casimir3d de 0) (de + 2 * j) x y
                calc (Dα : ℝ) * (evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                      evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y)
                    = evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                      ((Dα : ℝ) * evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y) := by ring
                  _ = evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                      (f11 (ds - s0) (casimir3d de 0) (de + 2 * j) * x ^ 2 +
                        2 * f12 ((ds + de) / 2 - σ0) (casimir3d de 0) (de + 2 * j) * x * y +
                        f22 (de - e0) (casimir3d de 0) (de + 2 * j) * y ^ 2) := by rw [hq]
                  _ = _ := by ring
              have hS_sum : (Dα : ℝ) * ∑ j ∈ Finset.range Ksig,
                    oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                      oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j) =
                  ∑ j ∈ Finset.range Ksig,
                    oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                      (if (0 + j) % 2 = 0 then
                        (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
                       else
                        (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rcases Nat.even_or_odd (0 + j) with ⟨m, hm⟩ | ⟨m, hm⟩
                · have hmod : (0 + j) % 2 = 0 := by omega
                  simp only [hmod, ↓reduceIte]
                  rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; ring
                · have hmod : ¬ (0 + j) % 2 = 0 := by omega
                  simp only [hmod, ↓reduceIte]
                  rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring
              rw [mul_add, hE_sum]
              have hS_mul : (Dα : ℝ) * (x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                  ∑ j ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) j *
                    rhoCoord (1 / 2) ^ j *
                    oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j))) =
                  ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                    ((Dα : ℝ) * ∑ j ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) j *
                      rhoCoord (1 / 2) ^ j *
                      oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j))) *
                    x ^ 2 := by ring
              rw [hS_mul, hS_sum]; ring
            rw [heq]; simp only [zero_add]; exact hpsd
          have hhead_nn := nonneg_of_mul_nonneg_right hhead_comb hDα_pos
          have hhead_tot :
              0 ≤ ∑ k ∈ Finset.range Keps, fE k + x ^ 2 * ∑ k ∈ Finset.range Ksig, fS k := by
            rw [hheadE, hheadS]
            have : (4 * rhoCoord (1 / 2)) ^ de * (∑ k ∈ Finset.range Keps,
                  evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                    evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
                x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
                  oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                    oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) =
                (4 * rhoCoord (1 / 2)) ^ de * ∑ k ∈ Finset.range Keps,
                  evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                    evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
                x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ de * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                  ∑ k ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) k *
                    rhoCoord (1 / 2) ^ k *
                    oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) := by ring
            rw [← this]
            exact mul_nonneg (Real.rpow_pos_of_pos h4r_pos de).le hhead_nn
          have htail_tot : 0 ≤ x ^ 2 * ∑' k, fS (k + Ksig) := mul_nonneg (sq_nonneg x) htailS
          have htot : (∑ k ∈ Finset.range Keps, fE k + ∑' k, fE (k + Keps)) +
              x ^ 2 * (∑ k ∈ Finset.range Ksig, fS k + ∑' k, fS (k + Ksig)) =
              (∑ k ∈ Finset.range Keps, fE k + x ^ 2 * ∑ k ∈ Finset.range Ksig, fS k) +
                ∑' k, fE (k + Keps) + x ^ 2 * ∑' k, fS (k + Ksig) := by ring
          rw [htot]
          exact add_nonneg (add_nonneg hhead_tot htailE) htail_tot

private theorem exists_subgrid_idx_c3 {lo hi x : ℝ} {n : ℕ} (hn : 0 < n)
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
    · subst hk0
      exact ⟨0, Nat.zero_lt_one, by simpa using h0, hx⟩
    · by_cases hmid : x ≤ lo + (k : ℝ) * (hi - lo) / (n : ℝ)
      · obtain ⟨i, hik, ha, hb⟩ := ih (by omega) hmid (by omega)
        exact ⟨i, Nat.lt_succ_of_lt hik, ha, hb⟩
      · exact ⟨k, Nat.lt_succ_self k, le_of_not_ge hmid, hx⟩

/-- **Master Centered `Λ`-Arbitrary Fast 2D-Rectangle Exclusion Theorem (`P46-C2b-6`):**
certifies `¬ isingMixedODE L hL ds de` uniformly across `[sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`
using centered cubic-Taylor `WPolyC3` for `(m11, m12, m22)` (`~5.4 × 10⁶×` tighter!), cell-local
isolated subgrid evaluation with arbitrary-sign `isoKappaGenI`, and the `O(K)` 1D diagonal ODE! -/
theorem not_isingMixedODE_on_rect_fast_c3.{u, v} (S L M : ℕ) (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW pmTableW rpTableW : List (List WPolyI))
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hwEnd : (wEnd : ℝ) / (Dw : ℝ) = 1)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (Keps Ksig nS nE : ℕ)
    (evenSpins : List (List EvenHeadBox)) (oddSpins : List (List OddHeadBox))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (hpmT : ∀ ds de, (sLoN : ℝ) / (Dr : ℝ) ≤ ds → ds ≤ (sHiN : ℝ) / (Dr : ℝ) →
      (eLoN : ℝ) / (Dr : ℝ) ≤ de → de ≤ (eHiN : ℝ) / (Dr : ℝ) →
      ∀ n m, 2 * n + m ≤ L →
        WPolyEncloses S (2 * n + m) ((pmTableW.getD n []).getD m WPolyI.zero)
          (fun C p => pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p) n m))
    (hrpT : ∀ ds de, (sLoN : ℝ) / (Dr : ℝ) ≤ ds → ds ≤ (sHiN : ℝ) / (Dr : ℝ) →
      (eLoN : ℝ) / (Dr : ℝ) ≤ de → de ≤ (eHiN : ℝ) / (Dr : ℝ) →
      ∀ n m, 2 * n + m ≤ L →
        WPolyEncloses S (2 * n + m) ((rpTableW.getD n []).getD m WPolyI.zero)
          (fun C p => rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p) n m))
    (hmat : checkEvenMatC3 S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11C3 m12C3 m22C3 = true)
    (hpsi : checkOddPsiW S L sLoN sHiN eLoN eHiN Dr αList pmTableW rpTableW pPosW pNegW = true)
    (hconeE : allPsdConePartitionI S L
      (m11C3.collapse S L (rectHalfI S sLoN sHiN Dr))
      (m12C3.collapse S L (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)))
      (m22C3.collapse S L (rectHalfI S eLoN eHiN Dr)) p0N Dw Dp ws = true)
    (hconePos : allNonnegConePartitionI L pPosW p0N Dw Dp ws = true)
    (hconeNeg : allNonnegConePartitionI L pNegW p0N Dw Dp ws = true)
    (hid : checkIdRectC3 S L αList sLoN sHiN eLoN eHiN Dr = true)
    (hiso : checkIsoFastSubGridC3 S L M sqrt2I roots m11C3 m12C3 m22C3 pPosW pNegW
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE = true)
    (hE : checkEvenContinuumFastC3 S L sqrt2I m11C3 m12C3 m22C3 sLoN sHiN eLoN eHiN Dr
      p0N Dp evenSpins = true)
    (hO : checkOddContinuumFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true)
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
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  set hσ : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  have hhsI : (rectHalfI S sLoN sHiN Dr).Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hheI : (rectHalfI S eLoN eHiN Dr).Mem S he := SInterval.mem_ofRat hS _ hDr2
  have hhσI : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S hσ :=
    SInterval.mem_ofRat hS _ hDr4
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
  have hδσ0 : -hσ ≤ (ds + de) / 2 - σ0 := by
    have : σ0 - hσ = ((sLoN : ℝ) / (Dr : ℝ) + (eLoN : ℝ) / (Dr : ℝ)) / 2 := by
      simp only [σ0, hσ, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδσ1 : (ds + de) / 2 - σ0 ≤ hσ := by
    have : σ0 + hσ = ((sHiN : ℝ) / (Dr : ℝ) + (eHiN : ℝ) / (Dr : ℝ)) / 2 := by
      simp only [σ0, hσ, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  obtain ⟨f11, f12, f22, hm11, hm12, hm22, hquad_all⟩ :=
    checkEvenMatC3_encloses hL hS hDα αList eqTableW heqT m11C3 m12C3 m22C3 hDr hmat
  have hquad := hquad_all ds de
  have hc11 := hm11.collapse_encloses hS hhsI hδs0 hδs1
  have hc12 := hm12.collapse_encloses hS hhσI hδσ0 hδσ1
  have hc22 := hm22.collapse_encloses hS hheI hδe0 hδe1
  obtain ⟨hPos, hNeg⟩ :=
    checkOddPsiW_encloses hL hS hDα αList pmTableW rpTableW hDr pPosW pNegW hpsi hs0 hs1 he0 he1
      (hpmT ds de hs0 hs1 he0 he1) (hrpT ds de hs0 hs1 he0 he1)
  have hconeE_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
    intro C p hp hC0 hC1 x y
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    have hnn := WPolyEncloses.quadForm_nonneg_on_cone hS hc11 hc12 hc22
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconeE hp hp_pos hC0 hC1' x y
    exact nonneg_of_mul_nonneg_right (by rw [hquad C p x y]; linarith) hDαR
  have hconeO_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := by
    intro C p hp hC0 hC1
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    exact oddPsiL_nonneg_on_rect_cone_witness S L hL hS Dα hDα αList pmTableW rpTableW
      sLoN sHiN eLoN eHiN Dr hDr wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast pPosW pNegW
      hpsi hconePos hconeNeg hs0 hs1 he0 he1
      (hpmT ds de hs0 hs1 he0 he1) (hrpT ds de hs0 hs1 he0 he1) hp hp_pos hC0 hC1'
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
    unfold checkIsoFastSubGridC3 at hiso
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hiso
    rcases hiso with ⟨⟨hnS, hnE⟩, hcells⟩
    obtain ⟨i, hi, his0, his1⟩ := exists_subgrid_idx_c3 hnS hs0 hs1
    obtain ⟨j, hj, hje0, hje1⟩ := exists_subgrid_idx_c3 hnE he0 he1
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
    exact isoFastCellC3_nonneg hL hS h2 hroots hDα αList hDr hDr_sub hDw hDp hp0 hbound hcell
      hs0 hs1 he0 he1 hs0' hs1' he0' he1' hm11 hm12 hm22 hquad hPos hNeg hconeE_ext hconeO_ext
      Sol x y
  · intro i x y
    clear hmat hpsi hconeE hconePos hconeNeg hid hiso hO hc11 hc12 hc22 hquad_all
      heqT hpmT hrpT hPos hNeg hconeO_ext hconeO_phys hhead hlast hwEnd
    unfold checkEvenContinuumFastC3 at hE
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hE
    rcases hE with ⟨hcut, hspins⟩
    have hev : Even (Sol.ℓE i) := by
      rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, h, _⟩
      · rw [h0]; exact Even.zero
      · exact h
    obtain ⟨idx, hℓeq⟩ : ∃ idx, Sol.ℓE i = 2 * idx := by
      obtain ⟨m, hm⟩ := hev; exact ⟨m, by omega⟩
    by_cases hidx : idx < evenSpins.length
    · have hsp := hspins idx hidx
      rw [← hℓeq] at hsp
      let dMin : ℤ := if Sol.ℓE i = 0 then 3 else ((Sol.ℓE i + 1 : ℕ) : ℤ)
      have hΔ0 : (dMin : ℝ) / ((1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        dsimp only [dMin]
        simp only [Nat.cast_one, div_one]
        split_ifs with h0
        · norm_cast; exact Sol.gapE i h0
        · rcases (Sol.blockE i).hunit with ⟨h0', _⟩ | ⟨_, _, hΔ⟩
          · exact absurd h0' h0
          · push_cast; exact hΔ
      exact evenSpinBoxesFastC3_nonneg hL hS h2 hDα αList hhsI hhσI hheI hm11 hm12 hm22
        hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1 hquad hDw hDp hp0 hbound hconeE_ext
        (evenSpins.getD idx []) dMin 1 (by decide) hsp hΔ0 (Sol.blockE i) (Sol.hE_ode i) x y
    · clear hspins hhsI hhσI hheI hm11 hm12 hm22 hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1
        hquad h2 hroots hDr hDr2 hDr4 hDrR hs0 hs1 he0 he1 hDαR
      have hcutR : (p0N : ℝ) ≤ ((2 * evenSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
        exact_mod_cast hcut
      have hℓ_ge : 2 * evenSpins.length ≤ Sol.ℓE i := by omega
      have hΔ_ge : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, _, hΔ⟩
        · have : evenSpins.length = 0 := by omega
          have h3 := Sol.gapE i h0
          rw [this]; norm_num; linarith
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
    exact oddContinuumFast_nonneg hL hS h2 hDα αList hDr hs0 hs1 he0 he1 hPos hNeg hDp oddSpins hO
      hconeO_phys (Sol.blockO k) (Sol.gapO k) (Sol.hO_ode k)

end CenteredMixedRect

end Bootstrap3D
end Criticality
end Ising
end StatMech
