/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBiCenteredCert

/-!
# Bi-Centered `TM2Quad2` Continuum & Master 2D-Rectangle Exclusion (`P46-C2b-6`)

Completes `Bootstrap3DBiCenteredCert` with correlated bivariate continuum checkers and the
master arbitrary-`Λ` macroscopic 2D-rectangle and single-strip exclusion theorems:

1. **Section A (`TM2Quad2` & Single-Strip `C3` Cone):**
   - `TM2.divNat` and `TM2Quad2`: quadratic Taylor model in `(ts, te) ∈ [-hs, hs] × [-he, he]`
     with `TM2` (quadratic in `tΔ ∈ [0, hΔ]`) coefficients, exact multiplication `TM2Quad2.mulF`,
     and 9-point bidegree-`(2, 2)` Bernstein positivity `TM2Quad2.isNonnegBern`.
   - `allNonnegConePartitionC3` + `not_isingMixedODE_on_strip_single_c3_grid`: centered `C3`-grid
     single-correlator vertical strip exclusion.
2. **Section B (`EvenContinuumBiQ2`):**
   - Correlated `TM2Quad2` even-sector continuum checker (`checkEvenBoxBiQ2`,
     `checkEvenSpinBoxesBiQ2`, `checkEvenContinuumBiQ2`), lifting `(m11C3, m12C3, m22C3)` to
     `(Q11, Q12, Q22)` on `(ts, te)` and certifying `Q11, Q22, Q11 * Q22 - Q12² ≥ 0`.
3. **Section C (`TM2Lin` & `OddContinuumBiQ2`):**
   - `TM2Lin` linear-in-`tδ = te - ts` diagonal ODE solver (`oddRpDiagODECoeffsTM2Lin`, supporting
     both regular and `Δ = ℓ + 1` pole-cancelled unitarity boxes) and `WPolyQ2` contraction into
     `TM2Quad2` (`checkOddBoxBiQ2`, `checkOddSpinBoxesBiQ2`, `checkOddContinuumBiQ2`).
4. **Section D (`BiQuad2Master`):**
   - `not_isingMixedODE_on_rect_bi_quad2`: Master arbitrary-`Λ` bi-centered 2D-rectangle
     exclusion wiring `checkIdRectC3`, `checkEvenMatC3`, `checkOddPsiQ2`,
     `allPsdConePartitionC3`, `allNonnegConePartitionQ2`, `checkIsoQuad2SubGrid`,
     `checkEvenContinuumBiQ2`, and `checkOddContinuumBiQ2`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. `TM2.divNat`, `TM2Quad2`, and `C3`-Grid Single-Strip Exclusion -/

section TM2Quad2Core

private theorem casimir3d_ge_cone_lo_bc {wStart p0N : ℤ} {Dw Dp : ℕ}
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (Δ p : ℝ) (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) :
    2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ casimir3d Δ 0 := by
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have h1 : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
    exact_mod_cast hbound
  have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4) := by
    have hpos : (0 : ℝ) < 4 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by positivity
    rw [← sub_nonpos]
    have heq : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 - (-(9 / 4)) =
        (8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 + 9 * (Dw : ℝ) * (Dp : ℝ) ^ 2) /
          (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) := by
      field_simp [hDwR.ne', hDpR.ne']; ring
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
    by_contra hpos; push Not at hpos
    have : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ p ^ 2 := by
    have h0 : 0 ≤ (p0N : ℝ) / (Dp : ℝ) := div_nonneg (by exact_mod_cast hp0.le) hDpR.le
    nlinarith
  have hmono : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤
      2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 :=
    mul_le_mul_of_nonpos_left hsq (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
  have hmin : -(9 / 4 : ℝ) ≤ casimir3d Δ 0 := by
    unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [sq_nonneg (Δ - 3 / 2)]
  linarith

private theorem derivKeysOdd_le_bc (L : ℕ) : ∀ nm ∈ derivKeysOdd L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysOdd at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, _, m, ⟨_, _⟩, rfl⟩
  omega

/-- Symmetric interval `[-x.hi, x.hi]` enclosing `v` whenever `|v| ≤ r` and `r ∈ x`. -/
private theorem mem_sym_of_abs_le {S : ℕ} {x : SInterval} {r v : ℝ}
    (hx : x.Mem S r) (hv : |v| ≤ r) :
    (SInterval.mk (-x.hi) x.hi).Mem S v := by
  have h1 : -r ≤ v ∧ v ≤ r := abs_le.mp hv
  constructor
  · have h2 : -(x.hi : ℝ) / (S : ℝ) ≤ -r := by
      have := hx.2; rw [neg_div]; linarith
    simpa [Int.cast_neg] using h2.trans h1.1
  · exact h1.2.trans hx.2

/-- Nonnegative interval `[0, x.hi]` enclosing `v` whenever `0 ≤ v ≤ r` and `r ∈ x`. -/
private theorem mem_nonneg_of_le {S : ℕ} {x : SInterval} {r v : ℝ}
    (hx : x.Mem S r) (hv0 : 0 ≤ v) (hv1 : v ≤ r) :
    (SInterval.mk 0 x.hi).Mem S v :=
  ⟨by simp [hv0], hv1.trans hx.2⟩

/-- Quadratic Taylor model in `(ts, te) ∈ [-hs, hs] × [-he, he]` with `TM2` coefficients in
`tΔ ∈ [0, hD]`. -/
structure TM2Quad2 where
  c0 : TM2
  cs : TM2
  ce : TM2
  css : TM2
  cse : TM2
  cee : TM2
  rem : TM2
  deriving Repr, DecidableEq

namespace TM2Quad2

/-- Strict-evaluation helper for `TM2Quad2` (eliminates kernel thunk buildup). -/
def strict {α : Type _} (Q : TM2Quad2) (k : TM2Quad2 → α) : α :=
  match Q with
  | ⟨c0, cs, ce, css, cse, cee, rem⟩ =>
    c0.strict fun c0' => cs.strict fun cs' => ce.strict fun ce' =>
    css.strict fun css' => cse.strict fun cse' => cee.strict fun cee' =>
    rem.strict fun rem' => k ⟨c0', cs', ce', css', cse', cee', rem'⟩

@[simp] theorem strict_eq {α : Type _} (Q : TM2Quad2) (k : TM2Quad2 → α) :
    Q.strict k = k Q := by
  cases Q; simp only [strict, TM2.strict_eq]

/-- Enclosure semantics of `TM2Quad2`: there exist coefficient functions `f0, …, fee : ℝ → ℝ`
enclosed by `(c0, …, cee)` on `[0, hD]` such that for every `(ts, te) ∈ [-hs, hs] × [-he, he]`,
the remainder `t ↦ f ts te t - (f0 t + ts * fs t + …)` is enclosed by `rem` on `[0, hD]`. -/
def Mem (S : ℕ) (hs he hD : ℝ) (Q : TM2Quad2) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ f0 fs fe fss fse fee : ℝ → ℝ,
    Q.c0.Mem S hD f0 ∧ Q.cs.Mem S hD fs ∧ Q.ce.Mem S hD fe ∧
    Q.css.Mem S hD fss ∧ Q.cse.Mem S hD fse ∧ Q.cee.Mem S hD fee ∧
    ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
      Q.rem.Mem S hD (fun t =>
        f ts te t - (f0 t + ts * fs t + te * fe t +
          ts ^ 2 * fss t + ts * te * fse t + te ^ 2 * fee t))

def zero : TM2Quad2 :=
  ⟨TM2.zero, TM2.zero, TM2.zero, TM2.zero, TM2.zero, TM2.zero, TM2.zero⟩

def add (A B : TM2Quad2) : TM2Quad2 :=
  ⟨A.c0.add B.c0, A.cs.add B.cs, A.ce.add B.ce,
   A.css.add B.css, A.cse.add B.cse, A.cee.add B.cee, A.rem.add B.rem⟩

def sub (A B : TM2Quad2) : TM2Quad2 :=
  ⟨A.c0.sub B.c0, A.cs.sub B.cs, A.ce.sub B.ce,
   A.css.sub B.css, A.cse.sub B.cse, A.cee.sub B.cee, A.rem.sub B.rem⟩

theorem mem_zero (S : ℕ) (hs he hD : ℝ) :
    TM2Quad2.zero.Mem S hs he hD (fun _ _ _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
   TM2.mem_zero S hD, TM2.mem_zero S hD, TM2.mem_zero S hD,
   TM2.mem_zero S hD, TM2.mem_zero S hD, TM2.mem_zero S hD,
   fun _ _ _ _ _ _ => by simpa [zero] using TM2.mem_zero S hD⟩

theorem mem_add {S : ℕ} {hs he hD : ℝ} {A B : TM2Quad2} {f g : ℝ → ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he hD f) (hB : B.Mem S hs he hD g) :
    (A.add B).Mem S hs he hD (fun ts te t => f ts te t + g ts te t) := by
  rcases hA with ⟨a0, as, ae, ass, ase, aee, ha0, has, hae, hass, hase, haee, hare⟩
  rcases hB with ⟨b0, bs, be, bss, bse, bee, hb0, hbs, hbe, hbss, hbse, hbee, hbre⟩
  refine ⟨fun t => a0 t + b0 t, fun t => as t + bs t, fun t => ae t + be t,
    fun t => ass t + bss t, fun t => ase t + bse t, fun t => aee t + bee t,
    TM2.mem_add ha0 hb0, TM2.mem_add has hbs, TM2.mem_add hae hbe,
    TM2.mem_add hass hbss, TM2.mem_add hase hbse, TM2.mem_add haee hbee,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hr := TM2.mem_add (hare ts te hts0 hts1 hte0 hte1) (hbre ts te hts0 hts1 hte0 hte1)
  have heq : (fun t =>
      (f ts te t - (a0 t + ts * as t + te * ae t + ts ^ 2 * ass t + ts * te * ase t +
        te ^ 2 * aee t)) +
      (g ts te t - (b0 t + ts * bs t + te * be t + ts ^ 2 * bss t + ts * te * bse t +
        te ^ 2 * bee t))) =
      (fun t => (f ts te t + g ts te t) -
        ((a0 t + b0 t) + ts * (as t + bs t) + te * (ae t + be t) +
         ts ^ 2 * (ass t + bss t) + ts * te * (ase t + bse t) +
         te ^ 2 * (aee t + bee t))) := by ext t; ring
  rwa [heq] at hr

theorem mem_sub {S : ℕ} {hs he hD : ℝ} {A B : TM2Quad2} {f g : ℝ → ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he hD f) (hB : B.Mem S hs he hD g) :
    (A.sub B).Mem S hs he hD (fun ts te t => f ts te t - g ts te t) := by
  rcases hA with ⟨a0, as, ae, ass, ase, aee, ha0, has, hae, hass, hase, haee, hare⟩
  rcases hB with ⟨b0, bs, be, bss, bse, bee, hb0, hbs, hbe, hbss, hbse, hbee, hbre⟩
  refine ⟨fun t => a0 t - b0 t, fun t => as t - bs t, fun t => ae t - be t,
    fun t => ass t - bss t, fun t => ase t - bse t, fun t => aee t - bee t,
    TM2.mem_sub ha0 hb0, TM2.mem_sub has hbs, TM2.mem_sub hae hbe,
    TM2.mem_sub hass hbss, TM2.mem_sub hase hbse, TM2.mem_sub haee hbee,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hr := TM2.mem_sub (hare ts te hts0 hts1 hte0 hte1) (hbre ts te hts0 hts1 hte0 hte1)
  have heq : (fun t =>
      (f ts te t - (a0 t + ts * as t + te * ae t + ts ^ 2 * ass t + ts * te * ase t +
        te ^ 2 * aee t)) -
      (g ts te t - (b0 t + ts * bs t + te * be t + ts ^ 2 * bss t + ts * te * bse t +
        te ^ 2 * bee t))) =
      (fun t => (f ts te t - g ts te t) -
        ((a0 t - b0 t) + ts * (as t - bs t) + te * (ae t - be t) +
         ts ^ 2 * (ass t - bss t) + ts * te * (ase t - bse t) +
         te ^ 2 * (aee t - bee t))) := by ext t; ring
  rwa [heq] at hr

/-- Range enclosure of the degree-`≤ 2` polynomial part of `TM2Quad2` as a `TM2`. -/
def polyRangeF (S : ℕ) (hsI heI : SInterval) (A : TM2Quad2) : TM2 :=
  let s1 := hsI.symHalf
  let e1 := heI.symHalf
  let s2 := SInterval.mk 0 (hsI.mulF S hsI).hi
  let se := s1.mulF S e1
  let e2 := SInterval.mk 0 (heI.mulF S heI).hi
  (((((A.c0.add (A.cs.smulIF S s1)).add (A.ce.smulIF S e1)).add
    (A.css.smulIF S s2)).add (A.cse.smulIF S se)).add (A.cee.smulIF S e2))

/-- Exact multiplication of two `TM2Quad2` models on `[-hs, hs] × [-he, he] × [0, hD]`. -/
def mulF (S : ℕ) (hDI hsI heI : SInterval) (A B : TM2Quad2) : TM2Quad2 :=
  hDI.strict fun hDI => hsI.strict fun hsI => heI.strict fun heI =>
  A.strict fun A => B.strict fun B =>
    let m (x y : TM2) : TM2 := x.mulF S hDI y
    let c0 := m A.c0 B.c0
    let cs := (m A.c0 B.cs).add (m A.cs B.c0)
    let ce := (m A.c0 B.ce).add (m A.ce B.c0)
    let css := ((m A.c0 B.css).add (m A.cs B.cs)).add (m A.css B.c0)
    let cse := ((m A.c0 B.cse).add (m A.cs B.ce)).add ((m A.ce B.cs).add (m A.cse B.c0))
    let cee := ((m A.c0 B.cee).add (m A.ce B.ce)).add (m A.cee B.c0)
    (hsI.mulF S hsI).strict fun s2 =>
    (heI.mulF S heI).strict fun e2 =>
    (s2.mulF S hsI).strict fun s3 =>
    (s2.mulF S heI).strict fun s2e =>
    (hsI.mulF S e2).strict fun se2 =>
    (e2.mulF S heI).strict fun e3 =>
    (s2.mulF S s2).strict fun s4 =>
    (s3.mulF S heI).strict fun s3e =>
    (s2.mulF S e2).strict fun s2e2 =>
    (hsI.mulF S e3).strict fun se3 =>
    (e2.mulF S e2).strict fun e4 =>
      let r30 := ((m A.cs B.css).add (m A.css B.cs)).smulIF S (SInterval.mk (-s3.hi) s3.hi)
      let r21 := (((m A.cs B.cse).add (m A.ce B.css)).add
        ((m A.css B.ce).add (m A.cse B.cs))).smulIF S (SInterval.mk (-s2e.hi) s2e.hi)
      let r12 := (((m A.cs B.cee).add (m A.ce B.cse)).add
        ((m A.cse B.ce).add (m A.cee B.cs))).smulIF S (SInterval.mk (-se2.hi) se2.hi)
      let r03 := ((m A.ce B.cee).add (m A.cee B.ce)).smulIF S (SInterval.mk (-e3.hi) e3.hi)
      let r40 := (m A.css B.css).smulIF S (SInterval.mk 0 s4.hi)
      let r31 := ((m A.css B.cse).add (m A.cse B.css)).smulIF S (SInterval.mk (-s3e.hi) s3e.hi)
      let r22 := (((m A.css B.cee).add (m A.cse B.cse)).add
        (m A.cee B.css)).smulIF S (SInterval.mk 0 s2e2.hi)
      let r13 := ((m A.cse B.cee).add (m A.cee B.cse)).smulIF S (SInterval.mk (-se3.hi) se3.hi)
      let r04 := (m A.cee B.cee).smulIF S (SInterval.mk 0 e4.hi)
      (polyRangeF S hsI heI A).strict fun pA =>
      (polyRangeF S hsI heI B).strict fun pB =>
        let tr := ((m pA B.rem).add (m A.rem pB)).add (m A.rem B.rem)
        let rem := ((((((((r30.add r21).add r12).add r03).add r40).add r31).add r22).add r13).add
          r04).add tr
        (⟨c0, cs, ce, css, cse, cee, rem⟩ : TM2Quad2).strict fun r => r

theorem mem_mulF {S : ℕ} (hS : 0 < S) {hs he hD : ℝ} {hDI hsI heI : SInterval}
    (hhD : hDI.Mem S hD) (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {A B : TM2Quad2} {f g : ℝ → ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he hD f) (hB : B.Mem S hs he hD g) :
    (A.mulF S hDI hsI heI B).Mem S hs he hD (fun ts te t => f ts te t * g ts te t) := by
  unfold mulF
  simp only [SInterval.strict_eq, TM2.strict_eq, strict_eq]
  rcases hA with ⟨a0, as, ae, ass, ase, aee, ha0, has, hae, hass, hase, haee, hare⟩
  rcases hB with ⟨b0, bs, be, bss, bse, bee, hb0, hbs, hbe, hbss, hbse, hbee, hbre⟩
  have h00 := TM2.mem_mulF hS hhD ha0 hb0
  have hcs := TM2.mem_add (TM2.mem_mulF hS hhD ha0 hbs) (TM2.mem_mulF hS hhD has hb0)
  have hce := TM2.mem_add (TM2.mem_mulF hS hhD ha0 hbe) (TM2.mem_mulF hS hhD hae hb0)
  have hcss := TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hhD ha0 hbss)
    (TM2.mem_mulF hS hhD has hbs)) (TM2.mem_mulF hS hhD hass hb0)
  have hcse := TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hhD ha0 hbse)
    (TM2.mem_mulF hS hhD has hbe))
    (TM2.mem_add (TM2.mem_mulF hS hhD hae hbs) (TM2.mem_mulF hS hhD hase hb0))
  have hcee := TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hhD ha0 hbee)
    (TM2.mem_mulF hS hhD hae hbe)) (TM2.mem_mulF hS hhD haee hb0)
  refine ⟨_, _, _, _, _, _, h00, hcs, hce, hcss, hcse, hcee, fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hhs_nn : 0 ≤ hs := by linarith
  have hhe_nn : 0 ≤ he := by linarith
  have habs_s : |ts| ≤ hs := abs_le.mpr ⟨hts0, hts1⟩
  have habs_e : |te| ≤ he := abs_le.mpr ⟨hte0, hte1⟩
  have hs2I : (hsI.mulF S hsI).Mem S (hs ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hhs hhs
  have he2I : (heI.mulF S heI).Mem S (he ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hhe hhe
  have hs3I : ((hsI.mulF S hsI).mulF S hsI).Mem S (hs ^ 3) := by
    have := SInterval.mem_mulF hS hs2I hhs; convert this using 1; ring
  have hs2eI : ((hsI.mulF S hsI).mulF S heI).Mem S (hs ^ 2 * he) := SInterval.mem_mulF hS hs2I hhe
  have hse2I : (hsI.mulF S (heI.mulF S heI)).Mem S (hs * he ^ 2) := SInterval.mem_mulF hS hhs he2I
  have he3I : ((heI.mulF S heI).mulF S heI).Mem S (he ^ 3) := by
    have := SInterval.mem_mulF hS he2I hhe; convert this using 1; ring
  have hs4I : ((hsI.mulF S hsI).mulF S (hsI.mulF S hsI)).Mem S (hs ^ 4) := by
    have := SInterval.mem_mulF hS hs2I hs2I; convert this using 1; ring
  have hs3eI : (((hsI.mulF S hsI).mulF S hsI).mulF S heI).Mem S (hs ^ 3 * he) :=
    SInterval.mem_mulF hS hs3I hhe
  have hs2e2I : ((hsI.mulF S hsI).mulF S (heI.mulF S heI)).Mem S (hs ^ 2 * he ^ 2) :=
    SInterval.mem_mulF hS hs2I he2I
  have hse3I : (hsI.mulF S ((heI.mulF S heI).mulF S heI)).Mem S (hs * he ^ 3) :=
    SInterval.mem_mulF hS hhs he3I
  have he4I : ((heI.mulF S heI).mulF S (heI.mulF S heI)).Mem S (he ^ 4) := by
    have := SInterval.mem_mulF hS he2I he2I; convert this using 1; ring
  have hs1M := SInterval.mem_symHalf hS hhs hts0 hts1
  have he1M := SInterval.mem_symHalf hS hhe hte0 hte1
  have hs2M : (SInterval.mk 0 (hsI.mulF S hsI).hi).Mem S (ts ^ 2) :=
    mem_nonneg_of_le hs2I (sq_nonneg ts) (by nlinarith)
  have hseM : (hsI.symHalf.mulF S heI.symHalf).Mem S (ts * te) := SInterval.mem_mulF hS hs1M he1M
  have he2M : (SInterval.mk 0 (heI.mulF S heI).hi).Mem S (te ^ 2) :=
    mem_nonneg_of_le he2I (sq_nonneg te) (by nlinarith)
  have hs3M : (SInterval.mk (-((hsI.mulF S hsI).mulF S hsI).hi)
      ((hsI.mulF S hsI).mulF S hsI).hi).Mem S (ts ^ 3) :=
    mem_sym_of_abs_le hs3I (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs_s 3)
  have hs2eM : (SInterval.mk (-((hsI.mulF S hsI).mulF S heI).hi)
      ((hsI.mulF S hsI).mulF S heI).hi).Mem S (ts ^ 2 * te) :=
    mem_sym_of_abs_le hs2eI (by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) habs_s 2) habs_e (abs_nonneg _)
        (pow_nonneg hhs_nn 2))
  have hse2M : (SInterval.mk (-(hsI.mulF S (heI.mulF S heI)).hi)
      (hsI.mulF S (heI.mulF S heI)).hi).Mem S (ts * te ^ 2) :=
    mem_sym_of_abs_le hse2I (by
      rw [abs_mul, abs_pow]
      exact mul_le_mul habs_s (pow_le_pow_left₀ (abs_nonneg _) habs_e 2)
        (pow_nonneg (abs_nonneg _) 2) hhs_nn)
  have he3M : (SInterval.mk (-((heI.mulF S heI).mulF S heI).hi)
      ((heI.mulF S heI).mulF S heI).hi).Mem S (te ^ 3) :=
    mem_sym_of_abs_le he3I (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs_e 3)
  have hs4M : (SInterval.mk 0 ((hsI.mulF S hsI).mulF S (hsI.mulF S hsI)).hi).Mem S (ts ^ 4) :=
    mem_nonneg_of_le hs4I (by positivity) (by
      have : |ts| ^ 4 ≤ hs ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs_s 4
      have hsq4 : ts ^ 4 = |ts| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      linarith)
  have hs3eM : (SInterval.mk (-(((hsI.mulF S hsI).mulF S hsI).mulF S heI).hi)
      (((hsI.mulF S hsI).mulF S hsI).mulF S heI).hi).Mem S (ts ^ 3 * te) :=
    mem_sym_of_abs_le hs3eI (by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) habs_s 3) habs_e (abs_nonneg _)
        (pow_nonneg hhs_nn 3))
  have hs2e2M : (SInterval.mk 0 ((hsI.mulF S hsI).mulF S (heI.mulF S heI)).hi).Mem S
      (ts ^ 2 * te ^ 2) :=
    mem_nonneg_of_le hs2e2I (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _))
  have hse3M : (SInterval.mk (-(hsI.mulF S ((heI.mulF S heI).mulF S heI)).hi)
      (hsI.mulF S ((heI.mulF S heI).mulF S heI)).hi).Mem S (ts * te ^ 3) :=
    mem_sym_of_abs_le hse3I (by
      rw [abs_mul, abs_pow]
      exact mul_le_mul habs_s (pow_le_pow_left₀ (abs_nonneg _) habs_e 3)
        (pow_nonneg (abs_nonneg _) 3) hhs_nn)
  have he4M : (SInterval.mk 0 ((heI.mulF S heI).mulF S (heI.mulF S heI)).hi).Mem S (te ^ 4) :=
    mem_nonneg_of_le he4I (by positivity) (by
      have : |te| ^ 4 ≤ he ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs_e 4
      have hsq4 : te ^ 4 = |te| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      linarith)
  have hr30 := TM2.mem_smulIF hS hs3M
    (TM2.mem_add (TM2.mem_mulF hS hhD has hbss) (TM2.mem_mulF hS hhD hass hbs))
  have hr21 := TM2.mem_smulIF hS hs2eM
    (TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hhD has hbse) (TM2.mem_mulF hS hhD hae hbss))
      (TM2.mem_add (TM2.mem_mulF hS hhD hass hbe) (TM2.mem_mulF hS hhD hase hbs)))
  have hr12 := TM2.mem_smulIF hS hse2M
    (TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hhD has hbee) (TM2.mem_mulF hS hhD hae hbse))
      (TM2.mem_add (TM2.mem_mulF hS hhD hase hbe) (TM2.mem_mulF hS hhD haee hbs)))
  have hr03 := TM2.mem_smulIF hS he3M
    (TM2.mem_add (TM2.mem_mulF hS hhD hae hbee) (TM2.mem_mulF hS hhD haee hbe))
  have hr40 := TM2.mem_smulIF hS hs4M (TM2.mem_mulF hS hhD hass hbss)
  have hr31 := TM2.mem_smulIF hS hs3eM
    (TM2.mem_add (TM2.mem_mulF hS hhD hass hbse) (TM2.mem_mulF hS hhD hase hbss))
  have hr22 := TM2.mem_smulIF hS hs2e2M
    (TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hhD hass hbee) (TM2.mem_mulF hS hhD hase hbse))
      (TM2.mem_mulF hS hhD haee hbss))
  have hr13 := TM2.mem_smulIF hS hse3M
    (TM2.mem_add (TM2.mem_mulF hS hhD hase hbee) (TM2.mem_mulF hS hhD haee hbse))
  have hr04 := TM2.mem_smulIF hS he4M (TM2.mem_mulF hS hhD haee hbee)
  have hpA : (polyRangeF S hsI heI A).Mem S hD (fun t =>
      a0 t + ts * as t + te * ae t + ts ^ 2 * ass t + ts * te * ase t + te ^ 2 * aee t) :=
    TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add ha0
      (TM2.mem_smulIF hS hs1M has)) (TM2.mem_smulIF hS he1M hae))
      (TM2.mem_smulIF hS hs2M hass)) (TM2.mem_smulIF hS hseM hase))
      (TM2.mem_smulIF hS he2M haee)
  have hpB : (polyRangeF S hsI heI B).Mem S hD (fun t =>
      b0 t + ts * bs t + te * be t + ts ^ 2 * bss t + ts * te * bse t + te ^ 2 * bee t) :=
    TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add hb0
      (TM2.mem_smulIF hS hs1M hbs)) (TM2.mem_smulIF hS he1M hbe))
      (TM2.mem_smulIF hS hs2M hbss)) (TM2.mem_smulIF hS hseM hbse))
      (TM2.mem_smulIF hS he2M hbee)
  have hra := hare ts te hts0 hts1 hte0 hte1
  have hrb := hbre ts te hts0 hts1 hte0 hte1
  have htr := TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hhD hpA hrb)
    (TM2.mem_mulF hS hhD hra hpB)) (TM2.mem_mulF hS hhD hra hrb)
  have htot := TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add
    (TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add hr30 hr21) hr12) hr03) hr40)
    hr31) hr22) hr13) hr04) htr
  exact Eq.mpr (congrArg (TM2.Mem S hD _) (by ext t; ring)) htot

/-- 9-point bidegree-`(2, 2)` Bernstein positivity check for `TM2Quad2` on
`[-hs, hs] × [-he, he] × [0, hD]`. -/
def isNonnegBern (S : ℕ) (hDI hsI heI : SInterval) (Q : TM2Quad2) : Bool :=
  hDI.strict fun hDI => hsI.strict fun hsI => heI.strict fun heI => Q.strict fun Q =>
    (Q.c0.add Q.rem).strict fun c0r =>
    (Q.cs.smulIF S hsI).strict fun aS =>
    (Q.ce.smulIF S heI).strict fun aE =>
    (Q.css.smulIF S (hsI.mulF S hsI)).strict fun aSS =>
    (Q.cse.smulIF S (hsI.mulF S heI)).strict fun aSE =>
    (Q.cee.smulIF S (heI.mulF S heI)).strict fun aEE =>
      let chk (s1 s2 e1 e2 : ℤ) : Bool :=
        (((((c0r.add (aS.smulInt s1)).add (aE.smulInt e1)).add (aSS.smulInt s2)).add
          (aSE.smulInt (s1 * e1))).add (aEE.smulInt e2)).isNonnegF S hDI
      chk (-1) 1 (-1) 1 && chk (-1) 1 0 (-1) && chk (-1) 1 1 1 &&
      chk 0 (-1) (-1) 1 && chk 0 (-1) 0 (-1) && chk 0 (-1) 1 1 &&
      chk 1 1 (-1) 1 && chk 1 1 0 (-1) && chk 1 1 1 1

theorem nonneg_of_isNonnegBern {S : ℕ} (hS : 0 < S) {hs he hD : ℝ}
    {hDI hsI heI : SInterval} (hhD : hDI.Mem S hD) (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    {Q : TM2Quad2} {f : ℝ → ℝ → ℝ → ℝ} (hQ : Q.Mem S hs he hD f)
    (hok : Q.isNonnegBern S hDI hsI heI = true)
    {ts te t : ℝ} (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs)
    (hte0 : -he ≤ te) (hte1 : te ≤ he) (ht0 : 0 ≤ t) (ht1 : t ≤ hD) :
    0 ≤ f ts te t := by
  rcases hQ with ⟨f0, fs, fe, fss, fse, fee, hf0, hfs, hfe, hfss, hfse, hfee, hrem_all⟩
  have hrem := hrem_all ts te hts0 hts1 hte0 hte1
  set r : ℝ → ℝ := fun τ => f ts te τ -
    (f0 τ + ts * fs τ + te * fe τ + ts ^ 2 * fss τ + ts * te * fse τ + te ^ 2 * fee τ)
  have hc0r : (Q.c0.add Q.rem).Mem S hD (fun τ => f0 τ + r τ) := TM2.mem_add hf0 hrem
  have haS : (Q.cs.smulIF S hsI).Mem S hD (fun τ => hs * fs τ) := TM2.mem_smulIF hS hhs hfs
  have haE : (Q.ce.smulIF S heI).Mem S hD (fun τ => he * fe τ) := TM2.mem_smulIF hS hhe hfe
  have haSS : (Q.css.smulIF S (hsI.mulF S hsI)).Mem S hD (fun τ => hs ^ 2 * fss τ) := by
    have h2 : (hsI.mulF S hsI).Mem S (hs ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hhs hhs
    exact TM2.mem_smulIF hS h2 hfss
  have haSE : (Q.cse.smulIF S (hsI.mulF S heI)).Mem S hD (fun τ => (hs * he) * fse τ) :=
    TM2.mem_smulIF hS (SInterval.mem_mulF hS hhs hhe) hfse
  have haEE : (Q.cee.smulIF S (heI.mulF S heI)).Mem S hD (fun τ => he ^ 2 * fee τ) := by
    have h2 : (heI.mulF S heI).Mem S (he ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hhe hhe
    exact TM2.mem_smulIF hS h2 hfee
  have hstep : ∀ (s1 s2 e1 e2 : ℤ),
      ((((((Q.c0.add Q.rem).add ((Q.cs.smulIF S hsI).smulInt s1)).add
          ((Q.ce.smulIF S heI).smulInt e1)).add
          ((Q.css.smulIF S (hsI.mulF S hsI)).smulInt s2)).add
          ((Q.cse.smulIF S (hsI.mulF S heI)).smulInt (s1 * e1))).add
          ((Q.cee.smulIF S (heI.mulF S heI)).smulInt e2)).isNonnegF S hDI = true →
      0 ≤ (f0 t + r t) + (s1 : ℝ) * (hs * fs t) + (e1 : ℝ) * (he * fe t) +
        (s2 : ℝ) * (hs ^ 2 * fss t) + ((s1 * e1 : ℤ) : ℝ) * ((hs * he) * fse t) +
        (e2 : ℝ) * (he ^ 2 * fee t) := by
    intro s1 s2 e1 e2 hchk
    have hm := TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add hc0r
      (TM2.mem_smulInt s1 haS)) (TM2.mem_smulInt e1 haE)) (TM2.mem_smulInt s2 haSS))
      (TM2.mem_smulInt (s1 * e1) haSE)) (TM2.mem_smulInt e2 haEE)
    exact TM2.nonneg_of_isNonnegF hS hhD (ht0.trans ht1) hm hchk ht0 ht1
  unfold isNonnegBern at hok
  simp only [SInterval.strict_eq, TM2.strict_eq, strict_eq, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩
  have b00 := hstep (-1) 1 (-1) 1 h00
  have b01 := hstep (-1) 1 0 (-1) h01
  have b02 := hstep (-1) 1 1 1 h02
  have b10 := hstep 0 (-1) (-1) 1 h10
  have b11 := hstep 0 (-1) 0 (-1) h11
  have b12 := hstep 0 (-1) 1 1 h12
  have b20 := hstep 1 1 (-1) 1 h20
  have b21 := hstep 1 1 0 (-1) h21
  have b22 := hstep 1 1 1 1 h22
  have hq := quad2_nonneg_of_bern9 hhs_nn hhe_nn hts0 hts1 hte0 hte1
    (c0 := f0 t + r t) (cs := fs t) (ce := fe t) (css := fss t) (cse := fse t) (cee := fee t)
    (by push_cast at b00; linarith) (by push_cast at b01; linarith)
    (by push_cast at b02; linarith) (by push_cast at b10; linarith)
    (by push_cast at b11; linarith) (by push_cast at b12; linarith)
    (by push_cast at b20; linarith) (by push_cast at b21; linarith)
    (by push_cast at b22; linarith)
  have heq : f0 t + r t + fs t * ts + fe t * te + fss t * ts ^ 2 + fse t * (ts * te) +
      fee t * te ^ 2 = f ts te t := by dsimp only [r]; ring
  linarith

end TM2Quad2

/-- Single-channel centered `C3`-grid cone slice check: every `(r, s)` Bernstein control point of
`coneGridC3` has `lo ≥ 0`. -/
def allNonnegConeSliceC3 (S L : ℕ) (hI : SInterval) (W : WPolyC3)
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) : Bool :=
  let g := coneGridC3 S L hI W wLoN wHiN p0N Dw Dp
  (List.range (L / 2 + 1)).all fun r =>
    (List.range (L + 1)).all fun s =>
      decide (0 ≤ ((g.getD r []).getD s SInterval.zero).lo)

/-- Partition wrapper for `allNonnegConeSliceC3` over `w ∈ [wStart/Dw, wEnd/Dw]`. -/
def allNonnegConePartitionC3 (S L : ℕ) (hI : SInterval) (W : WPolyC3)
    (p0N : ℤ) (Dw Dp : ℕ) : List ℤ → Bool
  | [] => false
  | [_] => false
  | [w0, w1] => decide (w0 < w1) && allNonnegConeSliceC3 S L hI W w0 w1 p0N Dw Dp
  | w0 :: w1 :: w2 :: rest =>
    decide (w0 < w1) &&
    allNonnegConeSliceC3 S L hI W w0 w1 p0N Dw Dp &&
    allNonnegConePartitionC3 S L hI W p0N Dw Dp (w1 :: w2 :: rest)

theorem WPolyC3Encloses.nonneg_on_cone_slice_c3 {S L : ℕ} (hS : 0 < S)
    {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hW : WPolyC3Encloses S L h W f)
    {δ : ℝ} (hlo : -h ≤ δ) (hhi : δ ≤ h)
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) (hDw : 0 < Dw) (hDp : 0 < Dp) (hw : wLoN < wHiN)
    (hok : allNonnegConeSliceC3 S L hI W wLoN wHiN p0N Dw Dp = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wLoN : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wHiN : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ f δ C p := by
  have hDw_pos : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDp_pos : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hdw_pos : (0 : ℝ) < ((wHiN - wLoN : ℤ) : ℝ) := by
    have : (wLoN : ℝ) < (wHiN : ℝ) := by exact_mod_cast hw
    push_cast; linarith
  have hscale_pos : (0 : ℝ) < (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L :=
    mul_pos (pow_pos hDw_pos _) (pow_pos hDp_pos _)
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set q : ℝ := p - (p0N : ℝ) / (Dp : ℝ)
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  set u : ℝ := (C * (Dw : ℝ) / (2 * p ^ 2) - (wLoN : ℝ)) / ((wHiN - wLoN : ℤ) : ℝ)
  have h2p2 : 0 < 2 * p ^ 2 := by positivity
  have hu0 : 0 ≤ u := by
    refine div_nonneg ?_ hdw_pos.le
    have h1 := mul_le_mul_of_nonneg_right hC0 hDw_pos.le
    have h2 : 2 * ((wLoN : ℝ) / (Dw : ℝ)) * p ^ 2 * (Dw : ℝ) = (wLoN : ℝ) * (2 * p ^ 2) := by
      field_simp [hDw_pos.ne']
    have hdiv : (wLoN : ℝ) ≤ C * (Dw : ℝ) / (2 * p ^ 2) := (le_div_iff₀ h2p2).mpr (by linarith)
    linarith
  have hu1 : u ≤ 1 := by
    refine (div_le_one hdw_pos).mpr ?_
    have h1 := mul_le_mul_of_nonneg_right hC1 hDw_pos.le
    have h2 : 2 * ((wHiN : ℝ) / (Dw : ℝ)) * p ^ 2 * (Dw : ℝ) = (wHiN : ℝ) * (2 * p ^ 2) := by
      field_simp [hDw_pos.ne']
    have hdiv : C * (Dw : ℝ) / (2 * p ^ 2) ≤ (wHiN : ℝ) := (div_le_iff₀ h2p2).mpr (by linarith)
    push_cast; linarith
  have hp_eq : (p0N : ℝ) / (Dp : ℝ) + q = p := by dsimp only [q]; ring
  have hC_eq : 2 * (((wLoN : ℝ) + ((wHiN - wLoN : ℤ) : ℝ) * u) / (Dw : ℝ)) * p ^ 2 = C := by
    dsimp only [u]; field_simp [hdw_pos.ne', hDw_pos.ne', h2p2.ne']; ring
  obtain ⟨c, hc_mem, hc_ev⟩ := coneGridC3_mem hS hh hW hlo hhi wLoN wHiN p0N Dw Dp
  have ev := hc_ev hDw_pos.ne' hDp_pos.ne' u q
  dsimp only at ev
  rw [hp_eq, hC_eq] at ev
  unfold allNonnegConeSliceC3 at hok
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have hnn : 0 ≤ (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * f δ C p := by
    rw [ev]
    refine Finset.sum_nonneg fun s _ => mul_nonneg (Finset.sum_nonneg fun r _ => ?_)
      (pow_nonneg hq s.1)
    have hlo_rs : (0 : ℝ) ≤ c r s := by
      have h0 : (0 : ℝ) ≤ ((((coneGridC3 S L hI W wLoN wHiN p0N Dw Dp).getD r.1 []).getD s.1
          SInterval.zero).lo : ℝ) / (S : ℝ) :=
        div_nonneg (by exact_mod_cast hok r.1 r.2 s.1 s.2) hSR.le
      exact h0.trans (hc_mem r s).1
    exact mul_nonneg hlo_rs (mul_nonneg (pow_nonneg hu0 r.1) (pow_nonneg (by linarith) _))
  exact nonneg_of_mul_nonneg_right hnn hscale_pos

theorem WPolyC3Encloses.nonneg_on_cone_c3 {S L : ℕ} (hS : 0 < S)
    {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hW : WPolyC3Encloses S L h W f)
    {δ : ℝ} (hlo : -h ≤ δ) (hhi : δ ≤ h)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (hok : allNonnegConePartitionC3 S L hI W p0N Dw Dp ws = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC_hi : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ f δ C p := by
  induction ws generalizing wStart with
  | nil => simp [allNonnegConePartitionC3] at hok
  | cons w0 tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases tl with
    | nil => simp [allNonnegConePartitionC3] at hok
    | cons w1 rest =>
      cases rest with
      | nil =>
        unfold allNonnegConePartitionC3 at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact WPolyC3Encloses.nonneg_on_cone_slice_c3 hS hh hW hlo hhi w0 w1 p0N Dw Dp
          hDw hDp hok.1 hok.2 hp hp_pos hC_lo hC_hi
      | cons w2 rest' =>
        unfold allNonnegConePartitionC3 at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨hw01, hslice⟩, hrest⟩
        by_cases hC1 : C ≤ 2 * ((w1 : ℝ) / (Dw : ℝ)) * p ^ 2
        · exact WPolyC3Encloses.nonneg_on_cone_slice_c3 hS hh hW hlo hhi w0 w1 p0N Dw Dp
            hDw hDp hw01 hslice hp hp_pos hC_lo hC1
        · push Not at hC1
          have hlast' : (w1 :: w2 :: rest').getLast? = some wEnd := by
            simpa using hlast
          exact ih w1 rfl hlast' hrest hC1.le

end TM2Quad2Core


/-! ## B. Correlated `TM2Quad2` Even Continuum & 3-Point Bernstein Single-Strip Exclusion -/

section EvenContinuumBiQ2

/-- Evaluates a centered `WPolyC3` on a radial head sum `k = 0, …, K - 1` into its 4 `TM2`
components `(e0, e1, e2, er)` without collapsing `δ ∈ [-h, h]`. -/
def evenHeadC3Quad (S L : ℕ) (hΔI : SInterval) (ΔTM : TM2) (cPows : List TM2)
    (rho2Pows : List SInterval) (cs : List TM2) (K : ℕ) (W : WPolyC3) :
    TM2 × TM2 × TM2 × TM2 :=
  let eval1 (P : WPolyI) : TM2 :=
    TM2.strictList (P.collapseWithCPows S L cPows) fun q =>
      evenHeadScalarFastTM2_go S hΔI ΔTM q rho2Pows cs K TM2.zero
  (eval1 W.w0, eval1 W.w1, eval1 W.w2, eval1 W.wrem)

private theorem evenHeadC3Quad_mem {S L : ℕ} (hS : 0 < S) {hΔ hδ : ℝ} {hΔI : SInterval}
    (hhΔ : hΔI.Mem S hΔ) {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔM : ΔTM.Mem S hΔ ΔFun)
    {cTM : TM2} {cFun : ℝ → ℝ} (hcTM : cTM.Mem S hΔ cFun)
    {cs : List TM2} {rho2Pows : List SInterval} (ℓ K : ℕ)
    (hcs : ∀ j < K, (cs.getD j TM2.zero).Mem S hΔ (fun t => evenDiagODECoeff (ΔFun t) ℓ j))
    (hrho : ∀ j < K, (rho2Pows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)))
    {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hW : WPolyC3Encloses S L hδ W f) :
    let q4 := evenHeadC3Quad S L hΔI ΔTM (TM2.powListF S hΔI cTM (L / 2)) rho2Pows cs K W
    ∃ g0 g1 g2 : ℝ → ℝ,
      q4.1.Mem S hΔ g0 ∧ q4.2.1.Mem S hΔ g1 ∧ q4.2.2.1.Mem S hΔ g2 ∧
      ∀ δ, -hδ ≤ δ → δ ≤ hδ → q4.2.2.2.Mem S hΔ (fun t =>
        (∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f δ (cFun t) (ΔFun t + 2 * (j : ℝ))) -
        (g0 t + δ * g1 t + δ ^ 2 * g2 t)) := by
  rcases hW with ⟨f0, f1, f2, hw0, hw1, hw2, hwrem⟩
  have hev : ∀ (P : WPolyI) (g : ℝ → ℝ → ℝ), WPolyEncloses S L P g →
      (TM2.strictList (P.collapseWithCPows S L (TM2.powListF S hΔI cTM (L / 2))) fun q =>
        evenHeadScalarFastTM2_go S hΔI ΔTM q rho2Pows cs K TM2.zero).Mem S hΔ
        (fun t => ∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            g (cFun t) (ΔFun t + 2 * (j : ℝ))) := by
    intro P g hP
    rw [TM2.strictList_eq]
    have h := evenHeadScalarFastTM2_go_mem hS hhΔ hΔM
      (fun pTM pF hp => hP.evalWithCPows_mem hS hhΔ hcTM hp) ℓ K hcs hrho
      TM2.zero (fun _ => 0) (TM2.mem_zero S hΔ)
    simpa using h
  refine ⟨_, _, _, hev W.w0 f0 hw0, hev W.w1 f1 hw1, hev W.w2 f2 hw2, fun δ hlo hhi => ?_⟩
  have hrm := hev W.wrem _ (hwrem δ hlo hhi)
  have heq : (fun t => ∑ j ∈ Finset.range K,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          (f δ (cFun t) (ΔFun t + 2 * (j : ℝ)) -
            (f0 (cFun t) (ΔFun t + 2 * (j : ℝ)) +
             δ * f1 (cFun t) (ΔFun t + 2 * (j : ℝ)) +
             δ ^ 2 * f2 (cFun t) (ΔFun t + 2 * (j : ℝ))))) =
      (fun t => (∑ j ∈ Finset.range K,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f δ (cFun t) (ΔFun t + 2 * (j : ℝ))) -
        ((∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f0 (cFun t) (ΔFun t + 2 * (j : ℝ))) +
         δ * (∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f1 (cFun t) (ΔFun t + 2 * (j : ℝ))) +
         δ ^ 2 * (∑ j ∈ Finset.range K,
          evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
            f2 (cFun t) (ΔFun t + 2 * (j : ℝ))))) := by
    ext t
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← heq]; exact hrm

/-- 3-point degree-2 Bernstein positivity check on `t_s ∈ [-hs, hs]` with `TM2` coefficients. -/
def isNonnegBern3TM2 (S : ℕ) (hDI hsI : SInterval) (e0 e1 e2 er : TM2) : Bool :=
  hDI.strict fun hDI => hsI.strict fun hsI =>
  (e0.add er).strict fun c0r =>
  (e1.smulIF S hsI).strict fun a1 =>
  (e2.smulIF S (hsI.mulF S hsI)).strict fun a2 =>
    ((c0r.sub a1).add a2).isNonnegF S hDI &&
    (c0r.sub a2).isNonnegF S hDI &&
    ((c0r.add a1).add a2).isNonnegF S hDI

theorem nonneg_of_isNonnegBern3TM2 {S : ℕ} (hS : 0 < S) {hs hD : ℝ}
    {hDI hsI : SInterval} (hhD : hDI.Mem S hD) (hhs : hsI.Mem S hs) (hhs_nn : 0 ≤ hs)
    {e0 e1 e2 er : TM2} {g0 g1 g2 : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (h0 : e0.Mem S hD g0) (h1 : e1.Mem S hD g1) (h2 : e2.Mem S hD g2)
    (hrem : ∀ ts, -hs ≤ ts → ts ≤ hs →
      er.Mem S hD (fun t => f ts t - (g0 t + ts * g1 t + ts ^ 2 * g2 t)))
    (hok : isNonnegBern3TM2 S hDI hsI e0 e1 e2 er = true)
    {ts t : ℝ} (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (ht0 : 0 ≤ t) (ht1 : t ≤ hD) :
    0 ≤ f ts t := by
  unfold isNonnegBern3TM2 at hok
  simp only [SInterval.strict_eq, TM2.strict_eq, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hb0, hb1⟩, hb2⟩
  have hrm := hrem ts hts0 hts1
  set r : ℝ → ℝ := fun τ => f ts τ - (g0 τ + ts * g1 τ + ts ^ 2 * g2 τ)
  have hc0r : (e0.add er).Mem S hD (fun τ => g0 τ + r τ) := TM2.mem_add h0 hrm
  have ha1 : (e1.smulIF S hsI).Mem S hD (fun τ => hs * g1 τ) := TM2.mem_smulIF hS hhs h1
  have hs2 : (hsI.mulF S hsI).Mem S (hs ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hhs hhs
  have ha2 : (e2.smulIF S (hsI.mulF S hsI)).Mem S hD (fun τ => hs ^ 2 * g2 τ) :=
    TM2.mem_smulIF hS hs2 h2
  have p0 := TM2.nonneg_of_isNonnegF hS hhD (ht0.trans ht1)
    (TM2.mem_add (TM2.mem_sub hc0r ha1) ha2) hb0 ht0 ht1
  have p1 := TM2.nonneg_of_isNonnegF hS hhD (ht0.trans ht1) (TM2.mem_sub hc0r ha2) hb1 ht0 ht1
  have p2 := TM2.nonneg_of_isNonnegF hS hhD (ht0.trans ht1)
    (TM2.mem_add (TM2.mem_add hc0r ha1) ha2) hb2 ht0 ht1
  have hq := quad2_nonneg_of_bern9 hhs_nn le_rfl hts0 hts1 (te := 0) (by norm_num) (by norm_num)
    (c0 := g0 t + r t) (cs := g1 t) (ce := 0) (css := g2 t) (cse := 0) (cee := 0)
    (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have heq : g0 t + r t + g1 t * ts + 0 * 0 + g2 t * ts ^ 2 + 0 * (ts * 0) + 0 * 0 ^ 2 =
      f ts t := by dsimp only [r]; ring
  linarith

/-- Single-correlator box checker preserving exact quadratic `t_s` correlation via 3-point
Bernstein (`isNonnegBern3TM2`). -/
def checkSingleBoxBiC3 (S L : ℕ) (sqrt2I : SInterval) (m11C3 : WPolyC3) (hsI : SInterval)
    (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : EvenHeadBox) : Bool :=
  decide (0 < box.DΔ) && decide (box.loN ≤ box.hiN) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + 2 * (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).strict fun hI =>
  (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).strict fun ΔTM =>
  (casimir3dTM2F S hI ΔTM ℓ).strict fun cTM =>
  (((ΔTM.sub (TM2.ofInt S 1)).mulF S hI (ΔTM.sub (TM2.ofInt S 2))).smulInt
    ((ℓ * (ℓ + 1) : ℕ) : ℤ)).strict fun c4TM =>
  (SInterval.rhoHalf S sqrt2I).strict fun rhoI =>
  SInterval.strictList ((rhoI.mulF S rhoI).powListF S box.K) fun rho2Pows =>
    match evenDiagODECoeffsTM2 S hI ΔTM cTM c4TM ℓ box.K with
    | (cs, ok) =>
      if !ok then false
      else
        TM2.strictList cs fun cs =>
        TM2.strictList (TM2.powListF S hI cTM (L / 2)) fun cPows =>
          match evenHeadC3Quad S L hI ΔTM cPows rho2Pows cs box.K m11C3 with
          | (e0, e1, e2, er) =>
            e0.strict fun e0 => e1.strict fun e1 => e2.strict fun e2 => er.strict fun er =>
              isNonnegBern3TM2 S hI hsI e0 e1 e2 er

/-- Box-chain checker for a single spin `ℓ` using `checkSingleBoxBiC3`. -/
def checkSingleSpinBoxesBiC3 (S L : ℕ) (sqrt2I : SInterval) (m11C3 : WPolyC3) (hsI : SInterval)
    (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (curN : ℤ) (curD : ℕ) : List EvenHeadBox → Bool
  | [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkSingleBoxBiC3 S L sqrt2I m11C3 hsI ℓ p0N Dp box &&
    checkSingleSpinBoxesBiC3 S L sqrt2I m11C3 hsI ℓ p0N Dp box.hiN box.DΔ rest

private theorem singleBoxBiC3_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (α0 : List ℤ)
    {s0 hs δ ds : ℝ} {hsI : SInterval} (hhs : hsI.Mem S hs) (hhs_nn : 0 ≤ hs)
    {m11C3 : WPolyC3}
    (hm11 : WPolyC3Encloses S L hs m11C3 (fun d C p =>
      ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (s0 + d) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2))
    (hδlo : -hs ≤ δ) (hδhi : δ ≤ hs) (hds_eq : s0 + δ = ds)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j)
    {ℓ : ℕ} {box : EvenHeadBox}
    (hbox : checkSingleBoxBiC3 S L sqrt2I m11C3 hsI ℓ p0N Dp box = true)
    {Δ de : ℝ} (hlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ) (hhi : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k))) (x y : ℝ) :
    0 ≤ mixedPairL (embedSingleVecL (fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)))
      (B.vec x y) := by
  let α₀ : Fin (nCompL L) → ℝ := fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)
  unfold checkSingleBoxBiC3 at hbox
  simp only [SInterval.strict_eq, SInterval.strictList_eq, TM2.strict_eq, TM2.strictList_eq,
    Bool.and_eq_true, decide_eq_true_eq] at hbox
  rcases hbox with ⟨⟨⟨hDΔ, hleN⟩, hcut⟩, hrest⟩
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set hΔ : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  set Δ0 : ℝ := (box.loN : ℝ) / (box.DΔ : ℝ)
  set t0 : ℝ := Δ - Δ0
  have ht0_lo : 0 ≤ t0 := by dsimp only [t0, Δ0]; linarith
  have ht0_hi : t0 ≤ hΔ := by
    dsimp only [t0, Δ0, hΔ]; push_cast; rw [sub_div]; linarith
  have hΔ_eq : Δ0 + t0 = Δ := by dsimp only [t0]; ring
  have hhΔ : (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).Mem S hΔ :=
    SInterval.mem_ofRat hS _ hDΔ
  have hΔTM : (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).Mem S hΔ (fun t => Δ0 + t) :=
    TM2.mem_var hS hΔ (SInterval.mem_ofRat hS _ hDΔ)
  have hcTM := casimir3dTM2F_mem hS hhΔ hΔTM ℓ
  have hc2 : (casimir3dTM2F S (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
      (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ).Mem S hΔ
      (fun t => 2 * diagODEC2 (Δ0 + t) ℓ) := by
    convert hcTM using 1; ext t; unfold diagODEC2; ring
  have hc4 : ((((TM2.var S (SInterval.ofRat S box.loN box.DΔ)).sub (TM2.ofInt S 1)).mulF S
      (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
      ((TM2.var S (SInterval.ofRat S box.loN box.DΔ)).sub (TM2.ofInt S 2))).smulInt
      ((ℓ * (ℓ + 1) : ℕ) : ℤ)).Mem S hΔ (fun t => diagODEC4 (Δ0 + t) ℓ) := by
    have h1 := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hΔ 1)
    have h2' := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hΔ 2)
    have hm := TM2.mem_smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ) (TM2.mem_mulF hS hhΔ h1 h2')
    convert hm using 1; ext t; unfold diagODEC4; push_cast; ring
  cases hodeC : evenDiagODECoeffsTM2 S (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
      (TM2.var S (SInterval.ofRat S box.loN box.DΔ))
      (casimir3dTM2F S (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
        (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ)
      ((((TM2.var S (SInterval.ofRat S box.loN box.DΔ)).sub (TM2.ofInt S 1)).mulF S
        (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
        ((TM2.var S (SInterval.ofRat S box.loN box.DΔ)).sub (TM2.ofInt S 2))).smulInt
        ((ℓ * (ℓ + 1) : ℕ) : ℤ)) ℓ box.K with
  | mk cs ok =>
    rw [hodeC] at hrest
    cases ok
    · simp at hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
      have hcs : ∀ j < box.K, (cs.getD j TM2.zero).Mem S hΔ
          (fun t => evenDiagODECoeff (Δ0 + t) ℓ j) := by
        have h := evenDiagODECoeffsTM2_mem hS hhΔ ℓ box.K hΔTM hc2 hc4 (by rw [hodeC])
        rw [hodeC] at h; exact h
      have hrho2 : ((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).Mem S
          (rhoCoord (1 / 2) ^ 2) := by
        have hr := SInterval.mem_rhoHalf hS h2
        simpa [sq] using SInterval.mem_mulF hS hr hr
      have hrho2P : ∀ j < box.K,
          ((((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powListF S
            box.K).getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)) := fun j hj => by
        simpa [pow_mul] using SInterval.mem_powListF hS hrho2 (by omega : j ≤ box.K)
      obtain ⟨g0, g1, g2, hg0, hg1, hg2, hgrem⟩ := evenHeadC3Quad_mem hS hhΔ hΔTM hcTM ℓ box.K
        hcs hrho2P hm11
      have hhead_nn := nonneg_of_isNonnegBern3TM2 hS hhΔ hhs hhs_nn hg0 hg1 hg2 hgrem hrest
        hδlo hδhi ht0_lo ht0_hi
      rw [hΔ_eq, hds_eq] at hhead_nn
      refine B.pair_nonneg_of_diagODE hode (embedSingleVecL α₀) box.K x y ?_ ?_
      · have hhead_sc : 0 ≤ ∑ j ∈ Finset.range box.K,
            evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
              ∑ q : Fin (nCompL L), α₀ q * oddCrossingVecL L ds
                (eqBlockTaylor (casimir3d Δ ℓ) (fun k => radialPowTaylorRec k (Δ + 2 * j))) q := by
          have hmul : (Dα : ℝ) * ∑ j ∈ Finset.range box.K,
                evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                  ∑ q : Fin (nCompL L), α₀ q * oddCrossingVecL L ds
                    (eqBlockTaylor (casimir3d Δ ℓ)
                      (fun k => radialPowTaylorRec k (Δ + 2 * j))) q =
              ∑ j ∈ Finset.range box.K,
                evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                  ∑ q : Fin (derivKeysOdd L).length, ((α0.getD q.1 0 : ℤ) : ℝ) *
                    crossingDeriv ds
                      (eqBlockTaylor (casimir3d Δ ℓ)
                        (fun k => radialPowTaylorRec k (Δ + 2 * j)))
                      ((derivKeysOdd L).get q).1 ((derivKeysOdd L).get q).2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [nCompL, α₀, oddCrossingVecL]
            rw [mul_left_comm]
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            field_simp [hDα_pos.ne']
          exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact hhead_nn) hDα_pos
        have heq_sum : ∑ j ∈ Finset.range box.K,
              evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                evenQuadL hL (embedSingleVecL α₀) ds de (casimir3d Δ ℓ) (Δ + 2 * j) x y =
            x ^ 2 * ∑ j ∈ Finset.range box.K,
              evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                ∑ q : Fin (nCompL L), α₀ q * oddCrossingVecL L ds
                  (eqBlockTaylor (casimir3d Δ ℓ)
                    (fun k => radialPowTaylorRec k (Δ + 2 * j))) q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [evenQuadL_embedSingleVecL]; ring
        rw [heq_sum]
        exact mul_nonneg (sq_nonneg x) hhead_sc
      · intro k hk
        rw [evenQuadL_embedSingleVecL]
        refine mul_nonneg (sq_nonneg x) ?_
        have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by
          have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
              ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by
            exact_mod_cast hcut
          have h1 : (box.loN : ℝ) ≤ Δ * (box.DΔ : ℝ) := (div_le_iff₀ hDΔR).mp hlo
          have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h2' : (box.K : ℝ) * (box.DΔ : ℝ) ≤ (k : ℝ) * (box.DΔ : ℝ) :=
            mul_le_mul_of_nonneg_right hkR hDΔR.le
          rw [div_le_iff₀ hDpR]
          have h3 : ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) ≤
              (Δ * (box.DΔ : ℝ) + 2 * ((k : ℝ) * (box.DΔ : ℝ))) * (Dp : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hDpR.le
          have h4 : (p0N : ℝ) * (box.DΔ : ℝ) ≤ ((Δ + 2 * (k : ℝ)) * (Dp : ℝ)) * (box.DΔ : ℝ) :=
            le_trans hcutR (by convert h3 using 1; ring)
          exact le_of_mul_le_mul_right h4 hDΔR
        have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
          have h0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ 0 :=
            casimir3d_ge_cone_lo_bc hDw hDp hp0 hbound Δ _ hp_ge
          have hle : casimir3d Δ 0 ≤ casimir3d Δ ℓ := by
            unfold casimir3d; simp only [Nat.cast_zero]; nlinarith
          exact h0.trans hle
        have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
          rcases B.hunit with ⟨rfl, hΔu⟩ | ⟨hℓ2, _, hΔu⟩
          · unfold casimir3d; simp only [Nat.cast_zero]
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
          · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
            unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact hcone (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_ge hC_lo hC_hi

theorem singleSpinBoxesBiC3_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (α0 : List ℤ)
    {s0 hs δ ds : ℝ} {hsI : SInterval} (hhs : hsI.Mem S hs) (hhs_nn : 0 ≤ hs)
    {m11C3 : WPolyC3}
    (hm11 : WPolyC3Encloses S L hs m11C3 (fun d C p =>
      ∑ j : Fin (derivKeysOdd L).length, ((α0.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (s0 + d) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2))
    (hδlo : -hs ≤ δ) (hδhi : δ ≤ hs) (hds_eq : s0 + δ = ds)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ ∑ j : Fin (nCompL L), (((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j)
    {ℓ : ℕ} :
    ∀ (boxes : List EvenHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      checkSingleSpinBoxesBiC3 S L sqrt2I m11C3 hsI ℓ p0N Dp curN curD boxes = true →
      ∀ {Δ de : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ, 0 ≤ mixedPairL
          (embedSingleVecL (fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ))) (B.vec x y) := by
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ de hΔ B hode x y
    unfold checkSingleSpinBoxesBiC3 at hok
    simp only [decide_eq_true_eq] at hok
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have hokR : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by exact_mod_cast hok
      rw [div_le_iff₀ hDpR]
      have h1 : (curN : ℝ) ≤ Δ * (curD : ℝ) := (div_le_iff₀ hcurDR).mp hΔ
      nlinarith
    refine B.pair_nonneg_of_diagODE hode _ 0 x y (by simp) ?_
    intro k _
    rw [evenQuadL_embedSingleVecL]
    refine mul_nonneg (sq_nonneg x) ?_
    have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
      have h0 := casimir3d_ge_cone_lo_bc hDw hDp hp0 hbound Δ (Δ + 2 * (k : ℝ)) (by linarith)
      have hle : casimir3d Δ 0 ≤ casimir3d Δ ℓ := by
        unfold casimir3d; simp only [Nat.cast_zero]; nlinarith
      exact h0.trans hle
    have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, hΔu⟩ | ⟨hℓ2, _, hΔu⟩
      · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hcone (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) (by linarith) hC_lo hC_hi
  | cons box rest ih =>
    intro curN curD hcurD hok Δ de hΔ B hode x y
    unfold checkSingleSpinBoxesBiC3 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · have hlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ := by
        have hlinkR : (box.loN : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (box.DΔ : ℝ) := by
          exact_mod_cast hlink
        have h1 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
          rw [div_le_div_iff₀ hDΔR hcurDR]; exact hlinkR
        exact h1.trans hΔ
      exact singleBoxBiC3_nonneg hL hS h2 hDα α0 hhs hhs_nn hm11 hδlo hδhi hds_eq
        hDw hDp hp0 hbound hcone hbox hlo hle B hode x y
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hle) B hode x y

/-- **Bi-Centered Single-Correlator Strip Exclusion (`P46-C2b-6`):**
certifies `¬ isingMixedODE L hL ds de` on `[sLoN/Dr, sHiN/Dr] × [eCutN/De, ∞)` using
`allNonnegConePartitionC3` (`C3`-grid cone) AND 3-point Bernstein `isNonnegBern3TM2` on
scalar & spinning radial heads! -/
theorem not_isingMixedODE_on_strip_single_bi_c3.{u, v} (S L : ℕ) (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    (Dα : ℕ) (hDα : 0 < Dα) (α0 : List ℤ)
    (eqTableW : List (List WPolyI)) (m11C3 : WPolyC3)
    (sLoN sHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN)
    (eCutN : ℤ) (De : ℕ) (hDe : 0 < De) (heCut3 : eCutN ≤ 3 * (De : ℤ))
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
      (channelPairC3 S L (derivKeysOdd L) α0 (rectMidI S sLoN sHiN Dr)
        (rectHalfI S sLoN sHiN Dr) eqTableW) m11C3 = true)
    (hcone : allNonnegConePartitionC3 S L (rectHalfI S sLoN sHiN Dr) m11C3 p0N Dw Dp ws = true)
    (hid : checkSingleIdC3 S L α0 sLoN sHiN Dr = true)
    (hSc : checkSingleSpinBoxesBiC3 S L sqrt2I m11C3 (rectHalfI S sLoN sHiN Dr) 0 p0N Dp
      eCutN De scalarBoxes = true)
    (hSp : decide (p0N ≤ ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hSpBoxes : (List.range spinEvenSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesBiC3 S L sqrt2I m11C3 (rectHalfI S sLoN sHiN Dr) ℓ p0N Dp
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
  have hhs_nn : 0 ≤ hs := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hsle) (by positivity)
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
  have hm11 := (channelPairC3_encloses hS (derivKeysOdd L) (derivKeysOdd_le_bc L) α0 ha0 hh heqT)
    |>.of_checkEncloses hS hmat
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
    exact singleSpinBoxesBiC3_nonneg hL hS h2 hDα α0 hh hhs_nn hm11 hδlo hδhi hds_eq
      hDw hDp hp0 hbound hcone_fn scalarBoxes eCutN De hDe hSc he0 Sol.epsBlock Sol.heps_ode x y
  · intro i x y
    rcases (Sol.blockE i).hunit with ⟨hℓ0, _⟩ | ⟨hℓ2, hev, hΔ⟩
    · have hgap : 3 ≤ Sol.ΔE i := Sol.gapE i hℓ0
      have hres : ∀ (ℓ : ℕ) (_ : ℓ = 0) (B : MixedEvenBlockDataL L hL ds de (Sol.ΔE i) ℓ),
          EvenDiagODE (Sol.ΔE i) ℓ (fun k => B.F.levelSum (2 * k)) →
          0 ≤ mixedPairL (embedSingleVecL α₀) (B.vec x y) := by
        rintro _ rfl B hode
        exact singleSpinBoxesBiC3_nonneg hL hS h2 hDα α0 hh hhs_nn hm11 hδlo hδhi hds_eq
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
        exact singleSpinBoxesBiC3_nonneg hL hS h2 hDα α0 hh hhs_nn hm11 hδlo hδhi hds_eq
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
          have h0 := casimir3d_ge_cone_lo_bc hDw hDp hp0 hbound (Sol.ΔE i)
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

/-- Correlated `TM2Quad2` even-sector continuum box checker: lifts `(m11C3, m12C3, m22C3)` to
`(Q11, Q12, Q22)` in `(ts, te)` and checks `Q11, Q22, Q11 * Q22 - Q12² ≥ 0` via 9-point
Bernstein (`TM2Quad2.isNonnegBern`). -/
def checkEvenBoxBiQ2 (S L : ℕ) (sqrt2I : SInterval) (m11C3 m12C3 m22C3 : WPolyC3)
    (hsI heI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : EvenHeadBox) : Bool :=
  decide (0 < box.DΔ) && decide (box.loN ≤ box.hiN) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + 2 * (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  hsI.strict fun hsI => heI.strict fun heI =>
  (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).strict fun hI =>
  (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).strict fun ΔTM =>
  (casimir3dTM2F S hI ΔTM ℓ).strict fun cTM =>
  (((ΔTM.sub (TM2.ofInt S 1)).mulF S hI (ΔTM.sub (TM2.ofInt S 2))).smulInt
    ((ℓ * (ℓ + 1) : ℕ) : ℤ)).strict fun c4TM =>
  (SInterval.rhoHalf S sqrt2I).strict fun rhoI =>
  SInterval.strictList ((rhoI.mulF S rhoI).powListF S box.K) fun rho2Pows =>
    match evenDiagODECoeffsTM2 S hI ΔTM cTM c4TM ℓ box.K with
    | (cs, ok) =>
      if !ok then false
      else
        TM2.strictList cs fun cs =>
        TM2.strictList (TM2.powListF S hI cTM (L / 2)) fun cPows =>
          match evenHeadC3Quad S L hI ΔTM cPows rho2Pows cs box.K m11C3,
                evenHeadC3Quad S L hI ΔTM cPows rho2Pows cs box.K m12C3,
                evenHeadC3Quad S L hI ΔTM cPows rho2Pows cs box.K m22C3 with
          | (a0, a1, a2, ar), (b0, b1, b2, br), (c0, c1, c2, cr) =>
            (⟨a0, a1, TM2.zero, a2, TM2.zero, TM2.zero, ar⟩ : TM2Quad2).strict fun Q11 =>
            (⟨c0, TM2.zero, c1, TM2.zero, TM2.zero, c2, cr⟩ : TM2Quad2).strict fun Q22 =>
            (b1.divNat 2).strict fun b1h =>
            (b2.divNat 4).strict fun b2q =>
            (b2.divNat 2).strict fun b2h =>
            (⟨b0, b1h, b1h, b2q, b2h, b2q, br⟩ : TM2Quad2).strict fun Q12 =>
            ((Q11.mulF S hI hsI heI Q22).sub (Q12.mulF S hI hsI heI Q12)).strict fun detQ =>
              Q11.isNonnegBern S hI hsI heI &&
              Q22.isNonnegBern S hI hsI heI &&
              detQ.isNonnegBern S hI hsI heI

/-- Box-chain checker for a single even spin `ℓ` using `checkEvenBoxBiQ2`. -/
def checkEvenSpinBoxesBiQ2 (S L : ℕ) (sqrt2I : SInterval) (m11C3 m12C3 m22C3 : WPolyC3)
    (hsI heI : SInterval) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (curN : ℤ) (curD : ℕ) :
    List EvenHeadBox → Bool
  | [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkEvenBoxBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp box &&
    checkEvenSpinBoxesBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp box.hiN box.DΔ rest

/-- All-even-spins correlated `TM2Quad2` continuum checker (`ℓ = 0, 2, …, 2*(n-1)`). -/
def checkEvenContinuumBiQ2 (S L : ℕ) (sqrt2I : SInterval) (m11C3 m12C3 m22C3 : WPolyC3)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ)
    (evenSpins : List (List EvenHeadBox)) : Bool :=
  let hsI := rectHalfI S sLoN sHiN Dr
  let heI := rectHalfI S eLoN eHiN Dr
  decide (p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range evenSpins.length).all fun idx =>
    let ℓ := 2 * idx
    let dMin : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    checkEvenSpinBoxesBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp dMin 1
      (evenSpins.getD idx [])

private theorem evenBoxBiQ2_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {s0 hs e0 he σ0 : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    {m11C3 m12C3 m22C3 : WPolyC3} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (hm11 : WPolyC3Encloses S L hs m11C3 f11)
    (hm12 : WPolyC3Encloses S L ((hs + he) / 2) m12C3 f12)
    (hm22 : WPolyC3Encloses S L he m22C3 f22)
    {ds de : ℝ}
    (hδs0 : -hs ≤ ds - s0) (hδs1 : ds - s0 ≤ hs)
    (hδe0 : -he ≤ de - e0) (hδe1 : de - e0 ≤ he)
    (hσ_eq : (ds + de) / 2 - σ0 = ((ds - s0) + (de - e0)) / 2)
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 (ds - s0) C p * x ^ 2 +
        2 * f12 ((ds + de) / 2 - σ0) C p * x * y +
        f22 (de - e0) C p * y ^ 2)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    {ℓ : ℕ} {box : EvenHeadBox}
    (hbox : checkEvenBoxBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp box = true)
    {Δ : ℝ} (hlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ) (hhi : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k))) (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  set α := mixedVecOfIntList L Dα αList
  unfold checkEvenBoxBiQ2 at hbox
  simp only [SInterval.strict_eq, SInterval.strictList_eq, TM2.strict_eq, TM2.strictList_eq,
    TM2Quad2.strict_eq, Bool.and_eq_true, decide_eq_true_eq] at hbox
  rcases hbox with ⟨⟨⟨hDΔ, hleN⟩, hcut⟩, hrest⟩
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set hΔ : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  set Δ0 : ℝ := (box.loN : ℝ) / (box.DΔ : ℝ)
  set t0 : ℝ := Δ - Δ0
  have ht0_lo : 0 ≤ t0 := by dsimp only [t0, Δ0]; linarith
  have ht0_hi : t0 ≤ hΔ := by
    dsimp only [t0, Δ0, hΔ]; push_cast; rw [sub_div]; linarith
  have hΔ_eq : Δ0 + t0 = Δ := by dsimp only [t0]; ring
  have hhΔ : (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).Mem S hΔ :=
    SInterval.mem_ofRat hS _ hDΔ
  have hΔTM : (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).Mem S hΔ (fun t => Δ0 + t) :=
    TM2.mem_var hS hΔ (SInterval.mem_ofRat hS _ hDΔ)
  have hcTM := casimir3dTM2F_mem hS hhΔ hΔTM ℓ
  have hc2 : (casimir3dTM2F S (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
      (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ).Mem S hΔ
      (fun t => 2 * diagODEC2 (Δ0 + t) ℓ) := by
    convert hcTM using 1; ext t; unfold diagODEC2; ring
  have hc4 : ((((TM2.var S (SInterval.ofRat S box.loN box.DΔ)).sub (TM2.ofInt S 1)).mulF S
      (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
      ((TM2.var S (SInterval.ofRat S box.loN box.DΔ)).sub (TM2.ofInt S 2))).smulInt
      ((ℓ * (ℓ + 1) : ℕ) : ℤ)).Mem S hΔ (fun t => diagODEC4 (Δ0 + t) ℓ) := by
    have h1 := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hΔ 1)
    have h2' := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hΔ 2)
    have hm := TM2.mem_smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ) (TM2.mem_mulF hS hhΔ h1 h2')
    convert hm using 1; ext t; unfold diagODEC4; push_cast; ring
  cases hodeC : evenDiagODECoeffsTM2 S (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
      (TM2.var S (SInterval.ofRat S box.loN box.DΔ))
      (casimir3dTM2F S (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
        (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ)
      ((((TM2.var S (SInterval.ofRat S box.loN box.DΔ)).sub (TM2.ofInt S 1)).mulF S
        (SInterval.ofRat S (box.hiN - box.loN) box.DΔ)
        ((TM2.var S (SInterval.ofRat S box.loN box.DΔ)).sub (TM2.ofInt S 2))).smulInt
        ((ℓ * (ℓ + 1) : ℕ) : ℤ)) ℓ box.K with
  | mk cs ok =>
    rw [hodeC] at hrest
    cases ok
    · simp at hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
      rcases hrest with ⟨⟨hq11_ok, hq22_ok⟩, hdet_ok⟩
      have hcs : ∀ j < box.K, (cs.getD j TM2.zero).Mem S hΔ
          (fun t => evenDiagODECoeff (Δ0 + t) ℓ j) := by
        have h := evenDiagODECoeffsTM2_mem hS hhΔ ℓ box.K hΔTM hc2 hc4 (by rw [hodeC])
        rw [hodeC] at h; exact h
      have hrho2 : ((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).Mem S
          (rhoCoord (1 / 2) ^ 2) := by
        have hr := SInterval.mem_rhoHalf hS h2
        simpa [sq] using SInterval.mem_mulF hS hr hr
      have hrho2P : ∀ j < box.K,
          ((((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powListF S
            box.K).getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)) := fun j hj => by
        simpa [pow_mul] using SInterval.mem_powListF hS hrho2 (by omega : j ≤ box.K)
      set hI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
      set ΔTM := TM2.var S (SInterval.ofRat S box.loN box.DΔ)
      set cPows := TM2.powListF S hI (casimir3dTM2F S hI ΔTM ℓ) (L / 2)
      set rho2Pows := ((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powListF S
        box.K
      set q11 := evenHeadC3Quad S L hI ΔTM cPows rho2Pows cs box.K m11C3
      set q12 := evenHeadC3Quad S L hI ΔTM cPows rho2Pows cs box.K m12C3
      set q22 := evenHeadC3Quad S L hI ΔTM cPows rho2Pows cs box.K m22C3
      obtain ⟨a0, a1, a2, ha0, ha1, ha2, harem⟩ := evenHeadC3Quad_mem hS hhΔ hΔTM hcTM ℓ box.K
        hcs hrho2P hm11
      obtain ⟨b0, b1, b2, hb0, hb1, hb2, hbrem⟩ := evenHeadC3Quad_mem hS hhΔ hΔTM hcTM ℓ box.K
        hcs hrho2P hm12
      obtain ⟨c0, c1, c2, hc0, hc1, hc2', hcrem⟩ := evenHeadC3Quad_mem hS hhΔ hΔTM hcTM ℓ box.K
        hcs hrho2P hm22
      let s11 : ℝ → ℝ → ℝ → ℝ := fun ts _ t => ∑ j ∈ Finset.range box.K,
        evenDiagODECoeff (Δ0 + t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f11 ts (casimir3d (Δ0 + t) ℓ) (Δ0 + t + 2 * (j : ℝ))
      let s12 : ℝ → ℝ → ℝ → ℝ := fun ts te t => ∑ j ∈ Finset.range box.K,
        evenDiagODECoeff (Δ0 + t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f12 ((ts + te) / 2) (casimir3d (Δ0 + t) ℓ) (Δ0 + t + 2 * (j : ℝ))
      let s22 : ℝ → ℝ → ℝ → ℝ := fun _ te t => ∑ j ∈ Finset.range box.K,
        evenDiagODECoeff (Δ0 + t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f22 te (casimir3d (Δ0 + t) ℓ) (Δ0 + t + 2 * (j : ℝ))
      have hQ11 : TM2Quad2.Mem S hs he hΔ
          ⟨q11.1, q11.2.1, TM2.zero, q11.2.2.1, TM2.zero, TM2.zero, q11.2.2.2⟩ s11 := by
        refine ⟨a0, a1, fun _ => 0, a2, fun _ => 0, fun _ => 0,
          ha0, ha1, TM2.mem_zero S hΔ, ha2, TM2.mem_zero S hΔ, TM2.mem_zero S hΔ,
          fun ts te hts0 hts1 _ _ => ?_⟩
        exact Eq.mpr (congrArg (TM2.Mem S hΔ _) (by ext t; dsimp only [s11]; ring))
          (harem ts hts0 hts1)
      have hQ22 : TM2Quad2.Mem S hs he hΔ
          ⟨q22.1, TM2.zero, q22.2.1, TM2.zero, TM2.zero, q22.2.2.1, q22.2.2.2⟩ s22 := by
        refine ⟨c0, fun _ => 0, c1, fun _ => 0, fun _ => 0, c2,
          hc0, TM2.mem_zero S hΔ, hc1, TM2.mem_zero S hΔ, TM2.mem_zero S hΔ, hc2',
          fun ts te _ _ hte0 hte1 => ?_⟩
        exact Eq.mpr (congrArg (TM2.Mem S hΔ _) (by ext t; dsimp only [s22]; ring))
          (hcrem te hte0 hte1)
      have hQ12 : TM2Quad2.Mem S hs he hΔ
          ⟨q12.1, q12.2.1.divNat 2, q12.2.1.divNat 2, q12.2.2.1.divNat 4,
            q12.2.2.1.divNat 2, q12.2.2.1.divNat 4, q12.2.2.2⟩ s12 := by
        refine ⟨b0, fun t => b1 t / 2, fun t => b1 t / 2, fun t => b2 t / 4,
          fun t => b2 t / 2, fun t => b2 t / 4,
          hb0, by simpa using TM2.mem_divNat hS hb1 (by decide : 0 < 2),
          by simpa using TM2.mem_divNat hS hb1 (by decide : 0 < 2),
          by simpa using TM2.mem_divNat hS hb2 (by decide : 0 < 4),
          by simpa using TM2.mem_divNat hS hb2 (by decide : 0 < 2),
          by simpa using TM2.mem_divNat hS hb2 (by decide : 0 < 4),
          fun ts te hts0 hts1 hte0 hte1 => ?_⟩
        have hrm := hbrem ((ts + te) / 2) (by linarith) (by linarith)
        exact Eq.mpr (congrArg (TM2.Mem S hΔ _) (by ext t; dsimp only [s12]; ring)) hrm
      have hdet := TM2Quad2.mem_sub (TM2Quad2.mem_mulF hS hhΔ hhs hhe hQ11 hQ22)
        (TM2Quad2.mem_mulF hS hhΔ hhs hhe hQ12 hQ12)
      have ha_nn := TM2Quad2.nonneg_of_isNonnegBern hS hhΔ hhs hhe hhs_nn hhe_nn hQ11 hq11_ok
        hδs0 hδs1 hδe0 hδe1 ht0_lo ht0_hi
      have hc_nn := TM2Quad2.nonneg_of_isNonnegBern hS hhΔ hhs hhe hhs_nn hhe_nn hQ22 hq22_ok
        hδs0 hδs1 hδe0 hδe1 ht0_lo ht0_hi
      have hd_nn := TM2Quad2.nonneg_of_isNonnegBern hS hhΔ hhs hhe hhs_nn hhe_nn hdet hdet_ok
        hδs0 hδs1 hδe0 hδe1 ht0_lo ht0_hi
      have hpsd : 0 ≤ s11 (ds - s0) (de - e0) t0 * x ^ 2 +
          2 * s12 (ds - s0) (de - e0) t0 * x * y +
          s22 (ds - s0) (de - e0) t0 * y ^ 2 := by
        have hq := quadForm_nonneg_of_psd ha_nn hc_nn (by linarith) x y
        linarith
      clear ha_nn hc_nn hd_nn hQ11 hQ12 hQ22 hdet hq11_ok hq22_ok hdet_ok
        ha0 ha1 ha2 harem hb0 hb1 hb2 hbrem hc0 hc1 hc2' hcrem hcs hrho2P hrho2
        hodeC hc4 hc2 hcTM hΔTM hhΔ
      refine B.pair_nonneg_of_diagODE hode α box.K x y ?_ ?_
      · have hmul : (Dα : ℝ) * ∑ j ∈ Finset.range box.K,
              evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * j) x y =
            s11 (ds - s0) (de - e0) t0 * x ^ 2 +
            2 * s12 (ds - s0) (de - e0) t0 * x * y +
            s22 (ds - s0) (de - e0) t0 * y ^ 2 := by
          dsimp only [s11, s12, s22]
          rw [hΔ_eq, ← hσ_eq, Finset.mul_sum]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hq := hquad (casimir3d Δ ℓ) (Δ + 2 * j) x y
          calc (Dα : ℝ) * (evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * j) x y)
              = evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                ((Dα : ℝ) * evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * j) x y) := by ring
            _ = evenDiagODECoeff Δ ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
                (f11 (ds - s0) (casimir3d Δ ℓ) (Δ + 2 * j) * x ^ 2 +
                 2 * f12 ((ds + de) / 2 - σ0) (casimir3d Δ ℓ) (Δ + 2 * j) * x * y +
                 f22 (de - e0) (casimir3d Δ ℓ) (Δ + 2 * j) * y ^ 2) := by rw [hq]
            _ = _ := by ring
        exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact hpsd) hDα_pos
      · intro k hk
        have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by
          have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
              ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by
            exact_mod_cast hcut
          have h1 : (box.loN : ℝ) ≤ Δ * (box.DΔ : ℝ) := (div_le_iff₀ hDΔR).mp hlo
          have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h2' : (box.K : ℝ) * (box.DΔ : ℝ) ≤ (k : ℝ) * (box.DΔ : ℝ) :=
            mul_le_mul_of_nonneg_right hkR hDΔR.le
          rw [div_le_iff₀ hDpR]
          have h3 : ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) ≤
              (Δ * (box.DΔ : ℝ) + 2 * ((k : ℝ) * (box.DΔ : ℝ))) * (Dp : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hDpR.le
          have h4 : (p0N : ℝ) * (box.DΔ : ℝ) ≤ ((Δ + 2 * (k : ℝ)) * (Dp : ℝ)) * (box.DΔ : ℝ) :=
            le_trans hcutR (by convert h3 using 1; ring)
          exact le_of_mul_le_mul_right h4 hDΔR
        have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
          have h0 := casimir3d_ge_cone_lo_bc hDw hDp hp0 hbound Δ (Δ + 2 * (k : ℝ)) hp_ge
          have hle : casimir3d Δ 0 ≤ casimir3d Δ ℓ := by
            unfold casimir3d; simp only [Nat.cast_zero]; nlinarith
          exact h0.trans hle
        have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
          rcases B.hunit with ⟨rfl, hΔu⟩ | ⟨hℓ2, _, hΔu⟩
          · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
            unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact hconeE (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_ge hC_lo hC_hi x y

theorem evenSpinBoxesBiQ2_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {s0 hs e0 he σ0 : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    {m11C3 m12C3 m22C3 : WPolyC3} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (hm11 : WPolyC3Encloses S L hs m11C3 f11)
    (hm12 : WPolyC3Encloses S L ((hs + he) / 2) m12C3 f12)
    (hm22 : WPolyC3Encloses S L he m22C3 f22)
    {ds de : ℝ}
    (hδs0 : -hs ≤ ds - s0) (hδs1 : ds - s0 ≤ hs)
    (hδe0 : -he ≤ de - e0) (hδe1 : de - e0 ≤ he)
    (hσ_eq : (ds + de) / 2 - σ0 = ((ds - s0) + (de - e0)) / 2)
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 (ds - s0) C p * x ^ 2 +
        2 * f12 ((ds + de) / 2 - σ0) C p * x * y +
        f22 (de - e0) C p * y ^ 2)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    {ℓ : ℕ} :
    ∀ (boxes : List EvenHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      checkEvenSpinBoxesBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp curN curD boxes =
        true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ, 0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ hΔ B hode x y
    unfold checkEvenSpinBoxesBiQ2 at hok
    simp only [decide_eq_true_eq] at hok
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have hokR : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by exact_mod_cast hok
      rw [div_le_iff₀ hDpR]
      have h1 : (curN : ℝ) ≤ Δ * (curD : ℝ) := (div_le_iff₀ hcurDR).mp hΔ
      nlinarith
    refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
    intro k _
    have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
      have h0 := casimir3d_ge_cone_lo_bc hDw hDp hp0 hbound Δ (Δ + 2 * (k : ℝ)) (by linarith)
      have hle : casimir3d Δ 0 ≤ casimir3d Δ ℓ := by
        unfold casimir3d; simp only [Nat.cast_zero]; nlinarith
      exact h0.trans hle
    have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, hΔu⟩ | ⟨hℓ2, _, hΔu⟩
      · unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hconeE (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) (by linarith) hC_lo hC_hi x y
  | cons box rest ih =>
    intro curN curD hcurD hok Δ hΔ B hode x y
    unfold checkEvenSpinBoxesBiQ2 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · have hlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ := by
        have hlinkR : (box.loN : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (box.DΔ : ℝ) := by
          exact_mod_cast hlink
        have h1 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
          rw [div_le_div_iff₀ hDΔR hcurDR]; exact hlinkR
        exact h1.trans hΔ
      exact evenBoxBiQ2_nonneg hL hS h2 hDα αList hhs hhe hhs_nn hhe_nn hm11 hm12 hm22
        hδs0 hδs1 hδe0 hδe1 hσ_eq hquad hDw hDp hp0 hbound hconeE hbox hlo hle B hode x y
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hle) B hode x y

end EvenContinuumBiQ2


/-! ## C. `TM2Lin` Odd Diagonal ODE & Correlated `WPolyQ2` Odd Continuum -/

section OddContinuumBiQ2

/-- Linear Taylor model in `tδ = te - ts ∈ [-hδ, hδ]` with `TM2` coefficients in `tΔ ∈ [0, hD]`. -/
structure TM2Lin where
  a0 : TM2
  a1 : TM2
  rem : TM2
  deriving Repr, DecidableEq

namespace TM2Lin

def strict {α : Type _} (X : TM2Lin) (k : TM2Lin → α) : α :=
  match X with
  | ⟨a0, a1, rem⟩ =>
    a0.strict fun a0' => a1.strict fun a1' => rem.strict fun rem' => k ⟨a0', a1', rem'⟩

@[simp] theorem strict_eq {α : Type _} (X : TM2Lin) (k : TM2Lin → α) :
    X.strict k = k X := by
  cases X; simp only [strict, TM2.strict_eq]

def strictList {α : Type _} : List TM2Lin → (List TM2Lin → α) → α
  | [], k => k []
  | x :: xs, k => x.strict fun x' => strictList xs fun xs' => k (x' :: xs')

@[simp] theorem strictList_eq {α : Type _} (l : List TM2Lin) (k : List TM2Lin → α) :
    strictList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [strictList, strict_eq, ih]

def Mem (S : ℕ) (hδ hD : ℝ) (X : TM2Lin) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ g0 g1 : ℝ → ℝ,
    X.a0.Mem S hD g0 ∧ X.a1.Mem S hD g1 ∧
    ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → X.rem.Mem S hD (fun t => f tδ t - (g0 t + tδ * g1 t))

def zero : TM2Lin := ⟨TM2.zero, TM2.zero, TM2.zero⟩
def const (M : TM2) : TM2Lin := ⟨M, TM2.zero, TM2.zero⟩
def add (A B : TM2Lin) : TM2Lin := ⟨A.a0.add B.a0, A.a1.add B.a1, A.rem.add B.rem⟩
def neg (A : TM2Lin) : TM2Lin := ⟨A.a0.neg, A.a1.neg, A.rem.neg⟩
def smulTM2 (S : ℕ) (hDI : SInterval) (M : TM2) (X : TM2Lin) : TM2Lin :=
  M.strict fun M => X.strict fun X =>
    ⟨M.mulF S hDI X.a0, M.mulF S hDI X.a1, M.mulF S hDI X.rem⟩
def smulIF (S : ℕ) (cI : SInterval) (X : TM2Lin) : TM2Lin :=
  cI.strict fun cI => X.strict fun X =>
    ⟨X.a0.smulIF S cI, X.a1.smulIF S cI, X.rem.smulIF S cI⟩

/-- Multiplies `X` (linear in `tδ`) by `P(δ0 + tδ) = -((δ0 + tδ)^2 / 4)`. -/
def mulPLin (S : ℕ) (p0I p1I premI p1hδ2 pFullI hδSym : SInterval) (X : TM2Lin) : TM2Lin :=
  X.strict fun X =>
    let b0 := X.a0.smulIF S p0I
    let b1 := (X.a1.smulIF S p0I).add (X.a0.smulIF S p1I)
    let r1 := X.a1.smulIF S p1hδ2
    let r2 := (X.a0.add (X.a1.smulIF S hδSym)).smulIF S premI
    let r3 := X.rem.smulIF S pFullI
    (⟨b0, b1, (r1.add r2).add r3⟩ : TM2Lin).strict fun r => r

theorem mem_zero (S : ℕ) (hδ hD : ℝ) : TM2Lin.zero.Mem S hδ hD (fun _ _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, TM2.mem_zero S hD, TM2.mem_zero S hD,
   fun _ _ _ => by simpa [zero] using TM2.mem_zero S hD⟩

theorem mem_const {S : ℕ} {hδ hD : ℝ} {M : TM2} {g : ℝ → ℝ} (hM : M.Mem S hD g) :
    (TM2Lin.const M).Mem S hδ hD (fun _ t => g t) :=
  ⟨g, fun _ => 0, hM, TM2.mem_zero S hD, fun _ _ _ => by simpa [const] using TM2.mem_zero S hD⟩

theorem mem_add {S : ℕ} {hδ hD : ℝ} {A B : TM2Lin} {f g : ℝ → ℝ → ℝ}
    (hA : A.Mem S hδ hD f) (hB : B.Mem S hδ hD g) :
    (A.add B).Mem S hδ hD (fun tδ t => f tδ t + g tδ t) := by
  rcases hA with ⟨a0, a1, ha0, ha1, hare⟩
  rcases hB with ⟨b0, b1, hb0, hb1, hbre⟩
  refine ⟨fun t => a0 t + b0 t, fun t => a1 t + b1 t,
    TM2.mem_add ha0 hb0, TM2.mem_add ha1 hb1, fun tδ h0 h1 => ?_⟩
  have hr := TM2.mem_add (hare tδ h0 h1) (hbre tδ h0 h1)
  have heq : (fun t => f tδ t + g tδ t - (a0 t + b0 t + tδ * (a1 t + b1 t))) =
      (fun t => (f tδ t - (a0 t + tδ * a1 t)) + (g tδ t - (b0 t + tδ * b1 t))) := by
    ext t; ring
  rw [heq]; exact hr

theorem mem_neg {S : ℕ} {hδ hD : ℝ} {A : TM2Lin} {f : ℝ → ℝ → ℝ} (hA : A.Mem S hδ hD f) :
    A.neg.Mem S hδ hD (fun tδ t => -f tδ t) := by
  rcases hA with ⟨a0, a1, ha0, ha1, hare⟩
  refine ⟨fun t => -a0 t, fun t => -a1 t, TM2.mem_neg ha0, TM2.mem_neg ha1, fun tδ h0 h1 => ?_⟩
  have hr := TM2.mem_neg (hare tδ h0 h1)
  have heq : (fun t => -f tδ t - (-a0 t + tδ * -a1 t)) =
      (fun t => -(f tδ t - (a0 t + tδ * a1 t))) := by
    ext t; ring
  rw [heq]; exact hr

theorem mem_smulTM2 {S : ℕ} (hS : 0 < S) {hδ hD : ℝ} {hDI : SInterval} (hhD : hDI.Mem S hD)
    {M : TM2} {m : ℝ → ℝ} (hM : M.Mem S hD m)
    {X : TM2Lin} {f : ℝ → ℝ → ℝ} (hX : X.Mem S hδ hD f) :
    (X.smulTM2 S hDI M).Mem S hδ hD (fun tδ t => m t * f tδ t) := by
  unfold smulTM2; simp only [TM2.strict_eq, strict_eq]
  rcases hX with ⟨g0, g1, hg0, hg1, hgre⟩
  refine ⟨fun t => m t * g0 t, fun t => m t * g1 t,
    TM2.mem_mulF hS hhD hM hg0, TM2.mem_mulF hS hhD hM hg1, fun tδ h0 h1 => ?_⟩
  have hr := TM2.mem_mulF hS hhD hM (hgre tδ h0 h1)
  have heq : (fun t => m t * f tδ t - (m t * g0 t + tδ * (m t * g1 t))) =
      (fun t => m t * (f tδ t - (g0 t + tδ * g1 t))) := by
    ext t; ring
  rw [heq]; exact hr

theorem mem_smulIF {S : ℕ} (hS : 0 < S) {hδ hD c : ℝ} {cI : SInterval} (hc : cI.Mem S c)
    {X : TM2Lin} {f : ℝ → ℝ → ℝ} (hX : X.Mem S hδ hD f) :
    (X.smulIF S cI).Mem S hδ hD (fun tδ t => c * f tδ t) := by
  unfold smulIF; simp only [SInterval.strict_eq, strict_eq]
  rcases hX with ⟨g0, g1, hg0, hg1, hgre⟩
  refine ⟨fun t => c * g0 t, fun t => c * g1 t,
    TM2.mem_smulIF hS hc hg0, TM2.mem_smulIF hS hc hg1, fun tδ h0 h1 => ?_⟩
  have hr := TM2.mem_smulIF hS hc (hgre tδ h0 h1)
  have heq : (fun t => c * f tδ t - (c * g0 t + tδ * (c * g1 t))) =
      (fun t => c * (f tδ t - (g0 t + tδ * g1 t))) := by
    ext t; ring
  rw [heq]; exact hr

theorem mem_mulPLin {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {p0I p1I premI p1hδ2 pFullI hδSym : SInterval}
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4)))
    (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {X : TM2Lin} {f : ℝ → ℝ → ℝ} (hX : X.Mem S hδ hD f) :
    (X.mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).Mem S hδ hD
      (fun tδ t => -((δ0 + tδ) ^ 2 / 4) * f tδ t) := by
  unfold mulPLin; simp only [strict_eq]
  rcases hX with ⟨g0, g1, hg0, hg1, hgre⟩
  refine ⟨fun t => -(δ0 ^ 2 / 4) * g0 t,
    fun t => -(δ0 ^ 2 / 4) * g1 t + -(δ0 / 2) * g0 t,
    TM2.mem_smulIF hS hp0 hg0,
    TM2.mem_add (TM2.mem_smulIF hS hp0 hg1) (TM2.mem_smulIF hS hp1 hg0),
    fun tδ h0 h1 => ?_⟩
  have hr1 := TM2.mem_smulIF hS (hp12 tδ h0 h1) hg1
  have hr2 := TM2.mem_smulIF hS (hprem tδ h0 h1)
    (TM2.mem_add hg0 (TM2.mem_smulIF hS (hSym tδ h0 h1) hg1))
  have hr3 := TM2.mem_smulIF hS (hpFull tδ h0 h1) (hgre tδ h0 h1)
  have htot := TM2.mem_add (TM2.mem_add hr1 hr2) hr3
  have heq : (fun t => -((δ0 + tδ) ^ 2 / 4) * f tδ t -
      (-(δ0 ^ 2 / 4) * g0 t + tδ * (-(δ0 ^ 2 / 4) * g1 t + -(δ0 / 2) * g0 t))) =
      (fun t => -(δ0 / 2) * tδ ^ 2 * g1 t + -(tδ ^ 2 / 4) * (g0 t + tδ * g1 t) +
        -((δ0 + tδ) ^ 2 / 4) * (f tδ t - (g0 t + tδ * g1 t))) := by
    ext t; ring
  rw [heq]; exact htot

end TM2Lin

/-- Single-step RHS evaluator of the 7-term odd reflection-positive diagonal ODE in `TM2Lin`. -/
def oddRpDiagODERHSTM2Lin (S : ℕ) (hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (n : ℕ) (acc : List TM2Lin) : TM2Lin :=
  let mulP (X : TM2Lin) : TM2Lin := X.mulPLin S p0I p1I premI p1hδ2 pFullI hδSym
  let t1 :=
    (ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).strict fun r1 =>
    (r1.sub (TM2.ofInt S 1)).strict fun r1m1 =>
      let q1 := (r1m1.mulF S hDI r1m1).smulInt 16
      let x1 := acc.getD 0 TM2Lin.zero
      (x1.smulTM2 S hDI (diagODER0TM2 S hDI r1 twoC2 c4).neg).add
        ((mulP x1).smulTM2 S hDI q1)
  let t2 := if 2 ≤ n then
    (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))).strict fun r2 =>
      let q2 := ((r2.mulF S hDI r2).sub (TM2.ofInt S 1)).smulInt 16
      let x2 := acc.getD 1 TM2Lin.zero
      (x2.smulTM2 S hDI (diagODER2TM2 S hDI r2 twoC2 c4)).add ((mulP x2).smulTM2 S hDI q2)
  else TM2Lin.zero
  let t3 := if 3 ≤ n then
    (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))).strict fun r3 =>
      let q3 := (((r3.mulF S hDI r3).sub r3).add (TM2.ofInt S 2)).smulInt (-32)
      let x3 := acc.getD 2 TM2Lin.zero
      (x3.smulTM2 S hDI (diagODER2TM2 S hDI r3 twoC2 c4).neg).add ((mulP x3).smulTM2 S hDI q3)
  else TM2Lin.zero
  let t4 := if 4 ≤ n then
    (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).strict fun r4 =>
      let q4 := (((r4.mulF S hDI r4).add r4).add (TM2.ofInt S 2)).smulInt (-32)
      let x4 := acc.getD 3 TM2Lin.zero
      (x4.smulTM2 S hDI (diagODER2TM2 S hDI r4.neg twoC2 c4).neg).add ((mulP x4).smulTM2 S hDI q4)
  else TM2Lin.zero
  let t5 := if 5 ≤ n then
    (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).strict fun r5 =>
      let q5 := ((r5.mulF S hDI r5).sub (TM2.ofInt S 1)).smulInt 16
      let x5 := acc.getD 4 TM2Lin.zero
      (x5.smulTM2 S hDI (diagODER2TM2 S hDI r5.neg twoC2 c4)).add ((mulP x5).smulTM2 S hDI q5)
  else TM2Lin.zero
  let t6 := if 6 ≤ n then
    (ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).strict fun r6 =>
    (r6.add (TM2.ofInt S 1)).strict fun r6p1 =>
      let q6 := (r6p1.mulF S hDI r6p1).smulInt 16
      let x6 := acc.getD 5 TM2Lin.zero
      (x6.smulTM2 S hDI (diagODER0TM2 S hDI r6.neg twoC2 c4).neg).add ((mulP x6).smulTM2 S hDI q6)
  else TM2Lin.zero
  let t7 := if 7 ≤ n then
    (ΔTM.add (TM2.ofInt S ((n : ℤ) - 7))).strict fun r7 =>
      (acc.getD 6 TM2Lin.zero).smulTM2 S hDI (diagODER0TM2 S hDI r7.neg twoC2 c4)
  else TM2Lin.zero
  t1.strict fun t1 => t2.strict fun t2 => t3.strict fun t3 => t4.strict fun t4 =>
  t5.strict fun t5 => t6.strict fun t6 => t7.strict fun t7 =>
    ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).strict fun r => r

private theorem oddRpDiagODERHSTM2Lin_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval} (hhD : hDI.Mem S hD)
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} {ℓ n : ℕ} (hn : 1 ≤ n)
    (hΔ : ΔTM.Mem S hD ΔFun)
    (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    {acc : List TM2Lin} {cFun : ℝ → ℝ → ℕ → ℝ}
    (hacc : ∀ i < 7, i < n →
      (acc.getD i TM2Lin.zero).Mem S hδ hD (fun tδ t => cFun tδ t (n - 1 - i))) :
    (oddRpDiagODERHSTM2Lin S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 n acc).Mem S
      hδ hD (fun tδ t => oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4)) (cFun tδ t) n) := by
  unfold oddRpDiagODERHSTM2Lin
  simp only [TM2.strict_eq, TM2Lin.strict_eq]
  have hsh : ∀ d : ℕ, (ΔTM.add (TM2.ofInt S ((n : ℤ) - (d : ℤ)))).Mem S hD
      (fun t => ΔFun t + (n : ℝ) - (d : ℝ)) := fun d => by
    have := TM2.mem_add hΔ (TM2.mem_ofInt hS hD ((n : ℤ) - (d : ℤ)))
    convert this using 1; ext t; push_cast; ring
  have hshNeg : ∀ d : ℕ, (ΔTM.add (TM2.ofInt S ((n : ℤ) - (d : ℤ)))).neg.Mem S hD
      (fun t => -(ΔFun t + (n : ℝ) - (d : ℝ))) := fun d => TM2.mem_neg (hsh d)
  have ht1 : (((acc.getD 0 TM2Lin.zero).smulTM2 S hDI
        (diagODER0TM2 S hDI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))) twoC2 c4).neg).add
      (((acc.getD 0 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2 S hDI
        ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).sub (TM2.ofInt S 1)).mulF S hDI
          ((ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).sub (TM2.ofInt S 1))).smulInt 16))).Mem S hδ hD
      (fun tδ t => (-diagODER0 (ΔFun t + (n : ℝ) - 1) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) * (ΔFun t + (n : ℝ) - 1 - 1) ^ 2) *
        cFun tδ t (n - 1)) := by
    have hr1 := hsh 1
    have hr1m1 := TM2.mem_sub hr1 (TM2.mem_ofInt hS hD 1)
    have hq1 := TM2.mem_smulInt 16 (TM2.mem_mulF hS hhD hr1m1 hr1m1)
    have hx1 := hacc 0 (by omega) hn
    have ha := TM2Lin.mem_smulTM2 hS hhD (TM2.mem_neg (diagODER0TM2_mem hS hhD hr1 hc2 hc4)) hx1
    have hb := TM2Lin.mem_smulTM2 hS hhD hq1
      (TM2Lin.mem_mulPLin hS hp0 hp1 hprem hp12 hpFull hSym hx1)
    have hm := TM2Lin.mem_add ha hb
    convert hm using 1; ext tδ t; simp only [Nat.sub_zero]; push_cast; ring
  have ht2 : (if 2 ≤ n then
      ((acc.getD 1 TM2Lin.zero).smulTM2 S hDI
        (diagODER2TM2 S hDI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))) twoC2 c4)).add
      (((acc.getD 1 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2 S hDI
        ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))).mulF S hDI
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2)))).sub (TM2.ofInt S 1)).smulInt 16))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 2 ≤ n then (diagODER2 (ΔFun t + (n : ℝ) - 2) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) *
          ((ΔFun t + (n : ℝ) - 2) ^ 2 - 1)) * cFun tδ t (n - 2) else 0) := by
    split_ifs with h2
    · have hr2 := hsh 2
      have hq2 := TM2.mem_smulInt 16
        (TM2.mem_sub (TM2.mem_mulF hS hhD hr2 hr2) (TM2.mem_ofInt hS hD 1))
      have hx2 := hacc 1 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2 hS hhD (diagODER2TM2_mem hS hhD hr2 hc2 hc4) hx2)
        (TM2Lin.mem_smulTM2 hS hhD hq2
          (TM2Lin.mem_mulPLin hS hp0 hp1 hprem hp12 hpFull hSym hx2))
      convert hm using 1; ext tδ t
      rw [show n - 1 - 1 = n - 2 by omega]; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht3 : (if 3 ≤ n then
      ((acc.getD 2 TM2Lin.zero).smulTM2 S hDI
        (diagODER2TM2 S hDI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))) twoC2 c4).neg).add
      (((acc.getD 2 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2 S hDI
        (((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))).mulF S hDI
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3)))).sub
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3)))).add (TM2.ofInt S 2)).smulInt (-32)))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 3 ≤ n then (-diagODER2 (ΔFun t + (n : ℝ) - 3) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) - 32 * (-((δ0 + tδ) ^ 2 / 4)) *
          ((ΔFun t + (n : ℝ) - 3) ^ 2 - (ΔFun t + (n : ℝ) - 3) + 2)) *
            cFun tδ t (n - 3) else 0) := by
    split_ifs with h3
    · have hr3 := hsh 3
      have hq3 := TM2.mem_smulInt (-32)
        (TM2.mem_add (TM2.mem_sub (TM2.mem_mulF hS hhD hr3 hr3) hr3) (TM2.mem_ofInt hS hD 2))
      have hx3 := hacc 2 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2 hS hhD (TM2.mem_neg (diagODER2TM2_mem hS hhD hr3 hc2 hc4)) hx3)
        (TM2Lin.mem_smulTM2 hS hhD hq3 (TM2Lin.mem_mulPLin hS hp0 hp1 hprem hp12 hpFull hSym hx3))
      convert hm using 1; ext tδ t
      rw [show n - 1 - 2 = n - 3 by omega]; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht4 : (if 4 ≤ n then
      ((acc.getD 3 TM2Lin.zero).smulTM2 S hDI
        (diagODER2TM2 S hDI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).neg twoC2 c4).neg).add
      (((acc.getD 3 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2 S hDI
        (((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).mulF S hDI
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4)))).add
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4)))).add (TM2.ofInt S 2)).smulInt (-32)))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 4 ≤ n then (-diagODER2 (-(ΔFun t + (n : ℝ) - 4)) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) - 32 * (-((δ0 + tδ) ^ 2 / 4)) *
          ((ΔFun t + (n : ℝ) - 4) ^ 2 + (ΔFun t + (n : ℝ) - 4) + 2)) *
            cFun tδ t (n - 4) else 0) := by
    split_ifs with h4
    · have hr4 := hsh 4
      have hr4n := hshNeg 4
      have hq4 := TM2.mem_smulInt (-32)
        (TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hhD hr4 hr4) hr4) (TM2.mem_ofInt hS hD 2))
      have hx4 := hacc 3 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2 hS hhD (TM2.mem_neg (diagODER2TM2_mem hS hhD hr4n hc2 hc4)) hx4)
        (TM2Lin.mem_smulTM2 hS hhD hq4 (TM2Lin.mem_mulPLin hS hp0 hp1 hprem hp12 hpFull hSym hx4))
      convert hm using 1; ext tδ t
      rw [show n - 1 - 3 = n - 4 by omega]; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht5 : (if 5 ≤ n then
      ((acc.getD 4 TM2Lin.zero).smulTM2 S hDI
        (diagODER2TM2 S hDI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).neg twoC2 c4)).add
      (((acc.getD 4 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2 S hDI
        ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).mulF S hDI
          (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5)))).sub (TM2.ofInt S 1)).smulInt 16))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 5 ≤ n then (diagODER2 (-(ΔFun t + (n : ℝ) - 5)) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) *
          ((ΔFun t + (n : ℝ) - 5) ^ 2 - 1)) * cFun tδ t (n - 5) else 0) := by
    split_ifs with h5
    · have hr5 := hsh 5
      have hr5n := hshNeg 5
      have hq5 := TM2.mem_smulInt 16
        (TM2.mem_sub (TM2.mem_mulF hS hhD hr5 hr5) (TM2.mem_ofInt hS hD 1))
      have hx5 := hacc 4 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2 hS hhD (diagODER2TM2_mem hS hhD hr5n hc2 hc4) hx5)
        (TM2Lin.mem_smulTM2 hS hhD hq5 (TM2Lin.mem_mulPLin hS hp0 hp1 hprem hp12 hpFull hSym hx5))
      convert hm using 1; ext tδ t
      rw [show n - 1 - 4 = n - 5 by omega]; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht6 : (if 6 ≤ n then
      ((acc.getD 5 TM2Lin.zero).smulTM2 S hDI
        (diagODER0TM2 S hDI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).neg twoC2 c4).neg).add
      (((acc.getD 5 TM2Lin.zero).mulPLin S p0I p1I premI p1hδ2 pFullI hδSym).smulTM2 S hDI
        ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).add (TM2.ofInt S 1)).mulF S hDI
          ((ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).add (TM2.ofInt S 1))).smulInt 16))
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 6 ≤ n then (-diagODER0 (-(ΔFun t + (n : ℝ) - 6)) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) *
          (ΔFun t + (n : ℝ) - 6 + 1) ^ 2) * cFun tδ t (n - 6) else 0) := by
    split_ifs with h6
    · have hr6 := hsh 6
      have hr6n := hshNeg 6
      have hr6p1 := TM2.mem_add hr6 (TM2.mem_ofInt hS hD 1)
      have hq6 := TM2.mem_smulInt 16 (TM2.mem_mulF hS hhD hr6p1 hr6p1)
      have hx6 := hacc 5 (by omega) (by omega)
      have hm := TM2Lin.mem_add
        (TM2Lin.mem_smulTM2 hS hhD (TM2.mem_neg (diagODER0TM2_mem hS hhD hr6n hc2 hc4)) hx6)
        (TM2Lin.mem_smulTM2 hS hhD hq6 (TM2Lin.mem_mulPLin hS hp0 hp1 hprem hp12 hpFull hSym hx6))
      convert hm using 1; ext tδ t
      rw [show n - 1 - 5 = n - 6 by omega]; push_cast; ring
    · exact TM2Lin.mem_zero S hδ hD
  have ht7 : (if 7 ≤ n then
      (acc.getD 6 TM2Lin.zero).smulTM2 S hDI
        (diagODER0TM2 S hDI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 7))).neg twoC2 c4)
      else TM2Lin.zero).Mem S hδ hD
      (fun tδ t => if 7 ≤ n then diagODER0 (-(ΔFun t + (n : ℝ) - 7)) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) * cFun tδ t (n - 7) else 0) := by
    split_ifs with h7
    · have hm := TM2Lin.mem_smulTM2 hS hhD (diagODER0TM2_mem hS hhD (hshNeg 7) hc2 hc4)
        (hacc 6 (by omega) (by omega))
      have heq : (fun tδ t => diagODER0 (-(ΔFun t + (n : ℝ) - 7)) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) * cFun tδ t (n - 7)) =
          (fun tδ t => diagODER0 (-(ΔFun t + (n : ℝ) - 7)) (diagODEC2 (ΔFun t) ℓ)
            (diagODEC4 (ΔFun t) ℓ) * cFun tδ t (n - 1 - 6)) := by
        ext tδ t; rw [show n - 1 - 6 = n - 7 by omega]
      rw [heq]; exact hm
    · exact TM2Lin.mem_zero S hδ hD
  have hsum := TM2Lin.mem_add (TM2Lin.mem_add (TM2Lin.mem_add (TM2Lin.mem_add (TM2Lin.mem_add
    (TM2Lin.mem_add ht1 ht2) ht3) ht4) ht5) ht6) ht7
  have hsum_eq : (fun tδ t => oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4)) (cFun tδ t) n) =
      (fun tδ t =>
        (-diagODER0 (ΔFun t + (n : ℝ) - 1) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) +
          16 * (-((δ0 + tδ) ^ 2 / 4)) * (ΔFun t + (n : ℝ) - 1 - 1) ^ 2) * cFun tδ t (n - 1) +
        (if 2 ≤ n then (diagODER2 (ΔFun t + (n : ℝ) - 2) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) *
            ((ΔFun t + (n : ℝ) - 2) ^ 2 - 1)) * cFun tδ t (n - 2) else 0) +
        (if 3 ≤ n then (-diagODER2 (ΔFun t + (n : ℝ) - 3) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) - 32 * (-((δ0 + tδ) ^ 2 / 4)) *
            ((ΔFun t + (n : ℝ) - 3) ^ 2 - (ΔFun t + (n : ℝ) - 3) + 2)) *
              cFun tδ t (n - 3) else 0) +
        (if 4 ≤ n then (-diagODER2 (-(ΔFun t + (n : ℝ) - 4)) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) - 32 * (-((δ0 + tδ) ^ 2 / 4)) *
            ((ΔFun t + (n : ℝ) - 4) ^ 2 + (ΔFun t + (n : ℝ) - 4) + 2)) *
              cFun tδ t (n - 4) else 0) +
        (if 5 ≤ n then (diagODER2 (-(ΔFun t + (n : ℝ) - 5)) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) *
            ((ΔFun t + (n : ℝ) - 5) ^ 2 - 1)) * cFun tδ t (n - 5) else 0) +
        (if 6 ≤ n then (-diagODER0 (-(ΔFun t + (n : ℝ) - 6)) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) + 16 * (-((δ0 + tδ) ^ 2 / 4)) *
            (ΔFun t + (n : ℝ) - 6 + 1) ^ 2) * cFun tδ t (n - 6) else 0) +
        (if 7 ≤ n then diagODER0 (-(ΔFun t + (n : ℝ) - 7)) (diagODEC2 (ΔFun t) ℓ)
          (diagODEC4 (ΔFun t) ℓ) * cFun tδ t (n - 7) else 0)) := by
    ext tδ t
    unfold oddRpDiagODERHS oddRpDiagODERHSFrom diagODER4 diagODER6 diagODER2 diagODER0
    dsimp only
    split_ifs <;> ring
  rw [hsum_eq]; exact hsum

/-- Tail-recursive `TM2Lin` odd diagonal ODE solver (`O(K)` steps). -/
def oddRpDiagODECoeffsTM2Lin_go (S : ℕ) (hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (ℓ K : ℕ) : ℕ → List TM2Lin → List TM2Lin × Bool
  | 0, acc => (acc.reverse, true)
  | rem + 1, acc =>
    let n := K - rem
    let rhs := oddRpDiagODERHSTM2Lin S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 n acc
    let piv := diagODEPivotTM2 S hDI ΔTM ℓ n
    match (TM2.ofInt S 1).divF S hDI piv with
    | (pivInv, ok) =>
      if !ok then ([], false)
      else
        (rhs.neg.smulTM2 S hDI pivInv).strict fun cn =>
          oddRpDiagODECoeffsTM2Lin_go S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K rem
            (cn :: acc)

/-- Computes `K` odd diagonal ODE coefficients in `TM2Lin` (`isPole = true` cancels the simple
pole at `Δ = ℓ + 1` for `ℓ ≥ 1`). -/
def oddRpDiagODECoeffsTM2Lin (S : ℕ) (hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (ℓ K : ℕ) (isPole : Bool) : List TM2Lin × Bool :=
  if isPole then
    match K with
    | 0 => ([], true)
    | 1 => ([TM2Lin.const (ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))], true)
    | K' + 2 =>
      let u0 := TM2Lin.const (ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))
      let num1 := (ΔTM.sub (TM2.ofInt S 1)).smulInt (-8)
      let den1 := ΔTM.add (TM2.ofInt S (ℓ : ℤ))
      match num1.divF S hDI den1 with
      | (f1, ok1) =>
        if !ok1 then ([], false)
        else
          let u1 : TM2Lin := ⟨f1.smulIF S p0I, f1.smulIF S p1I, f1.smulIF S premI⟩
          u1.strict fun u1' =>
            oddRpDiagODECoeffsTM2Lin_go S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ
              (K' + 1) K' [u1', u0]
  else
    match K with
    | 0 => ([], true)
    | K' + 1 =>
      oddRpDiagODECoeffsTM2Lin_go S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K' K'
        [TM2Lin.const (TM2.ofInt S 1)]

private theorem oddRpDiagODECoeffsTM2Lin_go_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval} (hhD : hDI.Mem S hD)
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K n0 : ℕ) (hn0 : 1 ≤ n0)
    (cFun : ℝ → ℝ → ℕ → ℝ)
    (hstep : ∀ tδ t n, n0 ≤ n →
      cFun tδ t n =
        -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4)) (cFun tδ t) n /
          diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ))
    (hΔ : ΔTM.Mem S hD ΔFun)
    (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ)) :
    ∀ (rem : ℕ), rem ≤ K → n0 ≤ K - rem + 1 →
      ∀ (acc : List TM2Lin), acc.length = K - rem + 1 →
      (∀ i < acc.length,
        (acc.getD i TM2Lin.zero).Mem S hδ hD (fun tδ t => cFun tδ t (K - rem - i))) →
      (oddRpDiagODECoeffsTM2Lin_go S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K rem
        acc).2 = true →
      (oddRpDiagODECoeffsTM2Lin_go S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K rem
        acc).1.length = K + 1 ∧
      ∀ k < K + 1,
        ((oddRpDiagODECoeffsTM2Lin_go S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K rem
          acc).1.getD k TM2Lin.zero).Mem S hδ hD (fun tδ t => cFun tδ t k) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ acc hlen hmem _
    simp only [oddRpDiagODECoeffsTM2Lin_go, Nat.sub_zero] at hlen hmem ⊢
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    have hlt : k < acc.reverse.length := by simp [hlen, hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_reverse]
    have hi : acc.length - 1 - k < acc.length := by omega
    have h := hmem (acc.length - 1 - k) hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    have hidx : K - (acc.length - 1 - k) = k := by omega
    simpa [hidx] using h
  | succ rem ih =>
    intro hle hge acc hlen hmem hok
    unfold oddRpDiagODECoeffsTM2Lin_go at hok ⊢
    dsimp only at hok ⊢
    set n := K - rem
    have hn_ge : n0 ≤ n := by omega
    have hn1 : 1 ≤ n := le_trans hn0 hn_ge
    have hacc : ∀ i < 7, i < n →
        (acc.getD i TM2Lin.zero).Mem S hδ hD (fun tδ t => cFun tδ t (n - 1 - i)) := by
      intro i _ hin
      have hi : i < acc.length := by omega
      have h := hmem i hi
      have heq : K - (rem + 1) - i = n - 1 - i := by omega
      rwa [heq] at h
    have hrhs := oddRpDiagODERHSTM2Lin_mem hS hhD hp0 hp1 hprem hp12 hpFull hSym hn1 hΔ hc2 hc4 hacc
    have hpiv := diagODEPivotTM2_mem hS hhD hΔ ℓ n
    cases hdiv : (TM2.ofInt S 1).divF S hDI (diagODEPivotTM2 S hDI ΔTM ℓ n) with
    | mk pivInv ok =>
      rw [hdiv] at hok
      dsimp only at hok ⊢
      cases ok
      · simp at hok
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TM2Lin.strict_eq] at hok ⊢
        have hpivInv : pivInv.Mem S hD (fun t =>
            1 / diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ)) := by
          have hm := TM2.mem_divF hS hhD (TM2.mem_ofInt hS hD 1) hpiv (by rw [hdiv])
          rw [hdiv] at hm
          have heq : (fun t => 1 / diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ)
              (diagODEC4 (ΔFun t) ℓ)) =
              (fun t => ((1 : ℤ) : ℝ) / diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ)
                (diagODEC4 (ΔFun t) ℓ)) := by ext t; push_cast; rfl
          rw [heq]; exact hm
        have hcn : ((oddRpDiagODERHSTM2Lin S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 n
            acc).neg.smulTM2 S hDI pivInv).Mem S hδ hD (fun tδ t => cFun tδ t n) := by
          have hm := TM2Lin.mem_smulTM2 hS hhD hpivInv (TM2Lin.mem_neg hrhs)
          have heq : (fun tδ t => cFun tδ t n) =
              (fun tδ t => 1 / diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ)
                (diagODEC4 (ΔFun t) ℓ) *
                -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4)) (cFun tδ t) n) := by
            ext tδ t; rw [hstep tδ t n hn_ge]; ring
          rw [heq]; exact hm
        refine ih (by omega) (by omega) _ (by simp [hlen]; omega) ?_ hok
        intro i hi
        cases i with
        | zero => simpa [n] using hcn
        | succ j =>
          have hj := hmem j (by simp at hi; omega)
          have hid : K - (rem + 1) - j = K - rem - (j + 1) := by omega
          rw [hid] at hj
          simpa using hj

theorem oddRpDiagODECoeffsTM2Lin_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval} (hhD : hDI.Mem S hD)
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K : ℕ)
    (hΔ : ΔTM.Mem S hD ΔFun)
    (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    (hok : (oddRpDiagODECoeffsTM2Lin S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K
      false).2 = true) :
    ∀ k < K, ((oddRpDiagODECoeffsTM2Lin S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K
      false).1.getD k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ) k) := by
  unfold oddRpDiagODECoeffsTM2Lin at hok ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K' =>
    have hstep : ∀ tδ t n, 1 ≤ n →
        oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ) n =
        -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4))
          (oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ)) n /
          diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
      intro tδ t n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact oddRpDiagODECoeff_succ (ΔFun t) ℓ (δ0 + tδ) m
    have h0 : ∀ i < ([TM2Lin.const (TM2.ofInt S 1)] : List TM2Lin).length,
        (([TM2Lin.const (TM2.ofInt S 1)] : List TM2Lin).getD i TM2Lin.zero).Mem S hδ hD
          (fun tδ t => oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ) (K' - K' - i)) := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [oddRpDiagODECoeff] using TM2Lin.mem_const (hδ := hδ) (TM2.mem_ofInt hS hD 1)
    have hres := oddRpDiagODECoeffsTM2Lin_go_mem hS hhD hp0 hp1 hprem hp12 hpFull hSym ℓ K' 1
      le_rfl (fun tδ t => oddRpDiagODECoeff (ΔFun t) ℓ (δ0 + tδ)) hstep hΔ hc2 hc4 K' le_rfl
      (by omega) [TM2Lin.const (TM2.ofInt S 1)] (by simp) h0 hok
    intro k hk; exact hres.2 k (by omega)

theorem oddRpDiagODECoeffsTM2Lin_pole_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval} (hhD : hDI.Mem S hD)
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K : ℕ)
    (hΔ : ΔTM.Mem S hD ΔFun)
    (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    (hok : (oddRpDiagODECoeffsTM2Lin S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K
      true).2 = true) :
    ∀ k < K, ((oddRpDiagODECoeffsTM2Lin S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K
      true).1.getD k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) k) := by
  unfold oddRpDiagODECoeffsTM2Lin at hok ⊢
  simp only [↓reduceIte] at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K1 =>
    cases K1 with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getD_cons_zero]
      have hu0 := TM2Lin.mem_const (hδ := hδ)
        (TM2.mem_sub hΔ (TM2.mem_ofInt hS hD ((ℓ + 1 : ℕ) : ℤ)))
      have heq : (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) 0) =
          (fun _ t => ΔFun t - (((ℓ + 1 : ℕ) : ℤ) : ℝ)) := by
        ext tδ t; unfold oddRpDiagODECoeffPole; push_cast; ring
      rw [heq]; exact hu0
    | succ K' =>
      dsimp only at hok ⊢
      cases hd : ((ΔTM.sub (TM2.ofInt S 1)).smulInt (-8)).divF S hDI
          (ΔTM.add (TM2.ofInt S (ℓ : ℤ))) with
      | mk f1 ok1 =>
        rw [hd] at hok
        dsimp only at hok ⊢
        cases ok1
        · simp at hok
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TM2Lin.strict_eq] at hok ⊢
          have hf1 : f1.Mem S hD (fun t => (-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))) := by
            have hnum := TM2.mem_smulInt (-8) (TM2.mem_sub hΔ (TM2.mem_ofInt hS hD 1))
            have hden := TM2.mem_add hΔ (TM2.mem_ofInt hS hD (ℓ : ℤ))
            have hm := TM2.mem_divF hS hhD hnum hden (by rw [hd])
            rw [hd] at hm
            have heq : (fun t => (-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))) =
                (fun t => ((-8 : ℤ) : ℝ) * (ΔFun t - ((1 : ℤ) : ℝ)) /
                  (ΔFun t + ((ℓ : ℤ) : ℝ))) := by
              ext t; push_cast; ring
            rw [heq]; exact hm
          have hu0 : (TM2Lin.const (ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))).Mem S hδ hD
              (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) 0) := by
            have hm := TM2Lin.mem_const (hδ := hδ)
              (TM2.mem_sub hΔ (TM2.mem_ofInt hS hD ((ℓ + 1 : ℕ) : ℤ)))
            have heq : (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) 0) =
                (fun _ t => ΔFun t - (((ℓ + 1 : ℕ) : ℤ) : ℝ)) := by
              ext tδ t; unfold oddRpDiagODECoeffPole; push_cast; ring
            rw [heq]; exact hm
          have hu1 : (TM2Lin.mk (f1.smulIF S p0I) (f1.smulIF S p1I) (f1.smulIF S premI)).Mem S
              hδ hD (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) 1) := by
            refine ⟨fun t => -(δ0 ^ 2 / 4) * ((-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))),
              fun t => -(δ0 / 2) * ((-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))),
              TM2.mem_smulIF hS hp0 hf1, TM2.mem_smulIF hS hp1 hf1, fun tδ h0 h1 => ?_⟩
            have hm := TM2.mem_smulIF hS (hprem tδ h0 h1) hf1
            have heq : (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) 1 -
                (-(δ0 ^ 2 / 4) * ((-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))) +
                  tδ * (-(δ0 / 2) * ((-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ)))))) =
                (fun t => -(tδ ^ 2 / 4) * ((-8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ)))) := by
              ext t; unfold oddRpDiagODECoeffPole; ring
            rw [heq]; exact hm
          have hstep : ∀ tδ t n, 2 ≤ n →
              oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) n =
              -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4))
                (oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ)) n /
                diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
            intro tδ t n hn
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            exact oddRpDiagODECoeffPole_add_two (ΔFun t) ℓ (δ0 + tδ) m
          have h0 : ∀ i < ([TM2Lin.mk (f1.smulIF S p0I) (f1.smulIF S p1I) (f1.smulIF S premI),
                TM2Lin.const (ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))] : List TM2Lin).length,
              (([TM2Lin.mk (f1.smulIF S p0I) (f1.smulIF S p1I) (f1.smulIF S premI),
                TM2Lin.const (ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))] : List TM2Lin).getD i
                  TM2Lin.zero).Mem S hδ hD
                (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ) (K' + 1 - K' - i)) := by
            intro i hi
            have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases hi2 with rfl | rfl
            · have : K' + 1 - K' - 0 = 1 := by omega
              rw [this]; simpa using hu1
            · have : K' + 1 - K' - 1 = 0 := by omega
              rw [this]; simpa using hu0
          have hres := oddRpDiagODECoeffsTM2Lin_go_mem hS hhD hp0 hp1 hprem hp12 hpFull hSym ℓ
            (K' + 1) 2 (by omega) (fun tδ t => oddRpDiagODECoeffPole (ΔFun t) ℓ (δ0 + tδ)) hstep
            hΔ hc2 hc4 K' (by omega) (by omega) _ (by simp) h0 hok
          intro k hk; exact hres.2 k (by omega)

/-- Homogeneous `U`-branch of the pole-cancelled odd radial ODE (`u_0 = 1, u_1 = 0`). -/
noncomputable def oddRpDiagODECoeffPoleU (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 =>
    let rhs := oddRpDiagODERHSFrom Δ ℓ (-(δ ^ 2 / 4)) (n + 2)
      (oddRpDiagODECoeffPoleU Δ ℓ δ (n + 1))
      (oddRpDiagODECoeffPoleU Δ ℓ δ n)
      (oddRpDiagODECoeffPoleU Δ ℓ δ (n - 1))
      (oddRpDiagODECoeffPoleU Δ ℓ δ (n - 2))
      (oddRpDiagODECoeffPoleU Δ ℓ δ (n - 3))
      (oddRpDiagODECoeffPoleU Δ ℓ δ (n - 4))
      (oddRpDiagODECoeffPoleU Δ ℓ δ (n - 5))
    (-rhs) / diagODER0 (Δ + ((n + 2 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ)

/-- Homogeneous `V`-branch of the pole-cancelled odd radial ODE
(`v_0 = 0, v_1 = 8(Δ - 1)/(Δ + ℓ)`). -/
noncomputable def oddRpDiagODECoeffPoleV (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 8 * (Δ - 1) / (Δ + (ℓ : ℝ))
  | n + 2 =>
    let rhs := oddRpDiagODERHSFrom Δ ℓ (-(δ ^ 2 / 4)) (n + 2)
      (oddRpDiagODECoeffPoleV Δ ℓ δ (n + 1))
      (oddRpDiagODECoeffPoleV Δ ℓ δ n)
      (oddRpDiagODECoeffPoleV Δ ℓ δ (n - 1))
      (oddRpDiagODECoeffPoleV Δ ℓ δ (n - 2))
      (oddRpDiagODECoeffPoleV Δ ℓ δ (n - 3))
      (oddRpDiagODECoeffPoleV Δ ℓ δ (n - 4))
      (oddRpDiagODECoeffPoleV Δ ℓ δ (n - 5))
    (-rhs) / diagODER0 (Δ + ((n + 2 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ)

private theorem oddRpDiagODECoeffPoleU_add_two (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (n : ℕ) :
    oddRpDiagODECoeffPoleU Δ ℓ δ (n + 2) =
      -oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeffPoleU Δ ℓ δ) (n + 2) /
        diagODER0 (Δ + ((n + 2 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) := by
  unfold oddRpDiagODECoeffPoleU oddRpDiagODERHS
  have h1 : n + 2 - 1 = n + 1 := by omega
  have h2 : n + 2 - 2 = n := by omega
  have h3 : n + 2 - 3 = n - 1 := by omega
  have h4 : n + 2 - 4 = n - 2 := by omega
  have h5 : n + 2 - 5 = n - 3 := by omega
  have h6 : n + 2 - 6 = n - 4 := by omega
  have h7 : n + 2 - 7 = n - 5 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem oddRpDiagODECoeffPoleV_add_two (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (n : ℕ) :
    oddRpDiagODECoeffPoleV Δ ℓ δ (n + 2) =
      -oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeffPoleV Δ ℓ δ) (n + 2) /
        diagODER0 (Δ + ((n + 2 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) := by
  unfold oddRpDiagODECoeffPoleV oddRpDiagODERHS
  have h1 : n + 2 - 1 = n + 1 := by omega
  have h2 : n + 2 - 2 = n := by omega
  have h3 : n + 2 - 3 = n - 1 := by omega
  have h4 : n + 2 - 4 = n - 2 := by omega
  have h5 : n + 2 - 5 = n - 3 := by omega
  have h6 : n + 2 - 6 = n - 4 := by omega
  have h7 : n + 2 - 7 = n - 5 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem oddRpDiagODERHSFrom_linear (Δ : ℝ) (ℓ : ℕ) (P a b : ℝ) (n : ℕ)
    (u1 u2 u3 u4 u5 u6 u7 v1 v2 v3 v4 v5 v6 v7 : ℝ) :
    oddRpDiagODERHSFrom Δ ℓ P n (a * u1 + b * v1) (a * u2 + b * v2) (a * u3 + b * v3)
      (a * u4 + b * v4) (a * u5 + b * v5) (a * u6 + b * v6) (a * u7 + b * v7) =
    a * oddRpDiagODERHSFrom Δ ℓ P n u1 u2 u3 u4 u5 u6 u7 +
    b * oddRpDiagODERHSFrom Δ ℓ P n v1 v2 v3 v4 v5 v6 v7 := by
  unfold oddRpDiagODERHSFrom
  dsimp only
  have hlin : ∀ (p : Prop) [Decidable p] (c u v : ℝ),
      (if p then c * (a * u + b * v) else 0) =
        a * (if p then c * u else 0) + b * (if p then c * v else 0) := by
    intro p _ c u v; split_ifs <;> ring
  rw [hlin (2 ≤ n), hlin (3 ≤ n), hlin (4 ≤ n), hlin (5 ≤ n), hlin (6 ≤ n), hlin (7 ≤ n)]
  ring

/-- Exact `(U, V)` linear decomposition of the pole-cancelled odd radial ODE coefficients:
`c_j^{pole} = (Δ - (ℓ + 1)) · U_j + (δ² / 4) · V_j` for all `j : ℕ`. -/
theorem oddRpDiagODECoeffPole_eq_UV (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (j : ℕ) :
    oddRpDiagODECoeffPole Δ ℓ δ j =
      (Δ - ((ℓ : ℝ) + 1)) * oddRpDiagODECoeffPoleU Δ ℓ δ j +
      (δ ^ 2 / 4) * oddRpDiagODECoeffPoleV Δ ℓ δ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 =>
      unfold oddRpDiagODECoeffPole oddRpDiagODECoeffPoleU oddRpDiagODECoeffPoleV; ring
    | 1 =>
      unfold oddRpDiagODECoeffPole oddRpDiagODECoeffPoleU oddRpDiagODECoeffPoleV; ring
    | n + 2 =>
      rw [oddRpDiagODECoeffPole_add_two, oddRpDiagODECoeffPoleU_add_two,
        oddRpDiagODECoeffPoleV_add_two]
      unfold oddRpDiagODERHS
      have h1 : n + 2 - 1 = n + 1 := by omega
      have h2 : n + 2 - 2 = n := by omega
      have h3 : n + 2 - 3 = n - 1 := by omega
      have h4 : n + 2 - 4 = n - 2 := by omega
      have h5 : n + 2 - 5 = n - 3 := by omega
      have h6 : n + 2 - 6 = n - 4 := by omega
      have h7 : n + 2 - 7 = n - 5 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7]
      rw [ih (n + 1) (by omega), ih n (by omega), ih (n - 1) (by omega), ih (n - 2) (by omega),
        ih (n - 3) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
      rw [oddRpDiagODERHSFrom_linear]
      ring

/-- Computes `K` coefficients of `oddRpDiagODECoeffPoleU` in `TM2Lin`. -/
def oddRpDiagODECoeffsTM2LinU (S : ℕ) (hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (ℓ K : ℕ) : List TM2Lin × Bool :=
  match K with
  | 0 => ([], true)
  | 1 => ([TM2Lin.const (TM2.ofInt S 1)], true)
  | K' + 2 =>
    oddRpDiagODECoeffsTM2Lin_go S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ
      (K' + 1) K' [TM2Lin.zero, TM2Lin.const (TM2.ofInt S 1)]

/-- Computes `K` coefficients of `oddRpDiagODECoeffPoleV` in `TM2Lin`. -/
def oddRpDiagODECoeffsTM2LinV (S : ℕ) (hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval)
    (ΔTM twoC2 c4 : TM2) (ℓ K : ℕ) : List TM2Lin × Bool :=
  match K with
  | 0 => ([], true)
  | 1 => ([TM2Lin.zero], true)
  | K' + 2 =>
    let num1 := (ΔTM.sub (TM2.ofInt S 1)).smulInt 8
    let den1 := ΔTM.add (TM2.ofInt S (ℓ : ℤ))
    match num1.divF S hDI den1 with
    | (f1, ok1) =>
      if !ok1 then ([], false)
      else
        (TM2Lin.const f1).strict fun v1 =>
          oddRpDiagODECoeffsTM2Lin_go S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ
            (K' + 1) K' [v1, TM2Lin.zero]

private theorem oddRpDiagODECoeffsTM2LinU_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval} (hhD : hDI.Mem S hD)
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K : ℕ)
    (hΔ : ΔTM.Mem S hD ΔFun)
    (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    (hok : (oddRpDiagODECoeffsTM2LinU S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K).2 =
      true) :
    ∀ k < K,
      ((oddRpDiagODECoeffsTM2LinU S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K).1.getD
        k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ) k) := by
  unfold oddRpDiagODECoeffsTM2LinU at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K1 =>
    cases K1 with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getD_cons_zero]
      simpa [oddRpDiagODECoeffPoleU] using TM2Lin.mem_const (hδ := hδ) (TM2.mem_ofInt hS hD 1)
    | succ K' =>
      have hstep : ∀ tδ t n, 2 ≤ n →
          oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ) n =
          -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4))
            (oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ)) n /
            diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
        intro tδ t n hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        exact oddRpDiagODECoeffPoleU_add_two (ΔFun t) ℓ (δ0 + tδ) m
      have h0 : ∀ i < ([TM2Lin.zero, TM2Lin.const (TM2.ofInt S 1)] : List TM2Lin).length,
          (([TM2Lin.zero, TM2Lin.const (TM2.ofInt S 1)] : List TM2Lin).getD i
            TM2Lin.zero).Mem S hδ hD
            (fun tδ t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ) (K' + 1 - K' - i)) := by
        intro i hi
        have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases hi2 with rfl | rfl
        · have : K' + 1 - K' - 0 = 1 := by omega
          rw [this]; simpa [oddRpDiagODECoeffPoleU] using TM2Lin.mem_zero S hδ hD
        · have : K' + 1 - K' - 1 = 0 := by omega
          rw [this]
          simpa [oddRpDiagODECoeffPoleU] using
            TM2Lin.mem_const (hδ := hδ) (TM2.mem_ofInt hS hD 1)
      have hres := oddRpDiagODECoeffsTM2Lin_go_mem hS hhD hp0 hp1 hprem hp12 hpFull hSym ℓ
        (K' + 1) 2 (by omega) (fun tδ t => oddRpDiagODECoeffPoleU (ΔFun t) ℓ (δ0 + tδ)) hstep
        hΔ hc2 hc4 K' (by omega) (by omega) _ (by simp) h0 hok
      intro k hk; exact hres.2 k (by omega)

private theorem oddRpDiagODECoeffsTM2LinV_mem {S : ℕ} (hS : 0 < S) {δ0 hδ hD : ℝ}
    {hDI p0I p1I premI p1hδ2 pFullI hδSym : SInterval} (hhD : hDI.Mem S hD)
    (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2)))
    (hprem : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)))
    (hp12 : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2))
    (hpFull : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)))
    (hSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K : ℕ)
    (hΔ : ΔTM.Mem S hD ΔFun)
    (hc2 : twoC2.Mem S hD (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S hD (fun t => diagODEC4 (ΔFun t) ℓ))
    (hok : (oddRpDiagODECoeffsTM2LinV S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K).2 =
      true) :
    ∀ k < K,
      ((oddRpDiagODECoeffsTM2LinV S hDI p0I p1I premI p1hδ2 pFullI hδSym ΔTM twoC2 c4 ℓ K).1.getD
        k TM2Lin.zero).Mem S hδ hD
      (fun tδ t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ) k) := by
  unfold oddRpDiagODECoeffsTM2LinV at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K1 =>
    cases K1 with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getD_cons_zero]
      simpa [oddRpDiagODECoeffPoleV] using TM2Lin.mem_zero S hδ hD
    | succ K' =>
      dsimp only at hok ⊢
      cases hd : ((ΔTM.sub (TM2.ofInt S 1)).smulInt 8).divF S hDI
          (ΔTM.add (TM2.ofInt S (ℓ : ℤ))) with
      | mk f1 ok1 =>
        rw [hd] at hok
        dsimp only at hok ⊢
        cases ok1
        · simp at hok
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TM2Lin.strict_eq] at hok ⊢
          have hf1 : f1.Mem S hD (fun t => (8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))) := by
            have hnum := TM2.mem_smulInt 8 (TM2.mem_sub hΔ (TM2.mem_ofInt hS hD 1))
            have hden := TM2.mem_add hΔ (TM2.mem_ofInt hS hD (ℓ : ℤ))
            have hm := TM2.mem_divF hS hhD hnum hden (by rw [hd])
            rw [hd] at hm
            have heq : (fun t => (8 * (ΔFun t - 1)) / (ΔFun t + (ℓ : ℝ))) =
                (fun t => ((8 : ℤ) : ℝ) * (ΔFun t - ((1 : ℤ) : ℝ)) /
                  (ΔFun t + ((ℓ : ℤ) : ℝ))) := by
              ext t; push_cast; ring
            rw [heq]; exact hm
          have hstep : ∀ tδ t n, 2 ≤ n →
              oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ) n =
              -oddRpDiagODERHS (ΔFun t) ℓ (-((δ0 + tδ) ^ 2 / 4))
                (oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ)) n /
                diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
            intro tδ t n hn
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            exact oddRpDiagODECoeffPoleV_add_two (ΔFun t) ℓ (δ0 + tδ) m
          have h0 : ∀ i < ([TM2Lin.const f1, TM2Lin.zero] : List TM2Lin).length,
              (([TM2Lin.const f1, TM2Lin.zero] : List TM2Lin).getD i TM2Lin.zero).Mem S hδ hD
                (fun tδ t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ) (K' + 1 - K' - i)) := by
            intro i hi
            have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases hi2 with rfl | rfl
            · have : K' + 1 - K' - 0 = 1 := by omega
              rw [this]; simpa [oddRpDiagODECoeffPoleV] using TM2Lin.mem_const (hδ := hδ) hf1
            · have : K' + 1 - K' - 1 = 0 := by omega
              rw [this]; simpa [oddRpDiagODECoeffPoleV] using TM2Lin.mem_zero S hδ hD
          have hres := oddRpDiagODECoeffsTM2Lin_go_mem hS hhD hp0 hp1 hprem hp12 hpFull hSym ℓ
            (K' + 1) 2 (by omega) (fun tδ t => oddRpDiagODECoeffPoleV (ΔFun t) ℓ (δ0 + tδ)) hstep
            hΔ hc2 hc4 K' (by omega) (by omega) _ (by simp) h0 hok
          intro k hk; exact hres.2 k (by omega)

/-- Multiplies every `(ts, te)` component of a `TM2Quad2` by a `TM2` scalar `M` in `t`. -/
def TM2Quad2.smulTM2 (S : ℕ) (hDI : SInterval) (M : TM2) (A : TM2Quad2) : TM2Quad2 :=
  M.strict fun M => A.strict fun A =>
    ⟨M.mulF S hDI A.c0, M.mulF S hDI A.cs, M.mulF S hDI A.ce,
     M.mulF S hDI A.css, M.mulF S hDI A.cse, M.mulF S hDI A.cee, M.mulF S hDI A.rem⟩

private theorem TM2Quad2.mem_smulTM2 {S : ℕ} (hS : 0 < S) {hs he hD : ℝ} {hDI : SInterval}
    (hhD : hDI.Mem S hD) {M : TM2} {mF : ℝ → ℝ} (hM : M.Mem S hD mF)
    {A : TM2Quad2} {f : ℝ → ℝ → ℝ → ℝ} (hA : A.Mem S hs he hD f) :
    (A.smulTM2 S hDI M).Mem S hs he hD (fun ts te t => mF t * f ts te t) := by
  unfold TM2Quad2.smulTM2; simp only [TM2.strict_eq, TM2Quad2.strict_eq]
  rcases hA with ⟨a0, as, ae, ass, ase, aee, h0, hs', he', hss, hse, hee, hr⟩
  refine ⟨fun t => mF t * a0 t, fun t => mF t * as t, fun t => mF t * ae t,
    fun t => mF t * ass t, fun t => mF t * ase t, fun t => mF t * aee t,
    TM2.mem_mulF hS hhD hM h0, TM2.mem_mulF hS hhD hM hs', TM2.mem_mulF hS hhD hM he',
    TM2.mem_mulF hS hhD hM hss, TM2.mem_mulF hS hhD hM hse, TM2.mem_mulF hS hhD hM hee,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hm := TM2.mem_mulF hS hhD hM (hr ts te hts0 hts1 hte0 hte1)
  convert hm using 1; ext t; ring

/-- Exact zero-remainder `TM2Quad2` enclosing `(δ0 + te - ts)² / 4`. -/
def qDel2TM2Quad2 (S : ℕ) (p0I p1I : SInterval) : TM2Quad2 :=
  ⟨TM2.const p0I.neg, TM2.const p1I, TM2.const p1I.neg,
   TM2.const (SInterval.ofRat S 1 4), TM2.const (SInterval.ofRat S (-1) 2),
   TM2.const (SInterval.ofRat S 1 4), TM2.zero⟩

private theorem qDel2TM2Quad2_mem {S : ℕ} (hS : 0 < S) {hs he hD δ0 : ℝ}
    {p0I p1I : SInterval} (hp0 : p0I.Mem S (-(δ0 ^ 2 / 4))) (hp1 : p1I.Mem S (-(δ0 / 2))) :
    (qDel2TM2Quad2 S p0I p1I).Mem S hs he hD (fun ts te _ => (δ0 + (te - ts)) ^ 2 / 4) := by
  unfold qDel2TM2Quad2
  have hc0 : p0I.neg.Mem S (δ0 ^ 2 / 4) := by
    simpa using SInterval.mem_neg hp0
  have hce : p1I.neg.Mem S (δ0 / 2) := by
    simpa using SInterval.mem_neg hp1
  have hq : (SInterval.ofRat S 1 4).Mem S ((1 : ℝ) / 4) := by
    simpa using SInterval.mem_ofRat hS 1 (by decide : 0 < 4)
  have hh : (SInterval.ofRat S (-1) 2).Mem S (-(1 : ℝ) / 2) := by
    simpa using SInterval.mem_ofRat hS (-1) (by decide : 0 < 2)
  refine ⟨fun _ => δ0 ^ 2 / 4, fun _ => -(δ0 / 2), fun _ => δ0 / 2,
    fun _ => 1 / 4, fun _ => -1 / 2, fun _ => 1 / 4,
    TM2.mem_const hD hc0, TM2.mem_const hD hp1, TM2.mem_const hD hce,
    TM2.mem_const hD hq, TM2.mem_const hD hh, TM2.mem_const hD hq,
    fun ts te _ _ _ _ => ?_⟩
  have hz := TM2.mem_zero S hD
  convert hz using 1; ext t; ring

/-- Multiplies a `TM2Lin` (in `tδ = te - ts`) by a `TM2Quad2` (in `(ts, te)`), yielding a
`TM2Quad2`. -/
def tm2LinMulQuad2 (S : ℕ) (hDI hsSym heSym hs2I hseSym he2I hδSym : SInterval)
    (W : TM2Lin) (V : TM2Quad2) : TM2Quad2 :=
  W.strict fun W => V.strict fun V =>
    let m (x y : TM2) : TM2 := x.mulF S hDI y
    let c0 := m W.a0 V.c0
    let cs := (m W.a0 V.cs).sub (m W.a1 V.c0)
    let ce := (m W.a0 V.ce).add (m W.a1 V.c0)
    let css := (m W.a0 V.css).sub (m W.a1 V.cs)
    let cse := (m W.a0 V.cse).add (m W.a1 (V.cs.sub V.ce))
    let cee := (m W.a0 V.cee).add (m W.a1 V.ce)
    (((V.css.smulIF S hs2I).add (V.cse.smulIF S hseSym)).add (V.cee.smulIF S he2I)).strict
      fun vQuad =>
      let rDeg3 := m W.a1 (vQuad.smulIF S hδSym)
      let rVr := m (W.a0.add (W.a1.smulIF S hδSym)) V.rem
      let vFull := ((((V.c0.add (V.cs.smulIF S hsSym)).add (V.ce.smulIF S heSym)).add vQuad).add
        V.rem)
      let rWr := m W.rem vFull
      (⟨c0, cs, ce, css, cse, cee, (rDeg3.add rVr).add rWr⟩ : TM2Quad2).strict fun r => r

private theorem tm2LinMulQuad2_mem {S : ℕ} (hS : 0 < S) {hs he hD : ℝ}
    {hDI hsSym heSym hs2I hseSym he2I hδSym : SInterval} (hhD : hDI.Mem S hD)
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhs2 : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2))
    (hhse : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te))
    (hhe2 : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2))
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    {W : TM2Lin} {wF : ℝ → ℝ → ℝ} (hW : W.Mem S (hs + he) hD wF)
    {V : TM2Quad2} {vF : ℝ → ℝ → ℝ → ℝ} (hV : V.Mem S hs he hD vF) :
    (tm2LinMulQuad2 S hDI hsSym heSym hs2I hseSym he2I hδSym W V).Mem S hs he hD
      (fun ts te t => wF (te - ts) t * vF ts te t) := by
  unfold tm2LinMulQuad2
  simp only [TM2.strict_eq, TM2Lin.strict_eq, TM2Quad2.strict_eq]
  rcases hW with ⟨u0, u1, hu0, hu1, hure⟩
  rcases hV with ⟨f0, fs, fe, fss, fse, fee, hf0, hfs, hfe, hfss, hfse, hfee, hfre⟩
  refine ⟨fun t => u0 t * f0 t,
    fun t => u0 t * fs t - u1 t * f0 t,
    fun t => u0 t * fe t + u1 t * f0 t,
    fun t => u0 t * fss t - u1 t * fs t,
    fun t => u0 t * fse t + u1 t * (fs t - fe t),
    fun t => u0 t * fee t + u1 t * fe t,
    TM2.mem_mulF hS hhD hu0 hf0,
    TM2.mem_sub (TM2.mem_mulF hS hhD hu0 hfs) (TM2.mem_mulF hS hhD hu1 hf0),
    TM2.mem_add (TM2.mem_mulF hS hhD hu0 hfe) (TM2.mem_mulF hS hhD hu1 hf0),
    TM2.mem_sub (TM2.mem_mulF hS hhD hu0 hfss) (TM2.mem_mulF hS hhD hu1 hfs),
    TM2.mem_add (TM2.mem_mulF hS hhD hu0 hfse) (TM2.mem_mulF hS hhD hu1 (TM2.mem_sub hfs hfe)),
    TM2.mem_add (TM2.mem_mulF hS hhD hu0 hfee) (TM2.mem_mulF hS hhD hu1 hfe),
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hδ0 : -(hs + he) ≤ te - ts := by linarith
  have hδ1 : te - ts ≤ hs + he := by linarith
  have hvQuad : (((V.css.smulIF S hs2I).add (V.cse.smulIF S hseSym)).add
      (V.cee.smulIF S he2I)).Mem S hD
      (fun t => ts ^ 2 * fss t + (ts * te) * fse t + te ^ 2 * fee t) :=
    TM2.mem_add (TM2.mem_add (TM2.mem_smulIF hS (hhs2 ts hts0 hts1) hfss)
      (TM2.mem_smulIF hS (hhse ts te hts0 hts1 hte0 hte1) hfse))
      (TM2.mem_smulIF hS (hhe2 te hte0 hte1) hfee)
  have hrDeg3 := TM2.mem_mulF hS hhD hu1 (TM2.mem_smulIF hS (hhδSym (te - ts) hδ0 hδ1) hvQuad)
  have hfr := hfre ts te hts0 hts1 hte0 hte1
  have hrVr := TM2.mem_mulF hS hhD
    (TM2.mem_add hu0 (TM2.mem_smulIF hS (hhδSym (te - ts) hδ0 hδ1) hu1)) hfr
  have hvFull : (((((V.c0.add (V.cs.smulIF S hsSym)).add (V.ce.smulIF S heSym)).add
      (((V.css.smulIF S hs2I).add (V.cse.smulIF S hseSym)).add
        (V.cee.smulIF S he2I))).add V.rem)).Mem S hD (fun t => vF ts te t) := by
    have hm := TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add hf0
      (TM2.mem_smulIF hS (hhsSym ts hts0 hts1) hfs))
      (TM2.mem_smulIF hS (hheSym te hte0 hte1) hfe)) hvQuad) hfr
    have heq : (fun t => vF ts te t) =
        (fun t => f0 t + ts * fs t + te * fe t +
          (ts ^ 2 * fss t + ts * te * fse t + te ^ 2 * fee t) +
          (vF ts te t - (f0 t + ts * fs t + te * fe t + ts ^ 2 * fss t +
            ts * te * fse t + te ^ 2 * fee t))) := by
      ext t; ring
    rw [heq]; exact hm
  have hrWr := TM2.mem_mulF hS hhD (hure (te - ts) hδ0 hδ1) hvFull
  have htot := TM2.mem_add (TM2.mem_add hrDeg3 hrVr) hrWr
  have heq2 : (fun t => wF (te - ts) t * vF ts te t -
      (u0 t * f0 t + ts * (u0 t * fs t - u1 t * f0 t) + te * (u0 t * fe t + u1 t * f0 t) +
       ts ^ 2 * (u0 t * fss t - u1 t * fs t) +
       ts * te * (u0 t * fse t + u1 t * (fs t - fe t)) +
       te ^ 2 * (u0 t * fee t + u1 t * fe t))) =
      (fun t => u1 t * ((te - ts) * (ts ^ 2 * fss t + ts * te * fse t + te ^ 2 * fee t)) +
        (u0 t + (te - ts) * u1 t) * (vF ts te t - (f0 t + ts * fs t + te * fe t +
          ts ^ 2 * fss t + ts * te * fse t + te ^ 2 * fee t)) +
        (wF (te - ts) t - (u0 t + (te - ts) * u1 t)) * vF ts te t) := by
    ext t; ring
  rw [heq2]; exact htot

/-- Evaluates a `WPolyQ2` collapsed with `cPows` at `pTM` into a `TM2Quad2`. -/
def evalCollapsedQ2TM2 (S : ℕ) (hDI : SInterval)
    (q0 qs qe qss qse qee qr : List TM2) (pTM : TM2) : TM2Quad2 :=
  pTM.strict fun pTM =>
    ⟨TM2.hornerF_fast S hDI q0 pTM, TM2.hornerF_fast S hDI qs pTM,
     TM2.hornerF_fast S hDI qe pTM, TM2.hornerF_fast S hDI qss pTM,
     TM2.hornerF_fast S hDI qse pTM, TM2.hornerF_fast S hDI qee pTM,
     TM2.hornerF_fast S hDI qr pTM⟩

private theorem evalCollapsedQ2TM2_mem {S L : ℕ} (hS : 0 < S) {hs he hD : ℝ}
    {hDI : SInterval} (hhD : hDI.Mem S hD)
    {W : WPolyQ2} {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hW : WPolyQ2Encloses S L hs he W f)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S hD cFun)
    {pTM : TM2} {pFun : ℝ → ℝ} (hp : pTM.Mem S hD pFun) :
    let cPows := TM2.powListF S hDI cTM (L / 2)
    (evalCollapsedQ2TM2 S hDI
      (W.w00.collapseWithCPows S L cPows) (W.ws.collapseWithCPows S L cPows)
      (W.we.collapseWithCPows S L cPows) (W.wss.collapseWithCPows S L cPows)
      (W.wse.collapseWithCPows S L cPows) (W.wee.collapseWithCPows S L cPows)
      (W.wrem.collapseWithCPows S L cPows) pTM).Mem S hs he hD
      (fun ts te t => f ts te (cFun t) (pFun t)) := by
  unfold evalCollapsedQ2TM2; simp only [TM2.strict_eq]
  rcases hW with ⟨g00, gs, ge, gss, gse, gee, h00, hs', he', hss, hse, hee, hrem⟩
  refine ⟨fun t => g00 (cFun t) (pFun t), fun t => gs (cFun t) (pFun t),
    fun t => ge (cFun t) (pFun t), fun t => gss (cFun t) (pFun t),
    fun t => gse (cFun t) (pFun t), fun t => gee (cFun t) (pFun t),
    h00.evalWithCPows_mem hS hhD hc hp, hs'.evalWithCPows_mem hS hhD hc hp,
    he'.evalWithCPows_mem hS hhD hc hp, hss.evalWithCPows_mem hS hhD hc hp,
    hse.evalWithCPows_mem hS hhD hc hp, hee.evalWithCPows_mem hS hhD hc hp,
    fun ts te hts0 hts1 hte0 hte1 =>
      (hrem ts te hts0 hts1 hte0 hte1).evalWithCPows_mem hS hhD hc hp⟩

/-- Sums the odd radial head `k = 0, …, K - 1` into a `TM2Quad2`. -/
def oddHeadQ2TM2_go (S : ℕ) (hDI hsSym heSym hs2I hseSym he2I hδSym : SInterval)
    (ΔTM : TM2) (ℓ : ℕ)
    (qP0 qPs qPe qPss qPse qPee qPr : List TM2)
    (qN0 qNs qNe qNss qNse qNee qNr : List TM2)
    (rhoPows : List SInterval) (cs : List TM2Lin) : ℕ → TM2Quad2 → TM2Quad2
  | 0, acc => acc
  | k' + 1, acc =>
    let w := (cs.getD k' TM2Lin.zero).smulIF S (rhoPows.getD k' SInterval.zero)
    let pTM := ΔTM.add (TM2.ofInt S (k' : ℤ))
    let v := if (ℓ + k') % 2 = 0 then
        evalCollapsedQ2TM2 S hDI qP0 qPs qPe qPss qPse qPee qPr pTM
      else
        evalCollapsedQ2TM2 S hDI qN0 qNs qNe qNss qNse qNee qNr pTM
    let term := tm2LinMulQuad2 S hDI hsSym heSym hs2I hseSym he2I hδSym w v
    (acc.add term).strict fun acc' =>
      oddHeadQ2TM2_go S hDI hsSym heSym hs2I hseSym he2I hδSym ΔTM ℓ
        qP0 qPs qPe qPss qPse qPee qPr qN0 qNs qNe qNss qNse qNee qNr rhoPows cs k' acc'

private theorem oddHeadQ2TM2_go_mem {S L : ℕ} (hS : 0 < S) {hs he hD : ℝ}
    {hDI hsSym heSym hs2I hseSym he2I hδSym : SInterval} (hhD : hDI.Mem S hD)
    (hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts)
    (hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te)
    (hhs2 : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2))
    (hhse : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te))
    (hhe2 : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2))
    (hhδSym : ∀ tδ, -(hs + he) ≤ tδ → tδ ≤ hs + he → hδSym.Mem S tδ)
    {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S hD ΔFun)
    {cTM : TM2} {cFun : ℝ → ℝ} (hc : cTM.Mem S hD cFun)
    {pPosQ2 pNegQ2 : WPolyQ2} {fPos fNeg : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hPos : WPolyQ2Encloses S L hs he pPosQ2 fPos)
    (hNeg : WPolyQ2Encloses S L hs he pNegQ2 fNeg)
    {cs : List TM2Lin} {rhoPows : List SInterval} {cCoeff : ℝ → ℝ → ℕ → ℝ} (ℓ : ℕ) :
    let cPows := TM2.powListF S hDI cTM (L / 2)
    ∀ (k : ℕ),
      (∀ j < k, (cs.getD j TM2Lin.zero).Mem S (hs + he) hD (fun tδ t => cCoeff tδ t j)) →
      (∀ j < k, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j)) →
      ∀ (acc : TM2Quad2) (g : ℝ → ℝ → ℝ → ℝ), acc.Mem S hs he hD g →
      (oddHeadQ2TM2_go S hDI hsSym heSym hs2I hseSym he2I hδSym ΔTM ℓ
        (pPosQ2.w00.collapseWithCPows S L cPows) (pPosQ2.ws.collapseWithCPows S L cPows)
        (pPosQ2.we.collapseWithCPows S L cPows) (pPosQ2.wss.collapseWithCPows S L cPows)
        (pPosQ2.wse.collapseWithCPows S L cPows) (pPosQ2.wee.collapseWithCPows S L cPows)
        (pPosQ2.wrem.collapseWithCPows S L cPows)
        (pNegQ2.w00.collapseWithCPows S L cPows) (pNegQ2.ws.collapseWithCPows S L cPows)
        (pNegQ2.we.collapseWithCPows S L cPows) (pNegQ2.wss.collapseWithCPows S L cPows)
        (pNegQ2.wse.collapseWithCPows S L cPows) (pNegQ2.wee.collapseWithCPows S L cPows)
        (pNegQ2.wrem.collapseWithCPows S L cPows)
        rhoPows cs k acc).Mem S hs he hD
        (fun ts te t => g ts te t + ∑ j ∈ Finset.range k,
          cCoeff (te - ts) t j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then fPos ts te (cFun t) (ΔFun t + (j : ℝ))
             else fNeg ts te (cFun t) (ΔFun t + (j : ℝ)))) := by
  intro cPows k
  induction k with
  | zero =>
    intro _ _ acc g hacc; simpa [oddHeadQ2TM2_go] using hacc
  | succ k' ih =>
    intro hcs hrho acc g hacc
    unfold oddHeadQ2TM2_go
    rw [TM2Quad2.strict_eq]
    have hw := TM2Lin.mem_smulIF hS (hrho k' (Nat.lt_succ_self k')) (hcs k' (Nat.lt_succ_self k'))
    have hp : (ΔTM.add (TM2.ofInt S (k' : ℤ))).Mem S hD (fun t => ΔFun t + (k' : ℝ)) := by
      simpa using TM2.mem_add hΔ (TM2.mem_ofInt hS hD (k' : ℤ))
    have hv : (if (ℓ + k') % 2 = 0 then
          evalCollapsedQ2TM2 S hDI
            (pPosQ2.w00.collapseWithCPows S L cPows) (pPosQ2.ws.collapseWithCPows S L cPows)
            (pPosQ2.we.collapseWithCPows S L cPows) (pPosQ2.wss.collapseWithCPows S L cPows)
            (pPosQ2.wse.collapseWithCPows S L cPows) (pPosQ2.wee.collapseWithCPows S L cPows)
            (pPosQ2.wrem.collapseWithCPows S L cPows) (ΔTM.add (TM2.ofInt S (k' : ℤ)))
        else
          evalCollapsedQ2TM2 S hDI
            (pNegQ2.w00.collapseWithCPows S L cPows) (pNegQ2.ws.collapseWithCPows S L cPows)
            (pNegQ2.we.collapseWithCPows S L cPows) (pNegQ2.wss.collapseWithCPows S L cPows)
            (pNegQ2.wse.collapseWithCPows S L cPows) (pNegQ2.wee.collapseWithCPows S L cPows)
            (pNegQ2.wrem.collapseWithCPows S L cPows) (ΔTM.add (TM2.ofInt S (k' : ℤ)))).Mem S
        hs he hD (fun ts te t => if (ℓ + k') % 2 = 0 then fPos ts te (cFun t) (ΔFun t + (k' : ℝ))
          else fNeg ts te (cFun t) (ΔFun t + (k' : ℝ))) := by
      by_cases hp2 : (ℓ + k') % 2 = 0
      · simp only [hp2, ↓reduceIte]; exact evalCollapsedQ2TM2_mem hS hhD hPos hc hp
      · simp only [hp2, ↓reduceIte]; exact evalCollapsedQ2TM2_mem hS hhD hNeg hc hp
    have hterm := tm2LinMulQuad2_mem hS hhD hhsSym hheSym hhs2 hhse hhe2 hhδSym hw hv
    have hacc' := TM2Quad2.mem_add hacc hterm
    have hres := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
    have heq : (fun ts te t => g ts te t + ∑ j ∈ Finset.range (k' + 1),
        cCoeff (te - ts) t j * rhoCoord (1 / 2) ^ j *
          (if (ℓ + j) % 2 = 0 then fPos ts te (cFun t) (ΔFun t + (j : ℝ))
           else fNeg ts te (cFun t) (ΔFun t + (j : ℝ)))) =
        (fun ts te t => (g ts te t + rhoCoord (1 / 2) ^ k' * cCoeff (te - ts) t k' *
          (if (ℓ + k') % 2 = 0 then fPos ts te (cFun t) (ΔFun t + (k' : ℝ))
           else fNeg ts te (cFun t) (ΔFun t + (k' : ℝ)))) +
          ∑ j ∈ Finset.range k', cCoeff (te - ts) t j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then fPos ts te (cFun t) (ΔFun t + (j : ℝ))
             else fNeg ts te (cFun t) (ΔFun t + (j : ℝ)))) := by
      ext ts te t; rw [Finset.sum_range_succ]; ring
    rw [heq]; exact hres

/-- Odd-sector continuum box checker using `TM2Lin` diagonal ODE and `WPolyQ2` contraction into
9-point Bernstein `TM2Quad2.isNonnegBern`. -/
def checkOddBoxBiQ2 (S L : ℕ) (sqrt2I : SInterval) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : OddHeadBox) : Bool :=
  decide (0 < box.DΔ) && decide (box.loN ≤ box.hiN) &&
  decide (!box.isPole || (1 ≤ ℓ && ((ℓ + 1 : ℕ) : ℤ) * (box.DΔ : ℤ) ≤ box.loN)) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).strict fun hI =>
  (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).strict fun ΔTM =>
  (casimir3dTM2F S hI ΔTM ℓ).strict fun cTM =>
  (((ΔTM.sub (TM2.ofInt S 1)).mulF S hI (ΔTM.sub (TM2.ofInt S 2))).smulInt
    ((ℓ * (ℓ + 1) : ℕ) : ℤ)).strict fun c4TM =>
  (rectMidI S sLoN sHiN Dr).strict fun sMid =>
  (rectMidI S eLoN eHiN Dr).strict fun eMid =>
  (rectHalfI S sLoN sHiN Dr).strict fun hsI =>
  (rectHalfI S eLoN eHiN Dr).strict fun heI =>
  (eMid.sub sMid).strict fun δ0I =>
  (hsI.add heI).strict fun hδI =>
  let hδSym := SInterval.mk (-hδI.hi) hδI.hi
  (SInterval.mk 0 (hδI.mulF S hδI).hi).strict fun hδ2 =>
  (((δ0I.mulF S δ0I).divNat 4).neg).strict fun p0I =>
  ((δ0I.divNat 2).neg).strict fun p1I =>
  ((hδ2.divNat 4).neg).strict fun premI =>
  (p1I.mulF S hδ2).strict fun p1hδ2 =>
  ((p0I.add (p1I.mulF S hδSym)).add premI).strict fun pFullI =>
  let hsSym := SInterval.mk (-hsI.hi) hsI.hi
  let heSym := SInterval.mk (-heI.hi) heI.hi
  (SInterval.mk 0 (hsI.mulF S hsI).hi).strict fun hs2I =>
  (SInterval.mk 0 (heI.mulF S heI).hi).strict fun he2I =>
  (SInterval.mk (-(hsI.mulF S heI).hi) (hsI.mulF S heI).hi).strict fun hseSym =>
  SInterval.strictList ((SInterval.rhoHalf S sqrt2I).powListF S box.K) fun rhoPows =>
  match oddRpDiagODECoeffsTM2Lin S hI p0I p1I premI p1hδ2 pFullI hδSym ΔTM cTM c4TM ℓ box.K
      box.isPole with
  | (cs, ok) =>
    if !ok then false
    else
      TM2Lin.strictList cs fun cs =>
      TM2.strictList (TM2.powListF S hI cTM (L / 2)) fun cPows =>
      TM2.strictList (pPosQ2.w00.collapseWithCPows S L cPows) fun qP0 =>
      TM2.strictList (pPosQ2.ws.collapseWithCPows S L cPows) fun qPs =>
      TM2.strictList (pPosQ2.we.collapseWithCPows S L cPows) fun qPe =>
      TM2.strictList (pPosQ2.wss.collapseWithCPows S L cPows) fun qPss =>
      TM2.strictList (pPosQ2.wse.collapseWithCPows S L cPows) fun qPse =>
      TM2.strictList (pPosQ2.wee.collapseWithCPows S L cPows) fun qPee =>
      TM2.strictList (pPosQ2.wrem.collapseWithCPows S L cPows) fun qPr =>
      TM2.strictList (pNegQ2.w00.collapseWithCPows S L cPows) fun qN0 =>
      TM2.strictList (pNegQ2.ws.collapseWithCPows S L cPows) fun qNs =>
      TM2.strictList (pNegQ2.we.collapseWithCPows S L cPows) fun qNe =>
      TM2.strictList (pNegQ2.wss.collapseWithCPows S L cPows) fun qNss =>
      TM2.strictList (pNegQ2.wse.collapseWithCPows S L cPows) fun qNse =>
      TM2.strictList (pNegQ2.wee.collapseWithCPows S L cPows) fun qNee =>
      TM2.strictList (pNegQ2.wrem.collapseWithCPows S L cPows) fun qNr =>
        let accQ := oddHeadQ2TM2_go S hI hsSym heSym hs2I hseSym he2I hδSym ΔTM ℓ
          qP0 qPs qPe qPss qPse qPee qPr qN0 qNs qNe qNss qNse qNee qNr rhoPows cs box.K
          TM2Quad2.zero
        if accQ.isNonnegBern S hI hsI heI then true
        else if !box.isPole then false
        else
          match oddRpDiagODECoeffsTM2LinU S hI p0I p1I premI p1hδ2 pFullI hδSym ΔTM cTM c4TM ℓ
              box.K,
            oddRpDiagODECoeffsTM2LinV S hI p0I p1I premI p1hδ2 pFullI hδSym ΔTM cTM c4TM ℓ
              box.K with
          | (us, okU), (vs, okV) =>
            if !(okU && okV) then false
            else
              TM2Lin.strictList us fun us =>
              TM2Lin.strictList vs fun vs =>
                (oddHeadQ2TM2_go S hI hsSym heSym hs2I hseSym he2I hδSym ΔTM ℓ
                  qP0 qPs qPe qPss qPse qPee qPr qN0 qNs qNe qNss qNse qNee qNr rhoPows us box.K
                  TM2Quad2.zero).strict fun accU =>
                (oddHeadQ2TM2_go S hI hsSym heSym hs2I hseSym he2I hδSym ΔTM ℓ
                  qP0 qPs qPe qPss qPse qPee qPr qN0 qNs qNe qNss qNse qNee qNr rhoPows vs box.K
                  TM2Quad2.zero).strict fun accV =>
                  (accU.isNonnegBern S hI hsI heI && accV.isNonnegBern S hI hsI heI) ||
                    ((accU.smulTM2 S hI (ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ)))).add
                      ((qDel2TM2Quad2 S p0I p1I).mulF S hI hsI heI accV)).isNonnegBern
                        S hI hsI heI

/-- Box-chain checker for a single odd spin `ℓ` using `checkOddBoxBiQ2`. -/
def checkOddSpinBoxesBiQ2 (S L : ℕ) (sqrt2I : SInterval) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ)
    (curN : ℤ) (curD : ℕ) : List OddHeadBox → Bool
  | [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkOddBoxBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr ℓ p0N Dp box &&
    checkOddSpinBoxesBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr ℓ p0N Dp
      box.hiN box.DΔ rest

/-- All-odd-spins correlated `WPolyQ2` continuum checker (`ℓ = 0, 1, …, n - 1`). -/
def checkOddContinuumBiQ2 (S L : ℕ) (sqrt2I : SInterval) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ)
    (oddSpins : List (List OddHeadBox)) : Bool :=
  decide (p0N ≤ ((oddSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range oddSpins.length).all fun ℓ =>
    let dMin : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    checkOddSpinBoxesBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr ℓ p0N Dp dMin 1
      (oddSpins.getD ℓ [])

private theorem oddBoxBiQ2_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pPosQ2 pNegQ2 : WPolyQ2}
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
    {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) {box : OddHeadBox}
    (hbox : checkOddBoxBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr ℓ p0N Dp box = true)
    {Δ : ℝ} (hlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ) (hhi : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (hgap : ℓ = 0 → 3 ≤ Δ) (B : MixedOddBlockDataL L hL ds de Δ ℓ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n))
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  let α := mixedVecOfIntList L Dα αList
  unfold checkOddBoxBiQ2 at hbox
  simp only [SInterval.strict_eq, SInterval.strictList_eq, TM2.strict_eq, TM2.strictList_eq,
    TM2Lin.strictList_eq, TM2Quad2.strict_eq, Bool.and_eq_true, decide_eq_true_eq] at hbox
  rcases hbox with ⟨⟨⟨⟨hDΔ, hleN⟩, hpole_ok⟩, hcut⟩, hrest⟩
  have hDr2 : 0 < 2 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set δ0 : ℝ := e0 - s0
  set hδ : ℝ := hs + he
  have hhs_nn : 0 ≤ hs := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hsle) (by positivity)
  have hhe_nn : 0 ≤ he := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hele) (by positivity)
  have hts0 : -hs ≤ ds - s0 := by
    have : s0 - hs = (sLoN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hts1 : ds - s0 ≤ hs := by
    have : s0 + hs = (sHiN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hte0 : -he ≤ de - e0 := by
    have : e0 - he = (eLoN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hte1 : de - e0 ≤ he := by
    have : e0 + he = (eHiN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  set hΔ : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  set Δ0 : ℝ := (box.loN : ℝ) / (box.DΔ : ℝ)
  set t0 : ℝ := Δ - Δ0
  have ht0_lo : 0 ≤ t0 := by dsimp only [t0, Δ0]; linarith
  have ht0_hi : t0 ≤ hΔ := by
    dsimp only [t0, Δ0, hΔ]; push_cast; rw [sub_div]; linarith
  have hΔ_eq : Δ0 + t0 = Δ := by dsimp only [t0]; ring
  have hhΔ : (SInterval.ofRat S (box.hiN - box.loN) box.DΔ).Mem S hΔ :=
    SInterval.mem_ofRat hS _ hDΔ
  have hΔTM : (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).Mem S hΔ (fun t => Δ0 + t) :=
    TM2.mem_var hS hΔ (SInterval.mem_ofRat hS _ hDΔ)
  set hI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  set ΔTM := TM2.var S (SInterval.ofRat S box.loN box.DΔ)
  set cTM := casimir3dTM2F S hI ΔTM ℓ
  set c4TM := ((ΔTM.sub (TM2.ofInt S 1)).mulF S hI (ΔTM.sub (TM2.ofInt S 2))).smulInt
    ((ℓ * (ℓ + 1) : ℕ) : ℤ)
  have hcTM : cTM.Mem S hΔ (fun t => casimir3d (Δ0 + t) ℓ) :=
    casimir3dTM2F_mem hS hhΔ hΔTM ℓ
  have hc2 : cTM.Mem S hΔ (fun t => 2 * diagODEC2 (Δ0 + t) ℓ) := by
    have heq : (fun t => 2 * diagODEC2 (Δ0 + t) ℓ) = (fun t => casimir3d (Δ0 + t) ℓ) := by
      ext t; unfold diagODEC2; ring
    rw [heq]; exact hcTM
  have hc4 : c4TM.Mem S hΔ (fun t => diagODEC4 (Δ0 + t) ℓ) := by
    have h1 := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hΔ 1)
    have h2' := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hΔ 2)
    have hm := TM2.mem_smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ) (TM2.mem_mulF hS hhΔ h1 h2')
    exact Eq.mpr (congrArg (TM2.Mem S hΔ _) (by ext t; unfold diagODEC4; push_cast; ring)) hm
  set sMid := rectMidI S sLoN sHiN Dr
  set eMid := rectMidI S eLoN eHiN Dr
  set hsI := rectHalfI S sLoN sHiN Dr
  set heI := rectHalfI S eLoN eHiN Dr
  set δ0I := eMid.sub sMid
  set hδI := hsI.add heI
  set hδSym := SInterval.mk (-hδI.hi) hδI.hi
  set hδ2 := SInterval.mk 0 (hδI.mulF S hδI).hi
  set p0I := ((δ0I.mulF S δ0I).divNat 4).neg
  set p1I := (δ0I.divNat 2).neg
  set premI := (hδ2.divNat 4).neg
  set p1hδ2 := p1I.mulF S hδ2
  set pFullI := (p0I.add (p1I.mulF S hδSym)).add premI
  set hsSym := SInterval.mk (-hsI.hi) hsI.hi
  set heSym := SInterval.mk (-heI.hi) heI.hi
  set hs2I := SInterval.mk 0 (hsI.mulF S hsI).hi
  set he2I := SInterval.mk 0 (heI.mulF S heI).hi
  set hseSym := SInterval.mk (-(hsI.mulF S heI).hi) (hsI.mulF S heI).hi
  have hsMidM : sMid.Mem S s0 := SInterval.mem_ofRat hS _ hDr2
  have heMidM : eMid.Mem S e0 := SInterval.mem_ofRat hS _ hDr2
  have hhsI : hsI.Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hheI : heI.Mem S he := SInterval.mem_ofRat hS _ hDr2
  have hδ0I : δ0I.Mem S δ0 := SInterval.mem_sub heMidM hsMidM
  have hhδI : hδI.Mem S hδ := SInterval.mem_add hhsI hheI
  have hhδ_sq : (hδI.mulF S hδI).Mem S (hδ ^ 2) := by
    simpa [sq] using SInterval.mem_mulF hS hhδI hhδI
  have hp0I : p0I.Mem S (-(δ0 ^ 2 / 4)) := by
    have hsq : (δ0I.mulF S δ0I).Mem S (δ0 ^ 2) := by
      simpa [sq] using SInterval.mem_mulF hS hδ0I hδ0I
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    simpa [p0I, h4] using SInterval.mem_neg (SInterval.mem_divNat hS hsq (by decide : 0 < 4))
  have hp1I : p1I.Mem S (-(δ0 / 2)) := by
    have h2' : ((2 : ℕ) : ℝ) = 2 := by norm_num
    simpa [p1I, h2'] using SInterval.mem_neg (SInterval.mem_divNat hS hδ0I (by decide : 0 < 2))
  have hhδSym : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδSym.Mem S tδ :=
    fun tδ h0 h1 => mem_sym_of_abs_le hhδI (abs_le.mpr ⟨h0, h1⟩)
  have hhδ2M : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → hδ2.Mem S (tδ ^ 2) :=
    fun tδ h0 h1 => mem_nonneg_of_le hhδ_sq (sq_nonneg tδ) (by nlinarith)
  have hpremM : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → premI.Mem S (-(tδ ^ 2 / 4)) := fun tδ h0 h1 => by
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    simpa [premI, h4] using
      SInterval.mem_neg (SInterval.mem_divNat hS (hhδ2M tδ h0 h1) (by decide : 0 < 4))
  have hp12M : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → p1hδ2.Mem S (-(δ0 / 2) * tδ ^ 2) :=
    fun tδ h0 h1 => SInterval.mem_mulF hS hp1I (hhδ2M tδ h0 h1)
  have hpFullM : ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → pFullI.Mem S (-((δ0 + tδ) ^ 2 / 4)) :=
    fun tδ h0 h1 => by
      have hm := SInterval.mem_add (SInterval.mem_add hp0I
        (SInterval.mem_mulF hS hp1I (hhδSym tδ h0 h1))) (hpremM tδ h0 h1)
      convert hm using 1; ring
  have hhsSym : ∀ ts, -hs ≤ ts → ts ≤ hs → hsSym.Mem S ts :=
    fun ts h0 h1 => mem_sym_of_abs_le hhsI (abs_le.mpr ⟨h0, h1⟩)
  have hheSym : ∀ te, -he ≤ te → te ≤ he → heSym.Mem S te :=
    fun te h0 h1 => mem_sym_of_abs_le hheI (abs_le.mpr ⟨h0, h1⟩)
  have hhs2M : ∀ ts, -hs ≤ ts → ts ≤ hs → hs2I.Mem S (ts ^ 2) := fun ts h0 h1 =>
    mem_nonneg_of_le (by simpa [sq] using SInterval.mem_mulF hS hhsI hhsI)
      (sq_nonneg ts) (by nlinarith)
  have hhe2M : ∀ te, -he ≤ te → te ≤ he → he2I.Mem S (te ^ 2) := fun te h0 h1 =>
    mem_nonneg_of_le (by simpa [sq] using SInterval.mem_mulF hS hheI hheI)
      (sq_nonneg te) (by nlinarith)
  have hhseM : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → hseSym.Mem S (ts * te) :=
    fun ts te h0 h1 g0 g1 =>
      mem_sym_of_abs_le (SInterval.mem_mulF hS hhsI hheI) (by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨h0, h1⟩) (abs_le.mpr ⟨g0, g1⟩) (abs_nonneg _) hhs_nn)
  cases hodeC : oddRpDiagODECoeffsTM2Lin S hI p0I p1I premI p1hδ2 pFullI hδSym ΔTM cTM c4TM
      ℓ box.K box.isPole with
  | mk cs ok =>
    rw [hodeC] at hrest
    cases ok
    · simp at hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
      have hrhoP : ∀ j < box.K,
          (((SInterval.rhoHalf S sqrt2I).powListF S box.K).getD j SInterval.zero).Mem S
            (rhoCoord (1 / 2) ^ j) := fun j hj =>
        SInterval.mem_powListF hS (SInterval.mem_rhoHalf hS h2) (by omega : j ≤ box.K)
      let cCoeff : ℝ → ℝ → ℕ → ℝ := fun tδ t j =>
        if box.isPole then oddRpDiagODECoeffPole (Δ0 + t) ℓ (δ0 + tδ) j
        else oddRpDiagODECoeff (Δ0 + t) ℓ (δ0 + tδ) j
      have hcs : ∀ j < box.K, (cs.getD j TM2Lin.zero).Mem S hδ hΔ (fun tδ t => cCoeff tδ t j) := by
        cases hpl : box.isPole
        · rw [hpl] at hodeC
          have hm := oddRpDiagODECoeffsTM2Lin_mem hS hhΔ hp0I hp1I hpremM hp12M hpFullM hhδSym
            ℓ box.K hΔTM hc2 hc4 (by rw [hodeC])
          rw [hodeC] at hm
          intro j hj; simp only [cCoeff, hpl, Bool.false_eq_true, ↓reduceIte]
          exact hm j hj
        · rw [hpl] at hodeC
          have hm := oddRpDiagODECoeffsTM2Lin_pole_mem hS hhΔ hp0I hp1I hpremM hp12M hpFullM hhδSym
            ℓ box.K hΔTM hc2 hc4 (by rw [hodeC])
          rw [hodeC] at hm
          intro j hj; simp only [cCoeff, hpl, ↓reduceIte]
          exact hm j hj
      have hheadM := oddHeadQ2TM2_go_mem hS hhΔ hhsSym hheSym hhs2M hhseM hhe2M hhδSym hΔTM hcTM
        hPos hNeg ℓ box.K hcs hrhoP TM2Quad2.zero (fun _ _ _ => 0) (TM2Quad2.mem_zero S hs he hΔ)
      have hhead_nn : 0 ≤ 0 + ∑ j ∈ Finset.range box.K,
          cCoeff ((de - e0) - (ds - s0)) t0 j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then
              (Dα : ℝ) * oddPsiL hL α (s0 + (ds - s0)) (e0 + (de - e0))
                (casimir3d (Δ0 + t0) ℓ) 1 (Δ0 + t0 + (j : ℝ))
             else
              (Dα : ℝ) * oddPsiL hL α (s0 + (ds - s0)) (e0 + (de - e0))
                (casimir3d (Δ0 + t0) ℓ) (-1) (Δ0 + t0 + (j : ℝ))) := by
        split_ifs at hrest with hdir hnotp hokUV
        · exact TM2Quad2.nonneg_of_isNonnegBern hS hhΔ hhsI hheI hhs_nn hhe_nn hheadM hdir
            hts0 hts1 hte0 hte1 ht0_lo ht0_hi
        · have hpl : box.isPole = true := by revert hnotp; cases box.isPole <;> simp
          have hokU : (oddRpDiagODECoeffsTM2LinU S hI p0I p1I premI p1hδ2 pFullI hδSym ΔTM cTM
              c4TM ℓ box.K).2 = true := by
            revert hokUV
            cases (oddRpDiagODECoeffsTM2LinU S hI p0I p1I premI p1hδ2 pFullI hδSym ΔTM cTM
              c4TM ℓ box.K).2 <;> simp
          have hokV : (oddRpDiagODECoeffsTM2LinV S hI p0I p1I premI p1hδ2 pFullI hδSym ΔTM cTM
              c4TM ℓ box.K).2 = true := by
            revert hokUV
            cases (oddRpDiagODECoeffsTM2LinV S hI p0I p1I premI p1hδ2 pFullI hδSym ΔTM cTM
              c4TM ℓ box.K).2 <;> simp
          have hus := oddRpDiagODECoeffsTM2LinU_mem hS hhΔ hp0I hp1I hpremM hp12M hpFullM
            hhδSym ℓ box.K hΔTM hc2 hc4 hokU
          have hvs := oddRpDiagODECoeffsTM2LinV_mem hS hhΔ hp0I hp1I hpremM hp12M hpFullM
            hhδSym ℓ box.K hΔTM hc2 hc4 hokV
          have hUM := oddHeadQ2TM2_go_mem hS hhΔ hhsSym hheSym hhs2M hhseM hhe2M hhδSym hΔTM
            hcTM hPos hNeg ℓ box.K hus hrhoP TM2Quad2.zero (fun _ _ _ => 0)
            (TM2Quad2.mem_zero S hs he hΔ)
          have hVM := oddHeadQ2TM2_go_mem hS hhΔ hhsSym hheSym hhs2M hhseM hhe2M hhδSym hΔTM
            hcTM hPos hNeg ℓ box.K hvs hrhoP TM2Quad2.zero (fun _ _ _ => 0)
            (TM2Quad2.mem_zero S hs he hΔ)
          have hUV_eq : ∀ ts te t,
              (0 + ∑ j ∈ Finset.range box.K,
                cCoeff (te - ts) t j * rhoCoord (1 / 2) ^ j *
                  (if (ℓ + j) % 2 = 0 then
                    (Dα : ℝ) * oddPsiL hL α (s0 + ts) (e0 + te)
                      (casimir3d (Δ0 + t) ℓ) 1 (Δ0 + t + (j : ℝ))
                   else
                    (Dα : ℝ) * oddPsiL hL α (s0 + ts) (e0 + te)
                      (casimir3d (Δ0 + t) ℓ) (-1) (Δ0 + t + (j : ℝ)))) =
              (Δ0 + t - ((ℓ : ℝ) + 1)) * (0 + ∑ j ∈ Finset.range box.K,
                oddRpDiagODECoeffPoleU (Δ0 + t) ℓ (δ0 + (te - ts)) j * rhoCoord (1 / 2) ^ j *
                  (if (ℓ + j) % 2 = 0 then
                    (Dα : ℝ) * oddPsiL hL α (s0 + ts) (e0 + te)
                      (casimir3d (Δ0 + t) ℓ) 1 (Δ0 + t + (j : ℝ))
                   else
                    (Dα : ℝ) * oddPsiL hL α (s0 + ts) (e0 + te)
                      (casimir3d (Δ0 + t) ℓ) (-1) (Δ0 + t + (j : ℝ)))) +
              ((δ0 + (te - ts)) ^ 2 / 4) * (0 + ∑ j ∈ Finset.range box.K,
                oddRpDiagODECoeffPoleV (Δ0 + t) ℓ (δ0 + (te - ts)) j * rhoCoord (1 / 2) ^ j *
                  (if (ℓ + j) % 2 = 0 then
                    (Dα : ℝ) * oddPsiL hL α (s0 + ts) (e0 + te)
                      (casimir3d (Δ0 + t) ℓ) 1 (Δ0 + t + (j : ℝ))
                   else
                    (Dα : ℝ) * oddPsiL hL α (s0 + ts) (e0 + te)
                      (casimir3d (Δ0 + t) ℓ) (-1) (Δ0 + t + (j : ℝ)))) := by
            intro ts te t
            simp only [cCoeff, hpl, ↓reduceIte, zero_add, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [oddRpDiagODECoeffPole_eq_UV]; ring
          rw [hUV_eq]
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hrest
          rcases hrest with ⟨hUok, hVok⟩ | hcombok
          · have hU_nn := TM2Quad2.nonneg_of_isNonnegBern hS hhΔ hhsI hheI hhs_nn hhe_nn hUM
              hUok hts0 hts1 hte0 hte1 ht0_lo ht0_hi
            have hV_nn := TM2Quad2.nonneg_of_isNonnegBern hS hhΔ hhsI hheI hhs_nn hhe_nn hVM
              hVok hts0 hts1 hte0 hte1 ht0_lo ht0_hi
            rw [hpl] at hpole_ok
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true,
              decide_eq_true_eq] at hpole_ok
            have hΔ_ge : 0 ≤ Δ0 + t0 - ((ℓ : ℝ) + 1) := by
              have hloR : (((ℓ + 1 : ℕ) : ℝ)) * (box.DΔ : ℝ) ≤ (box.loN : ℝ) := by
                exact_mod_cast hpole_ok.2
              have hΔ0_ge : (ℓ : ℝ) + 1 ≤ Δ0 := by
                dsimp only [Δ0]; rw [le_div_iff₀ hDΔR]; push_cast at hloR; linarith
              linarith
            have hδ2_nn : 0 ≤ (δ0 + ((de - e0) - (ds - s0))) ^ 2 / 4 := by positivity
            exact add_nonneg (mul_nonneg hΔ_ge hU_nn) (mul_nonneg hδ2_nn hV_nn)
          · have hdtM : (ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))).Mem S hΔ
                (fun t => Δ0 + t - ((ℓ : ℝ) + 1)) := by
              have hm := TM2.mem_sub hΔTM (TM2.mem_ofInt hS hΔ ((ℓ + 1 : ℕ) : ℤ))
              convert hm using 1; ext t; push_cast; ring
            have htUM := TM2Quad2.mem_smulTM2 hS hhΔ hdtM hUM
            have hqM := qDel2TM2Quad2_mem hS (hs := hs) (he := he) (hD := hΔ) hp0I hp1I
            have hd2VM := TM2Quad2.mem_mulF hS hhΔ hhsI hheI hqM hVM
            have hcombM := TM2Quad2.mem_add htUM hd2VM
            exact TM2Quad2.nonneg_of_isNonnegBern hS hhΔ hhsI hheI hhs_nn hhe_nn hcombM hcombok
              hts0 hts1 hte0 hte1 ht0_lo ht0_hi
      have hδ_eq : δ0 + ((de - e0) - (ds - s0)) = de - ds := by dsimp only [δ0]; ring
      have hs_eq : s0 + (ds - s0) = ds := by ring
      have he_eq : e0 + (de - e0) = de := by ring
      clear hheadM hrest hcs hrhoP hodeC hc4 hc2 hcTM hΔTM hhΔ hp0I hp1I hpremM hp12M hpFullM
        hhδSym hhδ2M hhsSym hheSym hhs2M hhe2M hhseM hsMidM heMidM hhsI hheI hδ0I hhδI hhδ_sq
        hI ΔTM cTM c4TM sMid eMid hsI heI δ0I hδI hδSym hδ2 p0I p1I premI p1hδ2 pFullI
        hsSym heSym hs2I he2I hseSym cs hPos hNeg h2
      have hpiv : ∀ n : ℕ, 1 ≤ n →
          diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0 := by
        intro n hn
        rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
        · exact (oddDiagODEPivot_pos (Or.inl ⟨rfl, hgap rfl⟩) hn).ne'
        · exact (oddDiagODEPivot_pos (Or.inr ⟨hℓ1, hΔu⟩) hn).ne'
      refine B.pair_nonneg_of_diagODE hode hpiv α box.K ?_ ?_
      · have hhead_simp : 0 ≤ ∑ j ∈ Finset.range box.K,
            (if box.isPole then oddRpDiagODECoeffPole Δ ℓ (de - ds) j
             else oddRpDiagODECoeff Δ ℓ (de - ds) j) * rhoCoord (1 / 2) ^ j *
              ((Dα : ℝ) * oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + j)) (Δ + (j : ℝ))) := by
          have heq : ∑ j ∈ Finset.range box.K,
                (if box.isPole then oddRpDiagODECoeffPole Δ ℓ (de - ds) j
                 else oddRpDiagODECoeff Δ ℓ (de - ds) j) * rhoCoord (1 / 2) ^ j *
                  ((Dα : ℝ) * oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + j)) (Δ + (j : ℝ))) =
              0 + ∑ j ∈ Finset.range box.K,
                cCoeff ((de - e0) - (ds - s0)) t0 j * rhoCoord (1 / 2) ^ j *
                  (if (ℓ + j) % 2 = 0 then
                    (Dα : ℝ) * oddPsiL hL α (s0 + (ds - s0)) (e0 + (de - e0))
                      (casimir3d (Δ0 + t0) ℓ) 1 (Δ0 + t0 + (j : ℝ))
                   else
                    (Dα : ℝ) * oddPsiL hL α (s0 + (ds - s0)) (e0 + (de - e0))
                      (casimir3d (Δ0 + t0) ℓ) (-1) (Δ0 + t0 + (j : ℝ))) := by
            rw [zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [cCoeff, hΔ_eq, hδ_eq, hs_eq, he_eq]
            rcases Nat.even_or_odd (ℓ + j) with ⟨m, hm⟩ | ⟨m, hm⟩
            · have hmod : (ℓ + j) % 2 = 0 := by omega
              have hneg : ((-1 : ℝ) ^ (ℓ + j)) = 1 := by
                rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
              simp only [hmod, ↓reduceIte, hneg]
            · have hmod : ¬ (ℓ + j) % 2 = 0 := by omega
              have hneg : ((-1 : ℝ) ^ (ℓ + j)) = -1 := by
                rw [hm, pow_succ, pow_mul]; norm_num
              simp only [hmod, ↓reduceIte, hneg]
          rw [heq]; exact hhead_nn
        cases hpl : box.isPole
        · simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hhead_simp
          have hmul : (Dα : ℝ) * ∑ j ∈ Finset.range box.K,
                oddRpDiagODECoeff Δ ℓ (de - ds) j * rhoCoord (1 / 2) ^ j *
                  oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + j)) (Δ + (j : ℝ)) =
              ∑ j ∈ Finset.range box.K,
                oddRpDiagODECoeff Δ ℓ (de - ds) j * rhoCoord (1 / 2) ^ j *
                  ((Dα : ℝ) * oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + j))
                    (Δ + (j : ℝ))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact hhead_simp) hDα_pos
        · rw [hpl] at hpole_ok hhead_simp
          simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
            ↓reduceIte] at hpole_ok hhead_simp
          have hℓ1 : 1 ≤ ℓ := hpole_ok.1
          have hΔ_gt : (ℓ : ℝ) + 1 < Δ := by
            rcases B.hunit with ⟨rfl, _⟩ | ⟨_, hΔu⟩
            · omega
            · exact hΔu
          have hfac_pos : 0 < (Dα : ℝ) * (Δ - ((ℓ : ℝ) + 1)) :=
            mul_pos hDα_pos (by linarith)
          have hmul : ((Dα : ℝ) * (Δ - ((ℓ : ℝ) + 1))) * ∑ j ∈ Finset.range box.K,
                oddRpDiagODECoeff Δ ℓ (de - ds) j * rhoCoord (1 / 2) ^ j *
                  oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + j)) (Δ + (j : ℝ)) =
              ∑ j ∈ Finset.range box.K,
                oddRpDiagODECoeffPole Δ ℓ (de - ds) j * rhoCoord (1 / 2) ^ j *
                  ((Dα : ℝ) * oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + j))
                    (Δ + (j : ℝ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [oddRpDiagODECoeffPole_eq hℓ1 hΔ_gt (de - ds) j]; ring
          exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact hhead_simp) hfac_pos
      · clear hhead_nn cCoeff hΔ_eq hδ_eq hs_eq he_eq hts0 hts1 hte0 hte1 ht0_lo ht0_hi
          hhs_nn hhe_nn hDr2 hDrR hDα_pos hpole_ok hleN hs0 hs1 he0 he1
        intro k hk
        have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + (k : ℝ) := by
          have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
              ((box.loN : ℝ) + (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by
            exact_mod_cast hcut
          have h1 : (box.loN : ℝ) ≤ Δ * (box.DΔ : ℝ) := (div_le_iff₀ hDΔR).mp hlo
          have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h2' : (box.K : ℝ) * (box.DΔ : ℝ) ≤ (k : ℝ) * (box.DΔ : ℝ) :=
            mul_le_mul_of_nonneg_right hkR hDΔR.le
          rw [div_le_iff₀ hDpR]
          have h3 : ((box.loN : ℝ) + (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) ≤
              (Δ * (box.DΔ : ℝ) + (k : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hDpR.le
          have h4 : (p0N : ℝ) * (box.DΔ : ℝ) ≤ ((Δ + (k : ℝ)) * (Dp : ℝ)) * (box.DΔ : ℝ) :=
            le_trans hcutR (by convert h3 using 1; ring)
          exact le_of_mul_le_mul_right h4 hDΔR
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hC_bounds : 0 ≤ casimir3d Δ ℓ ∧ casimir3d Δ ℓ ≤ 2 * (Δ + (k : ℝ)) ^ 2 := by
          rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
          · unfold casimir3d; simp only [Nat.cast_zero, zero_mul, add_zero]
            constructor <;> nlinarith [hgap rfl]
          · have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
            unfold casimir3d; constructor <;> nlinarith
        have hc := hconeO (casimir3d Δ ℓ) (Δ + (k : ℝ)) hp_ge hC_bounds.1 hC_bounds.2
        rcases Nat.even_or_odd (ℓ + k) with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
        · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2

theorem oddSpinBoxesBiQ2_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pPosQ2 pNegQ2 : WPolyQ2}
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
    {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) :
    ∀ (boxes : List OddHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      checkOddSpinBoxesBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr
        ℓ p0N Dp curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ → (ℓ = 0 → 3 ≤ Δ) →
      ∀ (B : MixedOddBlockDataL L hL ds de Δ ℓ),
        OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n) →
        0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ hΔ hgap B hode
    unfold checkOddSpinBoxesBiQ2 at hok
    simp only [decide_eq_true_eq] at hok
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have hokR : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by exact_mod_cast hok
      rw [div_le_iff₀ hDpR]
      have h1 : (curN : ℝ) ≤ Δ * (curD : ℝ) := (div_le_iff₀ hcurDR).mp hΔ
      nlinarith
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
    unfold checkOddSpinBoxesBiQ2 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · have hlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ := by
        have hlinkR : (box.loN : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (box.DΔ : ℝ) := by
          exact_mod_cast hlink
        have h1 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
          rw [div_le_div_iff₀ hDΔR hcurDR]; exact hlinkR
        exact h1.trans hΔ
      exact oddBoxBiQ2_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg hDp
        hbox hlo hle hgap B hode hconeO
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hle) hgap B hode

theorem oddContinuumBiQ2_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pPosQ2 pNegQ2 : WPolyQ2}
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
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) (oddSpins : List (List OddHeadBox))
    (hO : checkOddContinuumBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockDataL L hL ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n)) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  unfold checkOddContinuumBiQ2 at hO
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
    exact oddSpinBoxesBiQ2_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg hDp
      hconeO (oddSpins.getD ℓ []) dMin 1 (by decide) hsp hΔ0 hgap B hode
  · have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hcutR : (p0N : ℝ) ≤ ((oddSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
      exact_mod_cast hcut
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

end OddContinuumBiQ2

/-! ## D. Master Bi-Centered `WPolyQ2` / `Quad2` / `TM2Quad2` 2D-Rectangle Exclusion Theorem -/

section BiQuad2Master

private theorem exists_subgrid_idx_bi {lo hi x : ℝ} {n : ℕ} (hn : 0 < n)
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

/-- **Master Bi-Centered `Λ`-Arbitrary 2D-Rectangle Exclusion Theorem (`P46-C2b-6`):**
certifies `¬ isingMixedODE L hL ds de` uniformly across `[sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`
combining:
- Centered cubic-Taylor `WPolyC3` even matrix `(m11C3, m12C3, m22C3)` + entrywise `2 × 2` PSD cone
  `allPsdConePartitionC3`;
- Centered `pmTableC3` / `rpTableC3` bivariate `WPolyQ2` odd functionals `(pPosQ2, pNegQ2)` +
  9-point Bernstein cone `allNonnegConePartitionQ2`;
- 2D quadratic Taylor `Quad2` isolated block subgrid `checkIsoQuad2SubGrid`;
- Correlated `TM2Quad2` even continuum `checkEvenContinuumBiQ2`;
- Linear-in-`tδ` `TM2Lin` + `WPolyQ2` → `TM2Quad2` odd continuum `checkOddContinuumBiQ2`. -/
theorem not_isingMixedODE_on_rect_bi_quad2.{u, v} (S L M : ℕ) (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (pmTableC3 rpTableC3 : List (List WPolyC3))
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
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
    (hE : checkEvenContinuumBiQ2 S L sqrt2I m11C3 m12C3 m22C3 sLoN sHiN eLoN eHiN Dr
      p0N Dp evenSpins = true)
    (hO : checkOddContinuumBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr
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
    have hs_eq : ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (ds - s0) = ds := by
      dsimp only [s0]; ring
    have he_eq : ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (de - e0) = de := by
      dsimp only [e0]; ring
    have hp1 := hPos.nonneg_on_cone_q2 hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconePos hp hp_pos hC0 hC1'
    have hm1 := hNeg.nonneg_on_cone_q2 hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconeNeg hp hp_pos hC0 hC1'
    simp only [hs_eq, he_eq] at hp1 hm1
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
    obtain ⟨i, hi, his0, his1⟩ := exists_subgrid_idx_bi hnS hs0 hs1
    obtain ⟨j, hj, hje0, hje1⟩ := exists_subgrid_idx_bi hnE he0 he1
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
      heqT hpmT hrpT hPos hNeg hconeO_ext hconeO_phys hhead hlast hwEnd
    unfold checkEvenContinuumBiQ2 at hE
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
        dsimp only [dMin]; simp only [Nat.cast_one, div_one]
        split_ifs with h0
        · norm_cast; exact Sol.gapE i h0
        · rcases (Sol.blockE i).hunit with ⟨h0', _⟩ | ⟨_, _, hΔ⟩
          · exact absurd h0' h0
          · push_cast; exact hΔ
      have hm12' : WPolyC3Encloses S L ((hs + he) / 2) m12C3 f12 := by rwa [← hhσ_eq]
      exact evenSpinBoxesBiQ2_nonneg hL hS h2 hDα αList hhsI hheI hhs_nn hhe_nn hm11 hm12' hm22
        hδs0 hδs1 hδe0 hδe1 hσ0_eq hquad hDw hDp hp0 hbound hconeE_ext
        (evenSpins.getD idx []) dMin 1 (by decide) hsp hΔ0 (Sol.blockE i) (Sol.hE_ode i) x y
    · clear hspins hhsI hheI hhσI hm11 hm12 hm22 hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1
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
    exact oddContinuumBiQ2_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg hDp
      oddSpins hO hconeO_phys (Sol.blockO k) (Sol.gapO k) (Sol.hO_ode k)

end BiQuad2Master

/-! ## E. Kernel-Splitting Combinators for Per-Slice / Per-Box / Per-Cell `decide +kernel` -/

section KernelCombinators

theorem allNonnegConePartitionC3_pair {S L : ℕ} {hI : SInterval} {W : WPolyC3}
    {w0 w1 p0N : ℤ} {Dw Dp : ℕ}
    (hlt : w0 < w1) (hs : allNonnegConeSliceC3 S L hI W w0 w1 p0N Dw Dp = true) :
    allNonnegConePartitionC3 S L hI W p0N Dw Dp [w0, w1] = true := by
  simp [allNonnegConePartitionC3, hlt, hs]

theorem allNonnegConePartitionC3_cons {S L : ℕ} {hI : SInterval} {W : WPolyC3}
    {w0 w1 w2 p0N : ℤ} {Dw Dp : ℕ} {rest : List ℤ}
    (hlt : w0 < w1) (hs : allNonnegConeSliceC3 S L hI W w0 w1 p0N Dw Dp = true)
    (hrest : allNonnegConePartitionC3 S L hI W p0N Dw Dp (w1 :: w2 :: rest) = true) :
    allNonnegConePartitionC3 S L hI W p0N Dw Dp (w0 :: w1 :: w2 :: rest) = true := by
  simp [allNonnegConePartitionC3, hlt, hs, hrest]

theorem allPsdConePartitionC3_pair {S L : ℕ} {hsI hσI heI : SInterval} {m11 m12 m22 : WPolyC3}
    {w0 w1 p0N : ℤ} {Dw Dp : ℕ}
    (hlt : w0 < w1)
    (hs : allPsdConeSliceC3 S L hsI hσI heI m11 m12 m22 w0 w1 p0N Dw Dp = true) :
    allPsdConePartitionC3 S L hsI hσI heI m11 m12 m22 p0N Dw Dp [w0, w1] = true := by
  simp [allPsdConePartitionC3, hlt, hs]

theorem allPsdConePartitionC3_cons {S L : ℕ} {hsI hσI heI : SInterval} {m11 m12 m22 : WPolyC3}
    {w0 w1 w2 p0N : ℤ} {Dw Dp : ℕ} {rest : List ℤ}
    (hlt : w0 < w1)
    (hs : allPsdConeSliceC3 S L hsI hσI heI m11 m12 m22 w0 w1 p0N Dw Dp = true)
    (hrest : allPsdConePartitionC3 S L hsI hσI heI m11 m12 m22 p0N Dw Dp (w1 :: w2 :: rest) =
      true) :
    allPsdConePartitionC3 S L hsI hσI heI m11 m12 m22 p0N Dw Dp (w0 :: w1 :: w2 :: rest) =
      true := by
  simp [allPsdConePartitionC3, hlt, hs, hrest]

theorem allNonnegConePartitionQ2_pair {S L : ℕ} {hsI heI : SInterval} {W : WPolyQ2}
    {w0 w1 p0N : ℤ} {Dw Dp : ℕ}
    (hlt : w0 < w1) (hs : allNonnegConeSliceQ2 S L hsI heI W w0 w1 p0N Dw Dp = true) :
    allNonnegConePartitionQ2 S L hsI heI W p0N Dw Dp [w0, w1] = true := by
  simp [allNonnegConePartitionQ2, hlt, hs]

theorem allNonnegConePartitionQ2_cons {S L : ℕ} {hsI heI : SInterval} {W : WPolyQ2}
    {w0 w1 w2 p0N : ℤ} {Dw Dp : ℕ} {rest : List ℤ}
    (hlt : w0 < w1) (hs : allNonnegConeSliceQ2 S L hsI heI W w0 w1 p0N Dw Dp = true)
    (hrest : allNonnegConePartitionQ2 S L hsI heI W p0N Dw Dp (w1 :: w2 :: rest) = true) :
    allNonnegConePartitionQ2 S L hsI heI W p0N Dw Dp (w0 :: w1 :: w2 :: rest) = true := by
  simp [allNonnegConePartitionQ2, hlt, hs, hrest]

theorem checkSingleSpinBoxesBiC3_nil {S L : ℕ} {sqrt2I : SInterval} {m11C3 : WPolyC3}
    {hsI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    (h : p0N * (curD : ℤ) ≤ curN * (Dp : ℤ)) :
    checkSingleSpinBoxesBiC3 S L sqrt2I m11C3 hsI ℓ p0N Dp curN curD [] = true := by
  simp [checkSingleSpinBoxesBiC3, h]

theorem checkSingleSpinBoxesBiC3_cons {S L : ℕ} {sqrt2I : SInterval} {m11C3 : WPolyC3}
    {hsI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : EvenHeadBox} {rest : List EvenHeadBox}
    (hD : 0 < box.DΔ) (hlink : box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))
    (hb : checkSingleBoxBiC3 S L sqrt2I m11C3 hsI ℓ p0N Dp box = true)
    (hr : checkSingleSpinBoxesBiC3 S L sqrt2I m11C3 hsI ℓ p0N Dp box.hiN box.DΔ rest = true) :
    checkSingleSpinBoxesBiC3 S L sqrt2I m11C3 hsI ℓ p0N Dp curN curD (box :: rest) = true := by
  simp [checkSingleSpinBoxesBiC3, hD, hlink, hb, hr]

theorem checkEvenSpinBoxesBiQ2_nil {S L : ℕ} {sqrt2I : SInterval} {m11C3 m12C3 m22C3 : WPolyC3}
    {hsI heI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    (h : p0N * (curD : ℤ) ≤ curN * (Dp : ℤ)) :
    checkEvenSpinBoxesBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp curN curD [] = true := by
  simp [checkEvenSpinBoxesBiQ2, h]

theorem checkEvenSpinBoxesBiQ2_cons {S L : ℕ} {sqrt2I : SInterval} {m11C3 m12C3 m22C3 : WPolyC3}
    {hsI heI : SInterval} {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : EvenHeadBox} {rest : List EvenHeadBox}
    (hD : 0 < box.DΔ) (hlink : box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))
    (hb : checkEvenBoxBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp box = true)
    (hr : checkEvenSpinBoxesBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp
      box.hiN box.DΔ rest = true) :
    checkEvenSpinBoxesBiQ2 S L sqrt2I m11C3 m12C3 m22C3 hsI heI ℓ p0N Dp curN curD
      (box :: rest) = true := by
  simp [checkEvenSpinBoxesBiQ2, hD, hlink, hb, hr]

theorem checkEvenContinuumBiQ2_of_spins {S L : ℕ} {sqrt2I : SInterval}
    {m11C3 m12C3 m22C3 : WPolyC3} {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp : ℕ}
    {evenSpins : List (List EvenHeadBox)}
    (hcut : p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ))
    (hsp : ∀ idx < evenSpins.length,
      checkEvenSpinBoxesBiQ2 S L sqrt2I m11C3 m12C3 m22C3
        (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr) (2 * idx) p0N Dp
        (if 2 * idx = 0 then 3 else ((2 * idx + 1 : ℕ) : ℤ)) 1
        (evenSpins.getD idx []) = true) :
    checkEvenContinuumBiQ2 S L sqrt2I m11C3 m12C3 m22C3 sLoN sHiN eLoN eHiN Dr
      p0N Dp evenSpins = true := by
  unfold checkEvenContinuumBiQ2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨hcut, hsp⟩

theorem checkOddSpinBoxesBiQ2_nil {S L : ℕ} {sqrt2I : SInterval} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    (h : p0N * (curD : ℤ) ≤ curN * (Dp : ℤ)) :
    checkOddSpinBoxesBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp curN curD [] = true := by
  simp [checkOddSpinBoxesBiQ2, h]

theorem checkOddSpinBoxesBiQ2_cons {S L : ℕ} {sqrt2I : SInterval} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : OddHeadBox} {rest : List OddHeadBox}
    (hD : 0 < box.DΔ) (hlink : box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))
    (hb : checkOddBoxBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr ℓ p0N Dp box = true)
    (hr : checkOddSpinBoxesBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr ℓ p0N Dp
      box.hiN box.DΔ rest = true) :
    checkOddSpinBoxesBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr ℓ p0N Dp curN curD
      (box :: rest) = true := by
  simp [checkOddSpinBoxesBiQ2, hD, hlink, hb, hr]

theorem checkOddContinuumBiQ2_of_spins {S L : ℕ} {sqrt2I : SInterval} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp : ℕ}
    {oddSpins : List (List OddHeadBox)}
    (hcut : p0N ≤ ((oddSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ))
    (hsp : ∀ ℓ < oddSpins.length,
      checkOddSpinBoxesBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr ℓ p0N Dp
        (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 (oddSpins.getD ℓ []) = true) :
    checkOddContinuumBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true := by
  unfold checkOddContinuumBiQ2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨hcut, hsp⟩

theorem checkIsoQuad2SubGrid_of_cells {S L M : ℕ} {sqrt2I : SInterval} {roots : List SInterval}
    {m11C3 m12C3 m22C3 : WPolyC3} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp Keps Ksig nS nE : ℕ}
    (hnS : 0 < nS) (hnE : 0 < nE)
    (hcells : ∀ i < nS, ∀ j < nE,
      checkIsoQuad2Cell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
        sLoN sHiN eLoN eHiN Dr
        ((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ))
        ((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ))
        ((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ))
        ((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ))
        (Dr * nS * nE) p0N Dp Keps Ksig = true) :
    checkIsoQuad2SubGrid S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE = true := by
  unfold checkIsoQuad2SubGrid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨hnS, hnE⟩, hcells⟩

end KernelCombinators

end Bootstrap3D
end Criticality
end Ising
end StatMech
