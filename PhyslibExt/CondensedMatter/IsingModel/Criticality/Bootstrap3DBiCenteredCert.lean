/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCenteredRectCert

/-!
# All-Centered Bivariate `WPolyQ2` & `Quad2` Macroscopic 2D-Rectangle Certifier (`P46-C2b-6`)

Upgrades `Bootstrap3DCenteredRectCert` with three numerical engines eliminating all remaining
interval-dependency blowups on high-`Λ` (e.g. `Λ = 15`, 180-component) 2D rectangles
`[sLo, sHi] × [eLo, eHi]`:

1. **Section A (`EntrywiseConeC3` & `WPolyQ2`):**
   - Entrywise `2 × 2` PSD certification on centered Bernstein cone grids
     (`allPsdConePartitionC3`), completely eliminating degree-`2Λ` `wpolyDetI` multiplication.
   - Bivariate centered quadratic `WPolyQ2` `(w00, ws, we, wss, wse, wee, wrem)` directly in
     `(t_s, t_e) ∈ [-h_s, h_s] × [-h_e, h_e]`, with exact 9-point bidegree-`(2, 2)` Bernstein
     cone positivity (`allNonnegConePartitionQ2`).
2. **Section B (`CasimirTableC3` & `OddPsiQ2`):**
   - Centered `SPoly3`-in-`δ = Δ_ε - Δ_σ` depth-1 Casimir transverse table checkers
     (`checkCasimirTableC3`, `checkStripC3`, `checkRpTableC3`) for `pmTableC3` and `rpTableC3`
     (`~3.8 × 10⁸×` tighter remainder than flat `δI`!).
   - Bivariate contraction `channelPairQ2` & `checkOddPsiQ2` converting `(t_σ, t_δ) → (t_s, t_e)`
     so every downstream check operates on the exact rectangle `[-h_s, h_s] × [-h_e, h_e]`.
3. **Section C (`Quad2` Isolated Block):**
   - 2D quadratic Taylor model `Quad2` in `(t_s, t_e)` with exact algebraic reciprocal
     `1 / b = (1 / b₀)(1 - w + w²) - (1 / b) w³`, dyadic-root `lnIsoBaseI` + `Real.exp_bound`
     `isoKappaQuad2`, `Quad2` diagonal ODE evaluators, and 9-point Bernstein `2 × 2` PSD check.
4. **Section D (`TM2Quad2` Continuum & Master Theorem):**
   - Correlated `TM2Quad2` (`Quad2` of `TM2` in `Δ`) for even continuum `2 × 2` determinants and
     odd continuum `WPolyQ2` positivity, culminating in `not_isingMixedODE_on_rect_bi_quad2`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. Entrywise `2 × 2` PSD Cone (`WPolyC3`) & Bivariate `WPolyQ2` -/

section EntrywiseConeAndQ2

/-- Pure-integer entrywise `2 × 2` PSD check on three `SInterval`s:
`A.lo ≥ 0 ∧ C.lo ≥ 0 ∧ max(|B.lo|, |B.hi|)² ≤ A.lo * C.lo`. -/
def SInterval.isPsd2 (A B C : SInterval) : Bool :=
  let mb : ℕ := max (Int.natAbs B.lo) (Int.natAbs B.hi)
  decide (0 ≤ A.lo ∧ 0 ≤ C.lo ∧ ((mb * mb : ℕ) : ℤ) ≤ A.lo * C.lo)

theorem SInterval.quadForm_nonneg_of_isPsd2 {S : ℕ} (hS : 0 < S)
    {A B C : SInterval} {a b c : ℝ}
    (hA : A.Mem S a) (hB : B.Mem S b) (hC : C.Mem S c)
    (hok : SInterval.isPsd2 A B C = true) (x y : ℝ) :
    0 ≤ x ^ 2 * a + 2 * x * y * b + y ^ 2 * c := by
  unfold SInterval.isPsd2 at hok
  simp only [decide_eq_true_eq] at hok
  rcases hok with ⟨hAlo, hClo, hdet⟩
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have ha_lo : (A.lo : ℝ) ≤ a * (S : ℝ) := (div_le_iff₀ hSR).mp hA.1
  have hc_lo : (C.lo : ℝ) ≤ c * (S : ℝ) := (div_le_iff₀ hSR).mp hC.1
  have hb_lo : (B.lo : ℝ) ≤ b * (S : ℝ) := (div_le_iff₀ hSR).mp hB.1
  have hb_hi : b * (S : ℝ) ≤ (B.hi : ℝ) := (le_div_iff₀ hSR).mp hB.2
  have ha_nn : 0 ≤ a := by
    have : (0 : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hAlo
    nlinarith
  have hc_nn : 0 ≤ c := by
    have : (0 : ℝ) ≤ (C.lo : ℝ) := by exact_mod_cast hClo
    nlinarith
  set mb : ℕ := max (Int.natAbs B.lo) (Int.natAbs B.hi)
  have hmb_lo : -(mb : ℝ) ≤ (B.lo : ℝ) := by
    have h1 : (B.lo.natAbs : ℕ) ≤ mb := le_max_left _ _
    have h2 : -(B.lo.natAbs : ℤ) ≤ B.lo := by omega
    have h3 : -(mb : ℤ) ≤ B.lo := le_trans (by omega) h2
    exact_mod_cast h3
  have hmb_hi : (B.hi : ℝ) ≤ (mb : ℝ) := by
    have h1 : (B.hi.natAbs : ℕ) ≤ mb := le_max_right _ _
    have h2 : B.hi ≤ (B.hi.natAbs : ℤ) := Int.le_natAbs
    have h3 : B.hi ≤ (mb : ℤ) := le_trans h2 (by omega)
    exact_mod_cast h3
  have hb_sq : (b * (S : ℝ)) ^ 2 ≤ (mb : ℝ) ^ 2 := by nlinarith
  have hdetR : (mb : ℝ) ^ 2 ≤ (A.lo : ℝ) * (C.lo : ℝ) := by
    have h := (show (((mb * mb : ℕ) : ℤ) : ℝ) ≤ ((A.lo * C.lo : ℤ) : ℝ) by exact_mod_cast hdet)
    push_cast at h; nlinarith
  have hAloR : (0 : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hAlo
  have hCloR : (0 : ℝ) ≤ (C.lo : ℝ) := by exact_mod_cast hClo
  have hprod : (A.lo : ℝ) * (C.lo : ℝ) ≤ (a * (S : ℝ)) * (c * (S : ℝ)) :=
    mul_le_mul ha_lo hc_lo hCloR (by nlinarith)
  have hdt : b ^ 2 ≤ a * c := by
    have hS2 : 0 < (S : ℝ) ^ 2 := sq_pos_of_pos hSR
    have : b ^ 2 * (S : ℝ) ^ 2 ≤ (a * c) * (S : ℝ) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this hS2
  have hq := quadForm_nonneg_of_psd ha_nn hc_nn hdt x y
  linarith

/-- Bidegree-`(2, 2)` Bernstein positivity identity on `[-hs, hs] × [-he, he]`:
if all 9 Bernstein control points `C(i, j)` are nonnegative, then the quadratic polynomial
`c0 + cs * ts + ce * te + css * ts² + cse * ts * te + cee * te²` is nonnegative on the box. -/
theorem quad2_nonneg_of_bern9 {hs he ts te c0 cs ce css cse cee : ℝ}
    (hhs : 0 ≤ hs) (hhe : 0 ≤ he)
    (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he)
    (h00 : 0 ≤ c0 - cs * hs - ce * he + css * hs ^ 2 + cse * (hs * he) + cee * he ^ 2)
    (h01 : 0 ≤ c0 - cs * hs + css * hs ^ 2 - cee * he ^ 2)
    (h02 : 0 ≤ c0 - cs * hs + ce * he + css * hs ^ 2 - cse * (hs * he) + cee * he ^ 2)
    (h10 : 0 ≤ c0 - ce * he - css * hs ^ 2 + cee * he ^ 2)
    (h11 : 0 ≤ c0 - css * hs ^ 2 - cee * he ^ 2)
    (h12 : 0 ≤ c0 + ce * he - css * hs ^ 2 + cee * he ^ 2)
    (h20 : 0 ≤ c0 + cs * hs - ce * he + css * hs ^ 2 - cse * (hs * he) + cee * he ^ 2)
    (h21 : 0 ≤ c0 + cs * hs + css * hs ^ 2 - cee * he ^ 2)
    (h22 : 0 ≤ c0 + cs * hs + ce * he + css * hs ^ 2 + cse * (hs * he) + cee * he ^ 2) :
    0 ≤ c0 + cs * ts + ce * te + css * ts ^ 2 + cse * (ts * te) + cee * te ^ 2 := by
  set u : ℝ := if hs = 0 then (1 / 2 : ℝ) else (ts + hs) / (2 * hs)
  set v : ℝ := if he = 0 then (1 / 2 : ℝ) else (te + he) / (2 * he)
  have hu0 : 0 ≤ u := by
    dsimp only [u]; split_ifs with h0
    · norm_num
    · have hp : 0 < 2 * hs := by positivity
      exact div_nonneg (by linarith) hp.le
  have hu1 : u ≤ 1 := by
    dsimp only [u]; split_ifs with h0
    · norm_num
    · have hp : 0 < 2 * hs := by positivity
      exact (div_le_one hp).mpr (by linarith)
  have hv0 : 0 ≤ v := by
    dsimp only [v]; split_ifs with h0
    · norm_num
    · have hp : 0 < 2 * he := by positivity
      exact div_nonneg (by linarith) hp.le
  have hv1 : v ≤ 1 := by
    dsimp only [v]; split_ifs with h0
    · norm_num
    · have hp : 0 < 2 * he := by positivity
      exact (div_le_one hp).mpr (by linarith)
  have hts_eq : ts = hs * (2 * u - 1) := by
    dsimp only [u]; split_ifs with h0
    · subst h0; linarith
    · field_simp [h0]; ring
  have hte_eq : te = he * (2 * v - 1) := by
    dsimp only [v]; split_ifs with h0
    · subst h0; linarith
    · field_simp [h0]; ring
  rw [hts_eq, hte_eq]
  have hid : c0 + cs * (hs * (2 * u - 1)) + ce * (he * (2 * v - 1)) +
      css * (hs * (2 * u - 1)) ^ 2 + cse * (hs * (2 * u - 1) * (he * (2 * v - 1))) +
      cee * (he * (2 * v - 1)) ^ 2 =
      (1 - u) ^ 2 * (1 - v) ^ 2 *
        (c0 - cs * hs - ce * he + css * hs ^ 2 + cse * (hs * he) + cee * he ^ 2) +
      (1 - u) ^ 2 * (2 * v * (1 - v)) * (c0 - cs * hs + css * hs ^ 2 - cee * he ^ 2) +
      (1 - u) ^ 2 * v ^ 2 *
        (c0 - cs * hs + ce * he + css * hs ^ 2 - cse * (hs * he) + cee * he ^ 2) +
      (2 * u * (1 - u)) * (1 - v) ^ 2 * (c0 - ce * he - css * hs ^ 2 + cee * he ^ 2) +
      (2 * u * (1 - u)) * (2 * v * (1 - v)) * (c0 - css * hs ^ 2 - cee * he ^ 2) +
      (2 * u * (1 - u)) * v ^ 2 * (c0 + ce * he - css * hs ^ 2 + cee * he ^ 2) +
      u ^ 2 * (1 - v) ^ 2 *
        (c0 + cs * hs - ce * he + css * hs ^ 2 - cse * (hs * he) + cee * he ^ 2) +
      u ^ 2 * (2 * v * (1 - v)) * (c0 + cs * hs + css * hs ^ 2 - cee * he ^ 2) +
      u ^ 2 * v ^ 2 *
        (c0 + cs * hs + ce * he + css * hs ^ 2 + cse * (hs * he) + cee * he ^ 2) := by ring
  rw [hid]
  have hu1' : 0 ≤ 1 - u := by linarith
  have hv1' : 0 ≤ 1 - v := by linarith
  have b0u : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
  have b1u : 0 ≤ 2 * u * (1 - u) := by positivity
  have b2u : 0 ≤ u ^ 2 := sq_nonneg _
  have b0v : 0 ≤ (1 - v) ^ 2 := sq_nonneg _
  have b1v : 0 ≤ 2 * v * (1 - v) := by positivity
  have b2v : 0 ≤ v ^ 2 := sq_nonneg _
  have t00 : 0 ≤ (1 - u) ^ 2 * (1 - v) ^ 2 *
      (c0 - cs * hs - ce * he + css * hs ^ 2 + cse * (hs * he) + cee * he ^ 2) := by positivity
  have t01 : 0 ≤ (1 - u) ^ 2 * (2 * v * (1 - v)) *
      (c0 - cs * hs + css * hs ^ 2 - cee * he ^ 2) := by positivity
  have t02 : 0 ≤ (1 - u) ^ 2 * v ^ 2 *
      (c0 - cs * hs + ce * he + css * hs ^ 2 - cse * (hs * he) + cee * he ^ 2) := by positivity
  have t10 : 0 ≤ (2 * u * (1 - u)) * (1 - v) ^ 2 *
      (c0 - ce * he - css * hs ^ 2 + cee * he ^ 2) := by positivity
  have t11 : 0 ≤ (2 * u * (1 - u)) * (2 * v * (1 - v)) *
      (c0 - css * hs ^ 2 - cee * he ^ 2) := by positivity
  have t12 : 0 ≤ (2 * u * (1 - u)) * v ^ 2 *
      (c0 + ce * he - css * hs ^ 2 + cee * he ^ 2) := by positivity
  have t20 : 0 ≤ u ^ 2 * (1 - v) ^ 2 *
      (c0 + cs * hs - ce * he + css * hs ^ 2 - cse * (hs * he) + cee * he ^ 2) := by positivity
  have t21 : 0 ≤ u ^ 2 * (2 * v * (1 - v)) *
      (c0 + cs * hs + css * hs ^ 2 - cee * he ^ 2) := by positivity
  have t22 : 0 ≤ u ^ 2 * v ^ 2 *
      (c0 + cs * hs + ce * he + css * hs ^ 2 + cse * (hs * he) + cee * he ^ 2) := by positivity
  linarith

/-- Local copy of `conePowerR` exposing the exact linear Bernstein coefficient functional
`coneBernCoeffR` for centered `WPolyC3` and `WPolyQ2` cone checks. -/
private noncomputable def conePowerR_bi (L : ℕ) (a : ℕ → ℕ → ℝ) (wLoN wHiN p0N : ℤ)
    (Dw Dp : ℕ) (k s : ℕ) : ℝ :=
  let dC := L / 2
  let dw : ℝ := ((wHiN - wLoN : ℤ) : ℝ)
  ∑ i ∈ Finset.range (dC + 1),
    if k ≤ i then
      let ci : ℝ := (2 : ℝ) ^ i * (Dw : ℝ) ^ (dC - i) *
        (i.choose k : ℝ) * (wLoN : ℝ) ^ (i - k) * dw ^ k
      ci * ∑ j ∈ Finset.range (L + 1),
        let m := 2 * i + j
        if m ≤ L ∧ s ≤ m then
          (Dp : ℝ) ^ (L - m + s) * (m.choose s : ℝ) * (p0N : ℝ) ^ (m - s) * a i j
        else 0
    else 0

private noncomputable def coneBernCoeffR (L : ℕ) (a : ℕ → ℕ → ℝ) (wLoN wHiN p0N : ℤ)
    (Dw Dp : ℕ) (r : Fin (L / 2 + 1)) (s : Fin (L + 1)) : ℝ :=
  ∑ k ∈ Finset.range (r.1 + 1),
    (((L / 2 - k).choose (r.1 - k) : ℤ) : ℝ) * conePowerR_bi L a wLoN wHiN p0N Dw Dp k s.1

private theorem conePowerR_bi_eval (L : ℕ) (a : ℕ → ℕ → ℝ) (wLoN wHiN p0N : ℤ)
    (Dw Dp : ℕ) (hDw : (Dw : ℝ) ≠ 0) (hDp : (Dp : ℝ) ≠ 0) (u q : ℝ) :
    let dC := L / 2
    let w : ℝ := ((wLoN : ℝ) + ((wHiN - wLoN : ℤ) : ℝ) * u) / (Dw : ℝ)
    let p : ℝ := (p0N : ℝ) / (Dp : ℝ) + q
    (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L * evalWeightedPolyR L a (2 * w * p ^ 2) p =
      ∑ k : Fin (dC + 1), ∑ s : Fin (L + 1),
        conePowerR_bi L a wLoN wHiN p0N Dw Dp k.1 s.1 * (u ^ k.1 * q ^ s.1) := by
  intro dC w p
  have hterm : ∀ i : Fin (dC + 1), ∀ j : Fin (L + 1),
      (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L *
        (if 2 * i.1 + j.1 ≤ L then a i.1 j.1 * ((2 * w * p ^ 2) ^ i.1 * p ^ j.1) else 0) =
      ∑ k : Fin (dC + 1), ∑ s : Fin (L + 1),
        if k.1 ≤ i.1 then
          if 2 * i.1 + j.1 ≤ L ∧ s.1 ≤ 2 * i.1 + j.1 then
            ((2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) * (i.1.choose k.1 : ℝ) *
              (wLoN : ℝ) ^ (i.1 - k.1) * ((wHiN - wLoN : ℤ) : ℝ) ^ k.1) *
            ((Dp : ℝ) ^ (L - (2 * i.1 + j.1) + s.1) * ((2 * i.1 + j.1).choose s.1 : ℝ) *
              (p0N : ℝ) ^ (2 * i.1 + j.1 - s.1) * a i.1 j.1) * (u ^ k.1 * q ^ s.1)
          else 0
        else 0 := by
    intro i j
    set m := 2 * i.1 + j.1
    by_cases hm : m ≤ L
    · simp only [hm, ↓reduceIte, true_and]
      have hi_le : i.1 ≤ dC := Nat.lt_succ_iff.mp i.2
      have hCpow : (Dw : ℝ) ^ dC * (2 * w * p ^ 2) ^ i.1 * p ^ j.1 =
          (2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 * p ^ m := by
        have hw : (2 * w * p ^ 2) ^ i.1 * p ^ j.1 = (2 : ℝ) ^ i.1 * w ^ i.1 * p ^ m := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_assoc, mul_assoc, ← pow_add,
            show 2 * i.1 + j.1 = m from rfl]; ring
        rw [mul_assoc, hw]
        have hDwsplit : (Dw : ℝ) ^ dC = (Dw : ℝ) ^ (dC - i.1) * (Dw : ℝ) ^ i.1 := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        have hDwne : (Dw : ℝ) ^ i.1 ≠ 0 := pow_ne_zero _ hDw
        have hw' : w = (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) / (Dw : ℝ) := by
          dsimp only [w]; ring
        rw [hDwsplit, hw', div_pow]; field_simp [hDwne]
      have hPpow : (Dp : ℝ) ^ L * p ^ m =
          (Dp : ℝ) ^ (L - m) * ((Dp : ℝ) * q + (p0N : ℝ)) ^ m := by
        have hDpsplit : (Dp : ℝ) ^ L = (Dp : ℝ) ^ (L - m) * (Dp : ℝ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        have hDpne : (Dp : ℝ) ^ m ≠ 0 := pow_ne_zero _ hDp
        have hp' : p = ((Dp : ℝ) * q + (p0N : ℝ)) / (Dp : ℝ) := by
          dsimp only [p]; field_simp [hDp]; ring
        rw [hDpsplit, hp', div_pow]; field_simp [hDpne]
      have hLHS : (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L *
            (a i.1 j.1 * ((2 * w * p ^ 2) ^ i.1 * p ^ j.1)) =
          ((2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1) *
          ((Dp : ℝ) ^ (L - m) * ((Dp : ℝ) * q + (p0N : ℝ)) ^ m) * a i.1 j.1 := by
        linear_combination (Dp : ℝ) ^ L * a i.1 j.1 * hCpow +
          (2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 * a i.1 j.1 * hPpow
      have hsumU : (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 =
          ∑ k : Fin (dC + 1), if k.1 ≤ i.1 then
            (i.1.choose k.1 : ℝ) * (wLoN : ℝ) ^ (i.1 - k.1) *
              ((wHiN - wLoN : ℤ) : ℝ) ^ k.1 * u ^ k.1 else 0 := by
        rw [add_pow, Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.1 then
          (i.1.choose k : ℝ) * (wLoN : ℝ) ^ (i.1 - k) *
            ((wHiN - wLoN : ℤ) : ℝ) ^ k * u ^ k else 0)]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi_le))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          have hki : k ≤ i.1 := by omega
          simp only [hki, ↓reduceIte, mul_pow]; ring
        · intro k _ hk; simp only [Finset.mem_range] at hk; split_ifs <;> [omega; rfl]
      have hsumQ : ((Dp : ℝ) * q + (p0N : ℝ)) ^ m =
          ∑ s : Fin (L + 1), if s.1 ≤ m then
            (Dp : ℝ) ^ s.1 * (m.choose s.1 : ℝ) * (p0N : ℝ) ^ (m - s.1) * q ^ s.1 else 0 := by
        rw [add_pow, Fin.sum_univ_eq_sum_range (fun s => if s ≤ m then
          (Dp : ℝ) ^ s * (m.choose s : ℝ) * (p0N : ℝ) ^ (m - s) * q ^ s else 0)]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))]
        · refine Finset.sum_congr rfl fun s hs => ?_
          simp only [Finset.mem_range] at hs
          have hsm : s ≤ m := by omega
          simp only [hsm, ↓reduceIte, mul_pow]; ring
        · intro s _ hs; simp only [Finset.mem_range] at hs; split_ifs <;> [omega; rfl]
      rw [hLHS, hsumU, hsumQ]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hk : k.1 ≤ i.1
      · by_cases hs : s.1 ≤ m
        · simp only [hk, hs, ↓reduceIte, pow_add]; ring
        · simp [hk, hs]
      · simp [hk]
    · simp [hm]
  unfold evalWeightedPolyR
  rw [Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
  simp_rw [hterm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  unfold conePowerR_bi
  dsimp only
  rw [Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if k.1 ≤ i then
      if 2 * i + j.1 ≤ L ∧ s.1 ≤ 2 * i + j.1 then
        ((2 : ℝ) ^ i * (Dw : ℝ) ^ (dC - i) * (i.choose k.1 : ℝ) *
          (wLoN : ℝ) ^ (i - k.1) * ((wHiN - wLoN : ℤ) : ℝ) ^ k.1) *
        ((Dp : ℝ) ^ (L - (2 * i + j.1) + s.1) * ((2 * i + j.1).choose s.1 : ℝ) *
          (p0N : ℝ) ^ (2 * i + j.1 - s.1) * a i j.1) * (u ^ k.1 * q ^ s.1)
      else 0
    else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hki : k.1 ≤ i
  · simp only [hki, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * i + j ≤ L ∧ s.1 ≤ 2 * i + j then
        ((2 : ℝ) ^ i * (Dw : ℝ) ^ (dC - i) * (i.choose k.1 : ℝ) *
          (wLoN : ℝ) ^ (i - k.1) * ((wHiN - wLoN : ℤ) : ℝ) ^ k.1) *
        ((Dp : ℝ) ^ (L - (2 * i + j) + s.1) * ((2 * i + j).choose s.1 : ℝ) *
          (p0N : ℝ) ^ (2 * i + j - s.1) * a i j) * (u ^ k.1 * q ^ s.1)
      else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [dC]
  · simp [hki]

private theorem coneBernCoeffR_eval (L : ℕ) (a : ℕ → ℕ → ℝ) (wLoN wHiN p0N : ℤ)
    (Dw Dp : ℕ) (hDw : (Dw : ℝ) ≠ 0) (hDp : (Dp : ℝ) ≠ 0) (u q : ℝ) :
    let w : ℝ := ((wLoN : ℝ) + ((wHiN - wLoN : ℤ) : ℝ) * u) / (Dw : ℝ)
    let p : ℝ := (p0N : ℝ) / (Dp : ℝ) + q
    (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L a (2 * w * p ^ 2) p =
      ∑ s : Fin (L + 1), (∑ r : Fin (L / 2 + 1),
        coneBernCoeffR L a wLoN wHiN p0N Dw Dp r s *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1 := by
  intro w p
  rw [conePowerR_bi_eval L a wLoN wHiN p0N Dw Dp hDw hDp u q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpull : (∑ k : Fin (L / 2 + 1),
      conePowerR_bi L a wLoN wHiN p0N Dw Dp k.1 s.1 * (u ^ k.1 * q ^ s.1)) =
    (∑ k : Fin (L / 2 + 1),
      conePowerR_bi L a wLoN wHiN p0N Dw Dp k.1 s.1 * u ^ k.1) * q ^ s.1 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hpull, sum_power1_eq_bern1 (L / 2) (fun k => conePowerR_bi L a wLoN wHiN p0N Dw Dp k.1 s.1) u]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hberneq : (((L / 2).choose r.1 : ℝ) *
        power1ToBern1 (L / 2) (fun k => conePowerR_bi L a wLoN wHiN p0N Dw Dp k.1 s.1) r) =
      coneBernCoeffR L a wLoN wHiN p0N Dw Dp r s := by
    unfold coneBernCoeffR power1ToBern1
    rw [Finset.mul_sum]; dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ((L / 2).choose r.1 : ℝ) *
        (if k ≤ r.1 then ((r.1.choose k : ℝ) / ((L / 2).choose k : ℝ)) *
          conePowerR_bi L a wLoN wHiN p0N Dw Dp k s.1 else 0))]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp r.2)))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have hkr : k ≤ r.1 := by omega
      have hkd : k ≤ L / 2 := le_trans hkr (Nat.lt_succ_iff.mp r.2)
      have hdk_pos : (0 : ℝ) < ((L / 2).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
      have hch : ((L / 2).choose r.1 : ℝ) * (r.1.choose k : ℝ) =
          ((L / 2).choose k : ℝ) * (((L / 2) - k).choose (r.1 - k) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := L / 2) hkr
      simp only [hkr, ↓reduceIte]
      push_cast; field_simp [hdk_pos.ne']
      linear_combination conePowerR_bi L a wLoN wHiN p0N Dw Dp k s.1 * hch
    · intro k _ hk; simp only [Finset.mem_range] at hk; split_ifs <;> [omega; simp]
  unfold bern1L
  rw [← hberneq]; ring

private theorem getD_map_range_bi {α : Type*} (f : ℕ → α) (n : ℕ) (d : α) (k : ℕ) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem coneBernShiftGridI_mem_bi {S L : ℕ} {P : WPolyI} {a : ℕ → ℕ → ℝ}
    (ha : ∀ i j, 2 * i + j ≤ L → (P.coeff i j).Mem S (a i j))
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) (r : Fin (L / 2 + 1)) (s : Fin (L + 1)) :
    (((coneBernShiftGridI L P wLoN wHiN p0N Dw Dp).getD r.1 []).getD s.1 SInterval.zero).Mem S
      (coneBernCoeffR L a wLoN wHiN p0N Dw Dp r s) := by
  unfold coneBernCoeffR coneBernShiftGridI
  dsimp only
  rw [getD_map_range_bi _ (L / 2 + 1) _ r.1 r.2,
    getD_map_range_bi _ (L + 1) _ s.1 s.2]
  refine SInterval.sumRange_mem (r.1 + 1) _ _ fun k hk => ?_
  have hk' : k < L / 2 + 1 := by omega
  rw [getD_map_range_bi _ (L / 2 + 1) _ k hk',
    getD_map_range_bi _ (L + 1) _ s.1 s.2]
  refine SInterval.mem_smulInt _ ?_
  unfold conePowerR_bi
  dsimp only
  refine SInterval.sumRange_mem (L / 2 + 1) _ _ fun i hi => ?_
  by_cases hki : k ≤ i
  · simp only [hki, ↓reduceIte]
    rw [getD_map_range_bi _ (L / 2 + 1) _ i hi,
      getD_map_range_bi _ (L + 1) _ s.1 s.2]
    have hci : (((2 : ℤ) ^ i * (Dw : ℤ) ^ (L / 2 - i) *
        (i.choose k : ℤ) * wLoN ^ (i - k) * (wHiN - wLoN) ^ k : ℤ) : ℝ) =
        (2 : ℝ) ^ i * (Dw : ℝ) ^ (L / 2 - i) *
        (i.choose k : ℝ) * (wLoN : ℝ) ^ (i - k) * ((wHiN - wLoN : ℤ) : ℝ) ^ k := by
      push_cast; ring
    rw [← hci]
    refine SInterval.mem_smulInt _ ?_
    refine SInterval.sumRange_mem (L + 1) _ _ fun j _ => ?_
    split_ifs with hm
    · have hcj : (((Dp : ℤ) ^ (L - (2 * i + j) + s.1) * ((2 * i + j).choose s.1 : ℤ) *
          p0N ^ (2 * i + j - s.1) : ℤ) : ℝ) =
          (Dp : ℝ) ^ (L - (2 * i + j) + s.1) * ((2 * i + j).choose s.1 : ℝ) *
          (p0N : ℝ) ^ (2 * i + j - s.1) := by push_cast; ring
      rw [← hcj]
      exact SInterval.mem_smulInt _ (ha i j hm.1)
    · exact SInterval.mem_zero S
  · simp only [hki, ↓reduceIte]; exact SInterval.mem_zero S

/-- Evaluates the centered cone Bernstein grid for `W : WPolyC3` on `[wLoN/Dw, wHiN/Dw]` with
`p ≥ p0N/Dp`, keeping `w0, w1, w2, wrem` separate until after the exact integer cone pullback. -/
def coneGridC3 (S L : ℕ) (hI : SInterval) (W : WPolyC3) (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) :
    List (List SInterval) :=
  let g0 := coneBernShiftGridI L W.w0 wLoN wHiN p0N Dw Dp
  let g1 := coneBernShiftGridI L W.w1 wLoN wHiN p0N Dw Dp
  let g2 := coneBernShiftGridI L W.w2 wLoN wHiN p0N Dw Dp
  let gr := coneBernShiftGridI L W.wrem wLoN wHiN p0N Dw Dp
  let symH := hI.symHalf
  let sqH := hI.sqHalf S
  (List.range (L / 2 + 1)).map fun r =>
    let r0 := g0.getD r []
    let r1 := g1.getD r []
    let r2 := g2.getD r []
    let rr := gr.getD r []
    (List.range (L + 1)).map fun s =>
      let v0 := r0.getD s SInterval.zero
      let v1 := symH.mulF S (r1.getD s SInterval.zero)
      let v2 := sqH.mulF S (r2.getD s SInterval.zero)
      let vr := rr.getD s SInterval.zero
      ((v0.add v1).add v2).add vr

/-- Entrywise `2 × 2` PSD cone check on a single `w`-slice directly on centered `WPolyC3` grids
(NO degree-`2Λ` `wpolyDetI`!). -/
def allPsdConeSliceC3 (S L : ℕ) (hsI hσI heI : SInterval) (m11 m12 m22 : WPolyC3)
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) : Bool :=
  let g11 := coneGridC3 S L hsI m11 wLoN wHiN p0N Dw Dp
  let g12 := coneGridC3 S L hσI m12 wLoN wHiN p0N Dw Dp
  let g22 := coneGridC3 S L heI m22 wLoN wHiN p0N Dw Dp
  (List.range (L / 2 + 1)).all fun r =>
    let r11 := g11.getD r []
    let r12 := g12.getD r []
    let r22 := g22.getD r []
    (List.range (L + 1)).all fun s =>
      SInterval.isPsd2 (r11.getD s SInterval.zero) (r12.getD s SInterval.zero)
        (r22.getD s SInterval.zero)

/-- Partitioned entrywise `2 × 2` PSD cone checker for centered `(m11C3, m12C3, m22C3)`. -/
def allPsdConePartitionC3 (S L : ℕ) (hsI hσI heI : SInterval) (m11 m12 m22 : WPolyC3)
    (p0N : ℤ) (Dw Dp : ℕ) : List ℤ → Bool
  | [] => false
  | [_] => false
  | [w0, w1] => decide (w0 < w1) && allPsdConeSliceC3 S L hsI hσI heI m11 m12 m22 w0 w1 p0N Dw Dp
  | w0 :: w1 :: rest =>
      decide (w0 < w1) &&
      allPsdConeSliceC3 S L hsI hσI heI m11 m12 m22 w0 w1 p0N Dw Dp &&
      allPsdConePartitionC3 S L hsI hσI heI m11 m12 m22 p0N Dw Dp (w1 :: rest)

theorem coneGridC3_mem {S L : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hW : WPolyC3Encloses S L h W f)
    {δ : ℝ} (hlo : -h ≤ δ) (hhi : δ ≤ h)
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) :
    ∃ c : Fin (L / 2 + 1) → Fin (L + 1) → ℝ,
      (∀ r s, (((coneGridC3 S L hI W wLoN wHiN p0N Dw Dp).getD r.1 []).getD s.1
          SInterval.zero).Mem S (c r s)) ∧
      ((Dw : ℝ) ≠ 0 → (Dp : ℝ) ≠ 0 → ∀ (u q : ℝ),
        let w : ℝ := ((wLoN : ℝ) + ((wHiN - wLoN : ℤ) : ℝ) * u) / (Dw : ℝ)
        let p : ℝ := (p0N : ℝ) / (Dp : ℝ) + q
        (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * f δ (2 * w * p ^ 2) p =
          ∑ s : Fin (L + 1), (∑ r : Fin (L / 2 + 1),
            c r s * (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) := by
  rcases hW with ⟨f0, f1, f2, h0, h1, h2, hrem⟩
  rcases h0 with ⟨_, a0, ha0, hf0⟩
  rcases h1 with ⟨_, a1, ha1, hf1⟩
  rcases h2 with ⟨_, a2, ha2, hf2⟩
  rcases hrem δ hlo hhi with ⟨_, ar, har, hfr⟩
  let c : Fin (L / 2 + 1) → Fin (L + 1) → ℝ := fun r s =>
    coneBernCoeffR L a0 wLoN wHiN p0N Dw Dp r s +
    δ * coneBernCoeffR L a1 wLoN wHiN p0N Dw Dp r s +
    δ ^ 2 * coneBernCoeffR L a2 wLoN wHiN p0N Dw Dp r s +
    coneBernCoeffR L ar wLoN wHiN p0N Dw Dp r s
  refine ⟨c, fun r s => ?_, fun hDw hDp u q => ?_⟩
  · unfold coneGridC3; dsimp only
    rw [getD_map_range_bi _ (L / 2 + 1) _ r.1 r.2,
      getD_map_range_bi _ (L + 1) _ s.1 s.2]
    exact SInterval.mem_add
      (SInterval.mem_add
        (SInterval.mem_add
          (coneBernShiftGridI_mem_bi ha0 wLoN wHiN p0N Dw Dp r s)
          (SInterval.mem_mulF hS (SInterval.mem_symHalf hS hh hlo hhi)
            (coneBernShiftGridI_mem_bi ha1 wLoN wHiN p0N Dw Dp r s)))
        (SInterval.mem_mulF hS (SInterval.mem_sqHalf hS hh hlo hhi)
          (coneBernShiftGridI_mem_bi ha2 wLoN wHiN p0N Dw Dp r s)))
      (coneBernShiftGridI_mem_bi har wLoN wHiN p0N Dw Dp r s)
  · intro w p
    have hsplit : f δ (2 * w * p ^ 2) p =
        evalWeightedPolyR L a0 (2 * w * p ^ 2) p +
        δ * evalWeightedPolyR L a1 (2 * w * p ^ 2) p +
        δ ^ 2 * evalWeightedPolyR L a2 (2 * w * p ^ 2) p +
        evalWeightedPolyR L ar (2 * w * p ^ 2) p := by
      have h0' := hf0 (2 * w * p ^ 2) p
      have h1' := hf1 (2 * w * p ^ 2) p
      have h2' := hf2 (2 * w * p ^ 2) p
      have hr' := hfr (2 * w * p ^ 2) p
      dsimp only at hr'
      rw [← h0', ← h1', ← h2', ← hr']; ring
    have e0 := coneBernCoeffR_eval L a0 wLoN wHiN p0N Dw Dp hDw hDp u q
    have e1 := coneBernCoeffR_eval L a1 wLoN wHiN p0N Dw Dp hDw hDp u q
    have e2 := coneBernCoeffR_eval L a2 wLoN wHiN p0N Dw Dp hDw hDp u q
    have er := coneBernCoeffR_eval L ar wLoN wHiN p0N Dw Dp hDw hDp u q
    dsimp only at e0 e1 e2 er
    have hlhs : (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * f δ (2 * w * p ^ 2) p =
        (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L a0 (2 * w * p ^ 2) p +
        δ * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L a1 (2 * w * p ^ 2) p) +
        δ ^ 2 * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L a2 (2 * w * p ^ 2) p) +
        (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L ar (2 * w * p ^ 2) p := by
      rw [hsplit]; ring
    rw [hlhs, e0, e1, e2, er]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    simp only [← mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [c]; ring

theorem WPolyC3Encloses.quadForm_nonneg_on_cone_slice_c3 {S L : ℕ} (hS : 0 < S)
    {hs hσ he : ℝ} {hsI hσI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhσ : hσI.Mem S hσ) (hhe : heI.Mem S he)
    {m11 m12 m22 : WPolyC3} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (h11 : WPolyC3Encloses S L hs m11 f11)
    (h12 : WPolyC3Encloses S L hσ m12 f12)
    (h22 : WPolyC3Encloses S L he m22 f22)
    {δs δσ δe : ℝ}
    (hδs0 : -hs ≤ δs) (hδs1 : δs ≤ hs)
    (hδσ0 : -hσ ≤ δσ) (hδσ1 : δσ ≤ hσ)
    (hδe0 : -he ≤ δe) (hδe1 : δe ≤ he)
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) (hDw : 0 < Dw) (hDp : 0 < Dp) (hw : wLoN < wHiN)
    (hok : allPsdConeSliceC3 S L hsI hσI heI m11 m12 m22 wLoN wHiN p0N Dw Dp = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wLoN : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wHiN : ℝ) / (Dw : ℝ)) * p ^ 2) (x y : ℝ) :
    0 ≤ x ^ 2 * f11 δs C p + 2 * x * y * f12 δσ C p + y ^ 2 * f22 δe C p := by
  have hDw_pos : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDp_pos : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hdw_pos : (0 : ℝ) < ((wHiN - wLoN : ℤ) : ℝ) := by
    have : (wLoN : ℝ) < (wHiN : ℝ) := by exact_mod_cast hw
    push_cast; linarith
  have hscale_pos : (0 : ℝ) < (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L :=
    mul_pos (pow_pos hDw_pos _) (pow_pos hDp_pos _)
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
  obtain ⟨c11, hc11_mem, hc11_ev⟩ := coneGridC3_mem hS hhs h11 hδs0 hδs1 wLoN wHiN p0N Dw Dp
  obtain ⟨c12, hc12_mem, hc12_ev⟩ := coneGridC3_mem hS hhσ h12 hδσ0 hδσ1 wLoN wHiN p0N Dw Dp
  obtain ⟨c22, hc22_mem, hc22_ev⟩ := coneGridC3_mem hS hhe h22 hδe0 hδe1 wLoN wHiN p0N Dw Dp
  have e11 := hc11_ev hDw_pos.ne' hDp_pos.ne' u q
  have e12 := hc12_ev hDw_pos.ne' hDp_pos.ne' u q
  have e22 := hc22_ev hDw_pos.ne' hDp_pos.ne' u q
  dsimp only at e11 e12 e22
  rw [hp_eq, hC_eq] at e11 e12 e22
  unfold allPsdConeSliceC3 at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hnn : 0 ≤ (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L *
      (x ^ 2 * f11 δs C p + 2 * x * y * f12 δσ C p + y ^ 2 * f22 δe C p) := by
    have hlhs : (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L *
          (x ^ 2 * f11 δs C p + 2 * x * y * f12 δσ C p + y ^ 2 * f22 δe C p) =
        x ^ 2 * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * f11 δs C p) +
        2 * x * y * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * f12 δσ C p) +
        y ^ 2 * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * f22 δe C p) := by ring
    rw [hlhs, e11, e12, e22]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun s _ => ?_
    have hrow_eq : x ^ 2 * ((∑ r : Fin (L / 2 + 1), c11 r s *
            (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) +
        2 * x * y * ((∑ r : Fin (L / 2 + 1), c12 r s *
            (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) +
        y ^ 2 * ((∑ r : Fin (L / 2 + 1), c22 r s *
            (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) =
        (∑ r : Fin (L / 2 + 1),
          (x ^ 2 * c11 r s + 2 * x * y * c12 r s + y ^ 2 * c22 r s) *
            (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1 := by
      rw [Finset.sum_mul]
      simp only [← mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrow_eq]
    refine mul_nonneg (Finset.sum_nonneg fun r _ => ?_) (pow_nonneg hq s.1)
    have hpsd_rs := SInterval.quadForm_nonneg_of_isPsd2 hS (hc11_mem r s) (hc12_mem r s)
      (hc22_mem r s) (hok r.1 r.2 s.1 s.2) x y
    exact mul_nonneg hpsd_rs (mul_nonneg (pow_nonneg hu0 r.1) (pow_nonneg (by linarith) _))
  exact nonneg_of_mul_nonneg_right hnn hscale_pos

private theorem WPolyC3Encloses.quadForm_nonneg_on_cone_c3_aux {S L : ℕ} (hS : 0 < S)
    {hs hσ he : ℝ} {hsI hσI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhσ : hσI.Mem S hσ) (hhe : heI.Mem S he)
    {m11 m12 m22 : WPolyC3} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (h11 : WPolyC3Encloses S L hs m11 f11)
    (h12 : WPolyC3Encloses S L hσ m12 f12)
    (h22 : WPolyC3Encloses S L he m22 f22)
    {δs δσ δe : ℝ}
    (hδs0 : -hs ≤ δs) (hδs1 : δs ≤ hs)
    (hδσ0 : -hσ ≤ δσ) (hδσ1 : δσ ≤ hσ)
    (hδe0 : -he ≤ δe) (hδe1 : δe ≤ he)
    (p0N : ℤ) (Dw Dp : ℕ) (hDw : 0 < Dw) (hDp : 0 < Dp)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p) (x y : ℝ) :
    ∀ (rest : List ℤ) (w0 w1 : ℤ),
      allPsdConePartitionC3 S L hsI hσI heI m11 m12 m22 p0N Dw Dp (w0 :: w1 :: rest) = true →
      2 * ((w0 : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C →
      C ≤ 2 * (((w0 :: w1 :: rest).getLast (List.cons_ne_nil _ _) : ℝ) / (Dw : ℝ)) * p ^ 2 →
      0 ≤ x ^ 2 * f11 δs C p + 2 * x * y * f12 δσ C p + y ^ 2 * f22 δe C p := by
  intro rest
  induction rest with
  | nil =>
    intro w0 w1 h h0 h1
    simp only [allPsdConePartitionC3, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.getLast_cons_cons, List.getLast_singleton] at h1
    exact WPolyC3Encloses.quadForm_nonneg_on_cone_slice_c3 hS hhs hhσ hhe h11 h12 h22
      hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1 w0 w1 p0N Dw Dp hDw hDp h.1 h.2 hp hp_pos h0 h1 x y
  | cons w2 tail ih =>
    intro w0 w1 h h0 h1
    simp only [allPsdConePartitionC3, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hmid : C ≤ 2 * ((w1 : ℝ) / (Dw : ℝ)) * p ^ 2
    · exact WPolyC3Encloses.quadForm_nonneg_on_cone_slice_c3 hS hhs hhσ hhe h11 h12 h22
        hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1 w0 w1 p0N Dw Dp hDw hDp h.1.1 h.1.2 hp hp_pos h0 hmid x y
    · push Not at hmid
      have hlast : (w0 :: w1 :: w2 :: tail).getLast (List.cons_ne_nil _ _) =
          (w1 :: w2 :: tail).getLast (List.cons_ne_nil _ _) := by simp
      rw [hlast] at h1
      exact ih w1 w2 h.2 hmid.le h1

/-- **Kernel-fast entrywise `2 × 2` PSD cone certification for centered `(m11C3, m12C3, m22C3)`
(50× faster than `wpolyDetI`, zero degree-`2Λ` blowup!).** -/
theorem WPolyC3Encloses.quadForm_nonneg_on_cone_c3 {S L : ℕ} (hS : 0 < S)
    {hs hσ he : ℝ} {hsI hσI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhσ : hσI.Mem S hσ) (hhe : heI.Mem S he)
    {m11 m12 m22 : WPolyC3} {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (h11 : WPolyC3Encloses S L hs m11 f11)
    (h12 : WPolyC3Encloses S L hσ m12 f12)
    (h22 : WPolyC3Encloses S L he m22 f22)
    {δs δσ δe : ℝ}
    (hδs0 : -hs ≤ δs) (hδs1 : δs ≤ hs)
    (hδσ0 : -hσ ≤ δσ) (hδσ1 : δσ ≤ hσ)
    (hδe0 : -he ≤ δe) (hδe1 : δe ≤ he)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (h : allPsdConePartitionC3 S L hsI hσI heI m11 m12 m22 p0N Dw Dp ws = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) (x y : ℝ) :
    0 ≤ x ^ 2 * f11 δs C p + 2 * x * y * f12 δσ C p + y ^ 2 * f22 δe C p := by
  match ws with
  | [] => simp [allPsdConePartitionC3] at h
  | [_] => simp [allPsdConePartitionC3] at h
  | w0 :: w1 :: rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    simp only [Option.some.injEq] at hlast
    rw [← hlast] at hC1
    exact WPolyC3Encloses.quadForm_nonneg_on_cone_c3_aux hS hhs hhσ hhe h11 h12 h22
      hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1 p0N Dw Dp hDw hDp hp hp_pos x y rest w0 w1 h hC0 hC1

/-- Bivariate centered quadratic `WPolyI` model directly in `(ts, te) ∈ [-hs, hs] × [-he, he]`:
`f(ts, te, C, p) = f00 + ts f_s + te f_e + ts² f_ss + ts te f_se + te² f_ee + r(ts, te, C, p)`. -/
structure WPolyQ2 where
  w00 : WPolyI
  ws : WPolyI
  we : WPolyI
  wss : WPolyI
  wse : WPolyI
  wee : WPolyI
  wrem : WPolyI
deriving Repr, DecidableEq

/-- Forces all seven `WPolyI` tables of a `WPolyQ2` to kernel literals. -/
def WPolyQ2.strict {α : Type*} (P : WPolyQ2) (k : WPolyQ2 → α) : α :=
  match P with
  | ⟨w00, ws, we, wss, wse, wee, wrem⟩ =>
    SInterval.strictTable w00 fun w00' => SInterval.strictTable ws fun ws' =>
    SInterval.strictTable we fun we' => SInterval.strictTable wss fun wss' =>
    SInterval.strictTable wse fun wse' => SInterval.strictTable wee fun wee' =>
    SInterval.strictTable wrem fun wrem' => k ⟨w00', ws', we', wss', wse', wee', wrem'⟩

@[simp] theorem WPolyQ2.strict_eq {α : Type*} (P : WPolyQ2) (k : WPolyQ2 → α) :
    P.strict k = k P := by
  cases P; simp only [WPolyQ2.strict, SInterval.strictTable_eq]

def WPolyQ2.zero : WPolyQ2 :=
  ⟨WPolyI.zero, WPolyI.zero, WPolyI.zero, WPolyI.zero, WPolyI.zero, WPolyI.zero, WPolyI.zero⟩

def WPolyQ2.checkEncloses (L : ℕ) (P Q : WPolyQ2) : Bool :=
  P.strict fun P =>
    WPolyI.checkEncloses L P.w00 Q.w00 &&
    WPolyI.checkEncloses L P.ws Q.ws &&
    WPolyI.checkEncloses L P.we Q.we &&
    WPolyI.checkEncloses L P.wss Q.wss &&
    WPolyI.checkEncloses L P.wse Q.wse &&
    WPolyI.checkEncloses L P.wee Q.wee &&
    WPolyI.checkEncloses L P.wrem Q.wrem

def WPolyQ2.add (L : ℕ) (P Q : WPolyQ2) : WPolyQ2 :=
  P.strict fun P => Q.strict fun Q =>
    ⟨WPolyI.add L P.w00 Q.w00, WPolyI.add L P.ws Q.ws, WPolyI.add L P.we Q.we,
     WPolyI.add L P.wss Q.wss, WPolyI.add L P.wse Q.wse, WPolyI.add L P.wee Q.wee,
     WPolyI.add L P.wrem Q.wrem⟩

def WPolyQ2.sub (L : ℕ) (P Q : WPolyQ2) : WPolyQ2 :=
  P.strict fun P => Q.strict fun Q =>
    ⟨WPolyI.sub L P.w00 Q.w00, WPolyI.sub L P.ws Q.ws, WPolyI.sub L P.we Q.we,
     WPolyI.sub L P.wss Q.wss, WPolyI.sub L P.wse Q.wse, WPolyI.sub L P.wee Q.wee,
     WPolyI.sub L P.wrem Q.wrem⟩

/-- Semantics of `WPolyQ2` on `[-hs, hs] × [-he, he]`. -/
def WPolyQ2Encloses (S L : ℕ) (hs he : ℝ) (W : WPolyQ2) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ f00 fs fe fss fse fee : ℝ → ℝ → ℝ,
    WPolyEncloses S L W.w00 f00 ∧
    WPolyEncloses S L W.ws fs ∧
    WPolyEncloses S L W.we fe ∧
    WPolyEncloses S L W.wss fss ∧
    WPolyEncloses S L W.wse fse ∧
    WPolyEncloses S L W.wee fee ∧
    ∀ ts te : ℝ, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
      WPolyEncloses S L W.wrem (fun C p =>
        f ts te C p - (f00 C p + ts * fs C p + te * fe C p +
          ts ^ 2 * fss C p + (ts * te) * fse C p + te ^ 2 * fee C p))

theorem WPolyQ2Encloses.of_checkEncloses {S L : ℕ} (hS : 0 < S) {hs he : ℝ} {P Q : WPolyQ2}
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hP : WPolyQ2Encloses S L hs he P f)
    (hchk : WPolyQ2.checkEncloses L P Q = true) :
    WPolyQ2Encloses S L hs he Q f := by
  unfold WPolyQ2.checkEncloses at hchk
  simp only [WPolyQ2.strict_eq, Bool.and_eq_true] at hchk
  rcases hP with ⟨f00, fs, fe, fss, fse, fee, h00, hs_, he_, hss, hse, hee, hrem⟩
  exact ⟨f00, fs, fe, fss, fse, fee,
    h00.of_checkEncloses hS hchk.1.1.1.1.1.1,
    hs_.of_checkEncloses hS hchk.1.1.1.1.1.2,
    he_.of_checkEncloses hS hchk.1.1.1.1.2,
    hss.of_checkEncloses hS hchk.1.1.1.2,
    hse.of_checkEncloses hS hchk.1.1.2,
    hee.of_checkEncloses hS hchk.1.2,
    fun ts te hts0 hts1 hte0 hte1 => (hrem ts te hts0 hts1 hte0 hte1).of_checkEncloses hS hchk.2⟩

theorem WPolyQ2Encloses.add {S L : ℕ} {hs he : ℝ} {P Q : WPolyQ2} {f g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hP : WPolyQ2Encloses S L hs he P f) (hQ : WPolyQ2Encloses S L hs he Q g) :
    WPolyQ2Encloses S L hs he (WPolyQ2.add L P Q) (fun ts te C p => f ts te C p + g ts te C p) := by
  unfold WPolyQ2.add; simp only [WPolyQ2.strict_eq]
  rcases hP with ⟨a00, as_, ae, ass, ase, aee, ha00, has_, hae, hass, hase, haee, har⟩
  rcases hQ with ⟨b00, bs, be, bss, bse, bee, hb00, hbs, hbe, hbss, hbse, hbee, hbr⟩
  refine ⟨fun C p => a00 C p + b00 C p, fun C p => as_ C p + bs C p, fun C p => ae C p + be C p,
    fun C p => ass C p + bss C p, fun C p => ase C p + bse C p, fun C p => aee C p + bee C p,
    WPolyEncloses.add ha00 hb00, WPolyEncloses.add has_ hbs, WPolyEncloses.add hae hbe,
    WPolyEncloses.add hass hbss, WPolyEncloses.add hase hbse, WPolyEncloses.add haee hbee,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hsum := WPolyEncloses.add (har ts te hts0 hts1 hte0 hte1) (hbr ts te hts0 hts1 hte0 hte1)
  have heq : (fun C p => f ts te C p + g ts te C p -
      (a00 C p + b00 C p + ts * (as_ C p + bs C p) + te * (ae C p + be C p) +
        ts ^ 2 * (ass C p + bss C p) + ts * te * (ase C p + bse C p) +
        te ^ 2 * (aee C p + bee C p))) =
      (fun C p => (f ts te C p - (a00 C p + ts * as_ C p + te * ae C p +
        ts ^ 2 * ass C p + ts * te * ase C p + te ^ 2 * aee C p)) +
        (g ts te C p - (b00 C p + ts * bs C p + te * be C p +
          ts ^ 2 * bss C p + ts * te * bse C p + te ^ 2 * bee C p))) := by
    ext C p; ring
  rw [heq]; exact hsum

theorem WPolyQ2Encloses.sub {S L : ℕ} {hs he : ℝ} {P Q : WPolyQ2} {f g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hP : WPolyQ2Encloses S L hs he P f) (hQ : WPolyQ2Encloses S L hs he Q g) :
    WPolyQ2Encloses S L hs he (WPolyQ2.sub L P Q) (fun ts te C p => f ts te C p - g ts te C p) := by
  unfold WPolyQ2.sub; simp only [WPolyQ2.strict_eq]
  rcases hP with ⟨a00, as_, ae, ass, ase, aee, ha00, has_, hae, hass, hase, haee, har⟩
  rcases hQ with ⟨b00, bs, be, bss, bse, bee, hb00, hbs, hbe, hbss, hbse, hbee, hbr⟩
  refine ⟨fun C p => a00 C p - b00 C p, fun C p => as_ C p - bs C p, fun C p => ae C p - be C p,
    fun C p => ass C p - bss C p, fun C p => ase C p - bse C p, fun C p => aee C p - bee C p,
    WPolyEncloses.sub ha00 hb00, WPolyEncloses.sub has_ hbs, WPolyEncloses.sub hae hbe,
    WPolyEncloses.sub hass hbss, WPolyEncloses.sub hase hbse, WPolyEncloses.sub haee hbee,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hdif := WPolyEncloses.sub (har ts te hts0 hts1 hte0 hte1) (hbr ts te hts0 hts1 hte0 hte1)
  have heq : (fun C p => f ts te C p - g ts te C p -
      (a00 C p - b00 C p + ts * (as_ C p - bs C p) + te * (ae C p - be C p) +
        ts ^ 2 * (ass C p - bss C p) + ts * te * (ase C p - bse C p) +
        te ^ 2 * (aee C p - bee C p))) =
      (fun C p => (f ts te C p - (a00 C p + ts * as_ C p + te * ae C p +
        ts ^ 2 * ass C p + ts * te * ase C p + te ^ 2 * aee C p)) -
        (g ts te C p - (b00 C p + ts * bs C p + te * be C p +
          ts ^ 2 * bss C p + ts * te * bse C p + te ^ 2 * bee C p))) := by
    ext C p; ring
  rw [heq]; exact hdif

/-- 9-point bidegree-`(2, 2)` Bernstein positivity check on 7 `SInterval`s
`c0 + cs*ts + ce*te + css*ts² + cse*ts*te + cee*te² + rem` over `[-hs, hs] × [-he, he]`. -/
def isNonnegBern9I (S : ℕ) (hsI heI : SInterval)
    (c0 cs ce css cse cee rem : SInterval) : Bool :=
  hsI.strict fun hsI => heI.strict fun heI =>
  (c0.add rem).strict fun c0r =>
  (cs.mulF S hsI).strict fun aS =>
  (ce.mulF S heI).strict fun aE =>
  (css.mulF S (hsI.mulF S hsI)).strict fun aSS =>
  (cse.mulF S (hsI.mulF S heI)).strict fun aSE =>
  (cee.mulF S (heI.mulF S heI)).strict fun aEE =>
    (((((c0r.sub aS).sub aE).add aSS).add aSE).add aEE).isNonneg &&
    ((((c0r.sub aS).add aSS).sub aEE)).isNonneg &&
    (((((c0r.sub aS).add aE).add aSS).sub aSE).add aEE).isNonneg &&
    ((((c0r.sub aE).sub aSS).add aEE)).isNonneg &&
    (((c0r.sub aSS).sub aEE)).isNonneg &&
    ((((c0r.add aE).sub aSS).add aEE)).isNonneg &&
    (((((c0r.add aS).sub aE).add aSS).sub aSE).add aEE).isNonneg &&
    ((((c0r.add aS).add aSS).sub aEE)).isNonneg &&
    (((((c0r.add aS).add aE).add aSS).add aSE).add aEE).isNonneg

theorem nonneg_of_isNonnegBern9I {S : ℕ} (hS : 0 < S)
    {hs he ts te : ℝ} {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he)
    {c0I csI ceI cssI cseI ceeI remI : SInterval}
    {c0 cs ce css cse cee rem : ℝ}
    (hc0 : c0I.Mem S c0) (hcs : csI.Mem S cs) (hce : ceI.Mem S ce)
    (hcss : cssI.Mem S css) (hcse : cseI.Mem S cse) (hcee : ceeI.Mem S cee)
    (hrem : remI.Mem S rem)
    (hok : isNonnegBern9I S hsI heI c0I csI ceI cssI cseI ceeI remI = true) :
    0 ≤ (c0 + rem) + cs * ts + ce * te + css * ts ^ 2 + cse * (ts * te) + cee * te ^ 2 := by
  unfold isNonnegBern9I at hok
  simp only [SInterval.strict_eq, Bool.and_eq_true] at hok
  have hc0r := SInterval.mem_add hc0 hrem
  have haS := SInterval.mem_mulF hS hcs hhs
  have haE := SInterval.mem_mulF hS hce hhe
  have haSS : (cssI.mulF S (hsI.mulF S hsI)).Mem S (css * hs ^ 2) := by
    have h := SInterval.mem_mulF hS hcss (SInterval.mem_mulF hS hhs hhs)
    convert h using 1; ring
  have haSE := SInterval.mem_mulF hS hcse (SInterval.mem_mulF hS hhs hhe)
  have haEE : (ceeI.mulF S (heI.mulF S heI)).Mem S (cee * he ^ 2) := by
    have h := SInterval.mem_mulF hS hcee (SInterval.mem_mulF hS hhe hhe)
    convert h using 1; ring
  refine quad2_nonneg_of_bern9 hhs_nn hhe_nn hts0 hts1 hte0 hte1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add
        (SInterval.mem_sub (SInterval.mem_sub hc0r haS) haE) haSS) haSE) haEE)
      hok.1.1.1.1.1.1.1.1
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_sub (SInterval.mem_add (SInterval.mem_sub hc0r haS) haSS) haEE)
      hok.1.1.1.1.1.1.1.2
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_add (SInterval.mem_sub (SInterval.mem_add
        (SInterval.mem_add (SInterval.mem_sub hc0r haS) haE) haSS) haSE) haEE)
      hok.1.1.1.1.1.1.2
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_add (SInterval.mem_sub (SInterval.mem_sub hc0r haE) haSS) haEE)
      hok.1.1.1.1.1.2
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_sub (SInterval.mem_sub hc0r haSS) haEE)
      hok.1.1.1.1.2
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_add (SInterval.mem_sub (SInterval.mem_add hc0r haE) haSS) haEE)
      hok.1.1.1.2
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_add (SInterval.mem_sub (SInterval.mem_add
        (SInterval.mem_sub (SInterval.mem_add hc0r haS) haE) haSS) haSE) haEE)
      hok.1.1.2
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_sub (SInterval.mem_add (SInterval.mem_add hc0r haS) haSS) haEE)
      hok.1.2
  · exact SInterval.nonneg_of_isNonneg hS
      (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add
        (SInterval.mem_add (SInterval.mem_add hc0r haS) haE) haSS) haSE) haEE)
      hok.2

/-- Exact 9-point bidegree-`(2, 2)` Bernstein cone slice check on `WPolyQ2` (zero diamond-to-box
overestimation!). -/
def allNonnegConeSliceQ2 (S L : ℕ) (hsI heI : SInterval) (W : WPolyQ2)
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) : Bool :=
  let g00 := coneBernShiftGridI L W.w00 wLoN wHiN p0N Dw Dp
  let gs := coneBernShiftGridI L W.ws wLoN wHiN p0N Dw Dp
  let ge := coneBernShiftGridI L W.we wLoN wHiN p0N Dw Dp
  let gss := coneBernShiftGridI L W.wss wLoN wHiN p0N Dw Dp
  let gse := coneBernShiftGridI L W.wse wLoN wHiN p0N Dw Dp
  let gee := coneBernShiftGridI L W.wee wLoN wHiN p0N Dw Dp
  let gr := coneBernShiftGridI L W.wrem wLoN wHiN p0N Dw Dp
  (List.range (L / 2 + 1)).all fun r =>
    let r00 := g00.getD r []
    let rs := gs.getD r []
    let re := ge.getD r []
    let rss := gss.getD r []
    let rse := gse.getD r []
    let ree := gee.getD r []
    let rr := gr.getD r []
    (List.range (L + 1)).all fun s =>
      isNonnegBern9I S hsI heI
        (r00.getD s SInterval.zero) (rs.getD s SInterval.zero) (re.getD s SInterval.zero)
        (rss.getD s SInterval.zero) (rse.getD s SInterval.zero) (ree.getD s SInterval.zero)
        (rr.getD s SInterval.zero)

/-- Partitioned cone positivity checker for `WPolyQ2`. -/
def allNonnegConePartitionQ2 (S L : ℕ) (hsI heI : SInterval) (W : WPolyQ2)
    (p0N : ℤ) (Dw Dp : ℕ) : List ℤ → Bool
  | [] => false
  | [_] => false
  | [w0, w1] => decide (w0 < w1) && allNonnegConeSliceQ2 S L hsI heI W w0 w1 p0N Dw Dp
  | w0 :: w1 :: rest =>
      decide (w0 < w1) &&
      allNonnegConeSliceQ2 S L hsI heI W w0 w1 p0N Dw Dp &&
      allNonnegConePartitionQ2 S L hsI heI W p0N Dw Dp (w1 :: rest)

theorem WPolyQ2Encloses.nonneg_on_cone_slice_q2 {S L : ℕ} (hS : 0 < S)
    {hs he ts te : ℝ} {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he)
    {W : WPolyQ2} {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hW : WPolyQ2Encloses S L hs he W f)
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) (hDw : 0 < Dw) (hDp : 0 < Dp) (hw : wLoN < wHiN)
    (hok : allNonnegConeSliceQ2 S L hsI heI W wLoN wHiN p0N Dw Dp = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wLoN : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wHiN : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ f ts te C p := by
  have hDw_pos : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDp_pos : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hdw_pos : (0 : ℝ) < ((wHiN - wLoN : ℤ) : ℝ) := by
    have : (wLoN : ℝ) < (wHiN : ℝ) := by exact_mod_cast hw
    push_cast; linarith
  have hscale_pos : (0 : ℝ) < (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L :=
    mul_pos (pow_pos hDw_pos _) (pow_pos hDp_pos _)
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
  rcases hW with ⟨f00, fs, fe, fss, fse, fee, h00, hs_, he_, hss, hse, hee, hrem⟩
  rcases h00 with ⟨_, a00, ha00, hf00⟩
  rcases hs_ with ⟨_, as_, has_, hfs⟩
  rcases he_ with ⟨_, ae, hae, hfe⟩
  rcases hss with ⟨_, ass, hass, hfss⟩
  rcases hse with ⟨_, ase, hase, hfse⟩
  rcases hee with ⟨_, aee, haee, hfee⟩
  rcases hrem ts te hts0 hts1 hte0 hte1 with ⟨_, ar, har, hfr⟩
  have e00 := coneBernCoeffR_eval L a00 wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  have es_ := coneBernCoeffR_eval L as_ wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  have ee := coneBernCoeffR_eval L ae wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  have ess := coneBernCoeffR_eval L ass wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  have ese := coneBernCoeffR_eval L ase wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  have eee := coneBernCoeffR_eval L aee wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  have er := coneBernCoeffR_eval L ar wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  dsimp only at e00 es_ ee ess ese eee er
  rw [hp_eq, hC_eq] at e00 es_ ee ess ese eee er
  unfold allNonnegConeSliceQ2 at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hsplit : f ts te C p =
      evalWeightedPolyR L a00 C p + ts * evalWeightedPolyR L as_ C p +
      te * evalWeightedPolyR L ae C p + ts ^ 2 * evalWeightedPolyR L ass C p +
      (ts * te) * evalWeightedPolyR L ase C p + te ^ 2 * evalWeightedPolyR L aee C p +
      evalWeightedPolyR L ar C p := by
    have h0' := hf00 C p; have h1' := hfs C p; have h2' := hfe C p
    have h3' := hfss C p; have h4' := hfse C p; have h5' := hfee C p; have hr' := hfr C p
    dsimp only at hr'
    rw [← h0', ← h1', ← h2', ← h3', ← h4', ← h5', ← hr']; ring
  have hnn : 0 ≤ (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * f ts te C p := by
    have hlhs : (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * f ts te C p =
        (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L a00 C p +
        ts * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L as_ C p) +
        te * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L ae C p) +
        ts ^ 2 * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L ass C p) +
        (ts * te) * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L ase C p) +
        te ^ 2 * ((Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L aee C p) +
        (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L ar C p := by
      rw [hsplit]; ring
    rw [hlhs, e00, es_, ee, ess, ese, eee, er]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun s _ => ?_
    have hrow :
        (∑ r : Fin (L / 2 + 1), coneBernCoeffR L a00 wLoN wHiN p0N Dw Dp r s *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1 +
        ts * ((∑ r : Fin (L / 2 + 1), coneBernCoeffR L as_ wLoN wHiN p0N Dw Dp r s *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) +
        te * ((∑ r : Fin (L / 2 + 1), coneBernCoeffR L ae wLoN wHiN p0N Dw Dp r s *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) +
        ts ^ 2 * ((∑ r : Fin (L / 2 + 1), coneBernCoeffR L ass wLoN wHiN p0N Dw Dp r s *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) +
        (ts * te) * ((∑ r : Fin (L / 2 + 1), coneBernCoeffR L ase wLoN wHiN p0N Dw Dp r s *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) +
        te ^ 2 * ((∑ r : Fin (L / 2 + 1), coneBernCoeffR L aee wLoN wHiN p0N Dw Dp r s *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1) +
        (∑ r : Fin (L / 2 + 1), coneBernCoeffR L ar wLoN wHiN p0N Dw Dp r s *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1 =
        (∑ r : Fin (L / 2 + 1),
          ((coneBernCoeffR L a00 wLoN wHiN p0N Dw Dp r s +
            coneBernCoeffR L ar wLoN wHiN p0N Dw Dp r s) +
            coneBernCoeffR L as_ wLoN wHiN p0N Dw Dp r s * ts +
            coneBernCoeffR L ae wLoN wHiN p0N Dw Dp r s * te +
            coneBernCoeffR L ass wLoN wHiN p0N Dw Dp r s * ts ^ 2 +
            coneBernCoeffR L ase wLoN wHiN p0N Dw Dp r s * (ts * te) +
            coneBernCoeffR L aee wLoN wHiN p0N Dw Dp r s * te ^ 2) *
          (u ^ r.1 * (1 - u) ^ (L / 2 - r.1))) * q ^ s.1 := by
      rw [Finset.sum_mul]
      simp only [← mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrow]
    refine mul_nonneg (Finset.sum_nonneg fun r _ => ?_) (pow_nonneg hq s.1)
    have hcoeff := nonneg_of_isNonnegBern9I hS hhs hhe hhs_nn hhe_nn hts0 hts1 hte0 hte1
      (coneBernShiftGridI_mem_bi ha00 wLoN wHiN p0N Dw Dp r s)
      (coneBernShiftGridI_mem_bi has_ wLoN wHiN p0N Dw Dp r s)
      (coneBernShiftGridI_mem_bi hae wLoN wHiN p0N Dw Dp r s)
      (coneBernShiftGridI_mem_bi hass wLoN wHiN p0N Dw Dp r s)
      (coneBernShiftGridI_mem_bi hase wLoN wHiN p0N Dw Dp r s)
      (coneBernShiftGridI_mem_bi haee wLoN wHiN p0N Dw Dp r s)
      (coneBernShiftGridI_mem_bi har wLoN wHiN p0N Dw Dp r s)
      (hok r.1 r.2 s.1 s.2)
    exact mul_nonneg hcoeff (mul_nonneg (pow_nonneg hu0 r.1) (pow_nonneg (by linarith) _))
  exact nonneg_of_mul_nonneg_right hnn hscale_pos

private theorem WPolyQ2Encloses.nonneg_on_cone_q2_aux {S L : ℕ} (hS : 0 < S)
    {hs he ts te : ℝ} {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he)
    {W : WPolyQ2} {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hW : WPolyQ2Encloses S L hs he W f)
    (p0N : ℤ) (Dw Dp : ℕ) (hDw : 0 < Dw) (hDp : 0 < Dp)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p) :
    ∀ (rest : List ℤ) (w0 w1 : ℤ),
      allNonnegConePartitionQ2 S L hsI heI W p0N Dw Dp (w0 :: w1 :: rest) = true →
      2 * ((w0 : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C →
      C ≤ 2 * (((w0 :: w1 :: rest).getLast (List.cons_ne_nil _ _) : ℝ) / (Dw : ℝ)) * p ^ 2 →
      0 ≤ f ts te C p := by
  intro rest
  induction rest with
  | nil =>
    intro w0 w1 h h0 h1
    simp only [allNonnegConePartitionQ2, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.getLast_cons_cons, List.getLast_singleton] at h1
    exact hW.nonneg_on_cone_slice_q2 hS hhs hhe hhs_nn hhe_nn hts0 hts1 hte0 hte1
      w0 w1 p0N Dw Dp hDw hDp h.1 h.2 hp hp_pos h0 h1
  | cons w2 tail ih =>
    intro w0 w1 h h0 h1
    simp only [allNonnegConePartitionQ2, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hmid : C ≤ 2 * ((w1 : ℝ) / (Dw : ℝ)) * p ^ 2
    · exact hW.nonneg_on_cone_slice_q2 hS hhs hhe hhs_nn hhe_nn hts0 hts1 hte0 hte1
        w0 w1 p0N Dw Dp hDw hDp h.1.1 h.1.2 hp hp_pos h0 hmid
    · push Not at hmid
      have hlast : (w0 :: w1 :: w2 :: tail).getLast (List.cons_ne_nil _ _) =
          (w1 :: w2 :: tail).getLast (List.cons_ne_nil _ _) := by simp
      rw [hlast] at h1
      exact ih w1 w2 h.2 hmid.le h1

theorem WPolyQ2Encloses.nonneg_on_cone_q2 {S L : ℕ} (hS : 0 < S)
    {hs he ts te : ℝ} {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he)
    {W : WPolyQ2} {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hW : WPolyQ2Encloses S L hs he W f)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (h : allNonnegConePartitionQ2 S L hsI heI W p0N Dw Dp ws = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ f ts te C p := by
  match ws with
  | [] => simp [allNonnegConePartitionQ2] at h
  | [_] => simp [allNonnegConePartitionQ2] at h
  | w0 :: w1 :: rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    simp only [Option.some.injEq] at hlast
    rw [← hlast] at hC1
    exact hW.nonneg_on_cone_q2_aux hS hhs hhe hhs_nn hhe_nn hts0 hts1 hte0 hte1
      p0N Dw Dp hDw hDp hp hp_pos rest w0 w1 h hC0 hC1

end EntrywiseConeAndQ2

/-! ## B. Centered `WPolyC3` Casimir Tables (`pmTableC3`, `rpTableC3`) & `OddPsiQ2` -/

section CasimirC3AndOddQ2

def WPolyC3.const (W : WPolyI) : WPolyC3 :=
  ⟨W, WPolyI.zero, WPolyI.zero, WPolyI.zero⟩

def WPolyC3.sub (L : ℕ) (P Q : WPolyC3) : WPolyC3 :=
  P.strict fun P => Q.strict fun Q =>
    ⟨WPolyI.sub L P.w0 Q.w0, WPolyI.sub L P.w1 Q.w1, WPolyI.sub L P.w2 Q.w2,
      WPolyI.sub L P.wrem Q.wrem⟩

def WPolyC3.neg (L : ℕ) (P : WPolyC3) : WPolyC3 :=
  P.strict fun P =>
    ⟨WPolyI.neg L P.w0, WPolyI.neg L P.w1, WPolyI.neg L P.w2, WPolyI.neg L P.wrem⟩

def WPolyC3.smulInt (L : ℕ) (c : ℤ) (P : WPolyC3) : WPolyC3 :=
  P.strict fun P =>
    ⟨WPolyI.smulInt L c P.w0, WPolyI.smulInt L c P.w1, WPolyI.smulInt L c P.w2,
      WPolyI.smulInt L c P.wrem⟩

def WPolyC3.shiftC (L : ℕ) (P : WPolyC3) : WPolyC3 :=
  P.strict fun P =>
    ⟨WPolyI.shiftC L P.w0, WPolyI.shiftC L P.w1, WPolyI.shiftC L P.w2, WPolyI.shiftC L P.wrem⟩

/-- Multiplies a `WPolyC3` by a scalar `SPoly3` in the same centered variable `δ ∈ [-h, h]`. -/
def WPolyC3.smulSPoly3 (S L : ℕ) (hI : SInterval) (A : SPoly3) (P : WPolyC3) : WPolyC3 :=
  hI.strict fun hI => A.strict fun A => P.strict fun P =>
    let symH := hI.symHalf
    (hI.mulF S hI).strict fun h2 =>
      let sqH : SInterval := ⟨0, h2.hi⟩
      (h2.mulF S hI).strict fun h3 =>
        let cubH : SInterval := ⟨-h3.hi, h3.hi⟩
        (h2.mulF S h2).strict fun h4 =>
          let q4H : SInterval := ⟨0, h4.hi⟩
          let rA := A.c0.add ((A.c1.mulF S symH).add (A.c2.mulF S sqH))
          let c1 := (A.c2.mulF S cubH).add (A.rem.mulF S symH)
          let c2 := ((A.c1.mulF S cubH).add (A.c2.mulF S q4H)).add (A.rem.mulF S sqH)
          ⟨WPolyI.smulIF S L A.c0 P.w0,
           WPolyI.linearCombF S L [(A.c0, P.w1), (A.c1, P.w0)],
           WPolyI.linearCombF S L [(A.c0, P.w2), (A.c1, P.w1), (A.c2, P.w0)],
           WPolyI.linearCombF S L [(A.rem, P.w0), (c1, P.w1), (c2, P.w2), (rA.add A.rem, P.wrem)]⟩

theorem WPolyC3Encloses.zero (S d : ℕ) (h : ℝ) :
    WPolyC3Encloses S d h WPolyC3.zero (fun _ _ _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    WPolyEncloses.zero S d, WPolyEncloses.zero S d, WPolyEncloses.zero S d,
    fun δ _ _ => by
      have hz : (fun (_ _ : ℝ) => (0 : ℝ) - (0 + δ * 0 + δ ^ 2 * 0)) = fun _ _ => 0 := by
        ext C p; ring
      rw [hz]; exact WPolyEncloses.zero S d⟩

theorem WPolyC3Encloses.const {S d : ℕ} (h : ℝ) {W : WPolyI} {f : ℝ → ℝ → ℝ}
    (hW : WPolyEncloses S d W f) :
    WPolyC3Encloses S d h (WPolyC3.const W) (fun _ C p => f C p) :=
  ⟨f, fun _ _ => 0, fun _ _ => 0, hW, WPolyEncloses.zero S d, WPolyEncloses.zero S d,
    fun δ _ _ => by
      have hz : (fun C p => f C p - (f C p + δ * 0 + δ ^ 2 * 0)) = fun _ _ => 0 := by
        ext C p; ring
      rw [hz]; exact WPolyEncloses.zero S d⟩

theorem WPolyC3Encloses.mono {S d₁ d₂ : ℕ} {h : ℝ} {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ}
    (hW : WPolyC3Encloses S d₁ h W f) (hle : d₁ ≤ d₂) :
    WPolyC3Encloses S d₂ h W f := by
  rcases hW with ⟨f0, f1, f2, h0, h1, h2, hrem⟩
  exact ⟨f0, f1, f2, h0.mono hle, h1.mono hle, h2.mono hle,
    fun δ hlo hhi => (hrem δ hlo hhi).mono hle⟩

theorem WPolyC3Encloses.sub {S d : ℕ} {h : ℝ} {P Q : WPolyC3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hP : WPolyC3Encloses S d h P f) (hQ : WPolyC3Encloses S d h Q g) :
    WPolyC3Encloses S d h (WPolyC3.sub d P Q) (fun δ C p => f δ C p - g δ C p) := by
  unfold WPolyC3.sub; simp only [WPolyC3.strict_eq]
  rcases hP with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  rcases hQ with ⟨g0, g1, g2, hg0, hg1, hg2, hgr⟩
  refine ⟨fun C p => f0 C p - g0 C p, fun C p => f1 C p - g1 C p, fun C p => f2 C p - g2 C p,
    WPolyEncloses.sub hf0 hg0, WPolyEncloses.sub hf1 hg1, WPolyEncloses.sub hf2 hg2,
    fun δ hlo hhi => ?_⟩
  have hdif := WPolyEncloses.sub (hfr δ hlo hhi) (hgr δ hlo hhi)
  have heq : (fun C p => f δ C p - g δ C p -
      (f0 C p - g0 C p + δ * (f1 C p - g1 C p) + δ ^ 2 * (f2 C p - g2 C p))) =
      (fun C p => (f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p)) -
        (g δ C p - (g0 C p + δ * g1 C p + δ ^ 2 * g2 C p))) := by ext C p; ring
  rw [heq]; exact hdif

theorem WPolyC3Encloses.neg {S d : ℕ} {h : ℝ} {P : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ}
    (hP : WPolyC3Encloses S d h P f) :
    WPolyC3Encloses S d h (WPolyC3.neg d P) (fun δ C p => -f δ C p) := by
  unfold WPolyC3.neg; simp only [WPolyC3.strict_eq]
  rcases hP with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  refine ⟨fun C p => -f0 C p, fun C p => -f1 C p, fun C p => -f2 C p,
    WPolyEncloses.neg hf0, WPolyEncloses.neg hf1, WPolyEncloses.neg hf2, fun δ hlo hhi => ?_⟩
  have hn := WPolyEncloses.neg (hfr δ hlo hhi)
  have heq : (fun C p => -f δ C p - (-f0 C p + δ * -f1 C p + δ ^ 2 * -f2 C p)) =
      (fun C p => -(f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p))) := by ext C p; ring
  rw [heq]; exact hn

theorem WPolyC3Encloses.smulInt {S d : ℕ} (c : ℤ) {h : ℝ} {P : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ}
    (hP : WPolyC3Encloses S d h P f) :
    WPolyC3Encloses S d h (WPolyC3.smulInt d c P) (fun δ C p => (c : ℝ) * f δ C p) := by
  unfold WPolyC3.smulInt; simp only [WPolyC3.strict_eq]
  rcases hP with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  refine ⟨fun C p => (c : ℝ) * f0 C p, fun C p => (c : ℝ) * f1 C p, fun C p => (c : ℝ) * f2 C p,
    WPolyEncloses.smulInt c hf0, WPolyEncloses.smulInt c hf1, WPolyEncloses.smulInt c hf2,
    fun δ hlo hhi => ?_⟩
  have hs := WPolyEncloses.smulInt c (hfr δ hlo hhi)
  have heq : (fun C p => (c : ℝ) * f δ C p -
      ((c : ℝ) * f0 C p + δ * ((c : ℝ) * f1 C p) + δ ^ 2 * ((c : ℝ) * f2 C p))) =
      (fun C p => (c : ℝ) * (f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p))) := by
    ext C p; ring
  rw [heq]; exact hs

theorem WPolyC3Encloses.shiftC {S d : ℕ} {h : ℝ} {P : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ}
    (hP : WPolyC3Encloses S d h P f) :
    WPolyC3Encloses S (d + 2) h (WPolyC3.shiftC (d + 2) P) (fun δ C p => C * f δ C p) := by
  unfold WPolyC3.shiftC; simp only [WPolyC3.strict_eq]
  rcases hP with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  refine ⟨fun C p => C * f0 C p, fun C p => C * f1 C p, fun C p => C * f2 C p,
    WPolyEncloses.shiftC hf0, WPolyEncloses.shiftC hf1, WPolyEncloses.shiftC hf2,
    fun δ hlo hhi => ?_⟩
  have hs := WPolyEncloses.shiftC (hfr δ hlo hhi)
  have heq : (fun C p => C * f δ C p -
      (C * f0 C p + δ * (C * f1 C p) + δ ^ 2 * (C * f2 C p))) =
      (fun C p => C * (f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p))) := by ext C p; ring
  rw [heq]; exact hs

private theorem mem_cubHalf {S : ℕ} (hS : 0 < S) {hI : SInterval} {h δ : ℝ}
    (hh : hI.Mem S h) (hlo : -h ≤ δ) (hhi : δ ≤ h) :
    (⟨-((hI.mulF S hI).mulF S hI).hi, ((hI.mulF S hI).mulF S hI).hi⟩ : SInterval).Mem S
      (δ ^ 3) := by
  have hh2 := SInterval.mem_mulF hS hh hh
  have hh3 := SInterval.mem_mulF hS hh2 hh
  have hle : δ ^ 2 ≤ h * h := by nlinarith
  have h3lo : -(h * h * h) ≤ δ ^ 3 := by
    have h1 : -h * δ ^ 2 ≤ δ * δ ^ 2 := mul_le_mul_of_nonneg_right hlo (sq_nonneg δ)
    have h2 : -(h * (h * h)) ≤ -(h * δ ^ 2) := by
      have : h * δ ^ 2 ≤ h * (h * h) := mul_le_mul_of_nonneg_left hle (by linarith)
      linarith
    linarith [show δ ^ 3 = δ * δ ^ 2 by ring]
  have h3hi : δ ^ 3 ≤ h * h * h := by
    have h1 : δ * δ ^ 2 ≤ h * δ ^ 2 := mul_le_mul_of_nonneg_right hhi (sq_nonneg δ)
    have h2 : h * δ ^ 2 ≤ h * (h * h) := mul_le_mul_of_nonneg_left hle (by linarith)
    linarith [show δ ^ 3 = δ * δ ^ 2 by ring]
  unfold SInterval.Mem; dsimp only
  refine ⟨?_, le_trans h3hi hh3.2⟩
  rw [Int.cast_neg, neg_div]; linarith [hh3.2]

private theorem mem_q4Half {S : ℕ} (hS : 0 < S) {hI : SInterval} {h δ : ℝ}
    (hh : hI.Mem S h) (hlo : -h ≤ δ) (hhi : δ ≤ h) :
    (⟨0, ((hI.mulF S hI).mulF S (hI.mulF S hI)).hi⟩ : SInterval).Mem S (δ ^ 4) := by
  have hh2 := SInterval.mem_mulF hS hh hh
  have hh4 := SInterval.mem_mulF hS hh2 hh2
  have hle : δ ^ 2 ≤ h * h := by nlinarith
  have h4hi : δ ^ 4 ≤ (h * h) * (h * h) := by
    have : δ ^ 2 * δ ^ 2 ≤ (h * h) * (h * h) := mul_le_mul hle hle (sq_nonneg δ) (by nlinarith)
    linarith [show δ ^ 4 = δ ^ 2 * δ ^ 2 by ring]
  unfold SInterval.Mem; dsimp only
  refine ⟨?_, le_trans h4hi hh4.2⟩
  rw [Int.cast_zero, zero_div]; positivity

theorem WPolyC3Encloses.smulSPoly3 {S d : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {A : SPoly3} {aFun : ℝ → ℝ} (hA : A.Mem S h aFun)
    {P : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hP : WPolyC3Encloses S d h P f) :
    WPolyC3Encloses S d h (WPolyC3.smulSPoly3 S d hI A P)
      (fun δ C p => aFun δ * f δ C p) := by
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, har⟩
  rcases hP with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  refine ⟨fun C p => a0 * f0 C p, fun C p => a0 * f1 C p + a1 * f0 C p,
    fun C p => a0 * f2 C p + a1 * f1 C p + a2 * f0 C p, ?_, ?_, ?_, fun δ hlo hhi => ?_⟩
  · unfold WPolyC3.smulSPoly3
    simp only [SInterval.strict_eq, SPoly3.strict_eq, WPolyC3.strict_eq]
    exact WPolyEncloses.smulIF hS ha0 hf0
  · let cI : ℕ → SInterval := fun k => match k with | 0 => A.c0 | _ => A.c1
    let cR : ℕ → ℝ := fun k => match k with | 0 => a0 | _ => a1
    let Ps : ℕ → WPolyI := fun k => match k with | 0 => P.w1 | _ => P.w0
    let gs : ℕ → ℝ → ℝ → ℝ := fun k => match k with | 0 => f1 | _ => f0
    have hcomb := WPolyEncloses.linearCombF (L := d) (d := d) hS le_rfl 2 cI cR Ps gs
      (fun k hk => by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> assumption)
      (fun k hk => by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> assumption)
    have hlist : (List.range 2).map (fun k => (cI k, Ps k)) = [(A.c0, P.w1), (A.c1, P.w0)] := rfl
    unfold WPolyC3.smulSPoly3
    simp only [SInterval.strict_eq, SPoly3.strict_eq, WPolyC3.strict_eq]; rw [← hlist]
    have heq : (fun C p => a0 * f1 C p + a1 * f0 C p) =
        (fun C p => ∑ k ∈ Finset.range 2, cR k * gs k C p) := by
      ext C p; simp [Finset.sum_range_succ, cR, gs]
    rw [heq]; exact hcomb
  · let cI : ℕ → SInterval := fun k => match k with | 0 => A.c0 | 1 => A.c1 | _ => A.c2
    let cR : ℕ → ℝ := fun k => match k with | 0 => a0 | 1 => a1 | _ => a2
    let Ps : ℕ → WPolyI := fun k => match k with | 0 => P.w2 | 1 => P.w1 | _ => P.w0
    let gs : ℕ → ℝ → ℝ → ℝ := fun k => match k with | 0 => f2 | 1 => f1 | _ => f0
    have hcomb := WPolyEncloses.linearCombF (L := d) (d := d) hS le_rfl 3 cI cR Ps gs
      (fun k hk => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> assumption)
      (fun k hk => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> assumption)
    have hlist : (List.range 3).map (fun k => (cI k, Ps k)) =
        [(A.c0, P.w2), (A.c1, P.w1), (A.c2, P.w0)] := rfl
    unfold WPolyC3.smulSPoly3
    simp only [SInterval.strict_eq, SPoly3.strict_eq, WPolyC3.strict_eq]; rw [← hlist]
    have heq : (fun C p => a0 * f2 C p + a1 * f1 C p + a2 * f0 C p) =
        (fun C p => ∑ k ∈ Finset.range 3, cR k * gs k C p) := by
      ext C p; simp [Finset.sum_range_succ, cR, gs]
    rw [heq]; exact hcomb
  · set arR : ℝ := aFun δ - (a0 + a1 * δ + a2 * δ ^ 2)
    have har' : A.rem.Mem S arR := har δ hlo hhi
    have hsym := SInterval.mem_symHalf hS hh hlo hhi
    have hsq := SInterval.mem_sqHalf hS hh hlo hhi
    have hcub := mem_cubHalf hS hh hlo hhi
    have hq4 := mem_q4Half hS hh hlo hhi
    let symH := hI.symHalf
    let h2 := hI.mulF S hI
    let sqH : SInterval := ⟨0, h2.hi⟩
    let h3 := h2.mulF S hI
    let cubH : SInterval := ⟨-h3.hi, h3.hi⟩
    let h4 := h2.mulF S h2
    let q4H : SInterval := ⟨0, h4.hi⟩
    let rA := A.c0.add ((A.c1.mulF S symH).add (A.c2.mulF S sqH))
    let c1I := (A.c2.mulF S cubH).add (A.rem.mulF S symH)
    let c2I := ((A.c1.mulF S cubH).add (A.c2.mulF S q4H)).add (A.rem.mulF S sqH)
    have hrA : rA.Mem S (a0 + (a1 * δ + a2 * δ ^ 2)) :=
      SInterval.mem_add ha0 (SInterval.mem_add (SInterval.mem_mulF hS ha1 hsym)
        (SInterval.mem_mulF hS ha2 hsq))
    have hc1 : c1I.Mem S (a2 * δ ^ 3 + arR * δ) :=
      SInterval.mem_add (SInterval.mem_mulF hS ha2 hcub) (SInterval.mem_mulF hS har' hsym)
    have hc2 : c2I.Mem S (a1 * δ ^ 3 + a2 * δ ^ 4 + arR * δ ^ 2) :=
      SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF hS ha1 hcub)
        (SInterval.mem_mulF hS ha2 hq4)) (SInterval.mem_mulF hS har' hsq)
    have haFull : (rA.add A.rem).Mem S (aFun δ) := by
      have hm := SInterval.mem_add hrA har'
      have heq : a0 + (a1 * δ + a2 * δ ^ 2) + arR = aFun δ := by dsimp only [arR]; ring
      rwa [heq] at hm
    let cI : ℕ → SInterval := fun k =>
      match k with | 0 => A.rem | 1 => c1I | 2 => c2I | _ => rA.add A.rem
    let cR : ℕ → ℝ := fun k => match k with
      | 0 => arR | 1 => a2 * δ ^ 3 + arR * δ
      | 2 => a1 * δ ^ 3 + a2 * δ ^ 4 + arR * δ ^ 2 | _ => aFun δ
    let Ps : ℕ → WPolyI := fun k => match k with | 0 => P.w0 | 1 => P.w1 | 2 => P.w2 | _ => P.wrem
    let gs : ℕ → ℝ → ℝ → ℝ := fun k => match k with
      | 0 => f0 | 1 => f1 | 2 => f2
      | _ => fun C p => f δ C p - (f0 C p + δ * f1 C p + δ ^ 2 * f2 C p)
    have hcomb := WPolyEncloses.linearCombF (L := d) (d := d) hS le_rfl 4 cI cR Ps gs
      (fun k hk => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · exact har'
        · exact hc1
        · exact hc2
        · exact haFull)
      (fun k hk => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · exact hf0
        · exact hf1
        · exact hf2
        · exact hfr δ hlo hhi)
    have hlist : (List.range 4).map (fun k => (cI k, Ps k)) =
        [(A.rem, P.w0), (c1I, P.w1), (c2I, P.w2), (rA.add A.rem, P.wrem)] := rfl
    unfold WPolyC3.smulSPoly3
    simp only [SInterval.strict_eq, SPoly3.strict_eq, WPolyC3.strict_eq]; rw [← hlist]
    have heq : (fun C p => aFun δ * f δ C p -
        (a0 * f0 C p + δ * (a0 * f1 C p + a1 * f0 C p) +
          δ ^ 2 * (a0 * f2 C p + a1 * f1 C p + a2 * f0 C p))) =
        (fun C p => ∑ k ∈ Finset.range 4, cR k * gs k C p) := by
      ext C p
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cR, gs, arR]
      ring
    rw [heq]; exact hcomb

/-- Single-pass integer linear combination of `WPolyC3`s (zero `SInterval.mulF` calls!). -/
def WPolyC3.linearCombInt (d : ℕ) (terms : List (ℤ × WPolyC3)) : WPolyC3 :=
  ⟨WPolyI.linearCombInt d (terms.map fun tw => (tw.1, tw.2.w0)),
   WPolyI.linearCombInt d (terms.map fun tw => (tw.1, tw.2.w1)),
   WPolyI.linearCombInt d (terms.map fun tw => (tw.1, tw.2.w2)),
   WPolyI.linearCombInt d (terms.map fun tw => (tw.1, tw.2.wrem))⟩

theorem WPolyC3Encloses.linearCombInt_list {S d : ℕ} {h : ℝ}
    (terms : List (ℤ × WPolyC3)) (fs : List (ℝ → ℝ → ℝ → ℝ))
    (hlen : terms.length = fs.length)
    (hmem : ∀ k (hk : k < terms.length),
      WPolyC3Encloses S d h (terms[k]'hk).2 (fs[k]'(by omega))) :
    WPolyC3Encloses S d h (WPolyC3.linearCombInt d terms)
      (fun δ C p => (List.zipWith (fun t f => (t.1 : ℝ) * f δ C p) terms fs).sum) := by
  let n := terms.length
  choose g0 g1 g2 hg0 hg1 hg2 hgr using fun k (hk : k < n) => hmem k hk
  let L0 : List (ℝ → ℝ → ℝ) := List.ofFn fun k : Fin n => g0 k.1 k.2
  let L1 : List (ℝ → ℝ → ℝ) := List.ofFn fun k : Fin n => g1 k.1 k.2
  let L2 : List (ℝ → ℝ → ℝ) := List.ofFn fun k : Fin n => g2 k.1 k.2
  let T0 : List (ℤ × WPolyI) := terms.map fun tw => (tw.1, tw.2.w0)
  let T1 : List (ℤ × WPolyI) := terms.map fun tw => (tw.1, tw.2.w1)
  let T2 : List (ℤ × WPolyI) := terms.map fun tw => (tw.1, tw.2.w2)
  let Tr : List (ℤ × WPolyI) := terms.map fun tw => (tw.1, tw.2.wrem)
  have hW0 := WPolyEncloses.linearCombInt_list (S := S) (L := d)
    T0 L0 (by simp [T0, L0, n]) fun k hk => by
      have hkn : k < n := by simpa [T0, n] using hk
      simpa [T0, L0] using hg0 k hkn
  have hW1 := WPolyEncloses.linearCombInt_list (S := S) (L := d)
    T1 L1 (by simp [T1, L1, n]) fun k hk => by
      have hkn : k < n := by simpa [T1, n] using hk
      simpa [T1, L1] using hg1 k hkn
  have hW2 := WPolyEncloses.linearCombInt_list (S := S) (L := d)
    T2 L2 (by simp [T2, L2, n]) fun k hk => by
      have hkn : k < n := by simpa [T2, n] using hk
      simpa [T2, L2] using hg2 k hkn
  refine ⟨_, _, _, hW0, hW1, hW2, fun δ hlo hhi => ?_⟩
  let Lr : List (ℝ → ℝ → ℝ) := List.ofFn fun k : Fin n => fun C p =>
    (fs[k.1]'(by omega)) δ C p -
      (g0 k.1 k.2 C p + δ * g1 k.1 k.2 C p + δ ^ 2 * g2 k.1 k.2 C p)
  have hWr := WPolyEncloses.linearCombInt_list (S := S) (L := d)
    Tr Lr (by simp [Tr, Lr, n]) fun k hk => by
      have hkn : k < n := by simpa [Tr, n] using hk
      simpa [Tr, Lr] using hgr k hkn δ hlo hhi
  have hfun : (fun C p => (List.zipWith (fun t f => (t.1 : ℝ) * f δ C p) terms fs).sum -
        ((List.zipWith (fun t f => (t.1 : ℝ) * f C p) T0 L0).sum +
          δ * (List.zipWith (fun t f => (t.1 : ℝ) * f C p) T1 L1).sum +
          δ ^ 2 * (List.zipWith (fun t f => (t.1 : ℝ) * f C p) T2 L2).sum)) =
      (fun C p => (List.zipWith (fun t f => (t.1 : ℝ) * f C p) Tr Lr).sum) := by
    ext C p
    have hz_eq : ∀ (a : List (ℤ × WPolyI)) (b : List (ℝ → ℝ → ℝ))
        (ha : a.length = n) (hb : b.length = n),
        (List.zipWith (fun t f => (t.1 : ℝ) * f C p) a b).sum =
          ∑ k : Fin n, ((a[k.1]'(by omega)).1 : ℝ) * (b[k.1]'(by omega)) C p := by
      intro a b ha hb
      have hmap : List.zipWith (fun t f => (t.1 : ℝ) * f C p) a b =
          List.ofFn fun k : Fin n => ((a[k.1]'(by omega)).1 : ℝ) * (b[k.1]'(by omega)) C p := by
        refine List.ext_getElem (by simp [ha, hb]) fun i hi1 hi2 => ?_
        simp only [List.getElem_zipWith, List.getElem_ofFn]
      rw [hmap, List.sum_ofFn]
    have hzf : (List.zipWith (fun t f => (t.1 : ℝ) * f δ C p) terms fs).sum =
        ∑ k : Fin n, ((terms[k.1]'k.2).1 : ℝ) * (fs[k.1]'(by omega)) δ C p := by
      have hmap : List.zipWith (fun t f => (t.1 : ℝ) * f δ C p) terms fs =
          List.ofFn fun k : Fin n => ((terms[k.1]'k.2).1 : ℝ) * (fs[k.1]'(by omega)) δ C p := by
        refine List.ext_getElem (by simp [hlen, n]) fun i hi1 hi2 => ?_
        simp only [List.getElem_zipWith, List.getElem_ofFn]
      rw [hmap, List.sum_ofFn]
    rw [hzf, hz_eq T0 L0 (by simp [T0, n]) (by simp [L0]),
      hz_eq T1 L1 (by simp [T1, n]) (by simp [L1]),
      hz_eq T2 L2 (by simp [T2, n]) (by simp [L2]),
      hz_eq Tr Lr (by simp [Tr, n]) (by simp [Lr])]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [T0, T1, T2, Tr, L0, L1, L2, Lr, List.getElem_ofFn, List.getElem_map]
    ring
  dsimp only [WPolyC3.linearCombInt]
  rw [hfun]
  exact hWr

private theorem flatMap_linearCombF_encloses {α : Type*} {S d : ℕ} (hS : 0 < S)
    (l : List α) (fT : α → List (SInterval × WPolyI)) (fV : α → List (ℝ × (ℝ → ℝ → ℝ)))
    (hlen : ∀ x ∈ l, (fT x).length = (fV x).length)
    (hmem : ∀ x (hx : x ∈ l), ∀ k (hk : k < (fT x).length),
      ((fT x)[k]'hk).1.Mem S ((fV x)[k]'(by have := hlen x hx; omega)).1 ∧
      WPolyEncloses S d ((fT x)[k]'hk).2 ((fV x)[k]'(by have := hlen x hx; omega)).2) :
    WPolyEncloses S d (WPolyI.linearCombF S d (l.flatMap fT))
      (fun C p => (l.map fun x => ((fV x).map fun vf => vf.1 * vf.2 C p).sum).sum) := by
  have hlen_fm : ∀ l' : List α, (∀ x ∈ l', (fT x).length = (fV x).length) →
      (l'.flatMap fT).length = (l'.flatMap fV).length := by
    intro l'
    induction l' with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hl
      simp only [List.flatMap_cons, List.length_append, hl x List.mem_cons_self,
        ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  have hlen_l : (l.flatMap fT).length = (l.flatMap fV).length := hlen_fm l hlen
  have hmem_fm : ∀ (l' : List α) (hl : ∀ x ∈ l', (fT x).length = (fV x).length),
      (∀ x (hx : x ∈ l'), ∀ k (hk : k < (fT x).length),
        ((fT x)[k]'hk).1.Mem S ((fV x)[k]'(by have := hl x hx; omega)).1 ∧
        WPolyEncloses S d ((fT x)[k]'hk).2 ((fV x)[k]'(by have := hl x hx; omega)).2) →
      ∀ k (hk : k < (l'.flatMap fT).length),
        ((l'.flatMap fT)[k]'hk).1.Mem S ((l'.flatMap fV)[k]'(by rw [← hlen_fm l' hl]; exact hk)).1 ∧
        WPolyEncloses S d ((l'.flatMap fT)[k]'hk).2
          ((l'.flatMap fV)[k]'(by rw [← hlen_fm l' hl]; exact hk)).2 := by
    intro l'
    induction l' with
    | nil => intro _ _ k hk; simp at hk
    | cons x xs ih =>
      intro hl hm k hk
      have hxlen : (fT x).length = (fV x).length := hl x List.mem_cons_self
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      simp only [List.flatMap_cons]
      by_cases hkx : k < (fT x).length
      · have hkxV : k < (fV x).length := by omega
        rw [List.getElem_append_left hkx, List.getElem_append_left hkxV]
        exact hm x List.mem_cons_self k hkx
      · have hge : (fT x).length ≤ k := by omega
        have hgeV : (fV x).length ≤ k := by omega
        rw [List.getElem_append_right hge, List.getElem_append_right hgeV]
        have hsub : k - (fT x).length = k - (fV x).length := by omega
        simp only [hsub]
        exact hxs (k - (fV x).length)
          (by simp only [List.flatMap_cons, List.length_append] at hk; omega)
  have hlc := WPolyEncloses.linearCombF_list hS (l.flatMap fT) (l.flatMap fV) hlen_l
    (fun k hk => hmem_fm l hlen hmem k hk)
  have hsum_eq : ∀ (C p : ℝ) (l' : List α),
      (l'.map fun x => ((fV x).map fun vf => vf.1 * vf.2 C p).sum).sum =
        ((l'.flatMap fV).map fun vf => vf.1 * vf.2 C p).sum := by
    intro C p l'
    induction l' with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  have hfun : (fun C p => (l.map fun x => ((fV x).map fun vf => vf.1 * vf.2 C p).sum).sum) =
      (fun C p => ((l.flatMap fV).map fun vf => vf.1 * vf.2 C p).sum) := by
    ext C p; exact hsum_eq C p l
  rw [hfun]
  exact hlc

/-- Single-pass `WPolyI.linearCombF` accumulation of `∑ (A_k * W_k)` for `SPoly3 × WPolyC3` in the
same centered variable `δ ∈ [-h, h]` (precomputes `h², h³, h⁴` once and skips all zero terms!). -/
def WPolyC3.sumSPoly3 (S d : ℕ) (hI : SInterval) (terms : List (SPoly3 × WPolyC3)) : WPolyC3 :=
  hI.strict fun hI =>
    let symH := hI.symHalf
    (hI.mulF S hI).strict fun h2 =>
    let sqH : SInterval := ⟨0, h2.hi⟩
    (h2.mulF S hI).strict fun h3 =>
    let cubH : SInterval := ⟨-h3.hi, h3.hi⟩
    (h2.mulF S h2).strict fun h4 =>
    let q4H : SInterval := ⟨0, h4.hi⟩
    let t0 := terms.flatMap fun tw => [(tw.1.c0, tw.2.w0)]
    let t1 := terms.flatMap fun tw => [(tw.1.c0, tw.2.w1), (tw.1.c1, tw.2.w0)]
    let t2 := terms.flatMap fun tw =>
      [(tw.1.c0, tw.2.w2), (tw.1.c1, tw.2.w1), (tw.1.c2, tw.2.w0)]
    let tr := terms.flatMap fun tw =>
      let A := tw.1; let P := tw.2
      let rA := A.c0.add ((A.c1.mulF S symH).add (A.c2.mulF S sqH))
      let c1 := (A.c2.mulF S cubH).add (A.rem.mulF S symH)
      let c2 := ((A.c1.mulF S cubH).add (A.c2.mulF S q4H)).add (A.rem.mulF S sqH)
      [(A.rem, P.w0), (c1, P.w1), (c2, P.w2), (rA.add A.rem, P.wrem)]
    ⟨WPolyI.linearCombF S d t0, WPolyI.linearCombF S d t1,
     WPolyI.linearCombF S d t2, WPolyI.linearCombF S d tr⟩

theorem WPolyC3Encloses.sumSPoly3_list {S d : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) (l : List (SPoly3 × WPolyC3))
    (g : List ((ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ))) (hlg : l.length = g.length)
    (hmem : ∀ i (hi : i < l.length),
      (l[i]'hi).1.Mem S h (g[i]'(by omega)).1 ∧
      WPolyC3Encloses S d h (l[i]'hi).2 (g[i]'(by omega)).2) :
    WPolyC3Encloses S d h (WPolyC3.sumSPoly3 S d hI l)
      (fun δ C p => (g.map fun ab => ab.1 δ * ab.2 δ C p).sum) := by
  unfold WPolyC3.sumSPoly3; simp only [SInterval.strict_eq]
  let n := l.length
  choose a0 a1 a2 ha0 ha1 ha2 har using fun k (hk : k < n) => (hmem k hk).1
  choose f0 f1 f2 hf0 hf1 hf2 hfr using fun k (hk : k < n) => (hmem k hk).2
  let idxs := List.range n
  have hre : l = idxs.map (fun k => l.getD k (SPoly3.zero, WPolyC3.zero)) := by
    refine List.ext_getElem (by simp [idxs, n]) fun i hi1 hi2 => ?_
    simp only [idxs, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi1, Option.getD_some]
  have hW0 := flatMap_linearCombF_encloses (d := d) hS idxs
    (fun k => [((l.getD k (SPoly3.zero, WPolyC3.zero)).1.c0,
      (l.getD k (SPoly3.zero, WPolyC3.zero)).2.w0)])
    (fun k => if hk : k < n then [(a0 k hk, f0 k hk)] else [(0, fun _ _ => 0)])
    (fun k hk => by simp [List.mem_range.mp hk])
    (fun k hk j hj => by
      have hkn : k < n := List.mem_range.mp hk
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp only [hkn, ↓reduceDIte, List.getElem_cons_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hkn, Option.getD_some]
      exact ⟨ha0 k hkn, hf0 k hkn⟩)
  have hW1 := flatMap_linearCombF_encloses (d := d) hS idxs
    (fun k => [((l.getD k (SPoly3.zero, WPolyC3.zero)).1.c0,
        (l.getD k (SPoly3.zero, WPolyC3.zero)).2.w1),
      ((l.getD k (SPoly3.zero, WPolyC3.zero)).1.c1,
        (l.getD k (SPoly3.zero, WPolyC3.zero)).2.w0)])
    (fun k => if hk : k < n then [(a0 k hk, f1 k hk), (a1 k hk, f0 k hk)]
      else [(0, fun _ _ => 0), (0, fun _ _ => 0)])
    (fun k hk => by simp [List.mem_range.mp hk])
    (fun k hk j hj => by
      have hkn : k < n := List.mem_range.mp hk
      have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases hj2 with rfl | rfl
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkn, Option.getD_some]
        exact ⟨ha0 k hkn, hf1 k hkn⟩
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some]
        exact ⟨ha1 k hkn, hf0 k hkn⟩)
  have hW2 := flatMap_linearCombF_encloses (d := d) hS idxs
    (fun k => [((l.getD k (SPoly3.zero, WPolyC3.zero)).1.c0,
        (l.getD k (SPoly3.zero, WPolyC3.zero)).2.w2),
      ((l.getD k (SPoly3.zero, WPolyC3.zero)).1.c1,
        (l.getD k (SPoly3.zero, WPolyC3.zero)).2.w1),
      ((l.getD k (SPoly3.zero, WPolyC3.zero)).1.c2,
        (l.getD k (SPoly3.zero, WPolyC3.zero)).2.w0)])
    (fun k => if hk : k < n then
        [(a0 k hk, f2 k hk), (a1 k hk, f1 k hk), (a2 k hk, f0 k hk)]
      else [(0, fun _ _ => 0), (0, fun _ _ => 0), (0, fun _ _ => 0)])
    (fun k hk => by simp [List.mem_range.mp hk])
    (fun k hk j hj => by
      have hkn : k < n := List.mem_range.mp hk
      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
      rcases hj3 with rfl | rfl | rfl
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkn, Option.getD_some]
        exact ⟨ha0 k hkn, hf2 k hkn⟩
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some]
        exact ⟨ha1 k hkn, hf1 k hkn⟩
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some]
        exact ⟨ha2 k hkn, hf0 k hkn⟩)
  rw [hre, List.flatMap_map, List.flatMap_map, List.flatMap_map, List.flatMap_map]
  refine ⟨_, _, _, hW0, hW1, hW2, fun δ hlo hhi => ?_⟩
  have hsym := SInterval.mem_symHalf hS hh hlo hhi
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
    simp only [Int.cast_neg, neg_div]; linarith [hh3.2]
  have hq4 : (⟨0, ((hI.mulF S hI).mulF S (hI.mulF S hI)).hi⟩ : SInterval).Mem S (δ ^ 4) := by
    have hle : δ ^ 2 ≤ h * h := by nlinarith
    have h4hi : δ ^ 4 ≤ (h * h) * (h * h) := by nlinarith [sq_nonneg δ]
    refine ⟨?_, le_trans h4hi hh4.2⟩
    simp only [Int.cast_zero, zero_div]; positivity
  have hWr := flatMap_linearCombF_encloses (d := d) hS idxs
    (fun k =>
      let tw := l.getD k (SPoly3.zero, WPolyC3.zero)
      let A := tw.1; let P := tw.2
      let rA := A.c0.add ((A.c1.mulF S hI.symHalf).add (A.c2.mulF S ⟨0, (hI.mulF S hI).hi⟩))
      let c1 := (A.c2.mulF S ⟨-((hI.mulF S hI).mulF S hI).hi,
        ((hI.mulF S hI).mulF S hI).hi⟩).add (A.rem.mulF S hI.symHalf)
      let c2 := ((A.c1.mulF S ⟨-((hI.mulF S hI).mulF S hI).hi,
        ((hI.mulF S hI).mulF S hI).hi⟩).add
        (A.c2.mulF S ⟨0, ((hI.mulF S hI).mulF S (hI.mulF S hI)).hi⟩)).add
        (A.rem.mulF S ⟨0, (hI.mulF S hI).hi⟩)
      [(A.rem, P.w0), (c1, P.w1), (c2, P.w2), (rA.add A.rem, P.wrem)])
    (fun k => if hk : k < n then
        let rA_R := (g[k]'(by omega)).1 δ - (a0 k hk + a1 k hk * δ + a2 k hk * δ ^ 2)
        [(rA_R, f0 k hk),
         (a2 k hk * δ ^ 3 + rA_R * δ, f1 k hk),
         (a1 k hk * δ ^ 3 + a2 k hk * δ ^ 4 + rA_R * δ ^ 2, f2 k hk),
         ((g[k]'(by omega)).1 δ, fun C p => (g[k]'(by omega)).2 δ C p -
           (f0 k hk C p + δ * f1 k hk C p + δ ^ 2 * f2 k hk C p))]
      else [(0, fun _ _ => 0), (0, fun _ _ => 0), (0, fun _ _ => 0), (0, fun _ _ => 0)])
    (fun k hk => by simp [List.mem_range.mp hk])
    (fun k hk j hj => by
      have hkn : k < n := List.mem_range.mp hk
      have hremA := har k hkn δ hlo hhi
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp at hj; omega
      rcases hj4 with rfl | rfl | rfl | rfl
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkn, Option.getD_some]
        exact ⟨hremA, hf0 k hkn⟩
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some]
        exact ⟨SInterval.mem_add (SInterval.mem_mulF hS (ha2 k hkn) hcub)
          (SInterval.mem_mulF hS hremA hsym), hf1 k hkn⟩
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some]
        exact ⟨SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF hS (ha1 k hkn) hcub)
          (SInterval.mem_mulF hS (ha2 k hkn) hq4)) (SInterval.mem_mulF hS hremA hsq), hf2 k hkn⟩
      · simp only [hkn, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some]
        have hrA := SInterval.mem_add (ha0 k hkn)
          (SInterval.mem_add (SInterval.mem_mulF hS (ha1 k hkn) hsym)
            (SInterval.mem_mulF hS (ha2 k hkn) hsq))
        have hsumA := SInterval.mem_add hrA hremA
        have heqA : a0 k hkn + (a1 k hkn * δ + a2 k hkn * δ ^ 2) +
            ((g[k]'(by omega)).1 δ - (a0 k hkn + a1 k hkn * δ + a2 k hkn * δ ^ 2)) =
            (g[k]'(by omega)).1 δ := by ring
        rw [heqA] at hsumA
        exact ⟨hsumA, hfr k hkn δ hlo hhi⟩)
  convert hWr using 1
  ext C p
  have hgsum : (g.map fun ab => ab.1 δ * ab.2 δ C p).sum =
      ∑ k ∈ Finset.range n, if hk : k < n then
        (g[k]'(by omega)).1 δ * (g[k]'(by omega)).2 δ C p else 0 := by
    have hm : g.map (fun ab => ab.1 δ * ab.2 δ C p) = (List.range n).map fun k =>
        if hk : k < n then (g[k]'(by omega)).1 δ * (g[k]'(by omega)).2 δ C p else 0 := by
      refine List.ext_getElem (by simp [hlg, n]) fun i hi1 hi2 => ?_
      have hi : i < n := by simpa using hi2
      simp only [List.getElem_map]
      have hrg : (List.range n)[i]'(by simpa using hi2) = i := List.getElem_range _
      generalize (List.range n)[i]'(by simpa using hi2) = m at hrg ⊢
      subst hrg
      simp only [hi, ↓reduceDIte]
    rw [hm, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [idxs, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, hgsum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k < n := Finset.mem_range.mp hk
  simp only [hkn, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

theorem WPolyC3Encloses.sumSPoly3 {S d : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) (n : ℕ)
    (A : ℕ → SPoly3) (aFun : ℕ → ℝ → ℝ) (P : ℕ → WPolyC3) (f : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hA : ∀ k < n, (A k).Mem S h (aFun k))
    (hP : ∀ k < n, WPolyC3Encloses S d h (P k) (f k)) :
    WPolyC3Encloses S d h
      (WPolyC3.sumSPoly3 S d hI ((List.range n).map fun k => (A k, P k)))
      (fun δ C p => ∑ k ∈ Finset.range n, aFun k δ * f k δ C p) := by
  have hgen := WPolyC3Encloses.sumSPoly3_list hS hh
    ((List.range n).map fun k => (A k, P k))
    ((List.range n).map fun k => (aFun k, f k)) (by simp)
    (fun i hi => by
      have him : i < n := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      exact ⟨hA i him, hP i him⟩)
  have heq : (fun δ C p => ∑ k ∈ Finset.range n, aFun k δ * f k δ C p) =
      (fun δ C p => (((List.range n).map fun k => (aFun k, f k)).map
        fun ab => ab.1 δ * ab.2 δ C p).sum) := by
    ext δ C p
    rw [List.map_map, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]; rfl
  rw [heq]; exact hgen

/-- Generalized `vPowTaylorC3Of` for any `aC3 : SPoly3` (e.g. `-(δ₀ + t)/2` or `(δ₀ + t)/2`). -/
def vPowTaylorC3Of (S : ℕ) (hI : SInterval) (aC3 : SPoly3) (n m : ℕ) : SPoly3 :=
  aC3.strict fun aC3 =>
  (((descPochC3 S hI aC3 n).divNat n.factorial).smulInt ((-4 : ℤ) ^ n)).strict fun t1 =>
  ((aC3.smulInt 2).sub (SPoly3.ofInt S ((2 * n : ℕ) : ℤ))).strict fun a2 =>
  (((descPochC3 S hI a2 m).divNat m.factorial).smulInt ((-2 : ℤ) ^ m)).strict fun t2 =>
  t1.mulF S hI t2

theorem vPowTaylorC3Of_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {aC3 : SPoly3} {aFun : ℝ → ℝ} (ha : aC3.Mem S h aFun) (n m : ℕ) :
    (vPowTaylorC3Of S hI aC3 n m).Mem S h (fun δ => vPowTaylor (aFun δ) n m) := by
  have hdp1 := descPochC3_mem hS hh ha n
  have ht1 := SPoly3.mem_smulInt ((-4 : ℤ) ^ n) (SPoly3.mem_divNat hS hdp1 (Nat.factorial_pos n))
  have ha2 : ((aC3.smulInt 2).sub (SPoly3.ofInt S ((2 * n : ℕ) : ℤ))).Mem S h
      (fun δ => 2 * aFun δ - (2 * n : ℝ)) := by
    have hsm := SPoly3.mem_smulInt 2 ha
    have hsub := SPoly3.mem_sub hsm (SPoly3.mem_ofInt hS h ((2 * n : ℕ) : ℤ))
    convert hsub using 1; ext δ; push_cast; ring
  have hdp2 := descPochC3_mem hS hh ha2 m
  have ht2 := SPoly3.mem_smulInt ((-2 : ℤ) ^ m) (SPoly3.mem_divNat hS hdp2 (Nat.factorial_pos m))
  have hmul := SPoly3.mem_mulF hS hh ht1 ht2
  unfold vPowTaylorC3Of; simp only [SPoly3.strict_eq]
  convert hmul using 1
  ext δ; unfold vPowTaylor; push_cast; ring

def vPowTableC3Of (S L : ℕ) (hI : SInterval) (aC3 : SPoly3) : List (List SPoly3) :=
  (List.range (L / 2 + 1)).map fun n =>
    (List.range (L - 2 * n + 1)).map fun m => vPowTaylorC3Of S hI aC3 n m

theorem vPowTableC3Of_mem {S L : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {aC3 : SPoly3} {aFun : ℝ → ℝ} (ha : aC3.Mem S h aFun) {n m : ℕ} (hnm : 2 * n + m ≤ L) :
    (((vPowTableC3Of S L hI aC3).getD n []).getD m SPoly3.zero).Mem S h
      (fun δ => vPowTaylor (aFun δ) n m) := by
  unfold vPowTableC3Of
  rw [getD_map_range_bi _ (L / 2 + 1) _ n (by omega),
    getD_map_range_bi _ (L - 2 * n + 1) _ m (by omega)]
  exact vPowTaylorC3Of_mem hS hh ha n m

/-- Shifted lookup helpers for `List WPolyC3` at weighted degree cap `d`. -/
def shiftLookupC3 (row : List WPolyC3) (m dOff k : ℕ) : WPolyC3 :=
  if dOff ≤ m then row.getD (m - dOff + k) WPolyC3.zero else WPolyC3.zero

def shiftLookupD1C3 (d : ℕ) (row : List WPolyC3) (m dOff : ℕ) : WPolyC3 :=
  if dOff ≤ m then
    WPolyC3.smulInt d ((m - dOff + 1 : ℕ) : ℤ) (row.getD (m - dOff + 1) WPolyC3.zero)
  else WPolyC3.zero

def shiftLookupD2C3 (d : ℕ) (row : List WPolyC3) (m dOff : ℕ) : WPolyC3 :=
  if dOff ≤ m then
    WPolyC3.smulInt d (((m - dOff + 2) * (m - dOff + 1) : ℕ) : ℤ)
      (row.getD (m - dOff + 2) WPolyC3.zero)
  else WPolyC3.zero

/-- Exact `WPolyC3` mirror of `casimirRowRHS` at exact entry degree `d = 2 * (q1 + 1) + m`,
fused into one `WPolyC3.linearCombInt` + one `WPolyC3.sumSPoly3` pass (30× faster!). -/
def casimirRowRHSC3 (S : ℕ) (hI : SInterval) (sC3 pC3 : SPoly3) (q1 : ℕ)
    (row1 row2 : List WPolyC3) (m : ℕ) : WPolyC3 :=
  let d := 2 * (q1 + 1) + m
  let sp1 := sC3.add (SPoly3.ofInt S 1)
  let yy1 : ℤ := ((2 * q1 * (2 * q1 - 1) : ℕ) : ℤ)
  let twoq1 : ℤ := ((2 * q1 : ℕ) : ℤ)
  let twoq2 : ℤ := ((2 * (q1 - 1) : ℕ) : ℤ)
  let d1F (dOff : ℕ) : ℤ := if dOff ≤ m then ((m - dOff + 1 : ℕ) : ℤ) else 0
  let d2F (dOff : ℕ) : ℤ := if dOff ≤ m then (((m - dOff + 2) * (m - dOff + 1) : ℕ) : ℤ) else 0
  let r10 := shiftLookupC3 row1 m 0 0
  let r11 := shiftLookupC3 row1 m 1 0
  let r2m1 := row2.getD (m + 1) WPolyC3.zero
  let intTerms : List (ℤ × WPolyC3) :=
    [(-4 * yy1 - 4 * twoq1, r10),
     (-24 * yy1 + 8 * twoq1, r11),
     (4 * twoq1 * d1F 0, shiftLookupC3 row1 m 0 1),
     (-16 * twoq1 * d1F 1, shiftLookupC3 row1 m 1 1),
     (-48 * twoq1 * d1F 2, shiftLookupC3 row1 m 2 1),
     (d2F 0, shiftLookupC3 row1 m 0 2),
     (2 * d2F 1, shiftLookupC3 row1 m 1 2),
     (-4 * d2F 2, shiftLookupC3 row1 m 2 2),
     (-8 * d2F 3, shiftLookupC3 row1 m 3 2),
     (-4 * d2F 0, shiftLookupC3 row2 m 0 2),
     (-24 * d2F 1, shiftLookupC3 row2 m 1 2),
     (-16 * twoq2 * ((m + 1 : ℕ) : ℤ), r2m1),
     (-8, WPolyC3.shiftC d r10)]
  let u2Coeff := (sp1.smulInt (-4)).sub (SPoly3.ofInt S 2)
  let r2Coeff := ((sp1.smulInt (-4)).add (SPoly3.ofInt S 2)).smulInt ((m + 1 : ℕ) : ℤ)
  let spTerms : List (SPoly3 × WPolyC3) :=
    [((sp1.smulInt (-16 * twoq1)).add (pC3.smulInt (-16)), r10),
     ((sp1.smulInt (-32 * twoq1)).add (pC3.smulInt (-32)), r11),
     (u2Coeff.smulInt (d1F 0), shiftLookupC3 row1 m 0 1),
     (u2Coeff.smulInt (4 * d1F 1), shiftLookupC3 row1 m 1 1),
     (u2Coeff.smulInt (4 * d1F 2), shiftLookupC3 row1 m 2 1),
     (r2Coeff.smulInt 4, r2m1)]
  WPolyC3.divNat d (WPolyC3.add d (WPolyC3.linearCombInt d intTerms)
    (WPolyC3.sumSPoly3 S d hI spTerms)) 4

private theorem casimirRowRHSC3_encloses {S L q1 m : ℕ} (hS : 0 < S) (hm : 2 * (q1 + 1) + m ≤ L)
    {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {sC3 pC3 : SPoly3} {sFun pFun : ℝ → ℝ} (hs : sC3.Mem S h sFun) (hp : pC3.Mem S h pFun)
    {row1 row2 : List WPolyC3} {r1R r2R : ℝ → ℝ → ℝ → ℕ → ℝ}
    (h1 : ∀ j, 2 * q1 + j ≤ L →
      WPolyC3Encloses S (2 * q1 + j) h (row1.getD j WPolyC3.zero) (fun δ C p => r1R δ C p j))
    (h2 : ∀ j, 2 * (q1 - 1) + j ≤ L →
      WPolyC3Encloses S (2 * (q1 - 1) + j) h (row2.getD j WPolyC3.zero)
        (fun δ C p => r2R δ C p j)) :
    WPolyC3Encloses S (2 * (q1 + 1) + m) h
      (casimirRowRHSC3 S hI sC3 pC3 q1 row1 row2 m)
      (fun δ C p => casimirRowRHS C (sFun δ) (pFun δ) q1 (r1R δ C p) (r2R δ C p) m) := by
  set d := 2 * (q1 + 1) + m
  have hSL1 : ∀ dOff k, k ≤ 2 →
      WPolyC3Encloses S d h (shiftLookupC3 row1 m dOff k)
        (fun δ C p => shiftLookup (r1R δ C p) m dOff k) := by
    intro dOff k hk; unfold shiftLookupC3 shiftLookup
    split_ifs with hle
    · exact (h1 (m - dOff + k) (by omega)).mono (by omega)
    · exact WPolyC3Encloses.zero S d h
  have hSL2 : ∀ dOff k, k ≤ 2 →
      WPolyC3Encloses S d h (shiftLookupC3 row2 m dOff k)
        (fun δ C p => shiftLookup (r2R δ C p) m dOff k) := by
    intro dOff k hk; unfold shiftLookupC3 shiftLookup
    split_ifs with hle
    · exact (h2 (m - dOff + k) (by omega)).mono (by omega)
    · exact WPolyC3Encloses.zero S d h
  have hr2p1 : WPolyC3Encloses S d h (row2.getD (m + 1) WPolyC3.zero)
      (fun δ C p => r2R δ C p (m + 1)) :=
    (h2 (m + 1) (by omega)).mono (by omega)
  have hr10_deg : WPolyC3Encloses S (2 * q1 + m) h (shiftLookupC3 row1 m 0 0)
      (fun δ C p => shiftLookup (r1R δ C p) m 0 0) := by
    unfold shiftLookupC3 shiftLookup
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
    exact h1 m (by omega)
  have hshiftC : WPolyC3Encloses S d h (WPolyC3.shiftC d (shiftLookupC3 row1 m 0 0))
      (fun δ C p => C * shiftLookup (r1R δ C p) m 0 0) := by
    have hsc := WPolyC3Encloses.shiftC hr10_deg
    have hdeq : 2 * q1 + m + 2 = d := by dsimp only [d]; omega
    rwa [hdeq] at hsc
  have hsp1 : (sC3.add (SPoly3.ofInt S 1)).Mem S h (fun δ => sFun δ + 1) := by
    simpa using SPoly3.mem_add hs (SPoly3.mem_ofInt hS h 1)
  have hu2 : (((sC3.add (SPoly3.ofInt S 1)).smulInt (-4)).sub (SPoly3.ofInt S 2)).Mem S h
      (fun δ => -4 * (sFun δ + 1) - 2) := by
    have hsub := SPoly3.mem_sub (SPoly3.mem_smulInt (-4) hsp1) (SPoly3.mem_ofInt hS h 2)
    convert hsub using 1; ext δ; push_cast; ring
  have hr2c : ((((sC3.add (SPoly3.ofInt S 1)).smulInt (-4)).add (SPoly3.ofInt S 2)).smulInt
      ((m + 1 : ℕ) : ℤ)).Mem S h (fun δ => (-4 * (sFun δ + 1) + 2) * ((m + 1 : ℕ) : ℝ)) := by
    have hadd := SPoly3.mem_add (SPoly3.mem_smulInt (-4) hsp1) (SPoly3.mem_ofInt hS h 2)
    have hsm := SPoly3.mem_smulInt ((m + 1 : ℕ) : ℤ) hadd
    convert hsm using 1; ext δ; push_cast; ring
  unfold casimirRowRHSC3
  dsimp only
  let twoq1 : ℤ := ((2 * q1 : ℕ) : ℤ)
  let twoq2 : ℤ := ((2 * (q1 - 1) : ℕ) : ℤ)
  let yy1 : ℤ := ((2 * q1 * (2 * q1 - 1) : ℕ) : ℤ)
  let d1F (dOff : ℕ) : ℤ := if dOff ≤ m then ((m - dOff + 1 : ℕ) : ℤ) else 0
  let d2F (dOff : ℕ) : ℤ := if dOff ≤ m then (((m - dOff + 2) * (m - dOff + 1) : ℕ) : ℤ) else 0
  let sp1 := sC3.add (SPoly3.ofInt S 1)
  let r10 := shiftLookupC3 row1 m 0 0
  let r11 := shiftLookupC3 row1 m 1 0
  let r2m1 := row2.getD (m + 1) WPolyC3.zero
  let intTerms : List (ℤ × WPolyC3) :=
    [(-4 * yy1 - 4 * twoq1, r10),
     (-24 * yy1 + 8 * twoq1, r11),
     (4 * twoq1 * d1F 0, shiftLookupC3 row1 m 0 1),
     (-16 * twoq1 * d1F 1, shiftLookupC3 row1 m 1 1),
     (-48 * twoq1 * d1F 2, shiftLookupC3 row1 m 2 1),
     (d2F 0, shiftLookupC3 row1 m 0 2),
     (2 * d2F 1, shiftLookupC3 row1 m 1 2),
     (-4 * d2F 2, shiftLookupC3 row1 m 2 2),
     (-8 * d2F 3, shiftLookupC3 row1 m 3 2),
     (-4 * d2F 0, shiftLookupC3 row2 m 0 2),
     (-24 * d2F 1, shiftLookupC3 row2 m 1 2),
     (-16 * twoq2 * ((m + 1 : ℕ) : ℤ), r2m1),
     (-8, WPolyC3.shiftC d r10)]
  let u2Coeff := (sp1.smulInt (-4)).sub (SPoly3.ofInt S 2)
  let r2Coeff := ((sp1.smulInt (-4)).add (SPoly3.ofInt S 2)).smulInt ((m + 1 : ℕ) : ℤ)
  let spTerms : List (SPoly3 × WPolyC3) :=
    [((sp1.smulInt (-16 * twoq1)).add (pC3.smulInt (-16)), r10),
     ((sp1.smulInt (-32 * twoq1)).add (pC3.smulInt (-32)), r11),
     (u2Coeff.smulInt (d1F 0), shiftLookupC3 row1 m 0 1),
     (u2Coeff.smulInt (4 * d1F 1), shiftLookupC3 row1 m 1 1),
     (u2Coeff.smulInt (4 * d1F 2), shiftLookupC3 row1 m 2 1),
     (r2Coeff.smulInt 4, r2m1)]
  let intFs : List (ℝ → ℝ → ℝ → ℝ) :=
    [fun δ C p => shiftLookup (r1R δ C p) m 0 0,
     fun δ C p => shiftLookup (r1R δ C p) m 1 0,
     fun δ C p => shiftLookup (r1R δ C p) m 0 1,
     fun δ C p => shiftLookup (r1R δ C p) m 1 1,
     fun δ C p => shiftLookup (r1R δ C p) m 2 1,
     fun δ C p => shiftLookup (r1R δ C p) m 0 2,
     fun δ C p => shiftLookup (r1R δ C p) m 1 2,
     fun δ C p => shiftLookup (r1R δ C p) m 2 2,
     fun δ C p => shiftLookup (r1R δ C p) m 3 2,
     fun δ C p => shiftLookup (r2R δ C p) m 0 2,
     fun δ C p => shiftLookup (r2R δ C p) m 1 2,
     fun δ C p => r2R δ C p (m + 1),
     fun δ C p => C * shiftLookup (r1R δ C p) m 0 0]
  have hint := WPolyC3Encloses.linearCombInt_list (S := S) (d := d) (h := h) intTerms intFs rfl
    fun k hk => by
      have hk13 : k < 13 := by simpa [intTerms] using hk
      match k with
      | 0 => exact hSL1 0 0 (by omega)
      | 1 => exact hSL1 1 0 (by omega)
      | 2 => exact hSL1 0 1 (by omega)
      | 3 => exact hSL1 1 1 (by omega)
      | 4 => exact hSL1 2 1 (by omega)
      | 5 => exact hSL1 0 2 (by omega)
      | 6 => exact hSL1 1 2 (by omega)
      | 7 => exact hSL1 2 2 (by omega)
      | 8 => exact hSL1 3 2 (by omega)
      | 9 => exact hSL2 0 2 (by omega)
      | 10 => exact hSL2 1 2 (by omega)
      | 11 => exact hr2p1
      | 12 => exact hshiftC
      | _ + 13 => omega
  let spGs : List ((ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ)) :=
    [(fun δ => ((-16 * twoq1 : ℤ) : ℝ) * (sFun δ + 1) + ((-16 : ℤ) : ℝ) * pFun δ,
      fun δ C p => shiftLookup (r1R δ C p) m 0 0),
     (fun δ => ((-32 * twoq1 : ℤ) : ℝ) * (sFun δ + 1) + ((-32 : ℤ) : ℝ) * pFun δ,
      fun δ C p => shiftLookup (r1R δ C p) m 1 0),
     (fun δ => ((d1F 0 : ℤ) : ℝ) * (-4 * (sFun δ + 1) - 2),
      fun δ C p => shiftLookup (r1R δ C p) m 0 1),
     (fun δ => ((4 * d1F 1 : ℤ) : ℝ) * (-4 * (sFun δ + 1) - 2),
      fun δ C p => shiftLookup (r1R δ C p) m 1 1),
     (fun δ => ((4 * d1F 2 : ℤ) : ℝ) * (-4 * (sFun δ + 1) - 2),
      fun δ C p => shiftLookup (r1R δ C p) m 2 1),
     (fun δ => ((4 : ℤ) : ℝ) * ((-4 * (sFun δ + 1) + 2) * ((m + 1 : ℕ) : ℝ)),
      fun δ C p => r2R δ C p (m + 1))]
  have hsp := WPolyC3Encloses.sumSPoly3_list (S := S) (d := d) hS hh spTerms spGs rfl
    fun k hk => by
      have hk6 : k < 6 := by simpa [spTerms] using hk
      match k with
      | 0 =>
        exact ⟨SPoly3.mem_add (SPoly3.mem_smulInt _ hsp1) (SPoly3.mem_smulInt _ hp),
          hSL1 0 0 (by omega)⟩
      | 1 =>
        exact ⟨SPoly3.mem_add (SPoly3.mem_smulInt _ hsp1) (SPoly3.mem_smulInt _ hp),
          hSL1 1 0 (by omega)⟩
      | 2 => exact ⟨SPoly3.mem_smulInt _ hu2, hSL1 0 1 (by omega)⟩
      | 3 => exact ⟨SPoly3.mem_smulInt _ hu2, hSL1 1 1 (by omega)⟩
      | 4 => exact ⟨SPoly3.mem_smulInt _ hu2, hSL1 2 1 (by omega)⟩
      | 5 => exact ⟨SPoly3.mem_smulInt _ hr2c, hr2p1⟩
      | _ + 6 => omega
  have htot := WPolyC3Encloses.divNat hS (WPolyC3Encloses.add hint hsp) (by decide : 0 < 4)
  have hfun : (fun δ C p => casimirRowRHS C (sFun δ) (pFun δ) q1 (r1R δ C p) (r2R δ C p) m) =
      (fun δ C p => ((List.zipWith (fun t f => (t.1 : ℝ) * f δ C p) intTerms intFs).sum +
        (spGs.map fun ab => ab.1 δ * ab.2 δ C p).sum) / (4 : ℕ)) := by
    ext δ C p
    have hd1_eq : ∀ (r : ℕ → ℝ) (dOff : ℕ),
        shiftLookupD1 r m dOff = ((d1F dOff : ℤ) : ℝ) * shiftLookup r m dOff 1 := fun r dOff => by
      unfold shiftLookupD1 shiftLookup; dsimp only [d1F]; split_ifs <;> simp
    have hd2_eq : ∀ (r : ℕ → ℝ) (dOff : ℕ),
        shiftLookupD2 r m dOff = ((d2F dOff : ℤ) : ℝ) * shiftLookup r m dOff 2 := fun r dOff => by
      unfold shiftLookupD2 shiftLookup; dsimp only [d2F]; split_ifs <;> simp
    unfold casimirRowRHS
    simp only [hd1_eq, hd2_eq, intTerms, intFs, spGs, twoq1, twoq2, yy1,
      List.zipWith_cons_cons, List.zipWith_nil_left,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast; ring
  rw [hfun]
  exact htot

/-- Depth-1 expected `WPolyC3` entry `(q1 + 1, m)` for `checkCasimirTableC3`. -/
def casimirRowExpectedC3 (S : ℕ) (hI : SInterval) (sC3 pC3 : SPoly3) (q1 : ℕ)
    (row1 row2 rowOut : List WPolyC3) (m : ℕ) : WPolyC3 :=
  let d := 2 * (q1 + 1) + m
  let piv : ℕ := (q1 + 1) ^ 2
  let fm := WPolyC3.divNat d (WPolyC3.neg d (casimirRowRHSC3 S hI sC3 pC3 q1 row1 row2 m)) piv
  match m with
  | 0 => fm
  | 1 => WPolyC3.sub d fm (WPolyC3.smulInt d 2 (rowOut.getD 0 WPolyC3.zero))
  | 2 => WPolyC3.add d
      (WPolyC3.sub d fm (WPolyC3.smulInt d 2 (rowOut.getD 1 WPolyC3.zero)))
      (WPolyC3.smulInt d 4 (rowOut.getD 0 WPolyC3.zero))
  | t + 3 =>
      WPolyC3.add d
        (WPolyC3.add d
          (WPolyC3.sub d fm (WPolyC3.smulInt d 2 (rowOut.getD (t + 2) WPolyC3.zero)))
          (WPolyC3.smulInt d 4 (rowOut.getD (t + 1) WPolyC3.zero)))
        (WPolyC3.smulInt d 8 (rowOut.getD t WPolyC3.zero))

/-- **`O(L²)` depth-1 witness checker for a centered `WPolyC3` Casimir transverse table.** -/
def checkCasimirTableC3 (S L : ℕ) (hI : SInterval) (sC3 pC3 : SPoly3)
    (diagC3 : List WPolyC3) (tableC3 : List (List WPolyC3)) : Bool :=
  hI.strict fun hI => sC3.strict fun sC3 => pC3.strict fun pC3 =>
    ((List.range (L + 1)).all fun m =>
      WPolyC3.checkEncloses m (diagC3.getD m WPolyC3.zero)
        ((tableC3.getD 0 []).getD m WPolyC3.zero)) &&
    ((List.range (L / 2)).all fun q1 =>
      let row1 := tableC3.getD q1 []
      let row2 := if q1 = 0 then [] else tableC3.getD (q1 - 1) []
      let rowOut := tableC3.getD (q1 + 1) []
      (List.range (L - 2 * (q1 + 1) + 1)).all fun m =>
        WPolyC3.checkEncloses (2 * (q1 + 1) + m)
          (casimirRowExpectedC3 S hI sC3 pC3 q1 row1 row2 rowOut m)
          (rowOut.getD m WPolyC3.zero))

theorem checkCasimirTableC3_encloses {S L : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {sC3 pC3 : SPoly3} {sFun pFun : ℝ → ℝ}
    (hs : sC3.Mem S h sFun) (hp : pC3.Mem S h pFun)
    {diagC3 : List WPolyC3} {diagR : ℝ → ℝ → ℝ → ℕ → ℝ}
    (hdiag : ∀ m ≤ L, WPolyC3Encloses S m h (diagC3.getD m WPolyC3.zero)
      (fun δ C p => diagR δ C p m))
    {tableC3 : List (List WPolyC3)}
    (hchk : checkCasimirTableC3 S L hI sC3 pC3 diagC3 tableC3 = true) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) h ((tableC3.getD n []).getD m WPolyC3.zero)
        (fun δ C p => casimirTransverseTaylor C (sFun δ) (pFun δ) (diagR δ C p) n m) := by
  unfold checkCasimirTableC3 at hchk
  simp only [SInterval.strict_eq, SPoly3.strict_eq, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at hchk
  have hrow : ∀ n, 2 * n ≤ L → ∀ m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) h ((tableC3.getD n []).getD m WPolyC3.zero)
        (fun δ C p => (casimirTransversePair C (sFun δ) (pFun δ) (diagR δ C p) n).1 m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      match n with
      | 0 =>
        intro m hm
        simpa [casimirTransversePair] using
          (hdiag m (by omega)).of_checkEncloses hS (hchk.1 m (by omega))
      | q1 + 1 =>
        have h1 : ∀ j, 2 * q1 + j ≤ L →
            WPolyC3Encloses S (2 * q1 + j) h ((tableC3.getD q1 []).getD j WPolyC3.zero)
              (fun δ C p => (casimirTransversePair C (sFun δ) (pFun δ) (diagR δ C p) q1).1 j) :=
          ih q1 (by omega) (by omega)
        have h2 : ∀ j, 2 * (q1 - 1) + j ≤ L →
            WPolyC3Encloses S (2 * (q1 - 1) + j) h
              (((if q1 = 0 then [] else tableC3.getD (q1 - 1) [])).getD j WPolyC3.zero)
              (fun δ C p => (casimirTransversePair C (sFun δ) (pFun δ) (diagR δ C p) q1).2 j) := by
          intro j hj
          cases q1 with
          | zero => simpa [casimirTransversePair] using WPolyC3Encloses.zero S (2 * (0 - 1) + j) h
          | succ r =>
            have hprev := ih r (by omega) (by omega) j (by omega)
            simpa [casimirTransversePair] using hprev
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hm
          have hstep := hchk.2 q1 (by omega) m (by omega)
          have hrhs := casimirRowRHSC3_encloses hS hm hh hs hp h1 h2
          have hpiv_pos : 0 < (q1 + 1) ^ 2 := by positivity
          have hfm_raw := WPolyC3Encloses.divNat hS (WPolyC3Encloses.neg hrhs) hpiv_pos
          have hfm : WPolyC3Encloses S (2 * (q1 + 1) + m) h
              (WPolyC3.divNat (2 * (q1 + 1) + m)
                (WPolyC3.neg (2 * (q1 + 1) + m)
                  (casimirRowRHSC3 S hI sC3 pC3 q1 (tableC3.getD q1 [])
                    (if q1 = 0 then [] else tableC3.getD (q1 - 1) []) m))
                ((q1 + 1) ^ 2))
              (fun δ C p => -casimirRowRHS C (sFun δ) (pFun δ) q1
                (casimirTransversePair C (sFun δ) (pFun δ) (diagR δ C p) q1).1
                (casimirTransversePair C (sFun δ) (pFun δ) (diagR δ C p) q1).2 m /
                (((q1 + 1 : ℕ) : ℝ) ^ 2)) := by
            convert hfm_raw using 1; ext δ C p; push_cast; ring
          match m with
          | 0 =>
            have hgoal : WPolyC3Encloses S (2 * (q1 + 1) + 0) h
                (casimirRowExpectedC3 S hI sC3 pC3 q1 (tableC3.getD q1 [])
                  (if q1 = 0 then [] else tableC3.getD (q1 - 1) [])
                  (tableC3.getD (q1 + 1) []) 0)
                (fun δ C p =>
                  (casimirTransversePair C (sFun δ) (pFun δ) (diagR δ C p) (q1 + 1)).1 0) := by
              simpa [casimirRowExpectedC3, casimirTransversePair, casimirSolveRow] using hfm
            exact hgoal.of_checkEncloses hS hstep
          | 1 =>
            have hc0 := (ihm 0 (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + 0 ≤ 2 * (q1 + 1) + 1)
            have hres := WPolyC3Encloses.sub hfm (WPolyC3Encloses.smulInt 2 hc0)
            have hgoal : WPolyC3Encloses S (2 * (q1 + 1) + 1) h
                (casimirRowExpectedC3 S hI sC3 pC3 q1 (tableC3.getD q1 [])
                  (if q1 = 0 then [] else tableC3.getD (q1 - 1) [])
                  (tableC3.getD (q1 + 1) []) 1)
                (fun δ C p =>
                  (casimirTransversePair C (sFun δ) (pFun δ) (diagR δ C p) (q1 + 1)).1 1) := by
              unfold casimirRowExpectedC3; dsimp only
              convert hres using 1
              ext δ C p; simp only [casimirTransversePair, casimirSolveRow]; push_cast; ring
            exact hgoal.of_checkEncloses hS hstep
          | 2 =>
            have hc0 := (ihm 0 (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + 0 ≤ 2 * (q1 + 1) + 2)
            have hc1 := (ihm 1 (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + 1 ≤ 2 * (q1 + 1) + 2)
            have hres := WPolyC3Encloses.add
              (WPolyC3Encloses.sub hfm (WPolyC3Encloses.smulInt 2 hc1))
              (WPolyC3Encloses.smulInt 4 hc0)
            have hgoal : WPolyC3Encloses S (2 * (q1 + 1) + 2) h
                (casimirRowExpectedC3 S hI sC3 pC3 q1 (tableC3.getD q1 [])
                  (if q1 = 0 then [] else tableC3.getD (q1 - 1) [])
                  (tableC3.getD (q1 + 1) []) 2)
                (fun δ C p =>
                  (casimirTransversePair C (sFun δ) (pFun δ) (diagR δ C p) (q1 + 1)).1 2) := by
              unfold casimirRowExpectedC3; dsimp only
              convert hres using 1
              ext δ C p; simp only [casimirTransversePair, casimirSolveRow]; push_cast; ring
            exact hgoal.of_checkEncloses hS hstep
          | t + 3 =>
            have hc0 := (ihm t (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + t ≤ 2 * (q1 + 1) + (t + 3))
            have hc1 := (ihm (t + 1) (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + (t + 1) ≤ 2 * (q1 + 1) + (t + 3))
            have hc2 := (ihm (t + 2) (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + (t + 2) ≤ 2 * (q1 + 1) + (t + 3))
            have hres := WPolyC3Encloses.add
              (WPolyC3Encloses.add
                (WPolyC3Encloses.sub hfm (WPolyC3Encloses.smulInt 2 hc2))
                (WPolyC3Encloses.smulInt 4 hc1))
              (WPolyC3Encloses.smulInt 8 hc0)
            have hgoal : WPolyC3Encloses S (2 * (q1 + 1) + (t + 3)) h
                (casimirRowExpectedC3 S hI sC3 pC3 q1 (tableC3.getD q1 [])
                  (if q1 = 0 then [] else tableC3.getD (q1 - 1) [])
                  (tableC3.getD (q1 + 1) []) (t + 3))
                (fun δ C p => (casimirTransversePair C (sFun δ) (pFun δ)
                  (diagR δ C p) (q1 + 1)).1 (t + 3)) := by
              unfold casimirRowExpectedC3; dsimp only
              convert hres using 1
              ext δ C p
              simp only [casimirTransversePair]
              change _ - 2 * casimirSolveRow _ (t + 2) + 4 * casimirSolveRow _ (t + 1) +
                8 * casimirSolveRow _ t = _
              push_cast; ring
            exact hgoal.of_checkEncloses hS hstep
  intro n m hnm
  exact hrow n (by omega) m hnm

/-- Depth-1 checker for `pmTableC3` (`S = 0, P = -(δ₀ + t_δ)² / 4`). -/
def checkPmTableC3 (S L : ℕ) (δ0I hδI : SInterval)
    (radTaylorW : List WPolyI) (pmTableC3 : List (List WPolyC3)) : Bool :=
  let δC3 := SPoly3.var S δ0I 1
  let pC3 := ((δC3.mulF S hδI δC3).divNat 4).neg
  checkCasimirTableC3 S L hδI SPoly3.zero pC3 (radTaylorW.map WPolyC3.const) pmTableC3

theorem checkPmTableC3_encloses {S L : ℕ} (hS : 0 < S) {δ0 hδ : ℝ} {δ0I hδI : SInterval}
    (hδ0 : δ0I.Mem S δ0) (hhδ : hδI.Mem S hδ)
    {radTaylorW : List WPolyI}
    (hrad : ∀ m ≤ L, WPolyEncloses S m (radTaylorW.getD m WPolyI.zero)
      (fun _ p => radialPowTaylorRec m p))
    {pmTableC3 : List (List WPolyC3)}
    (hchk : checkPmTableC3 S L δ0I hδI radTaylorW pmTableC3 = true) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) hδ ((pmTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => pmBlockTaylor C (δ0 + tδ) (fun k => radialPowTaylorRec k p) n m) := by
  have hδC3 : (SPoly3.var S δ0I 1).Mem S hδ (fun tδ => δ0 + tδ) := by
    simpa using SPoly3.mem_var hS hδ hδ0 1
  have hpC3 : (((SPoly3.var S δ0I 1).mulF S hδI (SPoly3.var S δ0I 1)).divNat 4).neg.Mem S hδ
      (fun tδ => -((δ0 + tδ) ^ 2) / 4) := by
    have hm := SPoly3.mem_neg (SPoly3.mem_divNat hS (SPoly3.mem_mulF hS hhδ hδC3 hδC3)
      (by decide : 0 < 4))
    convert hm using 1; ext tδ; push_cast; ring
  have hdiag : ∀ m ≤ L,
      WPolyC3Encloses S m hδ ((radTaylorW.map WPolyC3.const).getD m WPolyC3.zero)
        (fun _ _ p => radialPowTaylorRec m p) := by
    intro m hm
    by_cases hlt : m < radTaylorW.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using
        WPolyC3Encloses.const hδ (hrad m hm)
    · have h0 := hrad m hm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h0
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]
      simpa [WPolyC3.const, WPolyC3.zero] using WPolyC3Encloses.const hδ h0
  have htab := checkCasimirTableC3_encloses hS hhδ (SPoly3.mem_zero S hδ) hpC3 hdiag hchk
  intro n m hnm
  exact htab n m hnm

/-- Depth-1 checker for `stripC3[m] = mul1DTaylor (vPowTaylor (-(δ₀ + t_δ)/2) 0) radTaylor m`. -/
def checkStripC3 (S L : ℕ) (δ0I hδI : SInterval)
    (radTaylorW : List WPolyI) (stripC3 : List WPolyC3) : Bool :=
  δ0I.strict fun δ0I => hδI.strict fun hδI =>
  (((SPoly3.var S δ0I 1).neg).divNat 2).strict fun negHalfδ =>
  SPoly3.strictList ((List.range (L + 1)).map fun j => vPowTaylorC3Of S hδI negHalfδ 0 j) fun vp0 =>
    (List.range (L + 1)).all fun m =>
      let terms := (List.range (m + 1)).map fun j =>
        (vp0.getD j SPoly3.zero, WPolyC3.const (radTaylorW.getD (m - j) WPolyI.zero))
      WPolyC3.checkEncloses m (WPolyC3.sumSPoly3 S m hδI terms) (stripC3.getD m WPolyC3.zero)

theorem checkStripC3_encloses {S L : ℕ} (hS : 0 < S) {δ0 hδ : ℝ} {δ0I hδI : SInterval}
    (hδ0 : δ0I.Mem S δ0) (hhδ : hδI.Mem S hδ)
    {radTaylorW : List WPolyI}
    (hrad : ∀ m ≤ L, WPolyEncloses S m (radTaylorW.getD m WPolyI.zero)
      (fun _ p => radialPowTaylorRec m p))
    {stripC3 : List WPolyC3}
    (hchk : checkStripC3 S L δ0I hδI radTaylorW stripC3 = true) :
    ∀ m ≤ L, WPolyC3Encloses S m hδ (stripC3.getD m WPolyC3.zero)
      (fun tδ _ p => mul1DTaylor (vPowTaylor (-((δ0 + tδ) / 2)) 0)
        (fun k => radialPowTaylorRec k p) m) := by
  have hneg : (((SPoly3.var S δ0I 1).neg).divNat 2).Mem S hδ (fun tδ => -((δ0 + tδ) / 2)) := by
    have hδC3 : (SPoly3.var S δ0I 1).Mem S hδ (fun tδ => δ0 + tδ) := by
      simpa using SPoly3.mem_var hS hδ hδ0 1
    have hd := SPoly3.mem_divNat hS (SPoly3.mem_neg hδC3) (by decide : 0 < 2)
    convert hd using 1; ext tδ; push_cast; ring
  unfold checkStripC3 at hchk
  simp only [SInterval.strict_eq, SPoly3.strict_eq, SPoly3.strictList_eq,
    List.all_eq_true, List.mem_range] at hchk
  intro m hm
  have hsum := WPolyC3Encloses.sumSPoly3 (d := m) hS hhδ (m + 1)
    (fun j => ((List.range (L + 1)).map fun k =>
      vPowTaylorC3Of S hδI (((SPoly3.var S δ0I 1).neg).divNat 2) 0 k).getD j SPoly3.zero)
    (fun j tδ => vPowTaylor (-((δ0 + tδ) / 2)) 0 j)
    (fun j => WPolyC3.const (radTaylorW.getD (m - j) WPolyI.zero))
    (fun j _ _ p => radialPowTaylorRec (m - j) p)
    (fun j hj => by
      rw [getD_map_range_bi _ (L + 1) _ j (by omega)]
      exact vPowTaylorC3Of_mem hS hhδ hneg 0 j)
    (fun j _ => (WPolyC3Encloses.const hδ (hrad (m - j) (by omega))).mono (by omega))
  exact hsum.of_checkEncloses hS (hchk m (by omega))

/-- Depth-1 checker for `ddTableC3` (`S = δ₀ + t_δ, P = (δ₀ + t_δ)² / 4`, diag = `stripC3`). -/
def checkDdTableC3 (S L : ℕ) (δ0I hδI : SInterval)
    (stripC3 : List WPolyC3) (ddTableC3 : List (List WPolyC3)) : Bool :=
  let δC3 := SPoly3.var S δ0I 1
  let pC3 := (δC3.mulF S hδI δC3).divNat 4
  checkCasimirTableC3 S L hδI δC3 pC3 stripC3 ddTableC3

theorem checkDdTableC3_encloses {S L : ℕ} (hS : 0 < S) {δ0 hδ : ℝ} {δ0I hδI : SInterval}
    (hδ0 : δ0I.Mem S δ0) (hhδ : hδI.Mem S hδ)
    {stripC3 : List WPolyC3}
    (hstrip : ∀ m ≤ L, WPolyC3Encloses S m hδ (stripC3.getD m WPolyC3.zero)
      (fun tδ _ p => mul1DTaylor (vPowTaylor (-((δ0 + tδ) / 2)) 0)
        (fun k => radialPowTaylorRec k p) m))
    {ddTableC3 : List (List WPolyC3)}
    (hchk : checkDdTableC3 S L δ0I hδI stripC3 ddTableC3 = true) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) hδ ((ddTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => casimirTransverseTaylor C (δ0 + tδ) ((δ0 + tδ) ^ 2 / 4)
          (mul1DTaylor (vPowTaylor (-((δ0 + tδ) / 2)) 0)
            (fun k => radialPowTaylorRec k p)) n m) := by
  have hδC3 : (SPoly3.var S δ0I 1).Mem S hδ (fun tδ => δ0 + tδ) := by
    simpa using SPoly3.mem_var hS hδ hδ0 1
  have hpC3 : ((SPoly3.var S δ0I 1).mulF S hδI (SPoly3.var S δ0I 1)).divNat 4 |>.Mem S hδ
      (fun tδ => (δ0 + tδ) ^ 2 / 4) := by
    have hm := SPoly3.mem_divNat hS (SPoly3.mem_mulF hS hhδ hδC3 hδC3) (by decide : 0 < 4)
    convert hm using 1; ext tδ; push_cast; ring
  exact checkCasimirTableC3_encloses hS hhδ hδC3 hpC3 hstrip hchk

/-- Depth-1 checker for `rpTableC3` (`mul2DTaylor (vPowTaylor ((δ₀ + t_δ)/2)) ddTableC3`). -/
def checkRpTableC3 (S L : ℕ) (δ0I hδI : SInterval)
    (ddTableC3 rpTableC3 : List (List WPolyC3)) : Bool :=
  δ0I.strict fun δ0I => hδI.strict fun hδI =>
  ((SPoly3.var S δ0I 1).divNat 2).strict fun halfδ =>
  SPoly3.strictTable (vPowTableC3Of S L hδI halfδ) fun vpTab =>
    (List.range (L / 2 + 1)).all fun n =>
      (List.range (L - 2 * n + 1)).all fun m =>
        let d := 2 * n + m
        let m1Count := m + 1
        let terms := (List.range ((n + 1) * m1Count)).map fun idx =>
          let n1 := idx / m1Count
          let m1 := idx % m1Count
          ((vpTab.getD n1 []).getD m1 SPoly3.zero,
            (ddTableC3.getD (n - n1) []).getD (m - m1) WPolyC3.zero)
        WPolyC3.checkEncloses d (WPolyC3.sumSPoly3 S d hδI terms)
          ((rpTableC3.getD n []).getD m WPolyC3.zero)

theorem checkRpTableC3_encloses {S L : ℕ} (hS : 0 < S) {δ0 hδ : ℝ} {δ0I hδI : SInterval}
    (hδ0 : δ0I.Mem S δ0) (hhδ : hδI.Mem S hδ)
    {ddTableC3 : List (List WPolyC3)} {ddR : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ}
    (hdd : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) hδ ((ddTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => ddR tδ C p n m))
    {rpTableC3 : List (List WPolyC3)}
    (hchk : checkRpTableC3 S L δ0I hδI ddTableC3 rpTableC3 = true) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) hδ ((rpTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => mul2DTaylor (vPowTaylor ((δ0 + tδ) / 2)) (ddR tδ C p) n m) := by
  have hhalf : ((SPoly3.var S δ0I 1).divNat 2).Mem S hδ (fun tδ => (δ0 + tδ) / 2) := by
    have hδC3 : (SPoly3.var S δ0I 1).Mem S hδ (fun tδ => δ0 + tδ) := by
      simpa using SPoly3.mem_var hS hδ hδ0 1
    simpa using SPoly3.mem_divNat hS hδC3 (by decide : 0 < 2)
  unfold checkRpTableC3 at hchk
  simp only [SInterval.strict_eq, SPoly3.strict_eq, SPoly3.strictTable_eq,
    List.all_eq_true, List.mem_range] at hchk
  intro n m hnm
  have hm1_pos : 0 < m + 1 := Nat.succ_pos m
  have hsum := WPolyC3Encloses.sumSPoly3 (d := 2 * n + m) hS hhδ ((n + 1) * (m + 1))
    (fun idx => ((vPowTableC3Of S L hδI ((SPoly3.var S δ0I 1).divNat 2)).getD
      (idx / (m + 1)) []).getD (idx % (m + 1)) SPoly3.zero)
    (fun idx tδ => vPowTaylor ((δ0 + tδ) / 2) (idx / (m + 1)) (idx % (m + 1)))
    (fun idx => (ddTableC3.getD (n - idx / (m + 1)) []).getD (m - idx % (m + 1)) WPolyC3.zero)
    (fun idx tδ C p => ddR tδ C p (n - idx / (m + 1)) (m - idx % (m + 1)))
    (fun idx hidx => by
      have hq : idx / (m + 1) < n + 1 := Nat.div_lt_of_lt_mul (by linarith)
      have hr : idx % (m + 1) < m + 1 := Nat.mod_lt idx hm1_pos
      exact vPowTableC3Of_mem hS hhδ hhalf (by omega))
    (fun idx _ => by
      have h1 := Nat.sub_le n (idx / (m + 1))
      have h2 := Nat.sub_le m (idx % (m + 1))
      exact (hdd _ _ (by omega)).mono (by omega))
  have heq : (fun tδ C p => mul2DTaylor (vPowTaylor ((δ0 + tδ) / 2)) (ddR tδ C p) n m) =
      (fun tδ C p => ∑ idx ∈ Finset.range ((n + 1) * (m + 1)),
        vPowTaylor ((δ0 + tδ) / 2) (idx / (m + 1)) (idx % (m + 1)) *
          ddR tδ C p (n - idx / (m + 1)) (m - idx % (m + 1))) := by
    ext tδ C p; unfold mul2DTaylor
    symm
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun idx _ => (idx / (m + 1), idx % (m + 1))) ?_ ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_range] at hidx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt idx hm1_pos⟩
    · intro i1 _ i2 _ heq'
      have hq : i1 / (m + 1) = i2 / (m + 1) := congrArg Prod.fst heq'
      have hr : i1 % (m + 1) = i2 % (m + 1) := congrArg Prod.snd heq'
      rw [← Nat.div_add_mod i1 (m + 1), ← Nat.div_add_mod i2 (m + 1), hq, hr]
    · intro nm hnm'
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnm'
      refine ⟨nm.1 * (m + 1) + nm.2, Finset.mem_range.mpr ?_, ?_⟩
      · nlinarith
      · ext
        · rw [mul_comm, Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt hnm'.2, add_zero]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hnm'.2]
    · intro _ _; rfl
  rw [heq]
  exact hsum.of_checkEncloses hS (hchk n (by omega) m (by omega))

/-- Forces the `SPoly3` weights in `List (SPoly3 × WPolyC3)` once before 10 `linearCombF` passes. -/
def strictSPoly3WPolyC3Pairs {α : Type*} :
    List (SPoly3 × WPolyC3) → (List (SPoly3 × WPolyC3) → α) → α
  | [], k => k []
  | (w, P) :: ts, k =>
    w.strict fun w' => strictSPoly3WPolyC3Pairs ts fun ts' => k ((w', P) :: ts')

@[simp] theorem strictSPoly3WPolyC3Pairs_eq {α : Type*} (l : List (SPoly3 × WPolyC3))
    (k : List (SPoly3 × WPolyC3) → α) : strictSPoly3WPolyC3Pairs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, P⟩
    simp only [strictSPoly3WPolyC3Pairs, SPoly3.strict_eq, ih]

/-- Exact linear conversion of a bivariate quadratic polynomial from `(t_σ, t_δ)` coordinates
(`t_σ = (t_s + t_e) / 2`, `t_δ = t_e - t_s`) directly to `(t_s, t_e)` coordinates. -/
def biToQ2 (L : ℕ) (u00 u10 u01 u20 u11 u02 urem : WPolyI) : WPolyQ2 :=
  SInterval.strictTable u10 fun u10 => SInterval.strictTable u01 fun u01 =>
  SInterval.strictTable u20 fun u20 => SInterval.strictTable u11 fun u11 =>
  SInterval.strictTable u02 fun u02 =>
  SInterval.strictTable (WPolyI.divNatF L u10 2) fun u10h =>
  SInterval.strictTable (WPolyI.divNatF L u20 4) fun u20q =>
  SInterval.strictTable (WPolyI.divNatF L u11 2) fun u11h =>
    let ws := WPolyI.sub L u10h u01
    let we := WPolyI.add L u10h u01
    let wss := WPolyI.add L (WPolyI.sub L u20q u11h) u02
    let wse := WPolyI.sub L (WPolyI.divNatF L u20 2) (WPolyI.smulInt L 2 u02)
    let wee := WPolyI.add L (WPolyI.add L u20q u11h) u02
    ⟨u00, ws, we, wss, wse, wee, urem⟩

/-- Bivariate scalar-first contraction producing a `WPolyQ2` directly in `(t_s, t_e)` from
`αRow` (in `t_σ = (t_s + t_e)/2`) and centered `G : List (List WPolyC3)` (in `t_δ = t_e - t_s`). -/
def channelPairQ2 (S L : ℕ) (keys : List (ℕ × ℕ)) (αRow : List ℤ)
    (σ0I hσI hδI : SInterval) (G : List (List WPolyC3)) : WPolyQ2 :=
  σ0I.strict fun σ0I => hσI.strict fun hσI => hδI.strict fun hδI =>
  SPoly3.strictTable (vPowTableC3 S L σ0I hσI) fun vpTab =>
    let pairs := allPairsW L
    let symS := hσI.symHalf
    (hσI.sqHalf S).strict fun sqS =>
    let symD := hδI.symHalf
    (hδI.sqHalf S).strict fun sqD =>
    let ws := pairs.map fun nm =>
      (channelWeightC3 keys αRow vpTab nm.1 nm.2, (G.getD nm.1 []).getD nm.2 WPolyC3.zero)
    strictSPoly3WPolyC3Pairs ws fun ws =>
      let u00 := WPolyI.linearCombF S L (ws.map fun wg => (wg.1.c0, wg.2.w0))
      let u10 := WPolyI.linearCombF S L (ws.map fun wg => (wg.1.c1, wg.2.w0))
      let u01 := WPolyI.linearCombF S L (ws.map fun wg => (wg.1.c0, wg.2.w1))
      let u20 := WPolyI.linearCombF S L (ws.map fun wg => (wg.1.c2, wg.2.w0))
      let u11 := WPolyI.linearCombF S L (ws.map fun wg => (wg.1.c1, wg.2.w1))
      let u02 := WPolyI.linearCombF S L (ws.map fun wg => (wg.1.c0, wg.2.w2))
      SInterval.strictTable (WPolyI.linearCombF S L (ws.map fun wg => (wg.1.rem, wg.2.w0)))
        fun ur0 =>
      SInterval.strictTable (WPolyI.linearCombF S L (ws.map fun wg =>
        (((wg.1.c2.mulF S sqS).add wg.1.rem).mulF S symD, wg.2.w1))) fun ur1 =>
      SInterval.strictTable (WPolyI.linearCombF S L (ws.map fun wg =>
        ((((wg.1.c1.mulF S symS).add (wg.1.c2.mulF S sqS)).add wg.1.rem).mulF S sqD, wg.2.w2)))
        fun ur2 =>
      SInterval.strictTable (WPolyI.linearCombF S L (ws.map fun wg =>
        ((((wg.1.c0.add (symS.mulF S wg.1.c1)).add (sqS.mulF S wg.1.c2)).add wg.1.rem),
          wg.2.wrem))) fun ur3 =>
      SInterval.strictTable (WPolyI.add L ur0 ur1) fun ur01 =>
      SInterval.strictTable (WPolyI.add L ur01 ur2) fun ur012 =>
        let urem := WPolyI.add L ur012 ur3
        biToQ2 L u00 u10 u01 u20 u11 u02 urem

private theorem crossing_sum_reindexed {L : ℕ} (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    (a : ℝ) (G : ℕ → ℕ → ℝ) :
    (∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a G (keys.get j).1 (keys.get j).2) =
      ∑ nm ∈ (allPairsW L).toFinset,
        (∑ j : Fin keys.length,
          if nm.1 ≤ (keys.get j).1 ∧ nm.2 ≤ (keys.get j).2 then
            ((αRow.getD j.1 0 : ℤ) : ℝ) *
              ((((keys.get j).2.factorial * (2 * (keys.get j).1).factorial : ℕ) : ℝ) *
                vPowTaylor a ((keys.get j).1 - nm.1) ((keys.get j).2 - nm.2))
          else 0) * G nm.1 nm.2 := by
  have h1 : ∀ j : Fin keys.length,
      ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a G (keys.get j).1 (keys.get j).2 =
      ∑ nm ∈ (allPairsW L).toFinset,
        (if nm.1 ≤ (keys.get j).1 ∧ nm.2 ≤ (keys.get j).2 then
          ((αRow.getD j.1 0 : ℤ) : ℝ) *
            ((((keys.get j).2.factorial * (2 * (keys.get j).1).factorial : ℕ) : ℝ) *
              vPowTaylor a ((keys.get j).1 - nm.1) ((keys.get j).2 - nm.2))
        else 0) * G nm.1 nm.2 := by
    intro j
    set n := (keys.get j).1
    set m := (keys.get j).2
    have hnm_le : 2 * n + m ≤ L := hkeys (keys.get j) (List.get_mem _ _)
    unfold crossingDeriv mul2DTaylor
    have hsum : ∑ n1 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (m + 1),
          vPowTaylor a n1 m1 * G (n - n1) (m - m1) =
        ∑ nm ∈ (allPairsW L).toFinset,
          if nm.1 ≤ n ∧ nm.2 ≤ m then vPowTaylor a (n - nm.1) (m - nm.2) * G nm.1 nm.2
          else 0 := by
      rw [← Finset.sum_product']
      have hsub : Finset.range (n + 1) ×ˢ Finset.range (m + 1) ⊆ (allPairsW L).toFinset := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [List.mem_toFinset, allPairsW_mem_iff]; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_bij (fun p _ => (n - p.1, m - p.2)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp1 hp2
          have h1' : n - p1.1 = n - p2.1 := congrArg Prod.fst heq
          have h2' : m - p1.2 = m - p2.2 := congrArg Prod.snd heq
          ext <;> omega
        · intro q hq
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
          refine ⟨(n - q.1, m - q.2), ?_, ?_⟩
          · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
          · ext <;> dsimp only <;> omega
        · intro p hp
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          have hle : n - p.1 ≤ n ∧ m - p.2 ≤ m := ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
          simp only [hle, and_self, ↓reduceIte, Nat.sub_sub_self (by omega : p.1 ≤ n),
            Nat.sub_sub_self (by omega : p.2 ≤ m)]
      · intro p _ hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        split_ifs with hle
        · exfalso; exact hp ⟨by omega, by omega⟩
        · rfl
    rw [hsum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nm _ => ?_
    split_ifs <;> [push_cast; skip] <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun nm _ => ?_
  rw [Finset.sum_mul]

private theorem channelWeightC3_go_mem_bi {S L : ℕ} (hS : 0 < S) {a0 h : ℝ} {a0I hI : SInterval}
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
  | zero => intro _ acc g hacc; simpa [channelWeightC3_go] using hacc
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
      have hres := ih (by omega) _ _ (SPoly3.mem_add hacc hterm)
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
        ext δ; rw [Finset.sum_range_succ]; dsimp only
        simp only [hcond.2, and_self, ↓reduceIte]; push_cast; ring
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
        ext δ; rw [Finset.sum_range_succ]; dsimp only
        by_cases hnm : n' ≤ (keys.getD j (0, 0)).1 ∧ m' ≤ (keys.getD j (0, 0)).2
        · have hc0 : αRow.getD j 0 = 0 := by tauto
          simp only [hnm, and_self, ↓reduceIte, hc0, Int.cast_zero, zero_mul, add_zero]
        · simp only [hnm, ↓reduceIte, add_zero]
      rw [heq]; exact hres

private theorem channelWeightC3_mem_bi {S L : ℕ} (hS : 0 < S) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    {σ0 hσ : ℝ} {σ0I hσI : SInterval} (hσ0 : σ0I.Mem S σ0) (hhσ : hσI.Mem S hσ)
    (n' m' : ℕ) :
    (channelWeightC3 keys αRow (vPowTableC3 S L σ0I hσI) n' m').Mem S hσ
      (fun tσ => ∑ j : Fin keys.length,
        if n' ≤ (keys.get j).1 ∧ m' ≤ (keys.get j).2 then
          ((αRow.getD j.1 0 : ℤ) : ℝ) *
            ((((keys.get j).2.factorial * (2 * (keys.get j).1).factorial : ℕ) : ℝ) *
              vPowTaylor (σ0 + tσ) ((keys.get j).1 - n') ((keys.get j).2 - m'))
        else 0) := by
  have hgo := channelWeightC3_go_mem_bi hS hσ0 hhσ keys hkeys αRow n' m' keys.length le_rfl
    SPoly3.zero (fun _ => 0) (SPoly3.mem_zero S hσ)
  unfold channelWeightC3
  convert hgo using 1
  ext tσ
  rw [zero_add]
  have hlhs : ∀ j : Fin keys.length, keys.get j = keys.getD j.1 (0, 0) := fun j => by
    simp [List.getD_eq_getElem?_getD]
  simp_rw [hlhs]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    let nm := keys.getD j (0, 0)
    if n' ≤ nm.1 ∧ m' ≤ nm.2 then
      ((αRow.getD j 0 : ℤ) : ℝ) *
        (((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℝ) *
          vPowTaylor (σ0 + tσ) (nm.1 - n') (nm.2 - m'))
    else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only; split_ifs <;> ring

private theorem biToQ2_encloses {S L : ℕ} (hS : 0 < S) {hs he : ℝ}
    {u00 u10 u01 u20 u11 u02 urem : WPolyI}
    {f00 f10 f01 f20 f11 f02 : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h00 : WPolyEncloses S L u00 f00) (h10 : WPolyEncloses S L u10 f10)
    (h01 : WPolyEncloses S L u01 f01) (h20 : WPolyEncloses S L u20 f20)
    (h11 : WPolyEncloses S L u11 f11) (h02 : WPolyEncloses S L u02 f02)
    (hrem : ∀ tσ tδ : ℝ, -((hs + he) / 2) ≤ tσ → tσ ≤ (hs + he) / 2 →
      -(hs + he) ≤ tδ → tδ ≤ hs + he →
      WPolyEncloses S L urem (fun C p =>
        g tσ tδ C p - (f00 C p + tσ * f10 C p + tδ * f01 C p +
          tσ ^ 2 * f20 C p + (tσ * tδ) * f11 C p + tδ ^ 2 * f02 C p))) :
    WPolyQ2Encloses S L hs he (biToQ2 L u00 u10 u01 u20 u11 u02 urem)
      (fun ts te C p => g ((ts + te) / 2) (te - ts) C p) := by
  have h2 : 0 < 2 := by decide
  have h4 : 0 < 4 := by decide
  unfold biToQ2; simp only [SInterval.strictTable_eq]
  refine ⟨f00, fun C p => f10 C p / 2 - f01 C p, fun C p => f10 C p / 2 + f01 C p,
    fun C p => f20 C p / 4 - f11 C p / 2 + f02 C p,
    fun C p => f20 C p / 2 - 2 * f02 C p,
    fun C p => f20 C p / 4 + f11 C p / 2 + f02 C p,
    h00, ?_, ?_, ?_, ?_, ?_, fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  · simpa using WPolyEncloses.sub (WPolyEncloses.divNatF hS h10 h2) h01
  · simpa using WPolyEncloses.add (WPolyEncloses.divNatF hS h10 h2) h01
  · simpa using WPolyEncloses.add
      (WPolyEncloses.sub (WPolyEncloses.divNatF hS h20 h4) (WPolyEncloses.divNatF hS h11 h2)) h02
  · simpa using WPolyEncloses.sub (WPolyEncloses.divNatF hS h20 h2) (WPolyEncloses.smulInt 2 h02)
  · simpa using WPolyEncloses.add
      (WPolyEncloses.add (WPolyEncloses.divNatF hS h20 h4) (WPolyEncloses.divNatF hS h11 h2)) h02
  · have hr := hrem ((ts + te) / 2) (te - ts) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have heq : (fun C p => g ((ts + te) / 2) (te - ts) C p -
        (f00 C p + ts * (f10 C p / 2 - f01 C p) + te * (f10 C p / 2 + f01 C p) +
          ts ^ 2 * (f20 C p / 4 - f11 C p / 2 + f02 C p) +
          ts * te * (f20 C p / 2 - 2 * f02 C p) +
          te ^ 2 * (f20 C p / 4 + f11 C p / 2 + f02 C p))) =
        (fun C p => g ((ts + te) / 2) (te - ts) C p -
          (f00 C p + (ts + te) / 2 * f10 C p + (te - ts) * f01 C p +
            ((ts + te) / 2) ^ 2 * f20 C p + (ts + te) / 2 * (te - ts) * f11 C p +
            (te - ts) ^ 2 * f02 C p)) := by ext C p; ring
    rw [heq]; exact hr

/-- **Soundness of `channelPairQ2`:** encloses the bivariate crossing sum directly as a `WPolyQ2`
in `(ts, te) ∈ [-hs, hs] × [-he, he]`. -/
theorem channelPairQ2_encloses {S L : ℕ} (hS : 0 < S) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    {σ0 hs he : ℝ} {σ0I hσI hδI : SInterval}
    (hσ0 : σ0I.Mem S σ0) (hhσ : hσI.Mem S ((hs + he) / 2)) (hhδ : hδI.Mem S (hs + he))
    {G : List (List WPolyC3)} {GR : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) (hs + he) ((G.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => GR tδ C p n m)) :
    WPolyQ2Encloses S L hs he (channelPairQ2 S L keys αRow σ0I hσI hδI G)
      (fun ts te C p => ∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv (σ0 + (ts + te) / 2) (GR (te - ts) C p) (keys.get j).1 (keys.get j).2) := by
  set pairs := allPairsW L
  set vpTab := vPowTableC3 S L σ0I hσI
  set hσ := (hs + he) / 2
  set hδ := hs + he
  let wFun : ℕ → ℝ → ℝ := fun k tσ =>
    let nm := pairs.getD k (0, 0)
    ∑ j : Fin keys.length,
      if nm.1 ≤ (keys.get j).1 ∧ nm.2 ≤ (keys.get j).2 then
        ((αRow.getD j.1 0 : ℤ) : ℝ) *
          ((((keys.get j).2.factorial * (2 * (keys.get j).1).factorial : ℕ) : ℝ) *
            vPowTaylor (σ0 + tσ) ((keys.get j).1 - nm.1) ((keys.get j).2 - nm.2))
      else 0
  let wSP : ℕ → SPoly3 := fun k =>
    let nm := pairs.getD k (0, 0)
    channelWeightC3 keys αRow vpTab nm.1 nm.2
  let gC3 : ℕ → WPolyC3 := fun k =>
    let nm := pairs.getD k (0, 0)
    (G.getD nm.1 []).getD nm.2 WPolyC3.zero
  have hwMem : ∀ k < pairs.length, (wSP k).Mem S hσ (wFun k) := fun k _ =>
    channelWeightC3_mem_bi hS keys hkeys αRow hσ0 hhσ
      (pairs.getD k (0, 0)).1 (pairs.getD k (0, 0)).2
  have hgMem : ∀ k < pairs.length, WPolyC3Encloses S L hδ (gC3 k)
      (fun tδ C p => GR tδ C p (pairs.getD k (0, 0)).1 (pairs.getD k (0, 0)).2) := by
    intro k hk
    have hmem : pairs.getD k (0, 0) ∈ pairs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
    have hle : 2 * (pairs.getD k (0, 0)).1 + (pairs.getD k (0, 0)).2 ≤ L :=
      allPairsW_mem_iff.mp hmem
    exact (hG _ _ hle).mono hle
  have hwEx : ∀ k, ∃ a0 a1 a2 : ℝ, k < pairs.length →
      (wSP k).c0.Mem S a0 ∧ (wSP k).c1.Mem S a1 ∧ (wSP k).c2.Mem S a2 ∧
      ∀ tσ, -hσ ≤ tσ → tσ ≤ hσ → (wSP k).rem.Mem S (wFun k tσ - (a0 + a1 * tσ + a2 * tσ ^ 2)) := by
    intro k
    by_cases hk : k < pairs.length
    · rcases hwMem k hk with ⟨a0, a1, a2, h0, h1, h2, hr⟩
      exact ⟨a0, a1, a2, fun _ => ⟨h0, h1, h2, hr⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose a0 a1 a2 ha_spec using hwEx
  have hgEx : ∀ k, ∃ g0 g1 g2 : ℝ → ℝ → ℝ, k < pairs.length →
      WPolyEncloses S L (gC3 k).w0 g0 ∧ WPolyEncloses S L (gC3 k).w1 g1 ∧
      WPolyEncloses S L (gC3 k).w2 g2 ∧
      ∀ tδ, -hδ ≤ tδ → tδ ≤ hδ → WPolyEncloses S L (gC3 k).wrem (fun C p =>
        GR tδ C p (pairs.getD k (0, 0)).1 (pairs.getD k (0, 0)).2 -
          (g0 C p + tδ * g1 C p + tδ ^ 2 * g2 C p)) := by
    intro k
    by_cases hk : k < pairs.length
    · rcases hgMem k hk with ⟨g0, g1, g2, h0, h1, h2, hr⟩
      exact ⟨g0, g1, g2, fun _ => ⟨h0, h1, h2, hr⟩⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun h => absurd h hk⟩
  choose g0 g1 g2 hg_spec using hgEx
  have hmap_eq : ∀ (α : Type) (F : (ℕ × ℕ) → α),
      (allPairsW L).map F = (List.range pairs.length).map (fun k => F (pairs.getD k (0, 0))) := by
    intro α F
    refine List.ext_getElem (by simp [pairs]) fun i h1 h2 => ?_
    have hi : i < pairs.length := by simpa [pairs] using h1
    simp [pairs, List.getD_eq_getElem?_getD, hi]
  have hlc_eq : ∀ (F : (ℕ × ℕ) → SInterval × WPolyI),
      WPolyI.linearCombF S L ((allPairsW L).map F) =
      WPolyI.linearCombF S L ((List.range pairs.length).map (fun k => F (pairs.getD k (0, 0)))) :=
    fun F => congrArg (WPolyI.linearCombF S L) (hmap_eq _ F)
  unfold channelPairQ2
  simp only [SInterval.strict_eq, SPoly3.strictTable_eq, strictSPoly3WPolyC3Pairs_eq,
    SInterval.strictTable_eq]
  simp only [List.map_map, Function.comp_def]
  repeat rw [hlc_eq]
  have h00 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => (wSP k).c0) a0 (fun k => (gC3 k).w0) g0
    (fun k hk => (ha_spec k hk).1) (fun k hk => (hg_spec k hk).1)
  have h10 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => (wSP k).c1) a1 (fun k => (gC3 k).w0) g0
    (fun k hk => (ha_spec k hk).2.1) (fun k hk => (hg_spec k hk).1)
  have h01 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => (wSP k).c0) a0 (fun k => (gC3 k).w1) g1
    (fun k hk => (ha_spec k hk).1) (fun k hk => (hg_spec k hk).2.1)
  have h20 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => (wSP k).c2) a2 (fun k => (gC3 k).w0) g0
    (fun k hk => (ha_spec k hk).2.2.1) (fun k hk => (hg_spec k hk).1)
  have h11 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => (wSP k).c1) a1 (fun k => (gC3 k).w1) g1
    (fun k hk => (ha_spec k hk).2.1) (fun k hk => (hg_spec k hk).2.1)
  have h02 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => (wSP k).c0) a0 (fun k => (gC3 k).w2) g2
    (fun k hk => (ha_spec k hk).1) (fun k hk => (hg_spec k hk).2.2.1)
  refine biToQ2_encloses (g := fun tσ tδ C p => ∑ j : Fin keys.length,
    ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv (σ0 + tσ) (GR tδ C p) (keys.get j).1 (keys.get j).2)
    hS h00 h10 h01 h20 h11 h02 ?_
  intro tσ tδ hσ0' hσ1' hδ0' hδ1'
  have hsymS := SInterval.mem_symHalf hS hhσ hσ0' hσ1'
  have hsqS := SInterval.mem_sqHalf hS hhσ hσ0' hσ1'
  have hsymD := SInterval.mem_symHalf hS hhδ hδ0' hδ1'
  have hsqD := SInterval.mem_sqHalf hS hhδ hδ0' hδ1'
  let arR : ℕ → ℝ := fun k => wFun k tσ - (a0 k + a1 k * tσ + a2 k * tσ ^ 2)
  have hr0 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => (wSP k).rem) arR (fun k => (gC3 k).w0) g0
    (fun k hk => (ha_spec k hk).2.2.2 tσ hσ0' hσ1') (fun k hk => (hg_spec k hk).1)
  have hr1 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => (((wSP k).c2.mulF S (hσI.sqHalf S)).add (wSP k).rem).mulF S hδI.symHalf)
    (fun k => (a2 k * tσ ^ 2 + arR k) * tδ) (fun k => (gC3 k).w1) g1
    (fun k hk => SInterval.mem_mulF hS (SInterval.mem_add
      (SInterval.mem_mulF hS (ha_spec k hk).2.2.1 hsqS)
      ((ha_spec k hk).2.2.2 tσ hσ0' hσ1')) hsymD)
    (fun k hk => (hg_spec k hk).2.1)
  have hr2 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => ((((wSP k).c1.mulF S hσI.symHalf).add
      ((wSP k).c2.mulF S (hσI.sqHalf S))).add (wSP k).rem).mulF S (hδI.sqHalf S))
    (fun k => (a1 k * tσ + a2 k * tσ ^ 2 + arR k) * tδ ^ 2) (fun k => (gC3 k).w2) g2
    (fun k hk => SInterval.mem_mulF hS (SInterval.mem_add (SInterval.mem_add
      (SInterval.mem_mulF hS (ha_spec k hk).2.1 hsymS)
      (SInterval.mem_mulF hS (ha_spec k hk).2.2.1 hsqS))
      ((ha_spec k hk).2.2.2 tσ hσ0' hσ1')) hsqD)
    (fun k hk => (hg_spec k hk).2.2.1)
  have hr3 := WPolyEncloses.linearCombF (L := L) (d := L) hS le_rfl pairs.length
    (fun k => ((((wSP k).c0.add (hσI.symHalf.mulF S (wSP k).c1)).add
      ((hσI.sqHalf S).mulF S (wSP k).c2)).add (wSP k).rem))
    (fun k => wFun k tσ) (fun k => (gC3 k).wrem)
    (fun k C p => GR tδ C p (pairs.getD k (0, 0)).1 (pairs.getD k (0, 0)).2 -
      (g0 k C p + tδ * g1 k C p + tδ ^ 2 * g2 k C p))
    (fun k hk => by
      have hm := SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (ha_spec k hk).1
        (SInterval.mem_mulF hS hsymS (ha_spec k hk).2.1))
        (SInterval.mem_mulF hS hsqS (ha_spec k hk).2.2.1))
        ((ha_spec k hk).2.2.2 tσ hσ0' hσ1')
      have heq : a0 k + tσ * a1 k + tσ ^ 2 * a2 k +
          (wFun k tσ - (a0 k + a1 k * tσ + a2 k * tσ ^ 2)) = wFun k tσ := by ring
      rwa [heq] at hm)
    (fun k hk => (hg_spec k hk).2.2.2 tδ hδ0' hδ1')
  have hremTot := WPolyEncloses.add (WPolyEncloses.add (WPolyEncloses.add hr0 hr1) hr2) hr3
  have heq : (fun C p => (∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv (σ0 + tσ) (GR tδ C p) (keys.get j).1 (keys.get j).2) -
        ((∑ k ∈ Finset.range pairs.length, a0 k * g0 k C p) +
          tσ * (∑ k ∈ Finset.range pairs.length, a1 k * g0 k C p) +
          tδ * (∑ k ∈ Finset.range pairs.length, a0 k * g1 k C p) +
          tσ ^ 2 * (∑ k ∈ Finset.range pairs.length, a2 k * g0 k C p) +
          tσ * tδ * (∑ k ∈ Finset.range pairs.length, a1 k * g1 k C p) +
          tδ ^ 2 * (∑ k ∈ Finset.range pairs.length, a0 k * g2 k C p))) =
      (fun C p =>
        (((∑ k ∈ Finset.range pairs.length, arR k * g0 k C p) +
          ∑ k ∈ Finset.range pairs.length, (a2 k * tσ ^ 2 + arR k) * tδ * g1 k C p) +
          ∑ k ∈ Finset.range pairs.length,
            (a1 k * tσ + a2 k * tσ ^ 2 + arR k) * tδ ^ 2 * g2 k C p) +
          ∑ k ∈ Finset.range pairs.length, wFun k tσ *
            (GR tδ C p (pairs.getD k (0, 0)).1 (pairs.getD k (0, 0)).2 -
              (g0 k C p + tδ * g1 k C p + tδ ^ 2 * g2 k C p))) := by
    ext C p
    rw [crossing_sum_reindexed keys hkeys αRow (σ0 + tσ) (GR tδ C p)]
    have hreidx : (∑ nm ∈ pairs.toFinset,
          (∑ j : Fin keys.length,
            if nm.1 ≤ (keys.get j).1 ∧ nm.2 ≤ (keys.get j).2 then
              ((αRow.getD j.1 0 : ℤ) : ℝ) *
                ((((keys.get j).2.factorial * (2 * (keys.get j).1).factorial : ℕ) : ℝ) *
                  vPowTaylor (σ0 + tσ) ((keys.get j).1 - nm.1) ((keys.get j).2 - nm.2))
            else 0) * GR tδ C p nm.1 nm.2) =
        ∑ k ∈ Finset.range pairs.length,
          wFun k tσ * GR tδ C p (pairs.getD k (0, 0)).1 (pairs.getD k (0, 0)).2 := by
      dsimp only [pairs]
      rw [List.sum_toFinset _ (allPairsW_nodup L)]
      have hlist := hmap_eq ℝ (fun nm =>
        (∑ j : Fin keys.length,
          if nm.1 ≤ (keys.get j).1 ∧ nm.2 ≤ (keys.get j).2 then
            ((αRow.getD j.1 0 : ℤ) : ℝ) *
              ((((keys.get j).2.factorial * (2 * (keys.get j).1).factorial : ℕ) : ℝ) *
                vPowTaylor (σ0 + tσ) ((keys.get j).1 - nm.1) ((keys.get j).2 - nm.2))
          else 0) * GR tδ C p nm.1 nm.2)
      rw [hlist, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [hreidx]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [arR]; ring
  rw [heq]; exact hremTot

private theorem derivKeysOdd_le_bi (L : ℕ) : ∀ nm ∈ derivKeysOdd L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysOdd at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, hn, m, ⟨hm, _⟩, rfl⟩; omega

private theorem derivKeysEven_le_bi (L : ℕ) : ∀ nm ∈ derivKeysEven L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysEven at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, hn, m, ⟨hm, _⟩, rfl⟩; omega

/-- Depth-1 witness checker for centered bivariate odd scalar polynomials `(pPosQ2, pNegQ2)`
directly in `(ts, te) ∈ [-hs, hs] × [-he, he]`. -/
def checkOddPsiQ2 (S L : ℕ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (αList : Fin 5 → List ℤ) (pmTableC3 rpTableC3 : List (List WPolyC3))
    (pPosQ2 pNegQ2 : WPolyQ2) : Bool :=
  (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)).strict fun σ0I =>
  (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).strict fun hσI =>
  (SInterval.ofRat S (eHiN - eLoN + (sHiN - sLoN)) (2 * Dr)).strict fun hδI =>
  let keysO := derivKeysOdd L
  let keysE := derivKeysEven L
  (channelPairQ2 S L keysO (αList 2) σ0I hσI hδI pmTableC3).strict fun o2 =>
  (channelPairQ2 S L keysO (αList 3) σ0I hσI hδI rpTableC3).strict fun o3 =>
  (channelPairQ2 S L keysE (αList 4) σ0I hσI hδI rpTableC3).strict fun o4 =>
  (WPolyQ2.sub L o3 o4).strict fun rpDiff =>
  WPolyQ2.checkEncloses L (WPolyQ2.add L o2 rpDiff) pPosQ2 &&
  WPolyQ2.checkEncloses L (WPolyQ2.sub L rpDiff o2) pNegQ2

theorem checkOddPsiQ2_encloses {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {pmTableC3 rpTableC3 : List (List WPolyC3)} {pPosQ2 pNegQ2 : WPolyQ2}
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
    (hchk : checkOddPsiQ2 S L sLoN sHiN eLoN eHiN Dr αList pmTableC3 rpTableC3
      pPosQ2 pNegQ2 = true) :
    let s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
    let hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
    let e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
    let he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
    WPolyQ2Encloses S L hs he pPosQ2
      (fun ts te C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList)
        (s0 + ts) (e0 + te) C 1 p) ∧
    WPolyQ2Encloses S L hs he pNegQ2
      (fun ts te C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList)
        (s0 + ts) (e0 + te) C (-1) p) := by
  intro s0 hs e0 he
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDα_ne : (Dα : ℝ) ≠ 0 := by exact_mod_cast hDα.ne'
  set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  set δ0 : ℝ := ((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  have hσ0I : (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)).Mem S σ0 :=
    SInterval.mem_ofRat hS _ hDr4
  have hhσ_eq : ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ) = (hs + he) / 2 := by
    simp only [hs, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hhδ_eq : ((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) = hs + he := by
    simp only [hs, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hhσI : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S ((hs + he) / 2) := by
    rw [← hhσ_eq]; exact SInterval.mem_ofRat hS _ hDr4
  have hhδI : (SInterval.ofRat S (eHiN - eLoN + (sHiN - sLoN)) (2 * Dr)).Mem S (hs + he) := by
    rw [← hhδ_eq]; exact SInterval.mem_ofRat hS _ hDr2
  have hpmT' : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) (hs + he) ((pmTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => pmBlockTaylor C (δ0 + tδ) (fun k => radialPowTaylorRec k p) n m) := by
    rw [← hhδ_eq]; exact hpmT
  have hrpT' : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m) (hs + he) ((rpTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => rpBlockTaylor C (δ0 + tδ) (fun k => radialPowTaylorRec k p) n m) := by
    rw [← hhδ_eq]; exact hrpT
  have ho2 := channelPairQ2_encloses hS (derivKeysOdd L) (derivKeysOdd_le_bi L) (αList 2)
    hσ0I hhσI hhδI hpmT'
  have ho3 := channelPairQ2_encloses hS (derivKeysOdd L) (derivKeysOdd_le_bi L) (αList 3)
    hσ0I hhσI hhδI hrpT'
  have ho4 := channelPairQ2_encloses hS (derivKeysEven L) (derivKeysEven_le_bi L) (αList 4)
    hσ0I hhσI hhδI hrpT'
  have hrpDiff := WPolyQ2Encloses.sub ho3 ho4
  unfold checkOddPsiQ2 at hchk
  simp only [SInterval.strict_eq, WPolyQ2.strict_eq, Bool.and_eq_true] at hchk
  have hσ_arg : ∀ ts te : ℝ, σ0 + (ts + te) / 2 = ((s0 + ts) + (e0 + te)) / 2 := fun ts te => by
    simp only [σ0, s0, e0, Int.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hδ_arg : ∀ ts te : ℝ, δ0 + (te - ts) = (e0 + te) - (s0 + ts) := fun ts te => by
    simp only [δ0, s0, e0, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hkey : ∀ (ds de s C p : ℝ),
      (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C s p =
      s * (∑ j : Fin (derivKeysOdd L).length, (((αList 2).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2)
          (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
      ((∑ j : Fin (derivKeysOdd L).length, (((αList 3).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2)
          (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) -
       (∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2)
          (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2)) := by
    intro ds de s C p
    unfold oddPsiL mixedPairL oddTermVecL mixedVecOfIntList oddCrossingVecL evenCrossingVecL
    simp only [Fin.sum_univ_five, Fin.isValue, mul_zero, Finset.sum_const_zero, zero_add]
    rw [mul_add, mul_add]
    have h1 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
        (((αList 2).getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ) *
          (s * crossingDeriv ((ds + de) / 2)
            (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) =
        s * ∑ j : Fin (derivKeysOdd L).length, (((αList 2).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
      dsimp only [nCompL]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hDα_ne]
    have h2 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
        (((αList 3).getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 =
        ∑ j : Fin (derivKeysOdd L).length, (((αList 3).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
      dsimp only [nCompL]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hDα_ne]
    have h3 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
        (((αList 4).getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ) *
          -crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2 =
        -(∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2) := by
      have hcongr : (Dα : ℝ) * ∑ j : Fin (nCompL L),
          (((αList 4).getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ) *
            -crossingDeriv ((ds + de) / 2)
              (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
              ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
              ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2 =
          -(∑ j : Fin (nCompL L), (((αList 4).getD j.1 0 : ℤ) : ℝ) *
            crossingDeriv ((ds + de) / 2)
              (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
              ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
              ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hDα_ne]
      rw [hcongr]; congr 1
      exact Finset.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) (by simp)
        (fun _ _ => rfl)
    rw [h1, h2, h3]; ring
  constructor
  · have hpos := (WPolyQ2Encloses.add ho2 hrpDiff).of_checkEncloses hS hchk.1
    convert hpos using 1
    ext ts te C p; rw [hkey (s0 + ts) (e0 + te) 1 C p, hσ_arg ts te, hδ_arg ts te]; ring
  · have hneg := (WPolyQ2Encloses.sub hrpDiff ho2).of_checkEncloses hS hchk.2
    convert hneg using 1
    ext ts te C p; rw [hkey (s0 + ts) (e0 + te) (-1) C p, hσ_arg ts te, hδ_arg ts te]; ring

end CasimirC3AndOddQ2

/-! ## C. 2D Quadratic Taylor Model (`Quad2`) & Isolated Block Engine -/

section Quad2Iso

/-- Centered 2D quadratic Taylor model on `(ts, te) ∈ [-hs, hs] × [-he, he]`:
represents `f(ts, te) = a0 + aS*ts + aE*te + aSS*ts² + aSE*ts*te + aEE*te² + r(ts, te)`. -/
structure Quad2 where
  c0 : SInterval
  cs : SInterval
  ce : SInterval
  css : SInterval
  cse : SInterval
  cee : SInterval
  rem : SInterval
  deriving DecidableEq, Repr

namespace Quad2

/-- Soundness predicate for `Quad2` on `[-hs, hs] × [-he, he]`. -/
def Mem (S : ℕ) (hs he : ℝ) (Q : Quad2) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a0 aS aE aSS aSE aEE : ℝ,
    Q.c0.Mem S a0 ∧ Q.cs.Mem S aS ∧ Q.ce.Mem S aE ∧
    Q.css.Mem S aSS ∧ Q.cse.Mem S aSE ∧ Q.cee.Mem S aEE ∧
    ∀ ts te : ℝ, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
      Q.rem.Mem S (f ts te - (a0 + aS * ts + aE * te +
        aSS * ts ^ 2 + aSE * (ts * te) + aEE * te ^ 2))

/-- Forces all seven `SInterval` fields of a `Quad2` to kernel literals. -/
def strict {α : Type _} (Q : Quad2) (k : Quad2 → α) : α :=
  match Q with
  | ⟨c0, cs, ce, css, cse, cee, rem⟩ =>
      c0.strict fun c0' => cs.strict fun cs' => ce.strict fun ce' =>
      css.strict fun css' => cse.strict fun cse' => cee.strict fun cee' =>
      rem.strict fun rem' => k ⟨c0', cs', ce', css', cse', cee', rem'⟩

@[simp] theorem strict_eq {α : Type _} (Q : Quad2) (k : Quad2 → α) :
    Q.strict k = k Q := by
  rcases Q with ⟨c0, cs, ce, css, cse, cee, rem⟩
  simp only [strict, SInterval.strict_eq]

/-- Forces every element of a `List Quad2` to kernel literals. -/
def strictList {α : Type _} : List Quad2 → (List Quad2 → α) → α
  | [], k => k []
  | q :: qs, k => q.strict fun q' => strictList qs fun qs' => k (q' :: qs')

@[simp] theorem strictList_eq {α : Type _} (l : List Quad2) (k : List Quad2 → α) :
    strictList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons q qs ih => simp only [strictList, strict_eq, ih]

def zero : Quad2 :=
  ⟨SInterval.zero, SInterval.zero, SInterval.zero, SInterval.zero,
    SInterval.zero, SInterval.zero, SInterval.zero⟩

def const (c : SInterval) : Quad2 :=
  ⟨c, SInterval.zero, SInterval.zero, SInterval.zero,
    SInterval.zero, SInterval.zero, SInterval.zero⟩

def ofInt (S : ℕ) (n : ℤ) : Quad2 := const (SInterval.ofInt S n)

def add (A B : Quad2) : Quad2 :=
  A.strict fun A => B.strict fun B =>
    ⟨A.c0.add B.c0, A.cs.add B.cs, A.ce.add B.ce,
      A.css.add B.css, A.cse.add B.cse, A.cee.add B.cee, A.rem.add B.rem⟩

def sub (A B : Quad2) : Quad2 :=
  A.strict fun A => B.strict fun B =>
    ⟨A.c0.sub B.c0, A.cs.sub B.cs, A.ce.sub B.ce,
      A.css.sub B.css, A.cse.sub B.cse, A.cee.sub B.cee, A.rem.sub B.rem⟩

def neg (A : Quad2) : Quad2 :=
  A.strict fun A =>
    ⟨A.c0.neg, A.cs.neg, A.ce.neg, A.css.neg, A.cse.neg, A.cee.neg, A.rem.neg⟩

def smulInt (k : ℤ) (A : Quad2) : Quad2 :=
  A.strict fun A =>
    ⟨A.c0.smulInt k, A.cs.smulInt k, A.ce.smulInt k,
      A.css.smulInt k, A.cse.smulInt k, A.cee.smulInt k, A.rem.smulInt k⟩

def smulIF (S : ℕ) (cI : SInterval) (A : Quad2) : Quad2 :=
  cI.strict fun cI =>
  if cI.lo == 0 && cI.hi == 0 then Quad2.zero
  else A.strict fun A =>
    ⟨A.c0.mulF0 S cI, A.cs.mulF0 S cI, A.ce.mulF0 S cI,
      A.css.mulF0 S cI, A.cse.mulF0 S cI, A.cee.mulF0 S cI, A.rem.mulF0 S cI⟩

def divNat (A : Quad2) (d : ℕ) : Quad2 :=
  A.strict fun A =>
    ⟨A.c0.divNatF d, A.cs.divNatF d, A.ce.divNatF d,
      A.css.divNatF d, A.cse.divNatF d, A.cee.divNatF d, A.rem.divNatF d⟩

theorem mem_zero (S : ℕ) (hs he : ℝ) : Quad2.zero.Mem S hs he (fun _ _ => 0) :=
  ⟨0, 0, 0, 0, 0, 0, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
    SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
    fun _ _ _ _ _ _ => by simpa [zero] using SInterval.mem_zero S⟩

theorem mem_const {S : ℕ} (hs he : ℝ) {cI : SInterval} {c : ℝ} (hc : cI.Mem S c) :
    (Quad2.const cI).Mem S hs he (fun _ _ => c) :=
  ⟨c, 0, 0, 0, 0, 0, hc, SInterval.mem_zero S, SInterval.mem_zero S,
    SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
    fun _ _ _ _ _ _ => by simpa [const] using SInterval.mem_zero S⟩

theorem mem_ofInt {S : ℕ} (hS : 0 < S) (hs he : ℝ) (n : ℤ) :
    (Quad2.ofInt S n).Mem S hs he (fun _ _ => (n : ℝ)) :=
  mem_const hs he (SInterval.mem_ofInt hS n)

theorem mem_add {S : ℕ} {hs he : ℝ} {A B : Quad2} {f g : ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he f) (hB : B.Mem S hs he g) :
    (A.add B).Mem S hs he (fun ts te => f ts te + g ts te) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, h0, hS', hE', hSS, hSE, hEE, hr⟩
  rcases hB with ⟨b0, bS, bE, bSS, bSE, bEE, g0, gS, gE, gSS, gSE, gEE, gr⟩
  unfold add; simp only [strict_eq]
  refine ⟨a0 + b0, aS + bS, aE + bE, aSS + bSS, aSE + bSE, aEE + bEE,
    SInterval.mem_add h0 g0, SInterval.mem_add hS' gS, SInterval.mem_add hE' gE,
    SInterval.mem_add hSS gSS, SInterval.mem_add hSE gSE, SInterval.mem_add hEE gEE,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  convert SInterval.mem_add (hr ts te hts0 hts1 hte0 hte1) (gr ts te hts0 hts1 hte0 hte1) using 1
  ring

theorem mem_sub {S : ℕ} {hs he : ℝ} {A B : Quad2} {f g : ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he f) (hB : B.Mem S hs he g) :
    (A.sub B).Mem S hs he (fun ts te => f ts te - g ts te) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, h0, hS', hE', hSS, hSE, hEE, hr⟩
  rcases hB with ⟨b0, bS, bE, bSS, bSE, bEE, g0, gS, gE, gSS, gSE, gEE, gr⟩
  unfold sub; simp only [strict_eq]
  refine ⟨a0 - b0, aS - bS, aE - bE, aSS - bSS, aSE - bSE, aEE - bEE,
    SInterval.mem_sub h0 g0, SInterval.mem_sub hS' gS, SInterval.mem_sub hE' gE,
    SInterval.mem_sub hSS gSS, SInterval.mem_sub hSE gSE, SInterval.mem_sub hEE gEE,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  convert SInterval.mem_sub (hr ts te hts0 hts1 hte0 hte1) (gr ts te hts0 hts1 hte0 hte1) using 1
  ring

theorem mem_neg {S : ℕ} {hs he : ℝ} {A : Quad2} {f : ℝ → ℝ → ℝ} (hA : A.Mem S hs he f) :
    A.neg.Mem S hs he (fun ts te => -f ts te) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, h0, hS', hE', hSS, hSE, hEE, hr⟩
  unfold neg; simp only [strict_eq]
  refine ⟨-a0, -aS, -aE, -aSS, -aSE, -aEE,
    SInterval.mem_neg h0, SInterval.mem_neg hS', SInterval.mem_neg hE',
    SInterval.mem_neg hSS, SInterval.mem_neg hSE, SInterval.mem_neg hEE,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  convert SInterval.mem_neg (hr ts te hts0 hts1 hte0 hte1) using 1
  ring

theorem mem_smulInt {S : ℕ} {hs he : ℝ} (k : ℤ) {A : Quad2} {f : ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he f) :
    (A.smulInt k).Mem S hs he (fun ts te => (k : ℝ) * f ts te) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, h0, hS', hE', hSS, hSE, hEE, hr⟩
  unfold smulInt; simp only [strict_eq]
  refine ⟨(k : ℝ) * a0, (k : ℝ) * aS, (k : ℝ) * aE,
    (k : ℝ) * aSS, (k : ℝ) * aSE, (k : ℝ) * aEE,
    SInterval.mem_smulInt k h0, SInterval.mem_smulInt k hS', SInterval.mem_smulInt k hE',
    SInterval.mem_smulInt k hSS, SInterval.mem_smulInt k hSE, SInterval.mem_smulInt k hEE,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  convert SInterval.mem_smulInt k (hr ts te hts0 hts1 hte0 hte1) using 1
  ring

theorem mem_smulIF {S : ℕ} (hS : 0 < S) {hs he : ℝ} {cI : SInterval} {c : ℝ}
    (hc : cI.Mem S c) {A : Quad2} {f : ℝ → ℝ → ℝ} (hA : A.Mem S hs he f) :
    (A.smulIF S cI).Mem S hs he (fun ts te => c * f ts te) := by
  unfold smulIF; simp only [SInterval.strict_eq]
  split_ifs with hc0
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc0
    have hcz : c = 0 := by
      have h1 := hc.1; have h2 := hc.2; rw [hc0.1] at h1; rw [hc0.2] at h2
      simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    simpa [hcz] using mem_zero S hs he
  · rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, h0, hS', hE', hSS, hSE, hEE, hr⟩
    simp only [strict_eq]
    refine ⟨a0 * c, aS * c, aE * c, aSS * c, aSE * c, aEE * c,
      SInterval.mem_mulF0 hS h0 hc, SInterval.mem_mulF0 hS hS' hc, SInterval.mem_mulF0 hS hE' hc,
      SInterval.mem_mulF0 hS hSS hc, SInterval.mem_mulF0 hS hSE hc, SInterval.mem_mulF0 hS hEE hc,
      fun ts te hts0 hts1 hte0 hte1 => ?_⟩
    convert SInterval.mem_mulF0 hS (hr ts te hts0 hts1 hte0 hte1) hc using 1
    ring

theorem mem_divNat {S : ℕ} (hS : 0 < S) {hs he : ℝ} {A : Quad2} {f : ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he f) {d : ℕ} (hd : 0 < d) :
    (A.divNat d).Mem S hs he (fun ts te => f ts te / (d : ℝ)) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, h0, hS', hE', hSS, hSE, hEE, hr⟩
  unfold divNat; simp only [strict_eq]
  refine ⟨a0 / (d : ℝ), aS / (d : ℝ), aE / (d : ℝ),
    aSS / (d : ℝ), aSE / (d : ℝ), aEE / (d : ℝ),
    SInterval.mem_divNatF hS h0 hd, SInterval.mem_divNatF hS hS' hd,
    SInterval.mem_divNatF hS hE' hd, SInterval.mem_divNatF hS hSS hd,
    SInterval.mem_divNatF hS hSE hd, SInterval.mem_divNatF hS hEE hd,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  convert SInterval.mem_divNatF hS (hr ts te hts0 hts1 hte0 hte1) hd using 1
  ring

/-- Polynomial part range on `[-hs, hs] × [-he, he]`. -/
def polyRange (S : ℕ) (hsI heI : SInterval) (A : Quad2) : SInterval :=
  let s1 := hsI.symHalf
  let e1 := heI.symHalf
  let s2 := hsI.sqHalf S
  let e2 := heI.sqHalf S
  let se := s1.mulF S e1
  ((((A.c0.add (A.cs.mulF0 S s1)).add (A.ce.mulF0 S e1)).add
    (A.css.mulF0 S s2)).add (A.cse.mulF0 S se)).add (A.cee.mulF0 S e2)

/-- Full value range on `[-hs, hs] × [-he, he]`. -/
def range (S : ℕ) (hsI heI : SInterval) (A : Quad2) : SInterval :=
  (A.polyRange S hsI heI).add A.rem

private theorem mem_polyRange_raw {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {A : Quad2}
    {a0 aS aE aSS aSE aEE ts te : ℝ}
    (h0 : A.c0.Mem S a0) (hS' : A.cs.Mem S aS) (hE' : A.ce.Mem S aE)
    (hSS : A.css.Mem S aSS) (hSE : A.cse.Mem S aSE) (hEE : A.cee.Mem S aEE)
    (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he) :
    (A.polyRange S hsI heI).Mem S
      (a0 + aS * ts + aE * te + aSS * ts ^ 2 + aSE * (ts * te) + aEE * te ^ 2) := by
  unfold polyRange
  have hs1 := SInterval.mem_symHalf hS hhs hts0 hts1
  have he1 := SInterval.mem_symHalf hS hhe hte0 hte1
  have hs2 := SInterval.mem_sqHalf hS hhs hts0 hts1
  have he2 := SInterval.mem_sqHalf hS hhe hte0 hte1
  have hse := SInterval.mem_mulF hS hs1 he1
  exact SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add
    (SInterval.mem_add h0 (SInterval.mem_mulF0 hS hS' hs1))
    (SInterval.mem_mulF0 hS hE' he1))
    (SInterval.mem_mulF0 hS hSS hs2))
    (SInterval.mem_mulF0 hS hSE hse))
    (SInterval.mem_mulF0 hS hEE he2)

theorem mem_range {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {A : Quad2} {f : ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he f) {ts te : ℝ}
    (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he) :
    (A.range S hsI heI).Mem S (f ts te) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, h0, hS', hE', hSS, hSE, hEE, hr⟩
  have hp := mem_polyRange_raw hS hhs hhe h0 hS' hE' hSS hSE hEE hts0 hts1 hte0 hte1
  have hsum := SInterval.mem_add hp (hr ts te hts0 hts1 hte0 hte1)
  unfold range; convert hsum using 1; ring

/-- Multiplication of two `Quad2` models on `[-hs, hs] × [-he, he]`, skipping zero terms
in `O(1)` via `SInterval.mulF0` and deferring `polyRange` / degree-3,4 bounds lazily. -/
def mulF (S : ℕ) (hsI heI : SInterval) (A B : Quad2) : Quad2 :=
  hsI.strict fun hsI => heI.strict fun heI => A.strict fun A => B.strict fun B =>
  let c0 := A.c0.mulF0 S B.c0
  let cs := (A.c0.mulF0 S B.cs).add (A.cs.mulF0 S B.c0)
  let ce := (A.c0.mulF0 S B.ce).add (A.ce.mulF0 S B.c0)
  let css := ((A.c0.mulF0 S B.css).add (A.cs.mulF0 S B.cs)).add (A.css.mulF0 S B.c0)
  let cse := (((A.c0.mulF0 S B.cse).add (A.cs.mulF0 S B.ce)).add
    (A.ce.mulF0 S B.cs)).add (A.cse.mulF0 S B.c0)
  let cee := ((A.c0.mulF0 S B.cee).add (A.ce.mulF0 S B.ce)).add (A.cee.mulF0 S B.c0)
  let s1 := hsI.symHalf
  let e1 := heI.symHalf
  let s2 := hsI.sqHalf S
  let e2 := heI.sqHalf S
  let s3 := s2.mulF S s1
  let s2e := s2.mulF S e1
  let se2 := s1.mulF S e2
  let e3 := e2.mulF S e1
  let s4 := s2.mulF S s2
  let s3e := s3.mulF S e1
  let s2e2 := s2.mulF S e2
  let se3 := s1.mulF S e3
  let e4 := e2.mulF S e2
  let r30 := ((A.cs.mulF0 S B.css).add (A.css.mulF0 S B.cs)).mulF0 S s3
  let r21 := ((((A.cs.mulF0 S B.cse).add (A.ce.mulF0 S B.css)).add
    (A.css.mulF0 S B.ce)).add (A.cse.mulF0 S B.cs)).mulF0 S s2e
  let r12 := ((((A.cs.mulF0 S B.cee).add (A.ce.mulF0 S B.cse)).add
    (A.cse.mulF0 S B.ce)).add (A.cee.mulF0 S B.cs)).mulF0 S se2
  let r03 := ((A.ce.mulF0 S B.cee).add (A.cee.mulF0 S B.ce)).mulF0 S e3
  let r40 := (A.css.mulF0 S B.css).mulF0 S s4
  let r31 := ((A.css.mulF0 S B.cse).add (A.cse.mulF0 S B.css)).mulF0 S s3e
  let r22 := (((A.css.mulF0 S B.cee).add (A.cse.mulF0 S B.cse)).add
    (A.cee.mulF0 S B.css)).mulF0 S s2e2
  let r13 := ((A.cse.mulF0 S B.cee).add (A.cee.mulF0 S B.cse)).mulF0 S se3
  let r04 := (A.cee.mulF0 S B.cee).mulF0 S e4
  let pA := A.polyRange S hsI heI
  let pB := B.polyRange S hsI heI
  let tr := ((B.rem.mulF0 S pA).add (A.rem.mulF0 S pB)).add (A.rem.mulF0 S B.rem)
  let rem := ((((((((r30.add r21).add r12).add r03).add r40).add r31).add r22).add
    r13).add r04).add tr
  (⟨c0, cs, ce, css, cse, cee, rem⟩ : Quad2).strict fun r => r

theorem mem_mulF {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {A B : Quad2} {f g : ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he f) (hB : B.Mem S hs he g) :
    (A.mulF S hsI heI B).Mem S hs he (fun ts te => f ts te * g ts te) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, ha0, haS, haE, haSS, haSE, haEE, har⟩
  rcases hB with ⟨b0, bS, bE, bSS, bSE, bEE, hb0, hbS, hbE, hbSS, hbSE, hbEE, hbr⟩
  unfold mulF; simp only [SInterval.strict_eq, strict_eq]
  refine ⟨a0 * b0, a0 * bS + aS * b0, a0 * bE + aE * b0,
    a0 * bSS + aS * bS + aSS * b0,
    a0 * bSE + aS * bE + aE * bS + aSE * b0,
    a0 * bEE + aE * bE + aEE * b0,
    SInterval.mem_mulF0 hS ha0 hb0,
    SInterval.mem_add (SInterval.mem_mulF0 hS ha0 hbS) (SInterval.mem_mulF0 hS haS hb0),
    SInterval.mem_add (SInterval.mem_mulF0 hS ha0 hbE) (SInterval.mem_mulF0 hS haE hb0),
    SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF0 hS ha0 hbSS)
      (SInterval.mem_mulF0 hS haS hbS)) (SInterval.mem_mulF0 hS haSS hb0),
    SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF0 hS ha0 hbSE)
      (SInterval.mem_mulF0 hS haS hbE)) (SInterval.mem_mulF0 hS haE hbS))
      (SInterval.mem_mulF0 hS haSE hb0),
    SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF0 hS ha0 hbEE)
      (SInterval.mem_mulF0 hS haE hbE)) (SInterval.mem_mulF0 hS haEE hb0),
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hs1 := SInterval.mem_symHalf hS hhs hts0 hts1
  have he1 := SInterval.mem_symHalf hS hhe hte0 hte1
  have hs2 := SInterval.mem_sqHalf hS hhs hts0 hts1
  have he2 := SInterval.mem_sqHalf hS hhe hte0 hte1
  have hs3 := SInterval.mem_mulF hS hs2 hs1
  have hs2e := SInterval.mem_mulF hS hs2 he1
  have hse2 := SInterval.mem_mulF hS hs1 he2
  have he3 := SInterval.mem_mulF hS he2 he1
  have hs4 := SInterval.mem_mulF hS hs2 hs2
  have hs3e := SInterval.mem_mulF hS hs3 he1
  have hs2e2 := SInterval.mem_mulF hS hs2 he2
  have hse3 := SInterval.mem_mulF hS hs1 he3
  have he4 := SInterval.mem_mulF hS he2 he2
  have hr30 := SInterval.mem_mulF0 hS
    (SInterval.mem_add (SInterval.mem_mulF0 hS haS hbSS) (SInterval.mem_mulF0 hS haSS hbS)) hs3
  have hr21 := SInterval.mem_mulF0 hS
    (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF0 hS haS hbSE)
      (SInterval.mem_mulF0 hS haE hbSS)) (SInterval.mem_mulF0 hS haSS hbE))
      (SInterval.mem_mulF0 hS haSE hbS)) hs2e
  have hr12 := SInterval.mem_mulF0 hS
    (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF0 hS haS hbEE)
      (SInterval.mem_mulF0 hS haE hbSE)) (SInterval.mem_mulF0 hS haSE hbE))
      (SInterval.mem_mulF0 hS haEE hbS)) hse2
  have hr03 := SInterval.mem_mulF0 hS
    (SInterval.mem_add (SInterval.mem_mulF0 hS haE hbEE) (SInterval.mem_mulF0 hS haEE hbE)) he3
  have hr40 := SInterval.mem_mulF0 hS (SInterval.mem_mulF0 hS haSS hbSS) hs4
  have hr31 := SInterval.mem_mulF0 hS
    (SInterval.mem_add (SInterval.mem_mulF0 hS haSS hbSE) (SInterval.mem_mulF0 hS haSE hbSS)) hs3e
  have hr22 := SInterval.mem_mulF0 hS
    (SInterval.mem_add (SInterval.mem_add (SInterval.mem_mulF0 hS haSS hbEE)
      (SInterval.mem_mulF0 hS haSE hbSE)) (SInterval.mem_mulF0 hS haEE hbSS)) hs2e2
  have hr13 := SInterval.mem_mulF0 hS
    (SInterval.mem_add (SInterval.mem_mulF0 hS haSE hbEE) (SInterval.mem_mulF0 hS haEE hbSE)) hse3
  have hr04 := SInterval.mem_mulF0 hS (SInterval.mem_mulF0 hS haEE hbEE) he4
  have hpA := mem_polyRange_raw hS hhs hhe ha0 haS haE haSS haSE haEE hts0 hts1 hte0 hte1
  have hpB := mem_polyRange_raw hS hhs hhe hb0 hbS hbE hbSS hbSE hbEE hts0 hts1 hte0 hte1
  have htr := SInterval.mem_add (SInterval.mem_add
    (SInterval.mem_mulF0 hS (hbr ts te hts0 hts1 hte0 hte1) hpA)
    (SInterval.mem_mulF0 hS (har ts te hts0 hts1 hte0 hte1) hpB))
    (SInterval.mem_mulF0 hS (har ts te hts0 hts1 hte0 hte1) (hbr ts te hts0 hts1 hte0 hte1))
  have hall := SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add
    (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add
    (SInterval.mem_add hr30 hr21) hr12) hr03) hr40) hr31) hr22) hr13) hr04) htr
  convert hall using 1
  ring

/-- Core algebraic reciprocal `1 / b = (1 / b₀)(1 - w + w²) - (1 / b) w³` given `inv0 ≈ 1/b₀`
and `invR ≈ 1/b`. -/
def invCore (S : ℕ) (hsI heI : SInterval) (B : Quad2) (inv0 invR : SInterval) : Quad2 :=
  B.strict fun B => inv0.strict fun inv0 => invR.strict fun invR =>
  let u : Quad2 := ⟨SInterval.zero, B.cs, B.ce, B.css, B.cse, B.cee, B.rem⟩
  (u.smulIF S inv0).strict fun w =>
  (w.mulF S hsI heI w).strict fun w2 =>
  ((((Quad2.ofInt S 1).sub w).add w2).smulIF S inv0).strict fun poly =>
  (w.range S hsI heI).strict fun wRng =>
  let w3Rng := (wRng.mulF S wRng).mulF S wRng
  let err := invR.neg.mulF S w3Rng
  (⟨poly.c0, poly.cs, poly.ce, poly.css, poly.cse, poly.cee, poly.rem.add err⟩ : Quad2).strict
    fun r => r

private theorem mem_invCore {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {B : Quad2} {f : ℝ → ℝ → ℝ}
    {b0 bS bE bSS bSE bEE : ℝ}
    (hbS : B.cs.Mem S bS) (hbE : B.ce.Mem S bE) (hbSS : B.css.Mem S bSS)
    (hbSE : B.cse.Mem S bSE) (hbEE : B.cee.Mem S bEE)
    (hbr : ∀ ts te : ℝ, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
      B.rem.Mem S (f ts te - (b0 + bS * ts + bE * te +
        bSS * ts ^ 2 + bSE * (ts * te) + bEE * te ^ 2)))
    {inv0 invR : SInterval} (hb0_ne : b0 ≠ 0) (hinv0 : inv0.Mem S (1 / b0))
    (hinvR : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
      f ts te ≠ 0 ∧ invR.Mem S (1 / f ts te)) :
    (invCore S hsI heI B inv0 invR).Mem S hs he (fun ts te => (f ts te)⁻¹) := by
  unfold invCore; simp only [SInterval.strict_eq, strict_eq]
  set u : Quad2 := ⟨SInterval.zero, B.cs, B.ce, B.css, B.cse, B.cee, B.rem⟩
  have hu : u.Mem S hs he (fun ts te => f ts te - b0) :=
    ⟨0, bS, bE, bSS, bSE, bEE, SInterval.mem_zero S, hbS, hbE, hbSS, hbSE, hbEE,
      fun ts te hts0 hts1 hte0 hte1 => by
        convert hbr ts te hts0 hts1 hte0 hte1 using 1; ring⟩
  set w := u.smulIF S inv0
  have hw : w.Mem S hs he (fun ts te => (1 / b0) * (f ts te - b0)) :=
    Quad2.mem_smulIF hS hinv0 hu
  set w2 := w.mulF S hsI heI w
  have hw2 : w2.Mem S hs he (fun ts te =>
      ((1 / b0) * (f ts te - b0)) * ((1 / b0) * (f ts te - b0))) :=
    Quad2.mem_mulF hS hhs hhe hw hw
  set poly := (((Quad2.ofInt S 1).sub w).add w2).smulIF S inv0
  have hpoly : poly.Mem S hs he (fun ts te =>
      (1 / b0) * (((1 : ℝ) - (1 / b0) * (f ts te - b0)) +
        ((1 / b0) * (f ts te - b0)) * ((1 / b0) * (f ts te - b0)))) := by
    simpa using Quad2.mem_smulIF hS hinv0
      (Quad2.mem_add (Quad2.mem_sub (Quad2.mem_ofInt hS hs he 1) hw) hw2)
  rcases hpoly with ⟨p0, pS, pE, pSS, pSE, pEE, hp0, hpS, hpE, hpSS, hpSE, hpEE, hpr⟩
  refine ⟨p0, pS, pE, pSS, pSE, pEE, hp0, hpS, hpE, hpSS, hpSE, hpEE,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  obtain ⟨hf_ne, hinvR_mem⟩ := hinvR ts te hts0 hts1 hte0 hte1
  have hwR := Quad2.mem_range hS hhs hhe hw hts0 hts1 hte0 hte1
  have hw3 := SInterval.mem_mulF hS (SInterval.mem_mulF hS hwR hwR) hwR
  have herr := SInterval.mem_mulF hS (SInterval.mem_neg hinvR_mem) hw3
  have hsum := SInterval.mem_add (hpr ts te hts0 hts1 hte0 hte1) herr
  convert hsum using 1
  field_simp [hb0_ne, hf_ne]; ring

/-- Exact algebraic reciprocal in `Quad2`, valid when `B.c0` and `B.range` share a strict sign. -/
def invF (S : ℕ) (hsI heI : SInterval) (B : Quad2) : Quad2 × Bool :=
  B.strict fun B =>
  (B.range S hsI heI).strict fun rng =>
  if decide (0 < B.c0.lo) && decide (0 < rng.lo) then
    (invCore S hsI heI B ((SInterval.ofInt S 1).divPosF S B.c0)
      ((SInterval.ofInt S 1).divPosF S rng), true)
  else if decide (B.c0.hi < 0) && decide (rng.hi < 0) then
    (invCore S hsI heI B (((SInterval.ofInt S 1).divPosF S B.c0.neg).neg)
      (((SInterval.ofInt S 1).divPosF S rng.neg).neg), true)
  else (Quad2.zero, false)

theorem mem_invF {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {B : Quad2} {f : ℝ → ℝ → ℝ}
    (hB : B.Mem S hs he f) (hok : (B.invF S hsI heI).2 = true) :
    (B.invF S hsI heI).1.Mem S hs he (fun ts te => (f ts te)⁻¹) := by
  have hB' := hB
  rcases hB with ⟨b0, bS, bE, bSS, bSE, bEE, hb0, hbS, hbE, hbSS, hbSE, hbEE, hbr⟩
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold invF at hok ⊢
  simp only [SInterval.strict_eq, strict_eq] at hok ⊢
  split_ifs at hok ⊢ with hpos hneg
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
    have hb0_pos : 0 < b0 := lt_of_lt_of_le (div_pos (by exact_mod_cast hpos.1) hSR) hb0.1
    refine mem_invCore hS hhs hhe hbS hbE hbSS hbSE hbEE hbr hb0_pos.ne'
      (SInterval.mem_divPosF hS (by simpa using SInterval.mem_ofInt hS 1) hb0 hpos.1)
      (fun ts te hts0 hts1 hte0 hte1 => ?_)
    have hr := Quad2.mem_range hS hhs hhe hB' hts0 hts1 hte0 hte1
    have hf_pos : 0 < f ts te := lt_of_lt_of_le (div_pos (by exact_mod_cast hpos.2) hSR) hr.1
    exact ⟨hf_pos.ne', SInterval.mem_divPosF hS (by simpa using SInterval.mem_ofInt hS 1) hr hpos.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hneg
    have hb0_neg : b0 < 0 :=
      lt_of_le_of_lt hb0.2 (div_neg_of_neg_of_pos (by exact_mod_cast hneg.1) hSR)
    have hnb0_lo : 0 < B.c0.neg.lo := by unfold SInterval.neg; dsimp only; omega
    have hinv0 : (((SInterval.ofInt S 1).divPosF S B.c0.neg).neg).Mem S (1 / b0) := by
      have hm := SInterval.mem_neg (SInterval.mem_divPosF hS
        (by simpa using SInterval.mem_ofInt hS 1) (SInterval.mem_neg hb0) hnb0_lo)
      convert hm using 1; field_simp [hb0_neg.ne]
    refine mem_invCore hS hhs hhe hbS hbE hbSS hbSE hbEE hbr hb0_neg.ne hinv0
      (fun ts te hts0 hts1 hte0 hte1 => ?_)
    have hr := Quad2.mem_range hS hhs hhe hB' hts0 hts1 hte0 hte1
    have hf_neg : f ts te < 0 :=
      lt_of_le_of_lt hr.2 (div_neg_of_neg_of_pos (by exact_mod_cast hneg.2) hSR)
    have hnr_lo : 0 < (B.range S hsI heI).neg.lo := by unfold SInterval.neg; dsimp only; omega
    refine ⟨hf_neg.ne, ?_⟩
    have hm := SInterval.mem_neg (SInterval.mem_divPosF hS
      (by simpa using SInterval.mem_ofInt hS 1) (SInterval.mem_neg hr) hnr_lo)
    convert hm using 1; field_simp [hf_neg.ne]

/-- Division `A / B` in `Quad2` via `invF`. -/
def divF (S : ℕ) (hsI heI : SInterval) (A B : Quad2) : Quad2 × Bool :=
  A.strict fun A => B.strict fun B =>
  match B.invF S hsI heI with
  | (invB, ok) =>
    if ok then ((A.mulF S hsI heI invB).strict fun r => r, true)
    else (Quad2.zero, false)

theorem mem_divF {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {A B : Quad2} {f g : ℝ → ℝ → ℝ}
    (hA : A.Mem S hs he f) (hB : B.Mem S hs he g)
    (hok : (A.divF S hsI heI B).2 = true) :
    (A.divF S hsI heI B).1.Mem S hs he (fun ts te => f ts te / g ts te) := by
  unfold divF at hok ⊢
  simp only [strict_eq] at hok ⊢
  cases hi : B.invF S hsI heI with
  | mk invB ok =>
    rw [hi] at hok
    cases ok
    · simp at hok
    · simp only [↓reduceIte]
      have hinv := mem_invF hS hhs hhe hB (by rw [hi])
      rw [hi] at hinv
      have hmul := mem_mulF hS hhs hhe hA hinv
      convert hmul using 1; ext ts te; exact (div_eq_mul_inv _ _).symm

/-- 9-point bidegree-`(2, 2)` Bernstein positivity check for `Quad2` on `[-hs, hs] × [-he, he]`. -/
def isNonnegBern (S : ℕ) (hsI heI : SInterval) (Q : Quad2) : Bool :=
  isNonnegBern9I S hsI heI Q.c0 Q.cs Q.ce Q.css Q.cse Q.cee Q.rem

theorem nonneg_of_isNonnegBern {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) (hhs_nn : 0 ≤ hs) (hhe_nn : 0 ≤ he)
    {Q : Quad2} {f : ℝ → ℝ → ℝ} (hQ : Q.Mem S hs he f)
    (hok : Q.isNonnegBern S hsI heI = true)
    {ts te : ℝ} (hts0 : -hs ≤ ts) (hts1 : ts ≤ hs) (hte0 : -he ≤ te) (hte1 : te ≤ he) :
    0 ≤ f ts te := by
  rcases hQ with ⟨a0, aS, aE, aSS, aSE, aEE, h0, hS', hE', hSS, hSE, hEE, hr⟩
  have hnn := nonneg_of_isNonnegBern9I hS hhs hhe hhs_nn hhe_nn hts0 hts1 hte0 hte1
    h0 hS' hE' hSS hSE hEE (hr ts te hts0 hts1 hte0 hte1) hok
  linarith

/-- Builds `[1, Q, Q², …, Q^n]` in `Quad2`. -/
def powListF_go (S : ℕ) (hsI heI : SInterval) (Q : Quad2) : ℕ → Quad2 → List Quad2 → List Quad2
  | 0, _, acc => acc.reverse
  | k + 1, cur, acc =>
    let nxt := cur.mulF S hsI heI Q
    nxt.strict fun nxt => powListF_go S hsI heI Q k nxt (nxt :: acc)

def powListF (S : ℕ) (hsI heI : SInterval) (Q : Quad2) (n : ℕ) : List Quad2 :=
  powListF_go S hsI heI Q n (Quad2.ofInt S 1) [Quad2.ofInt S 1]

private theorem powListF_go_spec {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {Q : Quad2} {f : ℝ → ℝ → ℝ}
    (hQ : Q.Mem S hs he f) :
    ∀ (k : ℕ) (cur : Quad2) (acc : List Quad2) (m : ℕ),
      acc.length = m + 1 →
      cur.Mem S hs he (fun ts te => f ts te ^ m) →
      (∀ i ≤ m, (acc.getD (m - i) Quad2.zero).Mem S hs he (fun ts te => f ts te ^ i)) →
      (powListF_go S hsI heI Q k cur acc).length = m + k + 1 ∧
      ∀ i ≤ m + k, ((powListF_go S hsI heI Q k cur acc).getD i Quad2.zero).Mem S hs he
        (fun ts te => f ts te ^ i) := by
  intro k
  induction k with
  | zero =>
    intro cur acc m hlen _ hacc
    refine ⟨by simp [powListF_go, hlen], fun i hi => ?_⟩
    unfold powListF_go
    have hget : acc.reverse.getD i Quad2.zero = acc.getD (m - i) Quad2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen]; omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.getElem_reverse, hlen, Nat.add_sub_cancel]
    rw [hget]; exact hacc i hi
  | succ k ih =>
    intro cur acc m hlen hcur hacc
    unfold powListF_go; simp only [strict_eq]
    have hnxt : (cur.mulF S hsI heI Q).Mem S hs he (fun ts te => f ts te ^ (m + 1)) := by
      have hm := mem_mulF hS hhs hhe hcur hQ
      convert hm using 1; ext ts te; rw [pow_succ]
    have hres := ih (cur.mulF S hsI heI Q) (cur.mulF S hsI heI Q :: acc) (m + 1)
      (by simp [hlen]) hnxt fun i hi => by
        by_cases heq : i = m + 1
        · subst heq; simpa using hnxt
        · have hlt : i ≤ m := by omega
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [hsub]; simpa using hacc i hlt
    exact ⟨by omega, fun i hi => hres.2 i (by omega)⟩

theorem powListF_spec {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {Q : Quad2} {f : ℝ → ℝ → ℝ}
    (hQ : Q.Mem S hs he f) (n : ℕ) :
    (powListF S hsI heI Q n).length = n + 1 ∧
    ∀ i ≤ n, ((powListF S hsI heI Q n).getD i Quad2.zero).Mem S hs he
      (fun ts te => f ts te ^ i) := by
  have h1 : (Quad2.ofInt S 1).Mem S hs he (fun ts te => f ts te ^ 0) := by
    simpa using mem_ofInt hS hs he 1
  have hres := powListF_go_spec hS hhs hhe hQ n (Quad2.ofInt S 1) [Quad2.ofInt S 1] 0
    rfl h1 fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; simpa using h1
  simpa [powListF] using hres

/-- Horner evaluation in `Quad2` over a coefficient list `[q_d, …, q_0]` (highest degree first). -/
def hornerF_go (S : ℕ) (hsI heI : SInterval) (pQ : Quad2) : List Quad2 → Quad2 → Quad2
  | [], acc => acc
  | q :: qs, acc =>
    let acc' := (acc.mulF S hsI heI pQ).add q
    acc'.strict fun a => hornerF_go S hsI heI pQ qs a

private theorem hornerF_go_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he) {pQ : Quad2} {pFun : ℝ → ℝ → ℝ}
    (hp : pQ.Mem S hs he pFun) :
    ∀ (l : List Quad2) (qFun : ℕ → ℝ → ℝ → ℝ),
      (∀ k < l.length, (l.getD k Quad2.zero).Mem S hs he (qFun k)) →
      ∀ (acc : Quad2) (aFun : ℝ → ℝ → ℝ), acc.Mem S hs he aFun →
      (hornerF_go S hsI heI pQ l acc).Mem S hs he (fun ts te =>
        aFun ts te * pFun ts te ^ l.length +
          ∑ k ∈ Finset.range l.length, qFun k ts te * pFun ts te ^ (l.length - 1 - k)) := by
  intro l
  induction l with
  | nil =>
    intro qFun _ acc aFun hacc
    simpa [hornerF_go] using hacc
  | cons q qs ih =>
    intro qFun hq acc aFun hacc
    unfold hornerF_go; simp only [strict_eq]
    have hq0 : q.Mem S hs he (qFun 0) := by simpa using hq 0 (by simp)
    have hacc' := mem_add (mem_mulF hS hhs hhe hacc hp) hq0
    have htl : ∀ k < qs.length,
        (qs.getD k Quad2.zero).Mem S hs he (fun ts te => qFun (k + 1) ts te) :=
      fun k hk => by simpa using hq (k + 1) (by simp; omega)
    have hres := ih (fun k => qFun (k + 1)) htl _ _ hacc'
    convert hres using 1
    ext ts te
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hsum_eq : ∑ x ∈ Finset.range qs.length,
        qFun (x + 1) ts te * pFun ts te ^ (qs.length - (x + 1)) =
        ∑ x ∈ Finset.range qs.length,
        qFun (x + 1) ts te * pFun ts te ^ (qs.length - 1 - x) :=
      Finset.sum_congr rfl fun x _ => by rw [Nat.sub_sub, add_comm]
    rw [hsum_eq]; ring

/-- Fast 5-mul linear multiplication `A * (p0 + ts)` in `Quad2`, skipping zero fields in `O(1)`. -/
def mulLinSF (S : ℕ) (s3 s2e se2 p0 pRng : SInterval) (A : Quad2) : Quad2 :=
  A.strict fun A =>
  let c0 := A.c0.mulF0 S p0
  let cs := (A.cs.mulF0 S p0).add A.c0
  let ce := A.ce.mulF0 S p0
  let css := (A.css.mulF0 S p0).add A.cs
  let cse := (A.cse.mulF0 S p0).add A.ce
  let cee := A.cee.mulF0 S p0
  let rem := (((A.css.mulF0 S s3).add (A.cse.mulF0 S s2e)).add
    (A.cee.mulF0 S se2)).add (A.rem.mulF0 S pRng)
  (⟨c0, cs, ce, css, cse, cee, rem⟩ : Quad2).strict fun r => r

private theorem mem_mulLinSF {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {s3 s2e se2 p0 pRng : SInterval} {p0R : ℝ}
    (hs3 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → s3.Mem S (ts ^ 2 * ts))
    (hs2e : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → s2e.Mem S (ts ^ 2 * te))
    (hse2 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → se2.Mem S (ts * te ^ 2))
    (hp0 : p0.Mem S p0R)
    (hpRng : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → pRng.Mem S (p0R + ts))
    {A : Quad2} {f : ℝ → ℝ → ℝ} (hA : A.Mem S hs he f) :
    (mulLinSF S s3 s2e se2 p0 pRng A).Mem S hs he (fun ts te => f ts te * (p0R + ts)) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, ha0, haS, haE, haSS, haSE, haEE, har⟩
  unfold mulLinSF; simp only [strict_eq]
  refine ⟨a0 * p0R, aS * p0R + a0, aE * p0R, aSS * p0R + aS, aSE * p0R + aE, aEE * p0R,
    SInterval.mem_mulF0 hS ha0 hp0,
    SInterval.mem_add (SInterval.mem_mulF0 hS haS hp0) ha0,
    SInterval.mem_mulF0 hS haE hp0,
    SInterval.mem_add (SInterval.mem_mulF0 hS haSS hp0) haS,
    SInterval.mem_add (SInterval.mem_mulF0 hS haSE hp0) haE,
    SInterval.mem_mulF0 hS haEE hp0,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have h1 := SInterval.mem_mulF0 hS haSS (hs3 ts te hts0 hts1 hte0 hte1)
  have h2 := SInterval.mem_mulF0 hS haSE (hs2e ts te hts0 hts1 hte0 hte1)
  have h3 := SInterval.mem_mulF0 hS haEE (hse2 ts te hts0 hts1 hte0 hte1)
  have h4 := SInterval.mem_mulF0 hS (har ts te hts0 hts1 hte0 hte1)
    (hpRng ts te hts0 hts1 hte0 hte1)
  convert SInterval.mem_add (SInterval.mem_add (SInterval.mem_add h1 h2) h3) h4 using 1
  ring

/-- Fast 5-mul linear multiplication `A * (p0 + te)` in `Quad2`, skipping zero fields in `O(1)`. -/
def mulLinEF (S : ℕ) (s2e se2 e3 p0 pRng : SInterval) (A : Quad2) : Quad2 :=
  A.strict fun A =>
  let c0 := A.c0.mulF0 S p0
  let cs := A.cs.mulF0 S p0
  let ce := (A.ce.mulF0 S p0).add A.c0
  let css := A.css.mulF0 S p0
  let cse := (A.cse.mulF0 S p0).add A.cs
  let cee := (A.cee.mulF0 S p0).add A.ce
  let rem := (((A.css.mulF0 S s2e).add (A.cse.mulF0 S se2)).add
    (A.cee.mulF0 S e3)).add (A.rem.mulF0 S pRng)
  (⟨c0, cs, ce, css, cse, cee, rem⟩ : Quad2).strict fun r => r

private theorem mem_mulLinEF {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {s2e se2 e3 p0 pRng : SInterval} {p0R : ℝ}
    (hs2e : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → s2e.Mem S (ts ^ 2 * te))
    (hse2 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → se2.Mem S (ts * te ^ 2))
    (he3 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → e3.Mem S (te ^ 2 * te))
    (hp0 : p0.Mem S p0R)
    (hpRng : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → pRng.Mem S (p0R + te))
    {A : Quad2} {f : ℝ → ℝ → ℝ} (hA : A.Mem S hs he f) :
    (mulLinEF S s2e se2 e3 p0 pRng A).Mem S hs he (fun ts te => f ts te * (p0R + te)) := by
  rcases hA with ⟨a0, aS, aE, aSS, aSE, aEE, ha0, haS, haE, haSS, haSE, haEE, har⟩
  unfold mulLinEF; simp only [strict_eq]
  refine ⟨a0 * p0R, aS * p0R, aE * p0R + a0, aSS * p0R, aSE * p0R + aS, aEE * p0R + aE,
    SInterval.mem_mulF0 hS ha0 hp0,
    SInterval.mem_mulF0 hS haS hp0,
    SInterval.mem_add (SInterval.mem_mulF0 hS haE hp0) ha0,
    SInterval.mem_mulF0 hS haSS hp0,
    SInterval.mem_add (SInterval.mem_mulF0 hS haSE hp0) haS,
    SInterval.mem_add (SInterval.mem_mulF0 hS haEE hp0) haE,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have h1 := SInterval.mem_mulF0 hS haSS (hs2e ts te hts0 hts1 hte0 hte1)
  have h2 := SInterval.mem_mulF0 hS haSE (hse2 ts te hts0 hts1 hte0 hte1)
  have h3 := SInterval.mem_mulF0 hS haEE (he3 ts te hts0 hts1 hte0 hte1)
  have h4 := SInterval.mem_mulF0 hS (har ts te hts0 hts1 hte0 hte1)
    (hpRng ts te hts0 hts1 hte0 hte1)
  convert SInterval.mem_add (SInterval.mem_add (SInterval.mem_add h1 h2) h3) h4 using 1
  ring

def hornerLinS_go (S : ℕ) (s3 s2e se2 p0 pRng : SInterval) : List Quad2 → Quad2 → Quad2
  | [], acc => acc
  | q :: qs, acc =>
    let acc' := (mulLinSF S s3 s2e se2 p0 pRng acc).add q
    acc'.strict fun a => hornerLinS_go S s3 s2e se2 p0 pRng qs a

private theorem hornerLinS_go_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {s3 s2e se2 p0 pRng : SInterval} {p0R : ℝ}
    (hs3 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → s3.Mem S (ts ^ 2 * ts))
    (hs2e : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → s2e.Mem S (ts ^ 2 * te))
    (hse2 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → se2.Mem S (ts * te ^ 2))
    (hp0 : p0.Mem S p0R)
    (hpRng : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → pRng.Mem S (p0R + ts)) :
    ∀ (l : List Quad2) (qFun : ℕ → ℝ → ℝ → ℝ),
      (∀ k < l.length, (l.getD k Quad2.zero).Mem S hs he (qFun k)) →
      ∀ (acc : Quad2) (aFun : ℝ → ℝ → ℝ), acc.Mem S hs he aFun →
      (hornerLinS_go S s3 s2e se2 p0 pRng l acc).Mem S hs he (fun ts te =>
        aFun ts te * (p0R + ts) ^ l.length +
          ∑ k ∈ Finset.range l.length, qFun k ts te * (p0R + ts) ^ (l.length - 1 - k)) := by
  intro l
  induction l with
  | nil =>
    intro qFun _ acc aFun hacc
    simpa [hornerLinS_go] using hacc
  | cons q qs ih =>
    intro qFun hq acc aFun hacc
    unfold hornerLinS_go; simp only [strict_eq]
    have hq0 : q.Mem S hs he (qFun 0) := by simpa using hq 0 (by simp)
    have hacc' := mem_add (mem_mulLinSF hS hs3 hs2e hse2 hp0 hpRng hacc) hq0
    have htl : ∀ k < qs.length,
        (qs.getD k Quad2.zero).Mem S hs he (fun ts te => qFun (k + 1) ts te) :=
      fun k hk => by simpa using hq (k + 1) (by simp; omega)
    have hres := ih (fun k => qFun (k + 1)) htl _ _ hacc'
    convert hres using 1
    ext ts te
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hsum_eq : ∑ x ∈ Finset.range qs.length,
        qFun (x + 1) ts te * (p0R + ts) ^ (qs.length - (x + 1)) =
        ∑ x ∈ Finset.range qs.length,
        qFun (x + 1) ts te * (p0R + ts) ^ (qs.length - 1 - x) :=
      Finset.sum_congr rfl fun x _ => by rw [Nat.sub_sub, add_comm]
    rw [hsum_eq]; ring

def hornerLinE_go (S : ℕ) (s2e se2 e3 p0 pRng : SInterval) : List Quad2 → Quad2 → Quad2
  | [], acc => acc
  | q :: qs, acc =>
    let acc' := (mulLinEF S s2e se2 e3 p0 pRng acc).add q
    acc'.strict fun a => hornerLinE_go S s2e se2 e3 p0 pRng qs a

private theorem hornerLinE_go_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {s2e se2 e3 p0 pRng : SInterval} {p0R : ℝ}
    (hs2e : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → s2e.Mem S (ts ^ 2 * te))
    (hse2 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → se2.Mem S (ts * te ^ 2))
    (he3 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → e3.Mem S (te ^ 2 * te))
    (hp0 : p0.Mem S p0R)
    (hpRng : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → pRng.Mem S (p0R + te)) :
    ∀ (l : List Quad2) (qFun : ℕ → ℝ → ℝ → ℝ),
      (∀ k < l.length, (l.getD k Quad2.zero).Mem S hs he (qFun k)) →
      ∀ (acc : Quad2) (aFun : ℝ → ℝ → ℝ), acc.Mem S hs he aFun →
      (hornerLinE_go S s2e se2 e3 p0 pRng l acc).Mem S hs he (fun ts te =>
        aFun ts te * (p0R + te) ^ l.length +
          ∑ k ∈ Finset.range l.length, qFun k ts te * (p0R + te) ^ (l.length - 1 - k)) := by
  intro l
  induction l with
  | nil =>
    intro qFun _ acc aFun hacc
    simpa [hornerLinE_go] using hacc
  | cons q qs ih =>
    intro qFun hq acc aFun hacc
    unfold hornerLinE_go; simp only [strict_eq]
    have hq0 : q.Mem S hs he (qFun 0) := by simpa using hq 0 (by simp)
    have hacc' := mem_add (mem_mulLinEF hS hs2e hse2 he3 hp0 hpRng hacc) hq0
    have htl : ∀ k < qs.length,
        (qs.getD k Quad2.zero).Mem S hs he (fun ts te => qFun (k + 1) ts te) :=
      fun k hk => by simpa using hq (k + 1) (by simp; omega)
    have hres := ih (fun k => qFun (k + 1)) htl _ _ hacc'
    convert hres using 1
    ext ts te
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hsum_eq : ∑ x ∈ Finset.range qs.length,
        qFun (x + 1) ts te * (p0R + te) ^ (qs.length - (x + 1)) =
        ∑ x ∈ Finset.range qs.length,
        qFun (x + 1) ts te * (p0R + te) ^ (qs.length - 1 - x) :=
      Finset.sum_congr rfl fun x _ => by rw [Nat.sub_sub, add_comm]
    rw [hsum_eq]; ring

/-- Horner evaluation in `Quad2` dispatching linear `p0 + ts` / `p0 + te` inputs to the 5-mul
fast paths `hornerLinS_go` / `hornerLinE_go`. -/
def hornerF (S : ℕ) (hsI heI : SInterval) (qs : List Quad2) (pQ : Quad2) : Quad2 :=
  pQ.strict fun pQ =>
    if pQ.cs.lo == (S : ℤ) && pQ.cs.hi == (S : ℤ) &&
        pQ.ce.lo == 0 && pQ.ce.hi == 0 &&
        pQ.css.lo == 0 && pQ.css.hi == 0 &&
        pQ.cse.lo == 0 && pQ.cse.hi == 0 &&
        pQ.cee.lo == 0 && pQ.cee.hi == 0 &&
        pQ.rem.lo == 0 && pQ.rem.hi == 0 then
      hsI.strict fun hsI => heI.strict fun heI =>
      let s1 := hsI.symHalf
      let e1 := heI.symHalf
      let s2 := hsI.sqHalf S
      let e2 := heI.sqHalf S
      (s2.mulF S s1).strict fun s3 =>
      let s2e := s2.mulF S e1
      let se2 := s1.mulF S e2
      (pQ.c0.add s1).strict fun pRng =>
        hornerLinS_go S s3 s2e se2 pQ.c0 pRng qs.reverse Quad2.zero
    else if pQ.cs.lo == 0 && pQ.cs.hi == 0 &&
        pQ.ce.lo == (S : ℤ) && pQ.ce.hi == (S : ℤ) &&
        pQ.css.lo == 0 && pQ.css.hi == 0 &&
        pQ.cse.lo == 0 && pQ.cse.hi == 0 &&
        pQ.cee.lo == 0 && pQ.cee.hi == 0 &&
        pQ.rem.lo == 0 && pQ.rem.hi == 0 then
      hsI.strict fun hsI => heI.strict fun heI =>
      let s1 := hsI.symHalf
      let e1 := heI.symHalf
      let s2 := hsI.sqHalf S
      let e2 := heI.sqHalf S
      let s2e := s2.mulF S e1
      let se2 := s1.mulF S e2
      (e2.mulF S e1).strict fun e3 =>
      (pQ.c0.add e1).strict fun pRng =>
        hornerLinE_go S s2e se2 e3 pQ.c0 pRng qs.reverse Quad2.zero
    else
      hornerF_go S hsI heI pQ qs.reverse Quad2.zero

theorem hornerF_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {qs : List Quad2} {qFun : ℕ → ℝ → ℝ → ℝ}
    (hqs : ∀ k < qs.length, (qs.getD k Quad2.zero).Mem S hs he (qFun k))
    {pQ : Quad2} {pFun : ℝ → ℝ → ℝ} (hp : pQ.Mem S hs he pFun) :
    (hornerF S hsI heI qs pQ).Mem S hs he
      (fun ts te => ∑ k ∈ Finset.range qs.length, qFun k ts te * pFun ts te ^ k) := by
  have hrev : ∀ k < qs.reverse.length,
      (qs.reverse.getD k Quad2.zero).Mem S hs he (qFun (qs.length - 1 - k)) := fun k hk => by
    have hlt : k < qs.length := by simpa using hk
    have hget : qs.reverse.getD k Quad2.zero = qs.getD (qs.length - 1 - k) Quad2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (by omega : qs.length - 1 - k < qs.length)]
      simp only [Option.getD_some, List.getElem_reverse]
    rw [hget]; exact hqs (qs.length - 1 - k) (by omega)
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold hornerF; simp only [strict_eq]
  split_ifs with hlinS hlinE
  · simp only [SInterval.strict_eq]
    simp only [Bool.and_eq_true, beq_iff_eq] at hlinS
    rcases hlinS with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl, hsh⟩, hel⟩, heh⟩, hssl⟩, hssh⟩, hsel⟩, hseh⟩,
      heel⟩, heeh⟩, hrl⟩, hrh⟩
    rcases hp with ⟨p0, pS, pE, pSS, pSE, pEE, hp0, hpS, hpE, hpSS, hpSE, hpEE, hpr⟩
    have hEq1 : ∀ {I : SInterval} {x : ℝ}, I.Mem S x → I.lo = (S : ℤ) → I.hi = (S : ℤ) → x = 1 :=
      fun hI hl hh => by
        have h1 := hI.1; have h2 := hI.2; rw [hl] at h1; rw [hh] at h2
        push_cast at h1 h2; rw [div_self hSR.ne'] at h1 h2; linarith
    have hEq0 : ∀ {I : SInterval} {x : ℝ}, I.Mem S x → I.lo = 0 → I.hi = 0 → x = 0 :=
      fun hI hl hh => by
        have h1 := hI.1; have h2 := hI.2; rw [hl] at h1; rw [hh] at h2
        simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    have hpS_eq := hEq1 hpS hsl hsh
    have hpE_eq := hEq0 hpE hel heh
    have hpSS_eq := hEq0 hpSS hssl hssh
    have hpSE_eq := hEq0 hpSE hsel hseh
    have hpEE_eq := hEq0 hpEE heel heeh
    have hpFun_eq : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        pFun ts te = p0 + ts := fun ts te hts0 hts1 hte0 hte1 => by
      have hr := hEq0 (hpr ts te hts0 hts1 hte0 hte1) hrl hrh
      rw [hpS_eq, hpE_eq, hpSS_eq, hpSE_eq, hpEE_eq] at hr; linarith
    have hs3 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        ((hsI.sqHalf S).mulF S hsI.symHalf).Mem S (ts ^ 2 * ts) := fun ts te hts0 hts1 _ _ =>
      SInterval.mem_mulF hS (SInterval.mem_sqHalf hS hhs hts0 hts1)
        (SInterval.mem_symHalf hS hhs hts0 hts1)
    have hs2e : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        ((hsI.sqHalf S).mulF S heI.symHalf).Mem S (ts ^ 2 * te) := fun ts te hts0 hts1 hte0 hte1 =>
      SInterval.mem_mulF hS (SInterval.mem_sqHalf hS hhs hts0 hts1)
        (SInterval.mem_symHalf hS hhe hte0 hte1)
    have hse2 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        (hsI.symHalf.mulF S (heI.sqHalf S)).Mem S (ts * te ^ 2) := fun ts te hts0 hts1 hte0 hte1 =>
      SInterval.mem_mulF hS (SInterval.mem_symHalf hS hhs hts0 hts1)
        (SInterval.mem_sqHalf hS hhe hte0 hte1)
    have hpRng : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        (pQ.c0.add hsI.symHalf).Mem S (p0 + ts) := fun ts te hts0 hts1 _ _ =>
      SInterval.mem_add hp0 (SInterval.mem_symHalf hS hhs hts0 hts1)
    have hgo := hornerLinS_go_mem hS hs3 hs2e hse2 hp0 hpRng qs.reverse
      (fun k => qFun (qs.length - 1 - k)) hrev Quad2.zero (fun _ _ => 0) (mem_zero S hs he)
    rcases hgo with ⟨a0, aS, aE, aSS, aSE, aEE, ha0, haS, haE, haSS, haSE, haEE, hrem⟩
    refine ⟨a0, aS, aE, aSS, aSE, aEE, ha0, haS, haE, haSS, haSE, haEE,
      fun ts te hts0 hts1 hte0 hte1 => ?_⟩
    convert hrem ts te hts0 hts1 hte0 hte1 using 2
    simp only [List.length_reverse, zero_mul, zero_add]
    rw [← Finset.sum_range_reflect (fun k => qFun k ts te * pFun ts te ^ k) qs.length]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpFun_eq ts te hts0 hts1 hte0 hte1]
  · simp only [SInterval.strict_eq]
    simp only [Bool.and_eq_true, beq_iff_eq] at hlinE
    rcases hlinE with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl, hsh⟩, hel⟩, heh⟩, hssl⟩, hssh⟩, hsel⟩, hseh⟩,
      heel⟩, heeh⟩, hrl⟩, hrh⟩
    rcases hp with ⟨p0, pS, pE, pSS, pSE, pEE, hp0, hpS, hpE, hpSS, hpSE, hpEE, hpr⟩
    have hEq1 : ∀ {I : SInterval} {x : ℝ}, I.Mem S x → I.lo = (S : ℤ) → I.hi = (S : ℤ) → x = 1 :=
      fun hI hl hh => by
        have h1 := hI.1; have h2 := hI.2; rw [hl] at h1; rw [hh] at h2
        push_cast at h1 h2; rw [div_self hSR.ne'] at h1 h2; linarith
    have hEq0 : ∀ {I : SInterval} {x : ℝ}, I.Mem S x → I.lo = 0 → I.hi = 0 → x = 0 :=
      fun hI hl hh => by
        have h1 := hI.1; have h2 := hI.2; rw [hl] at h1; rw [hh] at h2
        simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    have hpS_eq := hEq0 hpS hsl hsh
    have hpE_eq := hEq1 hpE hel heh
    have hpSS_eq := hEq0 hpSS hssl hssh
    have hpSE_eq := hEq0 hpSE hsel hseh
    have hpEE_eq := hEq0 hpEE heel heeh
    have hpFun_eq : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        pFun ts te = p0 + te := fun ts te hts0 hts1 hte0 hte1 => by
      have hr := hEq0 (hpr ts te hts0 hts1 hte0 hte1) hrl hrh
      rw [hpS_eq, hpE_eq, hpSS_eq, hpSE_eq, hpEE_eq] at hr; linarith
    have hs2e : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        ((hsI.sqHalf S).mulF S heI.symHalf).Mem S (ts ^ 2 * te) := fun ts te hts0 hts1 hte0 hte1 =>
      SInterval.mem_mulF hS (SInterval.mem_sqHalf hS hhs hts0 hts1)
        (SInterval.mem_symHalf hS hhe hte0 hte1)
    have hse2 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        (hsI.symHalf.mulF S (heI.sqHalf S)).Mem S (ts * te ^ 2) := fun ts te hts0 hts1 hte0 hte1 =>
      SInterval.mem_mulF hS (SInterval.mem_symHalf hS hhs hts0 hts1)
        (SInterval.mem_sqHalf hS hhe hte0 hte1)
    have he3 : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        ((heI.sqHalf S).mulF S heI.symHalf).Mem S (te ^ 2 * te) := fun ts te _ _ hte0 hte1 =>
      SInterval.mem_mulF hS (SInterval.mem_sqHalf hS hhe hte0 hte1)
        (SInterval.mem_symHalf hS hhe hte0 hte1)
    have hpRng : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
        (pQ.c0.add heI.symHalf).Mem S (p0 + te) := fun ts te _ _ hte0 hte1 =>
      SInterval.mem_add hp0 (SInterval.mem_symHalf hS hhe hte0 hte1)
    have hgo := hornerLinE_go_mem hS hs2e hse2 he3 hp0 hpRng qs.reverse
      (fun k => qFun (qs.length - 1 - k)) hrev Quad2.zero (fun _ _ => 0) (mem_zero S hs he)
    rcases hgo with ⟨a0, aS, aE, aSS, aSE, aEE, ha0, haS, haE, haSS, haSE, haEE, hrem⟩
    refine ⟨a0, aS, aE, aSS, aSE, aEE, ha0, haS, haE, haSS, haSE, haEE,
      fun ts te hts0 hts1 hte0 hte1 => ?_⟩
    convert hrem ts te hts0 hts1 hte0 hte1 using 2
    simp only [List.length_reverse, zero_mul, zero_add]
    rw [← Finset.sum_range_reflect (fun k => qFun k ts te * pFun ts te ^ k) qs.length]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpFun_eq ts te hts0 hts1 hte0 hte1]
  · have hgo := hornerF_go_mem hS hhs hhe hp qs.reverse
      (fun k => qFun (qs.length - 1 - k)) hrev Quad2.zero (fun _ _ => 0) (mem_zero S hs he)
    convert hgo using 1
    ext ts te
    simp only [List.length_reverse, zero_mul, zero_add]
    rw [← Finset.sum_range_reflect (fun k => qFun k ts te * pFun ts te ^ k) qs.length]

end Quad2

/-- `C`-hoisted collapse of a `WPolyI` using precomputed `cPows : List Quad2`. -/
def WPolyI.collapseRowC_Quad2_go (S : ℕ) (W : WPolyI) (cPows : List Quad2) (j : ℕ) :
    ℕ → Quad2 → Quad2
  | 0, acc => acc.add ((cPows.getD 0 Quad2.zero).smulIF S (W.coeff 0 j))
  | i' + 1, acc =>
    let term := (cPows.getD (i' + 1) Quad2.zero).smulIF S (W.coeff (i' + 1) j)
    (acc.add term).strict fun a => WPolyI.collapseRowC_Quad2_go S W cPows j i' a

def WPolyI.collapseRowC_Quad2 (S L : ℕ) (W : WPolyI) (cPows : List Quad2) (j : ℕ) : Quad2 :=
  WPolyI.collapseRowC_Quad2_go S W cPows j ((L - j) / 2) Quad2.zero

def WPolyI.collapseC_Quad2_with (S L : ℕ) (W : WPolyI) (cPows : List Quad2) : List Quad2 :=
  (List.range (L + 1)).map (fun j => WPolyI.collapseRowC_Quad2 S L W cPows j)

private theorem WPolyI.collapseRowC_Quad2_go_mem {S L : ℕ} (hS : 0 < S) {hs he : ℝ}
    {W : WPolyI} {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 2 * i + j ≤ L → (W.coeff i j).Mem S (a i j))
    {cPows : List Quad2} {cFun : ℝ → ℝ → ℝ}
    (hc : ∀ i ≤ L / 2, (cPows.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te ^ i))
    {j : ℕ} (hj : j ≤ L) :
    ∀ i ≤ (L - j) / 2, ∀ (acc : Quad2) (aFun : ℝ → ℝ → ℝ), acc.Mem S hs he aFun →
      (WPolyI.collapseRowC_Quad2_go S W cPows j i acc).Mem S hs he
        (fun ts te => aFun ts te + ∑ r ∈ Finset.range (i + 1), a r j * cFun ts te ^ r) := by
  intro i
  induction i with
  | zero =>
    intro _ acc aFun hacc
    unfold WPolyI.collapseRowC_Quad2_go
    have ht := Quad2.mem_smulIF hS (ha 0 j (by omega)) (hc 0 (Nat.zero_le _))
    simpa [Finset.sum_range_one] using Quad2.mem_add hacc ht
  | succ i ih =>
    intro hi acc aFun hacc
    unfold WPolyI.collapseRowC_Quad2_go; simp only [Quad2.strict_eq]
    have ht := Quad2.mem_smulIF hS (ha (i + 1) j (by omega)) (hc (i + 1) (by omega))
    have hrec := ih (by omega) _ _ (Quad2.mem_add hacc ht)
    convert hrec using 1
    ext ts te; rw [Finset.sum_range_succ]; ring

theorem WPolyEncloses.evalCollapsed_quad2_mem {S L : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {W : WPolyI} {f : ℝ → ℝ → ℝ} (hW : WPolyEncloses S L W f)
    {cPows : List Quad2} {cFun : ℝ → ℝ → ℝ}
    (hcP : ∀ i ≤ L / 2, (cPows.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te ^ i))
    {pQ : Quad2} {pFun : ℝ → ℝ → ℝ} (hp : pQ.Mem S hs he pFun) :
    (Quad2.hornerF S hsI heI (W.collapseC_Quad2_with S L cPows) pQ).Mem S hs he
      (fun ts te => f (cFun ts te) (pFun ts te)) := by
  rcases hW with ⟨_, a, ha, hf⟩
  set qs := W.collapseC_Quad2_with S L cPows
  have hqs_len : qs.length = L + 1 := by simp [qs, WPolyI.collapseC_Quad2_with]
  have hqs_mem : ∀ j < qs.length, (qs.getD j Quad2.zero).Mem S hs he
      (fun ts te => ∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun ts te ^ i) := by
    intro j hj
    have hj' : j < L + 1 := by omega
    have hget : qs.getD j Quad2.zero = WPolyI.collapseRowC_Quad2 S L W cPows j := by
      simp only [qs, WPolyI.collapseC_Quad2_with, List.getD_eq_getElem?_getD]
      have hlen : j < ((List.range (L + 1)).map
          (fun j => WPolyI.collapseRowC_Quad2 S L W cPows j)).length := by simp [hj']
      rw [List.getElem?_eq_getElem hlen]; simp
    rw [hget]; unfold WPolyI.collapseRowC_Quad2
    have hgo := WPolyI.collapseRowC_Quad2_go_mem hS ha hcP (by omega) ((L - j) / 2) le_rfl
      Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
    simpa using hgo
  have hhor := Quad2.hornerF_mem hS hhs hhe hqs_mem hp
  convert hhor using 1
  ext ts te
  rw [hf (cFun ts te) (pFun ts te), hqs_len]
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if 2 * i + j.1 ≤ L then a i j.1 * (cFun ts te ^ i * pFun ts te ^ j.1) else 0)]
  conv_lhs =>
    arg 2; ext i
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * i + j ≤ L then a i j * (cFun ts te ^ i * pFun ts te ^ j) else 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjL : j ≤ L := by simp only [Finset.mem_range] at hj; omega
  rw [Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : (L - j) / 2 + 1 ≤ L / 2 + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : 2 * i + j ≤ L := by simp only [Finset.mem_range] at hi; omega
    simp only [hi', ↓reduceIte]; ring
  · intro i hi hni
    have hgt : ¬ (2 * i + j ≤ L) := by simp only [Finset.mem_range] at hi hni; omega
    simp only [hgt, ↓reduceIte]

/-! ### C.1. Free `ln(isoBase)` from Dyadic Roots & `Quad2` Isolated Ratio `isoKappaQuad2` -/

/-- Encloses `Real.log isoBase` directly from the `M`-th dyadic root `r_M = isoBase ^ (1 / 2^M)`
via `2^M (r_M - 1) / r_M ≤ ln(isoBase) ≤ 2^M (r_M - 1)`. -/
def lnIsoBaseI (S M : ℕ) (roots : List SInterval) : SInterval × Bool :=
  let rM := roots.getD M SInterval.zero
  if decide (0 < rM.lo) then
    let y := rM.sub (SInterval.ofInt S 1)
    let p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
    let loI := (y.divPosF S rM).smulInt p2
    let hiI := y.smulInt p2
    (⟨loI.lo, hiI.hi⟩, true)
  else (SInterval.zero, false)

theorem lnIsoBaseI_mem {S M : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hroots : checkDyadicRoots S M sqrt2I roots = true)
    (hok : (lnIsoBaseI S M roots).2 = true) :
    (lnIsoBaseI S M roots).1.Mem S (Real.log isoBase) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hc_pos : 0 < isoBase := lt_trans zero_lt_one one_lt_isoBase
  have hrM := checkDyadicRoots_mem hS h2 hroots M le_rfl
  set r : ℝ := isoBase ^ ((1 : ℝ) / (2 : ℝ) ^ M)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hc_pos _
  have hlogr : Real.log r = Real.log isoBase / (2 : ℝ) ^ M := by
    rw [Real.log_rpow hc_pos]; ring
  have hlog_eq : Real.log isoBase = (2 : ℝ) ^ M * Real.log r := by
    rw [hlogr]; field_simp
  unfold lnIsoBaseI at hok ⊢
  dsimp only at hok ⊢
  set rM := roots.getD M SInterval.zero
  split_ifs at hok ⊢ with hpos
  · have hrM_pos : 0 < rM.lo := decide_eq_true_eq.mp hpos
    have hy : (rM.sub (SInterval.ofInt S 1)).Mem S (r - 1) :=
      SInterval.mem_sub hrM (by simpa using SInterval.mem_ofInt hS 1)
    have hloM : (((rM.sub (SInterval.ofInt S 1)).divPosF S rM).smulInt ((2 ^ M : ℕ) : ℤ)).Mem S
        ((((2 ^ M : ℕ) : ℤ) : ℝ) * ((r - 1) / r)) :=
      SInterval.mem_smulInt _ (SInterval.mem_divPosF hS hy hrM hrM_pos)
    have hhiM : ((rM.sub (SInterval.ofInt S 1)).smulInt ((2 ^ M : ℕ) : ℤ)).Mem S
        ((((2 ^ M : ℕ) : ℤ) : ℝ) * (r - 1)) :=
      SInterval.mem_smulInt _ hy
    have hlo_ineq : (2 : ℝ) ^ M * ((r - 1) / r) ≤ Real.log isoBase := by
      rw [hlog_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := Real.one_sub_inv_le_log_of_pos hr_pos
      have heq : (r - 1) / r = 1 - r⁻¹ := by field_simp [hr_pos.ne']
      linarith
    have hhi_ineq : Real.log isoBase ≤ (2 : ℝ) ^ M * (r - 1) := by
      rw [hlog_eq]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos) (by positivity)
    push_cast at hloM hhiM
    exact ⟨le_trans hloM.1 hlo_ineq, le_trans hhi_ineq hhiM.2⟩

/-- `Quad2` enclosure of `(4 * rhoCoord (1/2)) ^ ((s0 + ts) - (e0 + te))` on
`(ts, te) ∈ [-hs, hs] × [-he, he]` via `isoBase^δ₀ * exp(ln(isoBase) * (te - ts))`. -/
def isoKappaQuad2 (S M : ℕ) (roots : List SInterval) (lnB : SInterval)
    (csLo csHi ceLo ceHi : ℤ) (DrC : ℕ) (hsC heC : SInterval) : Quad2 × Bool :=
  let d0Num := (ceLo + ceHi) - (csLo + csHi)
  let kap0 := isoKappaGenI S M roots 0 0 d0Num d0Num (2 * DrC)
  let uMax := lnB.mulF S (hsC.add heC)
  if kap0.2 && decide (0 ≤ lnB.lo) && decide (0 ≤ hsC.lo) && decide (0 ≤ heC.lo) &&
     decide (uMax.hi ≤ (S : ℤ)) then
    let u3 := (uMax.mulF S uMax).mulF S uMax
    let errB : SInterval := ⟨-u3.hi, u3.hi⟩
    let ln2 := lnB.mulF S lnB
    let ln2Half := ln2.divNat 2
    let expQ : Quad2 :=
      ⟨SInterval.ofInt S 1, lnB.neg, lnB, ln2Half, ln2.neg, ln2Half, errB⟩
    ((expQ.smulIF S kap0.1).strict fun r => r, true)
  else (Quad2.zero, false)

theorem isoKappaQuad2_mem {S M : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {lnB : SInterval} (hln : lnB.Mem S (Real.log isoBase))
    {csLo csHi ceLo ceHi : ℤ} {DrC : ℕ} (hDrC : 0 < DrC)
    {hsC heC : SInterval}
    (hhs : hsC.Mem S (((csHi - csLo : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)))
    (hhe : heC.Mem S (((ceHi - ceLo : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)))
    (hok : (isoKappaQuad2 S M roots lnB csLo csHi ceLo ceHi DrC hsC heC).2 = true) :
    let s0 : ℝ := ((csLo + csHi : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
    let e0 : ℝ := ((ceLo + ceHi : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
    let hs : ℝ := ((csHi - csLo : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
    let he : ℝ := ((ceHi - ceLo : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
    (isoKappaQuad2 S M roots lnB csLo csHi ceLo ceHi DrC hsC heC).1.Mem S hs he
      (fun ts te => (4 * rhoCoord (1 / 2)) ^ ((s0 + ts) - (e0 + te))) := by
  intro s0 e0 hs he
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hDr2 : 0 < 2 * DrC := by omega
  have hDr2R : (0 : ℝ) < ((2 * DrC : ℕ) : ℝ) := by exact_mod_cast hDr2
  have hc_pos : 0 < isoBase := lt_trans zero_lt_one one_lt_isoBase
  unfold isoKappaQuad2 at hok ⊢
  dsimp only at hok ⊢
  set d0Num := (ceLo + ceHi) - (csLo + csHi)
  set kap0 := isoKappaGenI S M roots 0 0 d0Num d0Num (2 * DrC)
  set uMax := lnB.mulF S (hsC.add heC)
  split_ifs at hok ⊢ with hcond
  · simp only [Quad2.strict_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hkap_ok, hln0⟩, hhs0⟩, hhe0⟩, hu1⟩
    set δ0 : ℝ := (d0Num : ℝ) / ((2 * DrC : ℕ) : ℝ)
    have hkap0 : kap0.1.Mem S (isoBase ^ δ0) := by
      have hm := isoKappaGenI_mem hS h2 hroots hDr2 hkap_ok
        (ds := 0) (de := δ0) (by simp) (by simp) le_rfl le_rfl
      have heq : (4 * rhoCoord (1 / 2)) ^ (0 - δ0) = isoBase ^ δ0 := by
        rw [isoBase_eq_inv, Real.inv_rpow four_rhoCoord_half_pos.le,
          ← Real.rpow_neg four_rhoCoord_half_pos.le]; congr 1; ring
      rwa [heq] at hm
    have hL_nn : 0 ≤ Real.log isoBase :=
      le_trans (div_nonneg (by exact_mod_cast hln0) hSR.le) hln.1
    have hhs_nn : 0 ≤ hs := le_trans (div_nonneg (by exact_mod_cast hhs0) hSR.le) hhs.1
    have hhe_nn : 0 ≤ he := le_trans (div_nonneg (by exact_mod_cast hhe0) hSR.le) hhe.1
    have huMaxM : uMax.Mem S (Real.log isoBase * (hs + he)) :=
      SInterval.mem_mulF hS hln (SInterval.mem_add hhs hhe)
    have hu3M : ((uMax.mulF S uMax).mulF S uMax).Mem S
        ((Real.log isoBase * (hs + he)) ^ 3) := by
      have h := SInterval.mem_mulF hS (SInterval.mem_mulF hS huMaxM huMaxM) huMaxM
      convert h using 1; ring
    have huMax_le1 : Real.log isoBase * (hs + he) ≤ 1 := by
      have h1 : (uMax.hi : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hSR).mpr (by exact_mod_cast hu1)
      exact le_trans huMaxM.2 h1
    have hln2M : (lnB.mulF S lnB).Mem S (Real.log isoBase ^ 2) := by
      have h := SInterval.mem_mulF hS hln hln; convert h using 1; ring
    have hln2Half := SInterval.mem_divNat hS hln2M (by decide : 0 < 2)
    have hexpQ : (⟨SInterval.ofInt S 1, lnB.neg, lnB, (lnB.mulF S lnB).divNat 2,
        (lnB.mulF S lnB).neg, (lnB.mulF S lnB).divNat 2,
        ⟨-((uMax.mulF S uMax).mulF S uMax).hi,
          ((uMax.mulF S uMax).mulF S uMax).hi⟩⟩ : Quad2).Mem S hs he
        (fun ts te => Real.exp (Real.log isoBase * (te - ts))) := by
      refine ⟨1, -Real.log isoBase, Real.log isoBase, Real.log isoBase ^ 2 / 2,
        -(Real.log isoBase ^ 2), Real.log isoBase ^ 2 / 2,
        by simpa using SInterval.mem_ofInt hS 1, SInterval.mem_neg hln, hln,
        by simpa using hln2Half, SInterval.mem_neg hln2M, by simpa using hln2Half,
        fun ts te hts0 hts1 hte0 hte1 => ?_⟩
      set u : ℝ := Real.log isoBase * (te - ts)
      have habs_diff : |te - ts| ≤ hs + he := by
        rw [abs_le]; constructor <;> linarith
      have habs_u : |u| ≤ Real.log isoBase * (hs + he) := by
        rw [abs_mul, abs_of_nonneg hL_nn]
        exact mul_le_mul_of_nonneg_left habs_diff hL_nn
      have hu_le1 : |u| ≤ 1 := le_trans habs_u huMax_le1
      have hbd := Real.exp_bound hu_le1 (n := 3) (by decide)
      have hsum3 : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) =
          1 + u + u ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum3] at hbd
      have hc_le : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ) ≤ 1 := by
        norm_num [Nat.factorial]
      have hbd1 : |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
        calc |Real.exp u - (1 + u + u ^ 2 / 2)|
            ≤ |u| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ)) := hbd
          _ ≤ |u| ^ 3 * 1 := mul_le_mul_of_nonneg_left hc_le (pow_nonneg (abs_nonneg u) 3)
          _ = |u| ^ 3 := mul_one _
      have hu3_le : |u| ^ 3 ≤ (((uMax.mulF S uMax).mulF S uMax).hi : ℝ) / (S : ℝ) :=
        le_trans (pow_le_pow_left₀ (abs_nonneg u) habs_u 3) hu3M.2
      have hrem_eq : Real.exp u - (1 + -Real.log isoBase * ts + Real.log isoBase * te +
          Real.log isoBase ^ 2 / 2 * ts ^ 2 + -(Real.log isoBase ^ 2) * (ts * te) +
          Real.log isoBase ^ 2 / 2 * te ^ 2) = Real.exp u - (1 + u + u ^ 2 / 2) := by
        dsimp only [u]; ring
      rw [hrem_eq]
      have hle_abs := abs_le.mp (le_trans hbd1 hu3_le)
      constructor
      · have : ((-((uMax.mulF S uMax).mulF S uMax).hi : ℤ) : ℝ) / (S : ℝ) =
            -((((uMax.mulF S uMax).mulF S uMax).hi : ℝ) / (S : ℝ)) := by push_cast; ring
        linarith
      · exact hle_abs.2
    have hprod := Quad2.mem_smulIF hS hkap0 hexpQ
    convert hprod using 1
    ext ts te
    have hbase_eq : (4 * rhoCoord (1 / 2)) ^ ((s0 + ts) - (e0 + te)) =
        isoBase ^ ((e0 + te) - (s0 + ts)) := by
      rw [isoBase_eq_inv, Real.inv_rpow four_rhoCoord_half_pos.le,
        ← Real.rpow_neg four_rhoCoord_half_pos.le]; congr 1; ring
    have hexp_eq : (e0 + te) - (s0 + ts) = δ0 + (te - ts) := by
      simp only [e0, s0, δ0, d0Num, Int.cast_sub, Int.cast_add]
      field_simp [hDr2R.ne']; ring
    rw [hbase_eq, hexp_eq, Real.rpow_add hc_pos, Real.rpow_def_of_pos hc_pos (te - ts)]

/-! ### C.2. `Quad2` Diagonal Radial ODE Evaluators (Even & Odd Reflection-Positive) -/

def diagODER0Quad2 (S : ℕ) (hsI heI : SInterval) (rQ twoC2 c4 : Quad2) : Quad2 :=
  let r1 := rQ.sub (Quad2.ofInt S 1)
  let r2 := rQ.sub (Quad2.ofInt S 2)
  let r3 := rQ.sub (Quad2.ofInt S 3)
  let r12 := r1.mulF S hsI heI r2
  let t1 := (rQ.mulF S hsI heI r3).mulF S hsI heI r12
  let t2 := twoC2.mulF S hsI heI r12
  ((t1.sub t2).add c4).strict fun r => r

private theorem diagODER0Quad2_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {rQ twoC2 c4 : Quad2} {rFun c2Fun c4Fun : ℝ → ℝ → ℝ}
    (hr : rQ.Mem S hs he rFun) (hc2 : twoC2.Mem S hs he (fun ts te => 2 * c2Fun ts te))
    (hc4 : c4.Mem S hs he c4Fun) :
    (diagODER0Quad2 S hsI heI rQ twoC2 c4).Mem S hs he
      (fun ts te => diagODER0 (rFun ts te) (c2Fun ts te) (c4Fun ts te)) := by
  unfold diagODER0Quad2; simp only [Quad2.strict_eq]
  have hr1 := Quad2.mem_sub hr (Quad2.mem_ofInt hS hs he 1)
  have hr2 := Quad2.mem_sub hr (Quad2.mem_ofInt hS hs he 2)
  have hr3 := Quad2.mem_sub hr (Quad2.mem_ofInt hS hs he 3)
  have hr12 := Quad2.mem_mulF hS hhs hhe hr1 hr2
  have ht1 := Quad2.mem_mulF hS hhs hhe (Quad2.mem_mulF hS hhs hhe hr hr3) hr12
  have ht2 := Quad2.mem_mulF hS hhs hhe hc2 hr12
  have hall := Quad2.mem_add (Quad2.mem_sub ht1 ht2) hc4
  convert hall using 1; ext ts te; unfold diagODER0; push_cast; ring

def diagODER2Quad2 (S : ℕ) (hsI heI : SInterval) (rQ twoC2 c4 : Quad2) : Quad2 :=
  let u := rQ.mulF S hsI heI (rQ.sub (Quad2.ofInt S 1))
  let t1 := (u.mulF S hsI heI (u.add (Quad2.ofInt S 2))).smulInt (-3)
  let t2 := twoC2.mulF S hsI heI ((u.smulInt 3).add (Quad2.ofInt S 2))
  let t3 := c4.smulInt 3
  ((t1.add t2).sub t3).strict fun r => r

private theorem diagODER2Quad2_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {rQ twoC2 c4 : Quad2} {rFun c2Fun c4Fun : ℝ → ℝ → ℝ}
    (hr : rQ.Mem S hs he rFun) (hc2 : twoC2.Mem S hs he (fun ts te => 2 * c2Fun ts te))
    (hc4 : c4.Mem S hs he c4Fun) :
    (diagODER2Quad2 S hsI heI rQ twoC2 c4).Mem S hs he
      (fun ts te => diagODER2 (rFun ts te) (c2Fun ts te) (c4Fun ts te)) := by
  unfold diagODER2Quad2; simp only [Quad2.strict_eq]
  have hu := Quad2.mem_mulF hS hhs hhe hr (Quad2.mem_sub hr (Quad2.mem_ofInt hS hs he 1))
  have ht1 := Quad2.mem_smulInt (-3) (Quad2.mem_mulF hS hhs hhe hu
    (Quad2.mem_add hu (Quad2.mem_ofInt hS hs he 2)))
  have ht2 := Quad2.mem_mulF hS hhs hhe hc2
    (Quad2.mem_add (Quad2.mem_smulInt 3 hu) (Quad2.mem_ofInt hS hs he 2))
  have ht3 := Quad2.mem_smulInt 3 hc4
  have hall := Quad2.mem_sub (Quad2.mem_add ht1 ht2) ht3
  convert hall using 1; ext ts te; unfold diagODER2; push_cast; ring

def diagODEPivotQuad2 (S : ℕ) (hsI heI : SInterval) (ΔQ : Quad2) (ℓ n : ℕ) : Quad2 :=
  let f2 := (ΔQ.smulInt 2).add (Quad2.ofInt S ((n : ℤ) - 3))
  let f3 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - (ℓ : ℤ) - 2))
  let f4 := ΔQ.add (Quad2.ofInt S ((n : ℤ) + (ℓ : ℤ) - 1))
  (((f2.mulF S hsI heI f3).mulF S hsI heI f4).smulInt (n : ℤ)).strict fun r => r

private theorem diagODEPivotQuad2_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ : Quad2} {ΔFun : ℝ → ℝ → ℝ} (hΔ : ΔQ.Mem S hs he ΔFun) (ℓ n : ℕ) :
    (diagODEPivotQuad2 S hsI heI ΔQ ℓ n).Mem S hs he
      (fun ts te => diagODER0 (ΔFun ts te + (n : ℝ))
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ)) := by
  unfold diagODEPivotQuad2; simp only [Quad2.strict_eq]
  have hf2 := Quad2.mem_add (Quad2.mem_smulInt 2 hΔ) (Quad2.mem_ofInt hS hs he ((n : ℤ) - 3))
  have hf3 := Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) - (ℓ : ℤ) - 2))
  have hf4 := Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) + (ℓ : ℤ) - 1))
  have hall := Quad2.mem_smulInt (n : ℤ)
    (Quad2.mem_mulF hS hhs hhe (Quad2.mem_mulF hS hhs hhe hf2 hf3) hf4)
  convert hall using 1; ext ts te
  rw [diagODER0_eq_pivot]; push_cast; ring

/-- Recursive `O(K)` 3-term even diagonal ODE solver in `Quad2`. -/
def evenDiagODECoeffsQuad2_go (S : ℕ) (hsI heI : SInterval) (ΔQ twoC2 c4 : Quad2)
    (ℓ K' : ℕ) : ℕ → List Quad2 → List Quad2 × Bool
  | 0, acc => (acc.reverse, true)
  | rem' + 1, acc =>
    let cur := K' - rem'
    let n := 2 * cur
    let r1 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))
    let t1 := (diagODER2Quad2 S hsI heI r1 twoC2 c4).mulF S hsI heI (acc.getD 0 Quad2.zero)
    let t2 := if 2 ≤ cur then
        (diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).neg twoC2 c4).neg.mulF
          S hsI heI (acc.getD 1 Quad2.zero)
      else Quad2.zero
    let t3 := if 3 ≤ cur then
        (diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).neg twoC2 c4).neg.mulF
          S hsI heI (acc.getD 2 Quad2.zero)
      else Quad2.zero
    let rhs := (t1.add t2).add t3
    let piv := diagODEPivotQuad2 S hsI heI ΔQ ℓ n
    match rhs.neg.divF S hsI heI piv with
    | (cn, ok) =>
      if ok then cn.strict fun cn =>
        evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 ℓ K' rem' (cn :: acc)
      else ([], false)

def evenDiagODECoeffsQuad2 (S : ℕ) (hsI heI : SInterval) (ΔQ twoC2 c4 : Quad2)
    (ℓ K : ℕ) : List Quad2 × Bool :=
  match K with
  | 0 => ([], true)
  | K' + 1 => evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 ℓ K' K' [Quad2.ofInt S 1]

private theorem evenDiagODECoeffsQuad2_go_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 c4 : Quad2} {ΔFun : ℝ → ℝ → ℝ} (ℓ K' : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) ℓ))
    (hc4 : c4.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) ℓ)) :
    ∀ (rem : ℕ), rem ≤ K' → ∀ (acc : List Quad2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i Quad2.zero).Mem S hs he
        (fun ts te => evenDiagODECoeff (ΔFun ts te) ℓ (K' - rem - i))) →
      (evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 ℓ K' rem acc).2 = true →
      (evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 ℓ K' rem acc).1.length = K' + 1 ∧
      ∀ k ≤ K', ((evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 ℓ K' rem acc).1.getD k
        Quad2.zero).Mem S hs he (fun ts te => evenDiagODECoeff (ΔFun ts te) ℓ k) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc hlen hmem _
    unfold evenDiagODECoeffsQuad2_go
    have hlen' : acc.length = K' + 1 := by omega
    refine ⟨by simp [hlen'], fun k hk => ?_⟩
    have hget : acc.reverse.getD k Quad2.zero = acc.getD (K' - k) Quad2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen']; omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.getElem_reverse, hlen', Nat.add_sub_cancel]
    rw [hget]
    have hm := hmem (K' - k) (by omega)
    have hid : K' - 0 - (K' - k) = k := by omega
    rwa [hid] at hm
  | succ rem ih =>
    intro hrem acc hlen hmem hok
    unfold evenDiagODECoeffsQuad2_go at hok ⊢
    dsimp only at hok ⊢
    set cur := K' - rem
    set n := 2 * cur
    have hcur_pos : 1 ≤ cur := by omega
    have hsh : ∀ k : ℤ, (ΔQ.add (Quad2.ofInt S ((n : ℤ) - k))).Mem S hs he
        (fun ts te => ΔFun ts te + 2 * (cur : ℝ) - (k : ℝ)) := fun k => by
      have hm := Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) - k))
      convert hm using 1; ext ts te; simp only [n]; push_cast; ring
    have ht1 : ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))) twoC2 c4).mulF
        S hsI heI (acc.getD 0 Quad2.zero)).Mem S hs he
        (fun ts te => diagODER2 (ΔFun ts te + 2 * (cur : ℝ) - 2)
          (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) *
          evenDiagODECoeff (ΔFun ts te) ℓ (cur - 1)) := by
      have h0 := hmem 0 (by omega)
      have hid : K' - (rem + 1) - 0 = cur - 1 := by omega
      rw [hid] at h0
      exact Quad2.mem_mulF hS hhs hhe (diagODER2Quad2_mem hS hhs hhe (hsh 2) hc2 hc4) h0
    have ht2 : (if 2 ≤ cur then
        (diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).neg twoC2 c4).neg.mulF
          S hsI heI (acc.getD 1 Quad2.zero) else Quad2.zero).Mem S hs he
        (fun ts te => if 2 ≤ cur then diagODER4 (ΔFun ts te + 2 * (cur : ℝ) - 4)
          (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) *
          evenDiagODECoeff (ΔFun ts te) ℓ (cur - 2) else 0) := by
      split_ifs with h2
      · have h1 := hmem 1 (by omega)
        have hid : K' - (rem + 1) - 1 = cur - 2 := by omega
        rw [hid] at h1
        have hm := Quad2.mem_mulF hS hhs hhe
          (Quad2.mem_neg (diagODER2Quad2_mem hS hhs hhe (Quad2.mem_neg (hsh 4)) hc2 hc4)) h1
        convert hm using 1; ext ts te; unfold diagODER4; rfl
      · exact Quad2.mem_zero S hs he
    have ht3 : (if 3 ≤ cur then
        (diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).neg twoC2 c4).neg.mulF
          S hsI heI (acc.getD 2 Quad2.zero) else Quad2.zero).Mem S hs he
        (fun ts te => if 3 ≤ cur then diagODER6 (ΔFun ts te + 2 * (cur : ℝ) - 6)
          (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) *
          evenDiagODECoeff (ΔFun ts te) ℓ (cur - 3) else 0) := by
      split_ifs with h3
      · have h2 := hmem 2 (by omega)
        have hid : K' - (rem + 1) - 2 = cur - 3 := by omega
        rw [hid] at h2
        have hm := Quad2.mem_mulF hS hhs hhe
          (Quad2.mem_neg (diagODER0Quad2_mem hS hhs hhe (Quad2.mem_neg (hsh 6)) hc2 hc4)) h2
        convert hm using 1; ext ts te; unfold diagODER6; rfl
      · exact Quad2.mem_zero S hs he
    have hrhs := Quad2.mem_add (Quad2.mem_add ht1 ht2) ht3
    have hpiv := diagODEPivotQuad2_mem hS hhs hhe hΔ ℓ n
    set rhsQ := ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))) twoC2 c4).mulF
        S hsI heI (acc.getD 0 Quad2.zero)).add
        (if 2 ≤ cur then
          (diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).neg twoC2 c4).neg.mulF
            S hsI heI (acc.getD 1 Quad2.zero) else Quad2.zero) |>.add
        (if 3 ≤ cur then
          (diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).neg twoC2 c4).neg.mulF
            S hsI heI (acc.getD 2 Quad2.zero) else Quad2.zero)
    set pivQ := diagODEPivotQuad2 S hsI heI ΔQ ℓ n
    have hdiv_ok : (rhsQ.neg.divF S hsI heI pivQ).2 = true := by
      cases h : rhsQ.neg.divF S hsI heI pivQ with
      | mk cn ok =>
        rw [h] at hok; cases ok
        · simp at hok
        · rfl
    have hcn_raw := Quad2.mem_divF hS hhs hhe (Quad2.mem_neg hrhs) hpiv hdiv_ok
    have hcn : (rhsQ.neg.divF S hsI heI pivQ).1.Mem S hs he
        (fun ts te => evenDiagODECoeff (ΔFun ts te) ℓ cur) := by
      convert hcn_raw using 1; ext ts te
      obtain ⟨m, hm⟩ : ∃ m, cur = m + 1 := ⟨cur - 1, by omega⟩
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 1 - 2 = m - 1 := by omega
      have h3 : m + 1 - 3 = m - 2 := by omega
      have hnR : (n : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by
        simp only [n, hm]; push_cast; ring
      rw [hnR, hm]
      conv_lhs => rw [evenDiagODECoeff]
      simp only [h1, h2, h3]
    cases hd : rhsQ.neg.divF S hsI heI pivQ with
    | mk cn ok =>
      rw [hd] at hdiv_ok hcn hok; dsimp only at hdiv_ok hcn; subst hdiv_ok
      simp only [↓reduceIte, Quad2.strict_eq] at hok ⊢
      refine ih (by omega) (cn :: acc) (by simp [hlen]; omega) ?_ hok
      intro i hi
      cases i with
      | zero => simpa [cur] using hcn
      | succ j =>
        have hj := hmem j (by simp at hi; omega)
        have hid : K' - (rem + 1) - j = K' - rem - (j + 1) := by omega
        rw [hid] at hj; simpa using hj

theorem evenDiagODECoeffsQuad2_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 c4 : Quad2} {ΔFun : ℝ → ℝ → ℝ} (ℓ K : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) ℓ))
    (hc4 : c4.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) ℓ))
    (hok : (evenDiagODECoeffsQuad2 S hsI heI ΔQ twoC2 c4 ℓ K).2 = true) :
    ∀ k < K, ((evenDiagODECoeffsQuad2 S hsI heI ΔQ twoC2 c4 ℓ K).1.getD k Quad2.zero).Mem S hs he
      (fun ts te => evenDiagODECoeff (ΔFun ts te) ℓ k) := by
  unfold evenDiagODECoeffsQuad2 at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K' =>
    have h0 : ∀ i < ([Quad2.ofInt S 1] : List Quad2).length,
        (([Quad2.ofInt S 1] : List Quad2).getD i Quad2.zero).Mem S hs he
          (fun ts te => evenDiagODECoeff (ΔFun ts te) ℓ (K' - K' - i)) := by
      intro i hi; have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa [evenDiagODECoeff] using Quad2.mem_ofInt hS hs he 1
    have hres := evenDiagODECoeffsQuad2_go_mem hS hhs hhe ℓ K' hΔ hc2 hc4 K' le_rfl
      [Quad2.ofInt S 1] (by simp) h0 hok
    intro k hk; exact hres.2 k (by omega)

/-- 7-term odd reflection-positive diagonal ODE RHS in `Quad2` (supports varying `P(ts, te)`!). -/
def oddRpDiagODERHSQuad2 (S : ℕ) (hsI heI : SInterval) (ΔQ twoC2 c4 PQ : Quad2)
    (n : ℕ) (acc : List Quad2) : Quad2 :=
  let r1 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - 1))
  let r1m1 := r1.sub (Quad2.ofInt S 1)
  let t1 := ((diagODER0Quad2 S hsI heI r1 twoC2 c4).neg.add
    ((PQ.smulInt 16).mulF S hsI heI (r1m1.mulF S hsI heI r1m1))).mulF S hsI heI
    (acc.getD 0 Quad2.zero)
  let t2 := if 2 ≤ n then
      let r2 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))
      ((diagODER2Quad2 S hsI heI r2 twoC2 c4).add
        ((PQ.smulInt 16).mulF S hsI heI ((r2.mulF S hsI heI r2).sub (Quad2.ofInt S 1)))).mulF
        S hsI heI (acc.getD 1 Quad2.zero)
    else Quad2.zero
  let t3 := if 3 ≤ n then
      let r3 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3))
      let q3 := ((r3.mulF S hsI heI r3).sub r3).add (Quad2.ofInt S 2)
      ((diagODER2Quad2 S hsI heI r3 twoC2 c4).neg.sub
        ((PQ.smulInt 32).mulF S hsI heI q3)).mulF S hsI heI (acc.getD 2 Quad2.zero)
    else Quad2.zero
  let t4 := if 4 ≤ n then
      let r4 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))
      let q4 := ((r4.mulF S hsI heI r4).add r4).add (Quad2.ofInt S 2)
      ((diagODER2Quad2 S hsI heI r4.neg twoC2 c4).neg.sub
        ((PQ.smulInt 32).mulF S hsI heI q4)).mulF S hsI heI (acc.getD 3 Quad2.zero)
    else Quad2.zero
  let t5 := if 5 ≤ n then
      let r5 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - 5))
      ((diagODER2Quad2 S hsI heI r5.neg twoC2 c4).add
        ((PQ.smulInt 16).mulF S hsI heI ((r5.mulF S hsI heI r5).sub (Quad2.ofInt S 1)))).mulF
        S hsI heI (acc.getD 4 Quad2.zero)
    else Quad2.zero
  let t6 := if 6 ≤ n then
      let r6 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))
      let r6p1 := r6.add (Quad2.ofInt S 1)
      ((diagODER0Quad2 S hsI heI r6.neg twoC2 c4).neg.add
        ((PQ.smulInt 16).mulF S hsI heI (r6p1.mulF S hsI heI r6p1))).mulF S hsI heI
        (acc.getD 5 Quad2.zero)
    else Quad2.zero
  let t7 := if 7 ≤ n then
      let r7 := ΔQ.add (Quad2.ofInt S ((n : ℤ) - 7))
      (diagODER0Quad2 S hsI heI r7.neg twoC2 c4).mulF S hsI heI (acc.getD 6 Quad2.zero)
    else Quad2.zero
  ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).strict fun r => r

private theorem oddRpDiagODERHSQuad2_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 c4 PQ : Quad2} {ΔFun PFun : ℝ → ℝ → ℝ} {ℓ n : ℕ} (hn : 1 ≤ n)
    {acc : List Quad2} {cFun : ℝ → ℝ → ℕ → ℝ}
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) ℓ))
    (hc4 : c4.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) ℓ))
    (hP : PQ.Mem S hs he PFun)
    (hacc : ∀ i < 7, i < n →
      (acc.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te (n - 1 - i))) :
    (oddRpDiagODERHSQuad2 S hsI heI ΔQ twoC2 c4 PQ n acc).Mem S hs he
      (fun ts te => oddRpDiagODERHS (ΔFun ts te) ℓ (PFun ts te) (cFun ts te) n) := by
  unfold oddRpDiagODERHSQuad2 oddRpDiagODERHS oddRpDiagODERHSFrom
  simp only [Quad2.strict_eq]
  have hsh : ∀ k : ℤ, (ΔQ.add (Quad2.ofInt S ((n : ℤ) - k))).Mem S hs he
      (fun ts te => ΔFun ts te + (n : ℝ) - (k : ℝ)) := fun k => by
    have hm := Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) - k))
    convert hm using 1; ext ts te; push_cast; ring
  have hshNeg : ∀ k : ℤ, (ΔQ.add (Quad2.ofInt S ((n : ℤ) - k))).neg.Mem S hs he
      (fun ts te => -(ΔFun ts te + (n : ℝ) - (k : ℝ))) := fun k => Quad2.mem_neg (hsh k)
  have ht1 : (((diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 1))) twoC2 c4).neg.add
      ((PQ.smulInt 16).mulF S hsI heI
        (((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 1))).sub (Quad2.ofInt S 1)).mulF S hsI heI
          ((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 1))).sub (Quad2.ofInt S 1))))).mulF S hsI heI
      (acc.getD 0 Quad2.zero)).Mem S hs he
      (fun ts te => (-diagODER0 (ΔFun ts te + (n : ℝ) - 1) (diagODEC2 (ΔFun ts te) ℓ)
        (diagODEC4 (ΔFun ts te) ℓ) +
        16 * PFun ts te * (ΔFun ts te + (n : ℝ) - 1 - 1) ^ 2) * cFun ts te (n - 1)) := by
    have hr1 := hsh 1
    have hr1m1 := Quad2.mem_sub hr1 (Quad2.mem_ofInt hS hs he 1)
    have hc := Quad2.mem_add (Quad2.mem_neg (diagODER0Quad2_mem hS hhs hhe hr1 hc2 hc4))
      (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 16 hP)
        (Quad2.mem_mulF hS hhs hhe hr1m1 hr1m1))
    have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 0 (by omega) (by omega))
    convert hm using 1; ext ts te; simp only [Nat.sub_zero]; push_cast; ring
  have ht2 : (if 2 ≤ n then
      ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))) twoC2 c4).add
        ((PQ.smulInt 16).mulF S hsI heI
          (((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))).mulF S hsI heI
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2)))).sub (Quad2.ofInt S 1)))).mulF S hsI heI
        (acc.getD 1 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 2 ≤ n then (diagODER2 (ΔFun ts te + (n : ℝ) - 2)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) +
        16 * PFun ts te * ((ΔFun ts te + (n : ℝ) - 2) ^ 2 - 1)) * cFun ts te (n - 2)
        else 0) := by
    split_ifs with h2
    · have hr2 := hsh 2
      have hsq := Quad2.mem_sub (Quad2.mem_mulF hS hhs hhe hr2 hr2) (Quad2.mem_ofInt hS hs he 1)
      have hc := Quad2.mem_add (diagODER2Quad2_mem hS hhs hhe hr2 hc2 hc4)
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 16 hP) hsq)
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 1 (by omega) (by omega))
      convert hm using 1; ext ts te; rw [show n - 1 - 1 = n - 2 by omega]; push_cast; ring
    · exact Quad2.mem_zero S hs he
  have ht3 : (if 3 ≤ n then
      ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3))) twoC2 c4).neg.sub
        ((PQ.smulInt 32).mulF S hsI heI
          ((((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3))).mulF S hsI heI
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3)))).sub
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3)))).add (Quad2.ofInt S 2)))).mulF S hsI heI
        (acc.getD 2 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 3 ≤ n then (-diagODER2 (ΔFun ts te + (n : ℝ) - 3)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) -
        32 * PFun ts te * ((ΔFun ts te + (n : ℝ) - 3) ^ 2 - (ΔFun ts te + (n : ℝ) - 3) + 2)) *
        cFun ts te (n - 3) else 0) := by
    split_ifs with h3
    · have hr3 := hsh 3
      have hq3 := Quad2.mem_add (Quad2.mem_sub (Quad2.mem_mulF hS hhs hhe hr3 hr3) hr3)
        (Quad2.mem_ofInt hS hs he 2)
      have hc := Quad2.mem_sub (Quad2.mem_neg (diagODER2Quad2_mem hS hhs hhe hr3 hc2 hc4))
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 32 hP) hq3)
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 2 (by omega) (by omega))
      convert hm using 1; ext ts te; rw [show n - 1 - 2 = n - 3 by omega]; push_cast; ring
    · exact Quad2.mem_zero S hs he
  have ht4 : (if 4 ≤ n then
      ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).neg twoC2 c4).neg.sub
        ((PQ.smulInt 32).mulF S hsI heI
          ((((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).mulF S hsI heI
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4)))).add
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4)))).add (Quad2.ofInt S 2)))).mulF S hsI heI
        (acc.getD 3 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 4 ≤ n then (diagODER4 (ΔFun ts te + (n : ℝ) - 4)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) -
        32 * PFun ts te * ((ΔFun ts te + (n : ℝ) - 4) ^ 2 + (ΔFun ts te + (n : ℝ) - 4) + 2)) *
        cFun ts te (n - 4) else 0) := by
    split_ifs with h4
    · have hr4 := hsh 4; have hr4n := hshNeg 4
      have hq4 := Quad2.mem_add (Quad2.mem_add (Quad2.mem_mulF hS hhs hhe hr4 hr4) hr4)
        (Quad2.mem_ofInt hS hs he 2)
      have hc := Quad2.mem_sub (Quad2.mem_neg (diagODER2Quad2_mem hS hhs hhe hr4n hc2 hc4))
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 32 hP) hq4)
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 3 (by omega) (by omega))
      convert hm using 1; ext ts te
      rw [show n - 1 - 3 = n - 4 by omega]; unfold diagODER4; push_cast; ring
    · exact Quad2.mem_zero S hs he
  have ht5 : (if 5 ≤ n then
      ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 5))).neg twoC2 c4).add
        ((PQ.smulInt 16).mulF S hsI heI
          (((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 5))).mulF S hsI heI
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 5)))).sub (Quad2.ofInt S 1)))).mulF S hsI heI
        (acc.getD 4 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 5 ≤ n then (-diagODER4 (ΔFun ts te + (n : ℝ) - 5)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) +
        16 * PFun ts te * ((ΔFun ts te + (n : ℝ) - 5) ^ 2 - 1)) * cFun ts te (n - 5)
        else 0) := by
    split_ifs with h5
    · have hr5 := hsh 5; have hr5n := hshNeg 5
      have hsq := Quad2.mem_sub (Quad2.mem_mulF hS hhs hhe hr5 hr5) (Quad2.mem_ofInt hS hs he 1)
      have hc := Quad2.mem_add (diagODER2Quad2_mem hS hhs hhe hr5n hc2 hc4)
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 16 hP) hsq)
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 4 (by omega) (by omega))
      convert hm using 1; ext ts te
      rw [show n - 1 - 4 = n - 5 by omega]; unfold diagODER4; push_cast; ring
    · exact Quad2.mem_zero S hs he
  have ht6 : (if 6 ≤ n then
      ((diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).neg twoC2 c4).neg.add
        ((PQ.smulInt 16).mulF S hsI heI
          (((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).add (Quad2.ofInt S 1)).mulF S hsI heI
            ((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).add (Quad2.ofInt S 1))))).mulF S hsI heI
        (acc.getD 5 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 6 ≤ n then (diagODER6 (ΔFun ts te + (n : ℝ) - 6)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) +
        16 * PFun ts te * (ΔFun ts te + (n : ℝ) - 6 + 1) ^ 2) * cFun ts te (n - 6)
        else 0) := by
    split_ifs with h6
    · have hr6 := hsh 6; have hr6n := hshNeg 6
      have hr6p1 := Quad2.mem_add hr6 (Quad2.mem_ofInt hS hs he 1)
      have hc := Quad2.mem_add (Quad2.mem_neg (diagODER0Quad2_mem hS hhs hhe hr6n hc2 hc4))
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 16 hP)
          (Quad2.mem_mulF hS hhs hhe hr6p1 hr6p1))
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 5 (by omega) (by omega))
      convert hm using 1; ext ts te
      rw [show n - 1 - 5 = n - 6 by omega]; unfold diagODER6; push_cast; ring
    · exact Quad2.mem_zero S hs he
  have ht7 : (if 7 ≤ n then
      (diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 7))).neg twoC2 c4).mulF S hsI heI
        (acc.getD 6 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 7 ≤ n then (-diagODER6 (ΔFun ts te + (n : ℝ) - 7)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ)) * cFun ts te (n - 7)
        else 0) := by
    split_ifs with h7
    · have hr7n := hshNeg 7
      have hm := Quad2.mem_mulF hS hhs hhe (diagODER0Quad2_mem hS hhs hhe hr7n hc2 hc4)
        (hacc 6 (by omega) (by omega))
      convert hm using 1; ext ts te
      rw [show n - 1 - 6 = n - 7 by omega]; unfold diagODER6; push_cast; ring
    · exact Quad2.mem_zero S hs he
  exact Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_add
    (Quad2.mem_add ht1 ht2) ht3) ht4) ht5) ht6) ht7

def oddRpDiagODECoeffsQuad2_go (S : ℕ) (hsI heI : SInterval) (ΔQ twoC2 c4 PQ : Quad2)
    (ℓ K' : ℕ) : ℕ → List Quad2 → List Quad2 × Bool
  | 0, acc => (acc.reverse, true)
  | rem' + 1, acc =>
    let n := K' - rem'
    let rhs := oddRpDiagODERHSQuad2 S hsI heI ΔQ twoC2 c4 PQ n acc
    let piv := diagODEPivotQuad2 S hsI heI ΔQ ℓ n
    match rhs.neg.divF S hsI heI piv with
    | (cn, ok) =>
      if ok then cn.strict fun cn =>
        oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 PQ ℓ K' rem' (cn :: acc)
      else ([], false)

def oddRpDiagODECoeffsQuad2 (S : ℕ) (hsI heI : SInterval) (ΔQ twoC2 c4 PQ : Quad2)
    (ℓ K : ℕ) : List Quad2 × Bool :=
  match K with
  | 0 => ([], true)
  | K' + 1 => oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 PQ ℓ K' K' [Quad2.ofInt S 1]

private theorem oddRpDiagODECoeffsQuad2_go_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 c4 PQ : Quad2} {ΔFun δFun : ℝ → ℝ → ℝ} (ℓ K' : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) ℓ))
    (hc4 : c4.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) ℓ))
    (hP : PQ.Mem S hs he (fun ts te => -(δFun ts te ^ 2 / 4))) :
    ∀ (rem : ℕ), rem ≤ K' → ∀ (acc : List Quad2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i Quad2.zero).Mem S hs he
        (fun ts te => oddRpDiagODECoeff (ΔFun ts te) ℓ (δFun ts te) (K' - rem - i))) →
      (oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 PQ ℓ K' rem acc).2 = true →
      (oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 PQ ℓ K' rem acc).1.length = K' + 1 ∧
      ∀ k ≤ K', ((oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 c4 PQ ℓ K' rem acc).1.getD k
        Quad2.zero).Mem S hs he (fun ts te => oddRpDiagODECoeff (ΔFun ts te) ℓ (δFun ts te) k) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc hlen hmem _
    unfold oddRpDiagODECoeffsQuad2_go
    have hlen' : acc.length = K' + 1 := by omega
    refine ⟨by simp [hlen'], fun k hk => ?_⟩
    have hget : acc.reverse.getD k Quad2.zero = acc.getD (K' - k) Quad2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen']; omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.getElem_reverse, hlen', Nat.add_sub_cancel]
    rw [hget]
    have hm := hmem (K' - k) (by omega)
    have hid : K' - 0 - (K' - k) = k := by omega
    rwa [hid] at hm
  | succ rem ih =>
    intro hrem acc hlen hmem hok
    unfold oddRpDiagODECoeffsQuad2_go at hok ⊢
    dsimp only at hok ⊢
    set n := K' - rem
    have hn_pos : 1 ≤ n := by omega
    set rhs := oddRpDiagODERHSQuad2 S hsI heI ΔQ twoC2 c4 PQ n acc
    set piv := diagODEPivotQuad2 S hsI heI ΔQ ℓ n
    have hdiv_ok : (rhs.neg.divF S hsI heI piv).2 = true := by
      cases h : rhs.neg.divF S hsI heI piv with
      | mk cn ok =>
        rw [h] at hok; cases ok
        · simp at hok
        · rfl
    have hacc_pre : ∀ i < 7, i < n →
        (acc.getD i Quad2.zero).Mem S hs he
          (fun ts te => oddRpDiagODECoeff (ΔFun ts te) ℓ (δFun ts te) (n - 1 - i)) := by
      intro i _ hin
      have hm := hmem i (by omega)
      have hid : K' - (rem + 1) - i = n - 1 - i := by omega
      rwa [hid] at hm
    have hrhs := oddRpDiagODERHSQuad2_mem hS hhs hhe hn_pos hΔ hc2 hc4 hP hacc_pre
    have hpiv := diagODEPivotQuad2_mem hS hhs hhe hΔ ℓ n
    have hcn_raw := Quad2.mem_divF hS hhs hhe (Quad2.mem_neg hrhs) hpiv hdiv_ok
    have hcn : (rhs.neg.divF S hsI heI piv).1.Mem S hs he
        (fun ts te => oddRpDiagODECoeff (ΔFun ts te) ℓ (δFun ts te) n) := by
      convert hcn_raw using 1; ext ts te
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm]; exact oddRpDiagODECoeff_succ (ΔFun ts te) ℓ (δFun ts te) m
    cases hd : rhs.neg.divF S hsI heI piv with
    | mk cn ok =>
      rw [hd] at hdiv_ok hcn hok; dsimp only at hdiv_ok hcn; subst hdiv_ok
      simp only [↓reduceIte, Quad2.strict_eq] at hok ⊢
      refine ih (by omega) (cn :: acc) (by simp [hlen]; omega) ?_ hok
      intro i hi
      cases i with
      | zero => simpa [n] using hcn
      | succ j =>
        have hj := hmem j (by simp at hi; omega)
        have hid : K' - (rem + 1) - j = K' - rem - (j + 1) := by omega
        rw [hid] at hj; simpa using hj

theorem oddRpDiagODECoeffsQuad2_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 c4 PQ : Quad2} {ΔFun δFun : ℝ → ℝ → ℝ} (ℓ K : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) ℓ))
    (hc4 : c4.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) ℓ))
    (hP : PQ.Mem S hs he (fun ts te => -(δFun ts te ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsQuad2 S hsI heI ΔQ twoC2 c4 PQ ℓ K).2 = true) :
    ∀ k < K, ((oddRpDiagODECoeffsQuad2 S hsI heI ΔQ twoC2 c4 PQ ℓ K).1.getD k Quad2.zero).Mem
      S hs he (fun ts te => oddRpDiagODECoeff (ΔFun ts te) ℓ (δFun ts te) k) := by
  unfold oddRpDiagODECoeffsQuad2 at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K' =>
    have h0 : ∀ i < ([Quad2.ofInt S 1] : List Quad2).length,
        (([Quad2.ofInt S 1] : List Quad2).getD i Quad2.zero).Mem S hs he
          (fun ts te => oddRpDiagODECoeff (ΔFun ts te) ℓ (δFun ts te) (K' - K' - i)) := by
      intro i hi; have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa [oddRpDiagODECoeff] using Quad2.mem_ofInt hS hs he 1
    have hres := oddRpDiagODECoeffsQuad2_go_mem hS hhs hhe ℓ K' hΔ hc2 hc4 hP K' le_rfl
      [Quad2.ofInt S 1] (by simp) h0 hok
    intro k hk; exact hres.2 k (by omega)

/-! ### C.3. `Quad2` Radial-Head Evaluators & Isolated `2 × 2` Subgrid Certifier -/

/-- Evaluates `∑_{k < K} c_k * ρ^{2k} * W(C, Δ + 2k)` in `Quad2`. -/
def evalWPolyQuad2Head_go (S : ℕ) (hsI heI : SInterval) (dQ : Quad2)
    (qs : List Quad2) (rho2Pows : List SInterval) (csQ : List Quad2) :
    ℕ → Quad2 → Quad2
  | 0, acc => acc
  | k + 1, acc =>
    let w := (csQ.getD k Quad2.zero).smulIF S (rho2Pows.getD k SInterval.zero)
    let pQ := dQ.add (Quad2.ofInt S ((2 * k : ℕ) : ℤ))
    let term := w.mulF S hsI heI (Quad2.hornerF S hsI heI qs pQ)
    (acc.add term).strict fun a => evalWPolyQuad2Head_go S hsI heI dQ qs rho2Pows csQ k a

private theorem evalWPolyQuad2Head_go_mem {S L : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {dQ : Quad2} {dFun : ℝ → ℝ → ℝ} (hd : dQ.Mem S hs he dFun)
    {W : WPolyI} {f : ℝ → ℝ → ℝ} (hW : WPolyEncloses S L W f)
    {cPows : List Quad2} {cFun : ℝ → ℝ → ℝ}
    (hcP : ∀ i ≤ L / 2, (cPows.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te ^ i))
    {rho2Pows : List SInterval} {r2 : ℝ}
    (hr2 : ∀ k, k < rho2Pows.length → (rho2Pows.getD k SInterval.zero).Mem S (r2 ^ k))
    {csQ : List Quad2} {cSeq : ℝ → ℝ → ℕ → ℝ} :
    ∀ (K : ℕ), K ≤ rho2Pows.length →
      (∀ k < K, (csQ.getD k Quad2.zero).Mem S hs he (fun ts te => cSeq ts te k)) →
      ∀ (acc : Quad2) (aFun : ℝ → ℝ → ℝ), acc.Mem S hs he aFun →
      (evalWPolyQuad2Head_go S hsI heI dQ (W.collapseC_Quad2_with S L cPows) rho2Pows csQ K acc).Mem
        S hs he (fun ts te => aFun ts te + ∑ k ∈ Finset.range K,
          cSeq ts te k * r2 ^ k * f (cFun ts te) (dFun ts te + 2 * (k : ℝ))) := by
  intro K
  induction K with
  | zero =>
    intro _ _ acc aFun hacc
    simpa [evalWPolyQuad2Head_go] using hacc
  | succ K ih =>
    intro hK hcs acc aFun hacc
    unfold evalWPolyQuad2Head_go; simp only [Quad2.strict_eq]
    have hw : ((csQ.getD K Quad2.zero).smulIF S (rho2Pows.getD K SInterval.zero)).Mem S hs he
        (fun ts te => cSeq ts te K * r2 ^ K) := by
      have hm := Quad2.mem_smulIF hS (hr2 K (by omega)) (hcs K (Nat.lt_succ_self K))
      convert hm using 1; ext ts te; ring
    have hpQ : (dQ.add (Quad2.ofInt S ((2 * K : ℕ) : ℤ))).Mem S hs he
        (fun ts te => dFun ts te + 2 * (K : ℝ)) := by
      have hm := Quad2.mem_add hd (Quad2.mem_ofInt hS hs he ((2 * K : ℕ) : ℤ))
      convert hm using 1; ext ts te; push_cast; ring
    have hval := hW.evalCollapsed_quad2_mem hS hhs hhe hcP hpQ
    have hterm := Quad2.mem_mulF hS hhs hhe hw hval
    have hrec := ih (by omega) (fun k hk => hcs k (by omega)) _ _ (Quad2.mem_add hacc hterm)
    convert hrec using 1
    ext ts te; rw [Finset.sum_range_succ]; ring

/-- Evaluates a centered `WPolyC3` even radial head in `Quad2`, putting the `O(h³)` remainder
head's range into `rem` so `t`-dependent remainder witnesses stay 100% sound. -/
def evalWPolyC3Quad2Head (S L : ℕ) (hsI heI : SInterval) (tQ dQ : Quad2)
    (cPows : List Quad2) (rho2Pows : List SInterval) (csQ : List Quad2)
    (K : ℕ) (W : WPolyC3) : Quad2 :=
  Quad2.strictList (W.w0.collapseC_Quad2_with S L cPows) fun q0 =>
  Quad2.strictList (W.w1.collapseC_Quad2_with S L cPows) fun q1 =>
  Quad2.strictList (W.w2.collapseC_Quad2_with S L cPows) fun q2 =>
  Quad2.strictList (W.wrem.collapseC_Quad2_with S L cPows) fun qr =>
  (evalWPolyQuad2Head_go S hsI heI dQ q0 rho2Pows csQ K Quad2.zero).strict fun e0 =>
  (evalWPolyQuad2Head_go S hsI heI dQ q1 rho2Pows csQ K Quad2.zero).strict fun e1 =>
  (evalWPolyQuad2Head_go S hsI heI dQ q2 rho2Pows csQ K Quad2.zero).strict fun e2 =>
  (evalWPolyQuad2Head_go S hsI heI dQ qr rho2Pows csQ K Quad2.zero).strict fun er =>
  (tQ.mulF S hsI heI tQ).strict fun t2Q =>
  ((e0.add (tQ.mulF S hsI heI e1)).add (t2Q.mulF S hsI heI e2)).strict fun main =>
  let erRng := er.range S hsI heI
  (⟨main.c0, main.cs, main.ce, main.css, main.cse, main.cee, main.rem.add erRng⟩ : Quad2).strict
    fun r => r

theorem evalWPolyC3Quad2Head_mem {S L : ℕ} (hS : 0 < S) {hs he h : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {tQ dQ : Quad2} {tFun dFun : ℝ → ℝ → ℝ}
    (ht : tQ.Mem S hs he tFun) (hd : dQ.Mem S hs he dFun)
    (ht_bd : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he → -h ≤ tFun ts te ∧ tFun ts te ≤ h)
    {cPows : List Quad2} {cFun : ℝ → ℝ → ℝ}
    (hcP : ∀ i ≤ L / 2, (cPows.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te ^ i))
    {rho2Pows : List SInterval} {r2 : ℝ}
    (hr2 : ∀ k, k < rho2Pows.length → (rho2Pows.getD k SInterval.zero).Mem S (r2 ^ k))
    {csQ : List Quad2} {cSeq : ℝ → ℝ → ℕ → ℝ} {K : ℕ} (hK : K ≤ rho2Pows.length)
    (hcs : ∀ k < K, (csQ.getD k Quad2.zero).Mem S hs he (fun ts te => cSeq ts te k))
    {W : WPolyC3} {f : ℝ → ℝ → ℝ → ℝ} (hW : WPolyC3Encloses S L h W f) :
    (evalWPolyC3Quad2Head S L hsI heI tQ dQ cPows rho2Pows csQ K W).Mem S hs he
      (fun ts te => ∑ k ∈ Finset.range K,
        cSeq ts te k * r2 ^ k * f (tFun ts te) (cFun ts te) (dFun ts te + 2 * (k : ℝ))) := by
  rcases hW with ⟨f0, f1, f2, hf0, hf1, hf2, hfr⟩
  unfold evalWPolyC3Quad2Head; simp only [Quad2.strict_eq, Quad2.strictList_eq]
  have he0 := evalWPolyQuad2Head_go_mem hS hhs hhe hd hf0 hcP hr2 K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have he1 := evalWPolyQuad2Head_go_mem hS hhs hhe hd hf1 hcP hr2 K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have he2 := evalWPolyQuad2Head_go_mem hS hhs hhe hd hf2 hcP hr2 K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have ht2 := Quad2.mem_mulF hS hhs hhe ht ht
  have hmain := Quad2.mem_add (Quad2.mem_add he0 (Quad2.mem_mulF hS hhs hhe ht he1))
    (Quad2.mem_mulF hS hhs hhe ht2 he2)
  rcases hmain with ⟨m0, mS, mE, mSS, mSE, mEE, hm0, hmS, hmE, hmSS, hmSE, hmEE, hmr⟩
  refine ⟨m0, mS, mE, mSS, mSE, mEE, hm0, hmS, hmE, hmSS, hmSE, hmEE,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hbd := ht_bd ts te hts0 hts1 hte0 hte1
  have herQ := evalWPolyQuad2Head_go_mem hS hhs hhe hd (hfr (tFun ts te) hbd.1 hbd.2) hcP hr2
    K hK hcs Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have herR := Quad2.mem_range hS hhs hhe herQ hts0 hts1 hte0 hte1
  have hsum := SInterval.mem_add (hmr ts te hts0 hts1 hte0 hte1) herR
  convert hsum using 1
  simp only [zero_add]
  have hlin : (∑ k ∈ Finset.range K,
        cSeq ts te k * r2 ^ k * f (tFun ts te) (cFun ts te) (dFun ts te + 2 * (k : ℝ))) =
      ((∑ k ∈ Finset.range K, cSeq ts te k * r2 ^ k *
          f0 (cFun ts te) (dFun ts te + 2 * (k : ℝ))) +
        tFun ts te * (∑ k ∈ Finset.range K, cSeq ts te k * r2 ^ k *
          f1 (cFun ts te) (dFun ts te + 2 * (k : ℝ))) +
        (tFun ts te * tFun ts te) * (∑ k ∈ Finset.range K, cSeq ts te k * r2 ^ k *
          f2 (cFun ts te) (dFun ts te + 2 * (k : ℝ)))) +
      (∑ k ∈ Finset.range K, cSeq ts te k * r2 ^ k *
        (f (tFun ts te) (cFun ts te) (dFun ts te + 2 * (k : ℝ)) -
          (f0 (cFun ts te) (dFun ts te + 2 * (k : ℝ)) +
            tFun ts te * f1 (cFun ts te) (dFun ts te + 2 * (k : ℝ)) +
            tFun ts te ^ 2 * f2 (cFun ts te) (dFun ts te + 2 * (k : ℝ))))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  linarith

/-- Evaluates `∑_{k < K} c_k * ρ^k * (if k even then WPos else WNeg)(C, Δ + k)` in `Quad2`. -/
def evalOddWPolyQuad2Head_go (S : ℕ) (hsI heI : SInterval) (dQ : Quad2)
    (qPos qNeg : List Quad2) (rhoPows : List SInterval) (csQ : List Quad2) :
    ℕ → Quad2 → Quad2
  | 0, acc => acc
  | k + 1, acc =>
    let w := (csQ.getD k Quad2.zero).smulIF S (rhoPows.getD k SInterval.zero)
    let pQ := dQ.add (Quad2.ofInt S (k : ℤ))
    let q := if k % 2 == 0 then qPos else qNeg
    let term := w.mulF S hsI heI (Quad2.hornerF S hsI heI q pQ)
    (acc.add term).strict fun a =>
      evalOddWPolyQuad2Head_go S hsI heI dQ qPos qNeg rhoPows csQ k a

private theorem evalOddWPolyQuad2Head_go_mem {S L : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {dQ : Quad2} {dFun : ℝ → ℝ → ℝ} (hd : dQ.Mem S hs he dFun)
    {WPos WNeg : WPolyI} {fPos fNeg : ℝ → ℝ → ℝ}
    (hPos : WPolyEncloses S L WPos fPos) (hNeg : WPolyEncloses S L WNeg fNeg)
    {cPows : List Quad2} {cFun : ℝ → ℝ → ℝ}
    (hcP : ∀ i ≤ L / 2, (cPows.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te ^ i))
    {rhoPows : List SInterval} {r : ℝ}
    (hr : ∀ k, k < rhoPows.length → (rhoPows.getD k SInterval.zero).Mem S (r ^ k))
    {csQ : List Quad2} {cSeq : ℝ → ℝ → ℕ → ℝ} :
    ∀ (K : ℕ), K ≤ rhoPows.length →
      (∀ k < K, (csQ.getD k Quad2.zero).Mem S hs he (fun ts te => cSeq ts te k)) →
      ∀ (acc : Quad2) (aFun : ℝ → ℝ → ℝ), acc.Mem S hs he aFun →
      (evalOddWPolyQuad2Head_go S hsI heI dQ
        (WPos.collapseC_Quad2_with S L cPows) (WNeg.collapseC_Quad2_with S L cPows)
        rhoPows csQ K acc).Mem S hs he (fun ts te => aFun ts te +
          ∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
            (if k % 2 = 0 then fPos (cFun ts te) (dFun ts te + (k : ℝ))
             else fNeg (cFun ts te) (dFun ts te + (k : ℝ)))) := by
  intro K
  induction K with
  | zero =>
    intro _ _ acc aFun hacc
    simpa [evalOddWPolyQuad2Head_go] using hacc
  | succ K ih =>
    intro hK hcs acc aFun hacc
    unfold evalOddWPolyQuad2Head_go; simp only [Quad2.strict_eq]
    have hw : ((csQ.getD K Quad2.zero).smulIF S (rhoPows.getD K SInterval.zero)).Mem S hs he
        (fun ts te => cSeq ts te K * r ^ K) := by
      have hm := Quad2.mem_smulIF hS (hr K (by omega)) (hcs K (Nat.lt_succ_self K))
      convert hm using 1; ext ts te; ring
    have hpQ : (dQ.add (Quad2.ofInt S (K : ℤ))).Mem S hs he
        (fun ts te => dFun ts te + (K : ℝ)) := by
      simpa using Quad2.mem_add hd (Quad2.mem_ofInt hS hs he (K : ℤ))
    have hval : (Quad2.hornerF S hsI heI
        (if K % 2 == 0 then WPos.collapseC_Quad2_with S L cPows
         else WNeg.collapseC_Quad2_with S L cPows)
        (dQ.add (Quad2.ofInt S (K : ℤ)))).Mem S hs he
        (fun ts te => if K % 2 = 0 then fPos (cFun ts te) (dFun ts te + (K : ℝ))
          else fNeg (cFun ts te) (dFun ts te + (K : ℝ))) := by
      by_cases hev : K % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte]
        exact hPos.evalCollapsed_quad2_mem hS hhs hhe hcP hpQ
      · have hne : (K % 2 == 0) = false := beq_false_of_ne hev
        simp only [hne, hev, Bool.false_eq_true, ↓reduceIte]
        exact hNeg.evalCollapsed_quad2_mem hS hhs hhe hcP hpQ
    have hterm := Quad2.mem_mulF hS hhs hhe hw hval
    have hrec := ih (by omega) (fun k hk => hcs k (by omega)) _ _ (Quad2.mem_add hacc hterm)
    convert hrec using 1
    ext ts te; rw [Finset.sum_range_succ]; ring

/-- Evaluates the odd `WPolyQ2` radial head `(pPosQ2, pNegQ2)` in `Quad2`, keeping `(ts, te)`
polynomial terms correlated and placing the `wrem` head range into `rem`. -/
def evalOddQ2Quad2Head (S L : ℕ) (hsI heI : SInterval) (tsGlob teGlob dQ : Quad2)
    (cPows : List Quad2) (rhoPows : List SInterval) (csQ : List Quad2)
    (K : ℕ) (pPosQ2 pNegQ2 : WPolyQ2) : Quad2 :=
  let ev (Wp Wn : WPolyI) :=
    Quad2.strictList (Wp.collapseC_Quad2_with S L cPows) fun qp =>
    Quad2.strictList (Wn.collapseC_Quad2_with S L cPows) fun qn =>
    evalOddWPolyQuad2Head_go S hsI heI dQ qp qn rhoPows csQ K Quad2.zero
  (ev pPosQ2.w00 pNegQ2.w00).strict fun v0 =>
  (ev pPosQ2.ws pNegQ2.ws).strict fun vs =>
  (ev pPosQ2.we pNegQ2.we).strict fun ve =>
  (ev pPosQ2.wss pNegQ2.wss).strict fun vss =>
  (ev pPosQ2.wse pNegQ2.wse).strict fun vse =>
  (ev pPosQ2.wee pNegQ2.wee).strict fun vee =>
  (ev pPosQ2.wrem pNegQ2.wrem).strict fun vr =>
  (tsGlob.mulF S hsI heI tsGlob).strict fun tS2 =>
  (tsGlob.mulF S hsI heI teGlob).strict fun tSE =>
  (teGlob.mulF S hsI heI teGlob).strict fun tE2 =>
  (((((v0.add (tsGlob.mulF S hsI heI vs)).add (teGlob.mulF S hsI heI ve)).add
    (tS2.mulF S hsI heI vss)).add (tSE.mulF S hsI heI vse)).add
    (tE2.mulF S hsI heI vee)).strict fun main =>
  let vrRng := vr.range S hsI heI
  (⟨main.c0, main.cs, main.ce, main.css, main.cse, main.cee, main.rem.add vrRng⟩ : Quad2).strict
    fun r => r

theorem evalOddQ2Quad2Head_mem {S L : ℕ} (hS : 0 < S) {hs he hsG heG : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {tsGlob teGlob dQ : Quad2} {tsFun teFun dFun : ℝ → ℝ → ℝ}
    (htsG : tsGlob.Mem S hs he tsFun) (hteG : teGlob.Mem S hs he teFun)
    (hd : dQ.Mem S hs he dFun)
    (hts_bd : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
      -hsG ≤ tsFun ts te ∧ tsFun ts te ≤ hsG)
    (hte_bd : ∀ ts te, -hs ≤ ts → ts ≤ hs → -he ≤ te → te ≤ he →
      -heG ≤ teFun ts te ∧ teFun ts te ≤ heG)
    {cPows : List Quad2} {cFun : ℝ → ℝ → ℝ}
    (hcP : ∀ i ≤ L / 2, (cPows.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te ^ i))
    {rhoPows : List SInterval} {r : ℝ}
    (hr : ∀ k, k < rhoPows.length → (rhoPows.getD k SInterval.zero).Mem S (r ^ k))
    {csQ : List Quad2} {cSeq : ℝ → ℝ → ℕ → ℝ} {K : ℕ} (hK : K ≤ rhoPows.length)
    (hcs : ∀ k < K, (csQ.getD k Quad2.zero).Mem S hs he (fun ts te => cSeq ts te k))
    {pPosQ2 pNegQ2 : WPolyQ2} {fPos fNeg : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hPos : WPolyQ2Encloses S L hsG heG pPosQ2 fPos)
    (hNeg : WPolyQ2Encloses S L hsG heG pNegQ2 fNeg) :
    (evalOddQ2Quad2Head S L hsI heI tsGlob teGlob dQ cPows rhoPows csQ K pPosQ2 pNegQ2).Mem
      S hs he (fun ts te => ∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
        (if k % 2 = 0 then fPos (tsFun ts te) (teFun ts te) (cFun ts te) (dFun ts te + (k : ℝ))
         else fNeg (tsFun ts te) (teFun ts te) (cFun ts te) (dFun ts te + (k : ℝ)))) := by
  rcases hPos with ⟨p00, ps, pe, pss, pse, pee, hp00, hps, hpe, hpss, hpse, hpee, hpr⟩
  rcases hNeg with ⟨n00, ns, ne, nss, nse, nee, hn00, hns, hne, hnss, hnse, hnee, hnr⟩
  unfold evalOddQ2Quad2Head; simp only [Quad2.strict_eq, Quad2.strictList_eq]
  have hv0 := evalOddWPolyQuad2Head_go_mem hS hhs hhe hd hp00 hn00 hcP hr K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have hvs := evalOddWPolyQuad2Head_go_mem hS hhs hhe hd hps hns hcP hr K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have hve := evalOddWPolyQuad2Head_go_mem hS hhs hhe hd hpe hne hcP hr K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have hvss := evalOddWPolyQuad2Head_go_mem hS hhs hhe hd hpss hnss hcP hr K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have hvse := evalOddWPolyQuad2Head_go_mem hS hhs hhe hd hpse hnse hcP hr K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have hvee := evalOddWPolyQuad2Head_go_mem hS hhs hhe hd hpee hnee hcP hr K hK hcs
    Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have htS2 := Quad2.mem_mulF hS hhs hhe htsG htsG
  have htSE := Quad2.mem_mulF hS hhs hhe htsG hteG
  have htE2 := Quad2.mem_mulF hS hhs hhe hteG hteG
  have hmain := Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_add
    hv0 (Quad2.mem_mulF hS hhs hhe htsG hvs)) (Quad2.mem_mulF hS hhs hhe hteG hve))
    (Quad2.mem_mulF hS hhs hhe htS2 hvss)) (Quad2.mem_mulF hS hhs hhe htSE hvse))
    (Quad2.mem_mulF hS hhs hhe htE2 hvee)
  rcases hmain with ⟨m0, mS, mE, mSS, mSE, mEE, hm0, hmS, hmE, hmSS, hmSE, hmEE, hmr⟩
  refine ⟨m0, mS, mE, mSS, mSE, mEE, hm0, hmS, hmE, hmSS, hmSE, hmEE,
    fun ts te hts0 hts1 hte0 hte1 => ?_⟩
  have hbs := hts_bd ts te hts0 hts1 hte0 hte1
  have hbe := hte_bd ts te hts0 hts1 hte0 hte1
  have hvrQ := evalOddWPolyQuad2Head_go_mem hS hhs hhe hd
    (hpr (tsFun ts te) (teFun ts te) hbs.1 hbs.2 hbe.1 hbe.2)
    (hnr (tsFun ts te) (teFun ts te) hbs.1 hbs.2 hbe.1 hbe.2)
    hcP hr K hK hcs Quad2.zero (fun _ _ => 0) (Quad2.mem_zero S hs he)
  have hvrR := Quad2.mem_range hS hhs hhe hvrQ hts0 hts1 hte0 hte1
  have hsum := SInterval.mem_add (hmr ts te hts0 hts1 hte0 hte1) hvrR
  convert hsum using 1
  simp only [zero_add]
  have hlin : (∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
        (if k % 2 = 0 then fPos (tsFun ts te) (teFun ts te) (cFun ts te) (dFun ts te + (k : ℝ))
         else fNeg (tsFun ts te) (teFun ts te) (cFun ts te) (dFun ts te + (k : ℝ)))) =
      ((∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
          (if k % 2 = 0 then p00 (cFun ts te) (dFun ts te + (k : ℝ))
           else n00 (cFun ts te) (dFun ts te + (k : ℝ)))) +
        tsFun ts te * (∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
          (if k % 2 = 0 then ps (cFun ts te) (dFun ts te + (k : ℝ))
           else ns (cFun ts te) (dFun ts te + (k : ℝ)))) +
        teFun ts te * (∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
          (if k % 2 = 0 then pe (cFun ts te) (dFun ts te + (k : ℝ))
           else ne (cFun ts te) (dFun ts te + (k : ℝ)))) +
        (tsFun ts te * tsFun ts te) * (∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
          (if k % 2 = 0 then pss (cFun ts te) (dFun ts te + (k : ℝ))
           else nss (cFun ts te) (dFun ts te + (k : ℝ)))) +
        (tsFun ts te * teFun ts te) * (∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
          (if k % 2 = 0 then pse (cFun ts te) (dFun ts te + (k : ℝ))
           else nse (cFun ts te) (dFun ts te + (k : ℝ)))) +
        (teFun ts te * teFun ts te) * (∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
          (if k % 2 = 0 then pee (cFun ts te) (dFun ts te + (k : ℝ))
           else nee (cFun ts te) (dFun ts te + (k : ℝ))))) +
      (∑ k ∈ Finset.range K, cSeq ts te k * r ^ k *
        (if k % 2 = 0 then
          fPos (tsFun ts te) (teFun ts te) (cFun ts te) (dFun ts te + (k : ℝ)) -
            (p00 (cFun ts te) (dFun ts te + (k : ℝ)) +
              tsFun ts te * ps (cFun ts te) (dFun ts te + (k : ℝ)) +
              teFun ts te * pe (cFun ts te) (dFun ts te + (k : ℝ)) +
              tsFun ts te ^ 2 * pss (cFun ts te) (dFun ts te + (k : ℝ)) +
              tsFun ts te * teFun ts te * pse (cFun ts te) (dFun ts te + (k : ℝ)) +
              teFun ts te ^ 2 * pee (cFun ts te) (dFun ts te + (k : ℝ)))
         else
          fNeg (tsFun ts te) (teFun ts te) (cFun ts te) (dFun ts te + (k : ℝ)) -
            (n00 (cFun ts te) (dFun ts te + (k : ℝ)) +
              tsFun ts te * ns (cFun ts te) (dFun ts te + (k : ℝ)) +
              teFun ts te * ne (cFun ts te) (dFun ts te + (k : ℝ)) +
              tsFun ts te ^ 2 * nss (cFun ts te) (dFun ts te + (k : ℝ)) +
              tsFun ts te * teFun ts te * nse (cFun ts te) (dFun ts te + (k : ℝ)) +
              teFun ts te ^ 2 * nee (cFun ts te) (dFun ts te + (k : ℝ))))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  linarith

private theorem quad2_psd_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdet : 0 ≤ a * c - b ^ 2) (x y : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb; nlinarith [sq_nonneg y]
  · have hmul : 0 ≤ a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
      have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
          (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
      rw [hid]; nlinarith [sq_nonneg (a * x + b * y), sq_nonneg y]
    exact nonneg_of_mul_nonneg_right hmul hpos

/-- Single subgrid cell isolated `2 × 2` PSD checker in `Quad2` with 9-point bidegree-`(2, 2)`
Bernstein certification. -/
def checkIsoQuad2Cell (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (csLo csHi ceLo ceHi : ℤ) (DrC : ℕ)
    (p0N : ℤ) (Dp Keps Ksig : ℕ) : Bool :=
  decide (0 < Dr) && decide (0 < DrC) && decide (0 < Dp) && decide (0 < p0N) &&
  decide (sLoN ≤ sHiN) && decide (eLoN ≤ eHiN) &&
  decide (csLo ≤ csHi) && decide (ceLo ≤ ceHi) &&
  decide (sLoN * (DrC : ℤ) ≤ csLo * (Dr : ℤ)) &&
  decide (csHi * (Dr : ℤ) ≤ sHiN * (DrC : ℤ)) &&
  decide (eLoN * (DrC : ℤ) ≤ ceLo * (Dr : ℤ)) &&
  decide (ceHi * (Dr : ℤ) ≤ eHiN * (DrC : ℤ)) &&
  decide ((DrC : ℤ) < 2 * csLo) && decide (csHi < (DrC : ℤ)) &&
  decide ((DrC : ℤ) < 2 * ceLo) &&
  decide (p0N * (DrC : ℤ) ≤ (ceLo + 2 * (Keps : ℤ) * (DrC : ℤ)) * (Dp : ℤ)) &&
  decide (p0N * (DrC : ℤ) ≤ (csLo + (Ksig : ℤ) * (DrC : ℤ)) * (Dp : ℤ)) &&
  match lnIsoBaseI S M roots with
  | (lnB, okLn) =>
    if !okLn then false
    else
      lnB.strict fun lnB =>
      (rectMidI S sLoN sHiN Dr).strict fun sMid =>
      (rectMidI S eLoN eHiN Dr).strict fun eMid =>
      (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)).strict fun sigMid =>
      (rectMidI S csLo csHi DrC).strict fun sC =>
      (rectHalfI S csLo csHi DrC).strict fun hsC =>
      (rectMidI S ceLo ceHi DrC).strict fun eC =>
      (rectHalfI S ceLo ceHi DrC).strict fun heC =>
      (SInterval.ofInt S 1).strict fun one =>
      (one.divNat 2).strict fun half =>
      let z := SInterval.zero
      let dsQ : Quad2 := ⟨sC, one, z, z, z, z, z⟩
      let deQ : Quad2 := ⟨eC, z, one, z, z, z, z⟩
      (⟨sC.sub sMid, one, z, z, z, z, z⟩ : Quad2).strict fun tsGlob =>
      (⟨eC.sub eMid, z, one, z, z, z, z⟩ : Quad2).strict fun teGlob =>
      (⟨((sC.add eC).divNat 2).sub sigMid, half, half, z, z, z, z⟩ : Quad2).strict fun tSigGlob =>
      (deQ.mulF S hsC heC (deQ.sub (Quad2.ofInt S 3))).strict fun cEpsQ =>
      (dsQ.mulF S hsC heC (dsQ.sub (Quad2.ofInt S 3))).strict fun cSigQ =>
      (deQ.sub dsQ).strict fun delQ =>
      (((delQ.mulF S hsC heC delQ).divNat 4).neg).strict fun PQ =>
      Quad2.strictList (Quad2.powListF S hsC heC cEpsQ (L / 2)) fun cPowsE =>
      Quad2.strictList (Quad2.powListF S hsC heC cSigQ (L / 2)) fun cPowsS =>
      match evenDiagODECoeffsQuad2 S hsC heC deQ cEpsQ Quad2.zero 0 Keps,
            oddRpDiagODECoeffsQuad2 S hsC heC dsQ cSigQ Quad2.zero PQ 0 Ksig,
            isoKappaQuad2 S M roots lnB csLo csHi ceLo ceHi DrC hsC heC with
      | (csE, okE), (csS, okS), (kapQ, okK) =>
        if !(okE && okS && okK) then false
        else
          Quad2.strictList csE fun csE =>
          Quad2.strictList csS fun csS =>
          kapQ.strict fun kapQ =>
          ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).strict fun rhoI =>
          (rhoI.mulF S rhoI).strict fun rho2I =>
          SInterval.strictList (rho2I.powListF S Keps) fun rho2Pows =>
          SInterval.strictList (rhoI.powListF S Ksig) fun rhoPows =>
          (evalWPolyC3Quad2Head S L hsC heC tsGlob deQ cPowsE rho2Pows csE Keps m11C3).strict
            fun e11 =>
          (evalWPolyC3Quad2Head S L hsC heC tSigGlob deQ cPowsE rho2Pows csE Keps m12C3).strict
            fun e12 =>
          (evalWPolyC3Quad2Head S L hsC heC teGlob deQ cPowsE rho2Pows csE Keps m22C3).strict
            fun e22 =>
          (evalOddQ2Quad2Head S L hsC heC tsGlob teGlob dsQ cPowsS rhoPows csS
            Ksig pPosQ2 pNegQ2).strict fun sVal =>
          (e11.add (sVal.mulF S hsC heC kapQ)).strict fun a11 =>
          ((a11.mulF S hsC heC e22).sub (e12.mulF S hsC heC e12)).strict fun detQ =>
          a11.isNonnegBern S hsC heC && e22.isNonnegBern S hsC heC &&
            detQ.isNonnegBern S hsC heC

/-- Uniform `nS × nE` subgrid wrapper for `checkIsoQuad2Cell`. -/
def checkIsoQuad2SubGrid (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (p0N : ℤ) (Dp Keps Ksig nS nE : ℕ) : Bool :=
  decide (0 < nS) && decide (0 < nE) &&
  let DrC := Dr * nS * nE
  (List.range nS).all fun i =>
    let csLo := (sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ)
    let csHi := (sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ)
    (List.range nE).all fun j =>
      let ceLo := (eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ)
      let ceHi := (eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ)
      checkIsoQuad2Cell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
        sLoN sHiN eLoN eHiN Dr csLo csHi ceLo ceHi DrC p0N Dp Keps Ksig

private theorem casimir3d_ge_cone_lo {wStart p0N : ℤ} {Dw Dp : ℕ}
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
    mul_le_mul_of_nonpos_left hsq (by
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
  have hmin : -(9 / 4 : ℝ) ≤ casimir3d Δ 0 := by
    unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [sq_nonneg (Δ - 3 / 2)]
  linarith

/-- **Soundness of `checkIsoQuad2Cell`:** every isolated `(ε, σ)` quadratic form on a certified
`Quad2` subgrid cell is nonnegative. -/
theorem isoQuad2Cell_nonneg.{u, v} {S L M : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {m11C3 m12C3 m22C3 : WPolyC3} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {csLo csHi ceLo ceHi : ℤ} {DrC : ℕ} (hDrC : 0 < DrC)
    {wStart p0N : ℤ} {Dw Dp Keps Ksig : ℕ}
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcell : checkIsoQuad2Cell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr csLo csHi ceLo ceHi DrC p0N Dp Keps Ksig = true)
    {ds de : ℝ}
    (hcs0 : (csLo : ℝ) / (DrC : ℝ) ≤ ds) (hcs1 : ds ≤ (csHi : ℝ) / (DrC : ℝ))
    (hce0 : (ceLo : ℝ) / (DrC : ℝ) ≤ de) (hce1 : de ≤ (ceHi : ℝ) / (DrC : ℝ))
    {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (hm11 : WPolyC3Encloses S L (((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) m11C3 f11)
    (hm12 : WPolyC3Encloses S L
      (((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)) m12C3 f12)
    (hm22 : WPolyC3Encloses S L (((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) m22C3 f22)
    (hquad : ∀ C p x y,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 (ds - ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) C p * x ^ 2 +
        2 * f12 ((ds + de) / 2 - ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ))
          C p * x * y +
        f22 (de - ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) C p * y ^ 2)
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
  set α := mixedVecOfIntList L Dα αList
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDrC2 : 0 < 2 * DrC := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDrCR : (0 : ℝ) < (DrC : ℝ) := by exact_mod_cast hDrC
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  unfold checkIsoQuad2Cell at hcell
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hsle⟩, hele⟩, hcsle⟩, hcele⟩,
    hsubS0⟩, hsubS1⟩, hsubE0⟩, hsubE1⟩, hs_gt⟩, hs_lt⟩, he_gt⟩, hcutE⟩, hcutS⟩, hrest⟩
  cases hln : lnIsoBaseI S M roots with
  | mk lnB okLn =>
    rw [hln] at hrest
    cases okLn
    · simp at hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, SInterval.strict_eq,
        SInterval.strictList_eq, Quad2.strict_eq, Quad2.strictList_eq] at hrest
      have hlnM : lnB.Mem S (Real.log isoBase) := by
        have hm := lnIsoBaseI_mem hS h2 hroots (by rw [hln])
        rwa [hln] at hm
      set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set hsG : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set heG : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
      set hσG : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
      set s0C : ℝ := ((csLo + csHi : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
      set hsC_R : ℝ := ((csHi - csLo : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
      set e0C : ℝ := ((ceLo + ceHi : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
      set heC_R : ℝ := ((ceHi - ceLo : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
      have hhsC_nn : 0 ≤ hsC_R := div_nonneg (by exact_mod_cast (by omega : 0 ≤ csHi - csLo))
        (by positivity)
      have hheC_nn : 0 ≤ heC_R := div_nonneg (by exact_mod_cast (by omega : 0 ≤ ceHi - ceLo))
        (by positivity)
      set sMid := rectMidI S sLoN sHiN Dr
      set eMid := rectMidI S eLoN eHiN Dr
      set sigMid := SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)
      set sC := rectMidI S csLo csHi DrC
      set hsC := rectHalfI S csLo csHi DrC
      set eC := rectMidI S ceLo ceHi DrC
      set heC := rectHalfI S ceLo ceHi DrC
      have hsMidM : sMid.Mem S s0 := SInterval.mem_ofRat hS _ hDr2
      have heMidM : eMid.Mem S e0 := SInterval.mem_ofRat hS _ hDr2
      have hsigMidM : sigMid.Mem S σ0 := SInterval.mem_ofRat hS _ hDr4
      have hsCM : sC.Mem S s0C := SInterval.mem_ofRat hS _ hDrC2
      have hhsCM : hsC.Mem S hsC_R := SInterval.mem_ofRat hS _ hDrC2
      have heCM : eC.Mem S e0C := SInterval.mem_ofRat hS _ hDrC2
      have hheCM : heC.Mem S heC_R := SInterval.mem_ofRat hS _ hDrC2
      set dsQ : Quad2 := ⟨sC, SInterval.ofInt S 1, SInterval.zero, SInterval.zero,
        SInterval.zero, SInterval.zero, SInterval.zero⟩
      set deQ : Quad2 := ⟨eC, SInterval.zero, SInterval.ofInt S 1, SInterval.zero,
        SInterval.zero, SInterval.zero, SInterval.zero⟩
      set tsGlob : Quad2 := ⟨sC.sub sMid, SInterval.ofInt S 1, SInterval.zero, SInterval.zero,
        SInterval.zero, SInterval.zero, SInterval.zero⟩
      set teGlob : Quad2 := ⟨eC.sub eMid, SInterval.zero, SInterval.ofInt S 1, SInterval.zero,
        SInterval.zero, SInterval.zero, SInterval.zero⟩
      set tSigGlob : Quad2 := ⟨((sC.add eC).divNat 2).sub sigMid,
        (SInterval.ofInt S 1).divNat 2, (SInterval.ofInt S 1).divNat 2,
        SInterval.zero, SInterval.zero, SInterval.zero, SInterval.zero⟩
      have h1M : (SInterval.ofInt S 1).Mem S (1 : ℝ) := by simpa using SInterval.mem_ofInt hS 1
      have hdsQ : dsQ.Mem S hsC_R heC_R (fun ts _ => s0C + ts) :=
        ⟨s0C, 1, 0, 0, 0, 0, hsCM, h1M, SInterval.mem_zero S,
          SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      have hdeQ : deQ.Mem S hsC_R heC_R (fun _ te => e0C + te) :=
        ⟨e0C, 0, 1, 0, 0, 0, heCM, SInterval.mem_zero S, h1M,
          SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      have htsGlob : tsGlob.Mem S hsC_R heC_R (fun ts _ => (s0C + ts) - s0) :=
        ⟨s0C - s0, 1, 0, 0, 0, 0, SInterval.mem_sub hsCM hsMidM, h1M,
          SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      have hteGlob : teGlob.Mem S hsC_R heC_R (fun _ te => (e0C + te) - e0) :=
        ⟨e0C - e0, 0, 1, 0, 0, 0, SInterval.mem_sub heCM heMidM, SInterval.mem_zero S,
          h1M, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      have hhalfM : ((SInterval.ofInt S 1).divNat 2).Mem S (1 / 2 : ℝ) := by
        simpa using SInterval.mem_divNat hS h1M (by decide : 0 < 2)
      have havgM : ((sC.add eC).divNat 2).Mem S ((s0C + e0C) / 2) := by
        simpa using SInterval.mem_divNat hS (SInterval.mem_add hsCM heCM) (by decide : 0 < 2)
      have htSigGlob : tSigGlob.Mem S hsC_R heC_R
          (fun ts te => ((s0C + ts) + (e0C + te)) / 2 - σ0) :=
        ⟨(s0C + e0C) / 2 - σ0, 1 / 2, 1 / 2, 0, 0, 0,
          SInterval.mem_sub havgM hsigMidM,
          hhalfM, hhalfM, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      set cEpsQ := deQ.mulF S hsC heC (deQ.sub (Quad2.ofInt S 3))
      set cSigQ := dsQ.mulF S hsC heC (dsQ.sub (Quad2.ofInt S 3))
      set delQ := deQ.sub dsQ
      set PQ := ((delQ.mulF S hsC heC delQ).divNat 4).neg
      have hcEpsQ : cEpsQ.Mem S hsC_R heC_R (fun _ te => casimir3d (e0C + te) 0) := by
        have hm := Quad2.mem_mulF hS hhsCM hheCM hdeQ
          (Quad2.mem_sub hdeQ (Quad2.mem_ofInt hS hsC_R heC_R 3))
        convert hm using 1; ext ts te; unfold casimir3d; simp only [Nat.cast_zero]; ring
      have hcSigQ : cSigQ.Mem S hsC_R heC_R (fun ts _ => casimir3d (s0C + ts) 0) := by
        have hm := Quad2.mem_mulF hS hhsCM hheCM hdsQ
          (Quad2.mem_sub hdsQ (Quad2.mem_ofInt hS hsC_R heC_R 3))
        convert hm using 1; ext ts te; unfold casimir3d; simp only [Nat.cast_zero]; ring
      have hPQ : PQ.Mem S hsC_R heC_R (fun ts te => -(((e0C + te) - (s0C + ts)) ^ 2 / 4)) := by
        have hdel := Quad2.mem_sub hdeQ hdsQ
        have hm := Quad2.mem_neg (Quad2.mem_divNat hS
          (Quad2.mem_mulF hS hhsCM hheCM hdel hdel) (by decide : 0 < 4))
        convert hm using 1; ext ts te; push_cast; ring
      have hc2E : cEpsQ.Mem S hsC_R heC_R (fun _ te => 2 * diagODEC2 (e0C + te) 0) := by
        convert hcEpsQ using 1; ext ts te; unfold diagODEC2 casimir3d; simp; ring
      have hc2S : cSigQ.Mem S hsC_R heC_R (fun ts _ => 2 * diagODEC2 (s0C + ts) 0) := by
        convert hcSigQ using 1; ext ts te; unfold diagODEC2 casimir3d; simp; ring
      have hc4E : Quad2.zero.Mem S hsC_R heC_R (fun _ te => diagODEC4 (e0C + te) 0) := by
        convert Quad2.mem_zero S hsC_R heC_R using 1; ext ts te; unfold diagODEC4; simp
      have hc4S : Quad2.zero.Mem S hsC_R heC_R (fun ts _ => diagODEC4 (s0C + ts) 0) := by
        convert Quad2.mem_zero S hsC_R heC_R using 1; ext ts te; unfold diagODEC4; simp
      cases hEode : evenDiagODECoeffsQuad2 S hsC heC deQ cEpsQ Quad2.zero 0 Keps with
      | mk csE okE =>
        cases hSode : oddRpDiagODECoeffsQuad2 S hsC heC dsQ cSigQ Quad2.zero PQ 0 Ksig with
        | mk csS okS =>
          cases hKap : isoKappaQuad2 S M roots lnB csLo csHi ceLo ceHi DrC hsC heC with
          | mk kapQ okK =>
            rw [hEode, hSode, hKap] at hrest
            cases okE <;> cases okS <;> cases okK <;>
              simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
                ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at hrest
            rcases hrest with ⟨⟨ha11_ok, he22_ok⟩, hdet_ok⟩
            have hcsE_mem : ∀ k < Keps, (csE.getD k Quad2.zero).Mem S hsC_R heC_R
                (fun _ te => evenDiagODECoeff (e0C + te) 0 k) := by
              have hm := evenDiagODECoeffsQuad2_mem hS hhsCM hheCM 0 Keps hdeQ hc2E hc4E
                (by rw [hEode])
              rw [hEode] at hm; exact hm
            have hcsS_mem : ∀ k < Ksig, (csS.getD k Quad2.zero).Mem S hsC_R heC_R
                (fun ts te => oddRpDiagODECoeff (s0C + ts) 0 ((e0C + te) - (s0C + ts)) k) := by
              have hm := oddRpDiagODECoeffsQuad2_mem hS hhsCM hheCM 0 Ksig hdsQ hc2S hc4S hPQ
                (by rw [hSode])
              rw [hSode] at hm; exact hm
            have hkap_mem : kapQ.Mem S hsC_R heC_R
                (fun ts te => (4 * rhoCoord (1 / 2)) ^ ((s0C + ts) - (e0C + te))) := by
              have hm := isoKappaQuad2_mem hS h2 hroots hlnM hDrC hhsCM hheCM (by rw [hKap])
              rw [hKap] at hm; exact hm
            have hrhoM : ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).Mem S
                (rhoCoord (1 / 2)) := by
              rw [rhoCoord_half_eq]
              simpa using SInterval.mem_sub (SInterval.mem_ofInt hS 3) (SInterval.mem_smulInt 2 h2)
            have hrho2M : (((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).mulF S
                ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2))).Mem S (rhoCoord (1 / 2) ^ 2) := by
              have hm := SInterval.mem_mulF hS hrhoM hrhoM; convert hm using 1; ring
            have hrho2P := SInterval.powListF_spec hS hrho2M Keps
            have hrhoP := SInterval.powListF_spec hS hrhoM Ksig
            have hcPowsE := Quad2.powListF_spec hS hhsCM hheCM hcEpsQ (L / 2)
            have hcPowsS := Quad2.powListF_spec hS hhsCM hheCM hcSigQ (L / 2)
            have hsubS_lo : (sLoN : ℝ) / (Dr : ℝ) ≤ (csLo : ℝ) / (DrC : ℝ) := by
              rw [div_le_div_iff₀ hDrR hDrCR]; exact_mod_cast hsubS0
            have hsubS_hi : (csHi : ℝ) / (DrC : ℝ) ≤ (sHiN : ℝ) / (Dr : ℝ) := by
              rw [div_le_div_iff₀ hDrCR hDrR]; exact_mod_cast hsubS1
            have hsubE_lo : (eLoN : ℝ) / (Dr : ℝ) ≤ (ceLo : ℝ) / (DrC : ℝ) := by
              rw [div_le_div_iff₀ hDrR hDrCR]; exact_mod_cast hsubE0
            have hsubE_hi : (ceHi : ℝ) / (DrC : ℝ) ≤ (eHiN : ℝ) / (Dr : ℝ) := by
              rw [div_le_div_iff₀ hDrCR hDrR]; exact_mod_cast hsubE1
            have hs_lo_eq : s0 - hsG = (sLoN : ℝ) / (Dr : ℝ) := by
              simp only [s0, hsG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrR.ne']; ring
            have hs_hi_eq : s0 + hsG = (sHiN : ℝ) / (Dr : ℝ) := by
              simp only [s0, hsG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrR.ne']; ring
            have he_lo_eq : e0 - heG = (eLoN : ℝ) / (Dr : ℝ) := by
              simp only [e0, heG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrR.ne']; ring
            have he_hi_eq : e0 + heG = (eHiN : ℝ) / (Dr : ℝ) := by
              simp only [e0, heG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrR.ne']; ring
            have hcs_lo_eq : s0C - hsC_R = (csLo : ℝ) / (DrC : ℝ) := by
              simp only [s0C, hsC_R, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrCR.ne']; ring
            have hcs_hi_eq : s0C + hsC_R = (csHi : ℝ) / (DrC : ℝ) := by
              simp only [s0C, hsC_R, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrCR.ne']; ring
            have hce_lo_eq : e0C - heC_R = (ceLo : ℝ) / (DrC : ℝ) := by
              simp only [e0C, heC_R, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrCR.ne']; ring
            have hce_hi_eq : e0C + heC_R = (ceHi : ℝ) / (DrC : ℝ) := by
              simp only [e0C, heC_R, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrCR.ne']; ring
            have hts_bd : ∀ ts te, -hsC_R ≤ ts → ts ≤ hsC_R → -heC_R ≤ te → te ≤ heC_R →
                -hsG ≤ (s0C + ts) - s0 ∧ (s0C + ts) - s0 ≤ hsG := fun ts _ h1 h2 _ _ => by
              constructor <;> linarith
            have hte_bd : ∀ ts te, -hsC_R ≤ ts → ts ≤ hsC_R → -heC_R ≤ te → te ≤ heC_R →
                -heG ≤ (e0C + te) - e0 ∧ (e0C + te) - e0 ≤ heG := fun _ te _ _ h1 h2 => by
              constructor <;> linarith
            have htSig_bd : ∀ ts te, -hsC_R ≤ ts → ts ≤ hsC_R → -heC_R ≤ te → te ≤ heC_R →
                -hσG ≤ ((s0C + ts) + (e0C + te)) / 2 - σ0 ∧
                  ((s0C + ts) + (e0C + te)) / 2 - σ0 ≤ hσG := by
              intro ts te h1 h2 h3 h4
              have hσ_lo : σ0 - hσG = ((sLoN : ℝ) / (Dr : ℝ) + (eLoN : ℝ) / (Dr : ℝ)) / 2 := by
                simp only [σ0, hσG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
                field_simp [hDrR.ne']; ring
              have hσ_hi : σ0 + hσG = ((sHiN : ℝ) / (Dr : ℝ) + (eHiN : ℝ) / (Dr : ℝ)) / 2 := by
                simp only [σ0, hσG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
                field_simp [hDrR.ne']; ring
              constructor <;> linarith
            have he11M := evalWPolyC3Quad2Head_mem hS hhsCM hheCM htsGlob hdeQ hts_bd hcPowsE.2
              hrho2P.2 (by omega) hcsE_mem hm11
            have he12M := evalWPolyC3Quad2Head_mem hS hhsCM hheCM htSigGlob hdeQ htSig_bd hcPowsE.2
              hrho2P.2 (by omega) hcsE_mem hm12
            have he22M := evalWPolyC3Quad2Head_mem hS hhsCM hheCM hteGlob hdeQ hte_bd hcPowsE.2
              hrho2P.2 (by omega) hcsE_mem hm22
            have hsValM := evalOddQ2Quad2Head_mem hS hhsCM hheCM htsGlob hteGlob hdsQ
              hts_bd hte_bd hcPowsS.2 hrhoP.2 (by omega) hcsS_mem hPos hNeg
            have ha11M := Quad2.mem_add he11M (Quad2.mem_mulF hS hhsCM hheCM hsValM hkap_mem)
            have hdetM := Quad2.mem_sub (Quad2.mem_mulF hS hhsCM hheCM ha11M he22M)
              (Quad2.mem_mulF hS hhsCM hheCM he12M he12M)
            set ts0 : ℝ := ds - s0C
            set te0 : ℝ := de - e0C
            have hts0_lo : -hsC_R ≤ ts0 := by linarith
            have hts0_hi : ts0 ≤ hsC_R := by linarith
            have hte0_lo : -heC_R ≤ te0 := by linarith
            have hte0_hi : te0 ≤ heC_R := by linarith
            have ha11_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
              ha11M ha11_ok hts0_lo hts0_hi hte0_lo hte0_hi
            have he22_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
              he22M he22_ok hts0_lo hts0_hi hte0_lo hte0_hi
            have hdet_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
              hdetM hdet_ok hts0_lo hts0_hi hte0_lo hte0_hi
            have hs0_add : s0C + ts0 = ds := by ring
            have he0_add : e0C + te0 = de := by ring
            have hpsd := quad2_psd_of_nonneg ha11_nn he22_nn
              (by convert hdet_nn using 1; congr 1; exact sq _) x y
            simp only [hs0_add, he0_add, ← pow_mul] at hpsd
            clear ha11_ok he22_ok hdet_ok ha11_nn he22_nn hdet_nn ha11M hdetM he11M he12M he22M
              hsValM hkap_mem hcsE_mem hcsS_mem hEode hSode hKap hcPowsE hcPowsS hrho2P hrhoP
              hrho2M hrhoM hts_bd hte_bd htSig_bd hcEpsQ hcSigQ hPQ hc2E hc2S hc4E hc4S
              htsGlob hteGlob htSigGlob hdsQ hdeQ hhalfM havgM h1M hsCM heCM hhsCM hheCM
              hsMidM heMidM hsigMidM hhsC_nn hheC_nn hlnM hln hts0_lo hts0_hi hte0_lo hte0_hi
              hs0_add he0_add hsubS_lo hsubS_hi hsubE_lo hsubE_hi hs_lo_eq hs_hi_eq he_lo_eq
              he_hi_eq hcs_lo_eq hcs_hi_eq hce_lo_eq hce_hi_eq h2 hroots hm11 hm12 hm22 hPos hNeg
              cEpsQ cSigQ delQ PQ tsGlob teGlob tSigGlob dsQ deQ sMid eMid sigMid sC hsC eC heC
              csE csS kapQ lnB ts0 te0
            have hds_gt : (1 : ℝ) / 2 < ds := by
              have h1 : (1 : ℝ) / 2 < (csLo : ℝ) / (DrC : ℝ) := by
                rw [div_lt_div_iff₀ (by norm_num) hDrCR]; norm_cast; omega
              linarith
            have hds_lt : ds < 1 := by
              have h1 : (csHi : ℝ) / (DrC : ℝ) < 1 :=
                (div_lt_one hDrCR).mpr (by exact_mod_cast hs_lt)
              linarith
            have hde_gt : (1 : ℝ) / 2 < de := by
              have h1 : (1 : ℝ) / 2 < (ceLo : ℝ) / (DrC : ℝ) := by
                rw [div_lt_div_iff₀ (by norm_num) hDrCR]; norm_cast; omega
              linarith
            have hrho_pos : 0 < rhoCoord (1 / 2) := by
              have := four_rhoCoord_half_pos; linarith
            set fE : ℕ → ℝ := fun k =>
              Sol.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * (k : ℝ)) 0 *
                evenQuadL hL α ds de (casimir3d de 0) (de + 2 * (k : ℝ)) x y
            obtain ⟨hsfE, heqE⟩ := mixedPairL_tsum α
              (fun k => Sol.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * (k : ℝ)) 0)
              (fun k => evenTermVecL L hL ds de (casimir3d de 0) (de + 2 * (k : ℝ)) x y)
              (Sol.epsBlock.hsumm x y)
            set fS : ℕ → ℝ := fun k =>
              Sol.sigBlock.F.rpCoeff k * radialPow (ds + (k : ℝ)) 0 *
                oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + (k : ℝ))
            obtain ⟨hsfS, heqS⟩ := mixedPairL_tsum α
              (fun k => Sol.sigBlock.F.rpCoeff k * radialPow (ds + (k : ℝ)) 0)
              (fun k => oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + (k : ℝ)))
              Sol.sigBlock.hsumm
            rw [show mixedPairL α (Sol.epsBlock.vec x y) = ∑' k, fE k from heqE,
              show mixedPairL α Sol.sigBlock.vec = ∑' k, fS k from heqS,
              ← (show Summable fE from hsfE).sum_add_tsum_nat_add Keps,
              ← (show Summable fS from hsfS).sum_add_tsum_nat_add Ksig]
            have hC0_le := casimir3d_ge_cone_lo hDw hDp hp0 hbound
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
              have hpow : radialPow (de + 2 * k) 0 =
                  radialPow de 0 * rhoCoord (1 / 2) ^ (2 * k) := by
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
                    (∑ j ∈ Finset.range Ksig,
                      oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                        (if j % 2 = 0 then
                          (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
                         else
                          (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j))) *
                      (4 * rhoCoord (1 / 2)) ^ (ds - de)) * x ^ 2 +
                  2 * (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j *
                      rhoCoord (1 / 2) ^ (2 * j) *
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
                        ((Dα : ℝ) * evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y) := by
                          ring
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
                        (if j % 2 = 0 then
                          (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
                         else
                          (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
                  · have hmod : j % 2 = 0 := by omega
                    have hneg : ((-1 : ℝ) ^ (2 * m)) = 1 := by rw [pow_mul]; norm_num
                    simp only [hmod, ↓reduceIte, zero_add]
                    rw [hm, show m + m = 2 * m by omega, hneg]; ring
                  · have hmod : ¬ j % 2 = 0 := by omega
                    have hneg : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by
                      rw [pow_succ, pow_mul]; norm_num
                    simp only [hmod, ↓reduceIte, zero_add]
                    rw [hm, hneg]; ring
                rw [mul_add, hE_sum]
                have hS_mul : (Dα : ℝ) * (x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                    ∑ j ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) j *
                      rhoCoord (1 / 2) ^ j *
                      oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j))) =
                    (((Dα : ℝ) * ∑ j ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) j *
                        rhoCoord (1 / 2) ^ j *
                        oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j)) *
                      (4 * rhoCoord (1 / 2)) ^ (ds - de)) * x ^ 2 := by ring
                rw [hS_mul, hS_sum]; ring
              rw [heq]
              have hs_sub : s0 + (ds - s0) = ds := by ring
              have he_sub : e0 + (de - e0) = de := by ring
              simp only [hs_sub, he_sub] at hpsd
              exact hpsd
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

end Quad2Iso

end Bootstrap3D
end Criticality
end Ising
end StatMech
