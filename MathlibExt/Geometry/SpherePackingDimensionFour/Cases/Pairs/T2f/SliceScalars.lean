/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.KappaCharts
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars

/-!
# The one-point conditions of a mean-mode slice, as one rational check

T2d's `scalarsOK` (`TabScalars.lean`) for `FormDataM` in the mean mode: there `G1M` is `FormData.G1`
plus the moments' one-point parts, `Σ_m e_m(q) + (b_m(q) + d_m(q)) a` (`g1c = 0` in the mean mode).
With the moments' sums given as rationals `E q`, `BD q` and their constant `c₀` (each proved for a
file by `norm_num`, the moments' `if`s being classical), `scalarsOKM` is one decidable check of `hc`,
`hS1` and `C + Σ L < 0` for the moved terms `mdK T κ`, and `scalarsM_of` its consequence, in the
form `bentCertF2_of_slice` asks.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2f.Scal

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.Ordinary
open D4Packing.CasePairs.Ordinary.FileTab D4Packing.CasePairs.T2f.Kappa
open scoped Classical

variable {c : ℕ} (T : FileTab c)

/-- `G1M(q, a)` in `ℚ`: `G1q` plus the moments' one-point part. -/
def G1Mq (ubar : Fin c → ℚ) (E BD : Fin c → ℚ) (q : Fin c) (a : ℚ) : ℚ :=
  T.G1q ubar q a + E q + BD q * a

/-- **The one-point conditions of a mean-mode file and `C + Σ L < 0`, as one check.** -/
def scalarsOKM (ubar : Fin c → ℚ) (E BD : Fin c → ℚ) (c0 cC : ℚ) (upP upT : List ℤ) : Bool :=
  decide (cC + T.lam = c0 + ∑ q : Fin c, (T.n.getD q 0 : ℚ) * G1Mq T ubar E BD q 0) &&
  (List.finRange c).all (fun q => decide (T.n.getD q 0 = 0 ∨
    (T.shCq q - T.mgCq q) / (T.n.getD q 0 : ℚ) =
      G1Mq T ubar E BD q 1 - G1Mq T ubar E BD q 0 + T.lam)) &&
  decide (cC + (upP.sum : ℚ) + (upT.sum : ℚ) < 0) &&
  decide T.ps.Nodup && decide T.ts.Nodup &&
  decide (T.ps.length = upP.length) && decide (T.ts.length = upT.length)

theorem G1M_eq {ι : Type} [Fintype ι] (S : System (Fin c) ι) (D : FormDataM (Fin c))
    (hfd : D.fd = T.fd) (hm : D.mode = .mean) (ubar : Fin c → ℚ) (hh : ∀ r, S.h r = ubar r)
    (E BD : Fin c → ℚ)
    (hE : ∀ q, (D.moms.map fun m => (m.e q : ℝ)).sum = E q)
    (hBD : ∀ q, (D.moms.map fun m => (m.b q : ℝ) + (m.d q : ℝ)).sum = BD q)
    (q : Fin c) (a : ℚ) :
    D.G1M S q a = (G1Mq T ubar E BD q a : ℝ) := by
  have hg : ∀ k, D.g1c (k + 1) q (a : ℝ) = 0 := fun k => by
    unfold FormDataM.g1c; rw [hm]
  have hmom : (D.moms.map fun m => ((m.e q : ℝ) + (m.b q : ℝ) * a + (m.d q : ℝ) * a)).sum =
      E q + BD q * a := by
    have hz : ∀ (L : List (ClassPoly2 (Fin c))),
        (L.map fun m => ((m.e q : ℝ) + (m.b q : ℝ) * a + (m.d q : ℝ) * a)).sum =
          (L.map fun m => (m.e q : ℝ)).sum +
            (L.map fun m => (m.b q : ℝ) + (m.d q : ℝ)).sum * a := by
      intro L
      induction L with
      | nil => simp
      | cons m L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hz, hE, hBD]
  unfold FormDataM.G1M
  rw [sum_congr rfl fun k _ => hg k, sum_const_zero, add_zero, hmom, hfd, T.G1_eq S ubar hh]
  unfold G1Mq
  push_cast
  ring

/-- **The consequences of `scalarsOKM`**: `hc`, `hS1` and `hN` of `bentCertF2_of_slice` for the
moved terms `mdK T κ`, the constant `cC` and the bounds `upP`, `upT` in the order of the types. -/
theorem scalarsM_of {ι : Type} [Fintype ι] (S : System (Fin c) ι) (D : FormDataM (Fin c))
    (hfd : D.fd = T.fd) (hm : D.mode = .mean) (ubar : Fin c → ℚ) (hh : ∀ r, S.h r = ubar r)
    {ι' : Type} [Fintype ι'] (cls : ι' → Fin c)
    (hn : ∀ q, ncl cls q = (T.n.getD q 0 : ℝ))
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (E BD : Fin c → ℚ) (c0 cC : ℚ) (upP upT : List ℤ)
    (hE : ∀ q, (D.moms.map fun m => (m.e q : ℝ)).sum = E q)
    (hBD : ∀ q, (D.moms.map fun m => (m.b q : ℝ) + (m.d q : ℝ)).sum = BD q)
    (hc0 : D.c0 = c0)
    (h : scalarsOKM T ubar E BD c0 cC upP upT = true) :
    ((cC : ℝ) + (mdK T κ).lam = D.c0 + ∑ q, ncl cls q * D.G1M S q 0) ∧
    (∀ q, ncl cls q ≠ 0 →
      (shC (mdK T κ) q - mgC (mdK T κ) q) / ncl cls q =
        D.G1M S q 1 - D.G1M S q 0 + (mdK T κ).lam) ∧
    ((cC : ℝ) + ((mdK T κ).ps.map (boundOf T.ps upP)).sum +
      ((mdK T κ).ts.map (boundOf T.ts upT)).sum < 0) := by
  simp only [scalarsOKM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hS⟩, hN⟩, hdp⟩, hdt⟩, hlp⟩, hlt⟩ := h
  have hG : ∀ q (a : ℚ), D.G1M S q a = (G1Mq T ubar E BD q a : ℝ) :=
    G1M_eq T S D hfd hm ubar hh E BD hE hBD
  have hG0 : ∀ q, D.G1M S q 0 = (G1Mq T ubar E BD q 0 : ℝ) := fun q => by simpa using hG q 0
  have hG1 : ∀ q, D.G1M S q 1 = (G1Mq T ubar E BD q 1 : ℝ) := fun q => by simpa using hG q 1
  refine ⟨?_, fun q hq => ?_, ?_⟩
  · simp only [hn, hG0, hc0]
    change (cC : ℝ) + (T.lam : ℝ) = _
    exact_mod_cast hc
  · rcases hS q with h0 | h1
    · exact absurd (by rw [hn q, h0]; simp) hq
    · change (shC T.md q - mgC T.md q) / ncl cls q = _ + (T.lam : ℝ)
      rw [shC_eq, mgC_eq, hn q, hG1, hG0]
      exact_mod_cast h1
  · change (cC : ℝ) + (T.ps.map (boundOf T.ps upP)).sum + (T.ts.map (boundOf T.ts upT)).sum < 0
    rw [boundOf_sum _ _ hdp hlp, boundOf_sum _ _ hdt hlt]
    have h3 := (Rat.cast_lt (K := ℝ)).mpr hN
    push_cast at h3 ⊢
    simp only [List.map_map, Function.comp_def, Rat.cast_intCast] at h3
    linarith

end D4Packing.CasePairs.T2f.Scal
