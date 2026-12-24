/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.FileDataM
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars

/-!
# The one-point conditions of a ladder file, as one rational check

T2d's `scalarsOK` (`TabScalars.lean`) for a `FileTabM` in any mode. Here
`G1M = FormData.G1 + Σ_k g1c + Σ_m (e_m + (b_m + d_m) a)`: in the discount mode
`g1c k q a = −δ_k(q) V_k(q, q) a`, in the other modes `0`. The moments' one-point parts are
computed from the tables (`momE`, `momBD`, `momC0`, each equal to the field of `MomTab.toPoly` by
cases), so a file needs no `norm_num` on its moment sums: `scalarsOKL` is one decidable check of
`hc`, `hS1` and `c + Σ L_p + Σ L_t < 0` for the moved terms `T.tab.md`, the pair bounds `upP` and the
triple bounds `upT` of the file, and `scalarsL_of` gives them in the form of `markedData_ofM`, with
`c = cC` and `L_p`, `L_t` read off `upP`, `upT` by `boundOf`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ladder.LScal

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.Ordinary
open D4Packing.CasePairs.Ordinary.FileTab
open scoped Classical

variable {c : ℕ}

/-- `e_m(q)` of a moment table (computable; `momE_eq`). -/
def momE : MomTab c → Fin c → ℚ
  | .square r w a, q => if q = r then w * a ^ 2 else 0
  | _, _ => 0

/-- `b_m(q) + d_m(q)` of a moment table (computable; `momBD_eq`). -/
def momBD : MomTab c → Fin c → ℚ
  | .square r w a, q => (if q = r then -2 * w * a else 0) + (if q = r then w else 0)
  | .clip r w h, q => (if q = r then w * h else 0) + (if q = r then -w else 0)
  | .mass M, q => 0 + (MomTab.ent M q q + 0)
  | .spreadVar r w n, q => 0 + ((if q = r ∧ q = r then -w else 0) + (if q = r then w * n else 0))
  | .spreadVert r w h k, q => (if q = r then -2 * w * k * h else 0) +
      ((if q = r ∧ q = r then w else 0) + (if q = r then -w else 0))

/-- `c₀` of a moment table (computable; `momC0_eq`). -/
def momC0 : MomTab c → ℚ
  | .spreadVert _ w h k => w * (k ^ 2 * h ^ 2 + k * h ^ 2)
  | _ => 0

theorem momE_eq (m : MomTab c) (q : Fin c) : m.toPoly.e q = momE m q := by
  cases m <;>
    simp only [MomTab.toPoly, momE, ClassPoly2.square, ClassPoly2.clip, ClassPoly2.mass,
      ClassPoly2.spreadVar, ClassPoly2.spreadVert, ClassPoly2.classForm] <;>
    (try split_ifs) <;> rfl

theorem momBD_eq (m : MomTab c) (q : Fin c) : m.toPoly.b q + m.toPoly.d q = momBD m q := by
  cases m <;>
    simp only [MomTab.toPoly, momBD, ClassPoly2.square, ClassPoly2.clip, ClassPoly2.mass,
      ClassPoly2.spreadVar, ClassPoly2.spreadVert, ClassPoly2.classForm] <;>
    first | rfl | ring

theorem momC0_eq (m : MomTab c) : m.toPoly.c0 = momC0 m := by
  cases m <;>
    simp only [MomTab.toPoly, momC0, ClassPoly2.square, ClassPoly2.clip, ClassPoly2.mass,
      ClassPoly2.spreadVar, ClassPoly2.spreadVert, ClassPoly2.classForm]

variable (T : FileTabM c)

/-- The discount correction `g1c k q a / a` of the file (computable). -/
def g1cQ (k : ℕ) (q : Fin c) : ℚ :=
  match T.mode with
  | .disc δ => -(((δ.getD (k - 1) []).getD q 0) * (T.tab.fd.Vq k q q : ℚ))
  | _ => 0

/-- `G1M(q, a)` in `ℚ`. -/
def G1Mq (ubar : Fin c → ℚ) (q : Fin c) (a : ℚ) : ℚ :=
  T.tab.G1q ubar q a + (∑ k ∈ range T.tab.fd.K, g1cQ T (k + 1) q) * a
    + ((T.moms.map fun m => momE m q).sum + (T.moms.map fun m => momBD m q).sum * a)

/-- `c₀` in `ℚ`. -/
def c0Q : ℚ := (T.moms.map momC0).sum

/-- The constant `c` of the file, from `hc`. -/
def cC (ubar : Fin c → ℚ) : ℚ :=
  c0Q T + ∑ q : Fin c, (T.tab.n.getD q 0 : ℚ) * G1Mq T ubar q 0 - T.tab.lam

theorem g1c_eq (k : ℕ) (q : Fin c) (a : ℝ) :
    T.fdm.g1c (k + 1) q a = (g1cQ T (k + 1) q : ℝ) * a := by
  unfold FormDataM.g1c g1cQ
  rcases hm : T.mode with _ | δ | _ <;>
    simp [FileTabM.fdm, hm, ModeTab.toMode]

theorem c0_eq : T.fdm.c0 = (c0Q T : ℝ) := by
  unfold FormDataM.c0 c0Q
  simp only [FileTabM.fdm, List.map_map, Function.comp_def, momC0_eq]
  rw [Rat.cast_list_sum, List.map_map]
  rfl

theorem G1M_eq {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ)
    (hh : ∀ r, S.h r = ubar r) (q : Fin c) (a : ℚ) :
    T.fdm.G1M S q a = (G1Mq T ubar q a : ℝ) := by
  have hz : ∀ (L : List (MomTab c)),
      (L.map fun m => ((m.toPoly.e q : ℝ) + (m.toPoly.b q : ℝ) * a + (m.toPoly.d q : ℝ) * a)).sum =
        (((L.map fun m => momE m q).sum + (L.map fun m => momBD m q).sum * a : ℚ) : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← momE_eq, ← momBD_eq]
      push_cast; ring
  unfold FormDataM.G1M G1Mq
  rw [sum_congr rfl fun k _ => g1c_eq T k q a]
  simp only [FileTabM.fdm, List.map_map, Function.comp_def]
  rw [hz, T.tab.G1_eq S ubar hh]
  push_cast
  rw [← sum_mul]

/-- **The one-point conditions of a ladder file and `c + Σ L < 0`, as one check.** -/
def scalarsOKL (ubar : Fin c → ℚ) (upP upT : List ℤ) : Bool :=
  (List.finRange c).all (fun q => decide (T.tab.n.getD q 0 = 0 ∨
    (T.tab.shCq q - T.tab.mgCq q) / (T.tab.n.getD q 0 : ℚ) =
      G1Mq T ubar q 1 - G1Mq T ubar q 0 + T.tab.lam)) &&
  decide (cC T ubar + (upP.sum : ℚ) + (upT.sum : ℚ) < 0) &&
  decide T.tab.ps.Nodup && decide T.tab.ts.Nodup &&
  decide (T.tab.ps.length = upP.length) && decide (T.tab.ts.length = upT.length)

/-- **The consequences of `scalarsOKL`**: `hc`, `hS1` and `hN` of `markedData_ofM` for
`D = T.fdm`, `M = T.tab.md`, `c = cC`, `L_p = boundOf T.tab.ps upP`, `L_t = boundOf T.tab.ts upT`,
on any system with mark bounds `ubar` and the file's class sizes. -/
theorem scalarsL_of {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ q, ncl S.cls q = (T.tab.n.getD q 0 : ℝ))
    (upP upT : List ℤ) (h : scalarsOKL T ubar upP upT = true) :
    ((cC T ubar : ℝ) + T.tab.md.lam = T.fdm.c0 + ∑ q, ncl S.cls q * T.fdm.G1M S q 0) ∧
    (∀ q, ncl S.cls q ≠ 0 →
      (shC T.tab.md q - mgC T.tab.md q) / ncl S.cls q =
        T.fdm.G1M S q 1 - T.fdm.G1M S q 0 + T.tab.md.lam) ∧
    ((cC T ubar : ℝ) + (T.tab.md.ps.map (boundOf T.tab.ps upP)).sum +
      (T.tab.md.ts.map (boundOf T.tab.ts upT)).sum < 0) := by
  simp only [scalarsOKL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨⟨hS, hN⟩, hdp⟩, hdt⟩, hlp⟩, hlt⟩ := h
  have hG : ∀ q (a : ℚ), T.fdm.G1M S q a = (G1Mq T ubar q a : ℝ) := G1M_eq T S ubar hh
  have hG0 : ∀ q, T.fdm.G1M S q 0 = (G1Mq T ubar q 0 : ℝ) := fun q => by simpa using hG q 0
  have hG1 : ∀ q, T.fdm.G1M S q 1 = (G1Mq T ubar q 1 : ℝ) := fun q => by simpa using hG q 1
  refine ⟨?_, fun q hq => ?_, ?_⟩
  · simp only [hn, hG0, c0_eq]
    change ((cC T ubar : ℚ) : ℝ) + (T.tab.lam : ℝ) = _
    unfold cC
    push_cast
    ring
  · rcases hS q with h0 | h1
    · exact absurd (by rw [hn q, h0]; simp) hq
    · change (shC T.tab.md q - mgC T.tab.md q) / ncl S.cls q = _ + (T.tab.lam : ℝ)
      rw [shC_eq, mgC_eq, hn q, hG1, hG0]
      exact_mod_cast h1
  · change (cC T ubar : ℝ) + (T.tab.ps.map (boundOf T.tab.ps upP)).sum +
      (T.tab.ts.map (boundOf T.tab.ts upT)).sum < 0
    rw [boundOf_sum _ _ hdp hlp, boundOf_sum _ _ hdt hlt]
    have h3 : ((cC T ubar + (upP.sum : ℚ) + (upT.sum : ℚ) : ℚ) : ℝ) < 0 := by exact_mod_cast hN
    rwa [Rat.cast_add, Rat.cast_add, Rat.cast_intCast, Rat.cast_intCast] at h3

end D4Packing.CasePairs.Ladder.LScal
