/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.FileCheck
public import MathlibExt.Geometry.JaswalSlices.Kron.L1

/-!
# The residual `r₁` is a constant

The multipliers of family `1` of a program have weights and vectors whose monomials all have
exponent `0` (`ConstP`). Then Jaswal's `sosFam p c 1 x` does not depend on `x`
(`sosFam_const`), so the polynomial `r1P p c` is the constant `C (r1Q p c)` (`r1P_eq_C`) and the
first residual bound is `l1 (r1P p c) = |r1Q p c|` (`l1_r1P`). With one multiplier of family `1`
(`sosFam_single`) the number `r1Q p c` is a computation on rationals.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices.Kron

open MvPolynomial D4Packing.Capture.Files D4Packing.SlicePolynomials
open SA

/-- Every monomial of the file polynomial `P` has all exponents `0`. -/
def ConstP (P : SPoly) : Bool := P.all fun ce => ce.2.all (· == 0)

/-- The family-`k` multipliers of `p` have constant weights and vectors. -/
def FamConst (p : Prog) (k : ℕ) : Prop :=
  ∀ m ∈ p.mults, m.fam = k → ∀ wv ∈ m.parts, ConstP wv.1 = true ∧ ∀ v ∈ wv.2, ConstP v = true

section
variable {α : Type} [SA α]

lemma zip_fold_const : ∀ (x y : List α) (es : List ℕ) (a : α), x.length = y.length →
    (∀ e ∈ es, e = 0) →
    (x.zip es).foldl (fun m xe => m * spow xe.1 xe.2) a =
      (y.zip es).foldl (fun m xe => m * spow xe.1 xe.2) a
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _ => rfl
  | x :: xs, y :: ys, e :: es, a, hl, he => by
      have he0 : e = 0 := he e List.mem_cons_self
      subst he0
      simp only [List.zip_cons_cons, List.foldl_cons]
      have hs : spow x 0 = spow y 0 := rfl
      rw [hs]
      exact zip_fold_const xs ys es _ (by simpa using hl)
        (fun e' h => he e' (List.mem_cons_of_mem _ h))

lemma pev_const (P : SPoly) (hP : ConstP P = true) (x y : List α) (hl : x.length = y.length) :
    pev P x = pev P y := by
  unfold pev
  refine List.foldl_ext _ _ _ fun acc ce hce => ?_
  unfold ConstP at hP
  rw [List.all_eq_true] at hP
  have he := hP ce hce
  rw [List.all_eq_true] at he
  rw [zip_fold_const x y ce.2 _ hl fun e h => by simpa using he e h]

lemma sosFam_const (p : Prog) (c : Cert) (k : ℕ) (h : FamConst p k) (x y : List α)
    (hl : x.length = y.length) : sosFam p c k x = sosFam p c k y := by
  unfold sosFam
  refine List.foldl_ext _ _ _ fun acc m hm => ?_
  rw [List.mem_filter, decide_eq_true_iff] at hm
  congr 2
  refine List.map_congr_left fun wv hwv => ?_
  have hc := h m hm.1 hm.2 wv hwv
  rw [pev_const _ hc.1 x y hl]
  congr 1
  exact List.map_congr_left fun v hv => pev_const _ (hc.2 v hv) x y hl

lemma sosFam_single (p : Prog) (c : Cert) (k : ℕ) (m : Mult)
    (h : p.mults.filter (·.fam = k) = [m]) (x : List α) :
    sosFam p c k x = ofRat 0 + sosVal c.den (c.block m.name)
      (m.parts.map fun wv => (pev wv.1 x, wv.2.map fun v => pev v x)) := by
  unfold sosFam; rw [h]; rfl

end

lemma saHom_C {σ : Type} : SAHom (fun q : ℚ => (C q : MvPolynomial σ ℚ)) :=
  ⟨fun a b => map_add C a b, fun a b => map_mul C a b, fun a b => map_sub C a b, fun _ => rfl⟩

/-- With constant family-`1` multipliers, `r₁` is the constant `r1Q`. -/
lemma r1P_eq_C (p : Prog) (c : Cert) (h : FamConst p 1) : r1P p c = C (r1Q p c) := by
  have h1 := (saHom_C (σ := Fin 1)).map_sosFam p c 1 [(0 : ℚ)]
  simp only [List.map_cons, List.map_nil] at h1
  unfold r1P r1Q
  rw [sosFam_const p c 1 h [X 0] [C 0] rfl, ← h1, map_neg, map_add]

/-- With constant family-`1` multipliers, `ε̄₁ = |r1Q|`. -/
lemma l1_r1P (p : Prog) (c : Cert) (h : FamConst p 1) : l1 (r1P p c) = |r1Q p c| := by
  rw [r1P_eq_C p c h, l1_C]

end MathlibExt.Geometry.JaswalSlices.Kron
