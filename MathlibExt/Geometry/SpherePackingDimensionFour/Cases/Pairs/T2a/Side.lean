/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Side conditions matching M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ExplicitCertificates
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Bounds
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Data.F27_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Data.F27_20_le
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Data.F27_20_ge

/-!
# Side conditions of the BB7-T2a certificates (`Cert2725F`, `Cert2720F`)

Proves that the file caps `b`, slopes `w`, and mark bounds `ubar` of:
- `pairs/27-25/two_class.json` (`Cert2725F`, Proposition 6.1),
- `pairs/27-20/s27_le_2.35.json` (`Cert2720F`, first conjunct, Section E.3),
- `pairs/27-20/s27_ge_2.35.json` (`Cert2720F`, second conjunct, Section E.3)
dominate the caps and meet the mark-bound inequalities of `ExplicitCertificates`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a

open D4Packing.CasePairs D4Packing.Cases D4Packing.MarkedBridge

/-- Dominance of `capGen` by the affine cap `capA` when `b₀ ≤ b` and `w₀ ≤ w`. -/
theorem capGen_le_capA_of_le {κ : Type} {v : κ → ℝ} {b0 w0 b w : κ → κ → ℝ}
    (hb : ∀ r s, b0 r s ≤ b r s) (hw : ∀ r s, w0 r s ≤ w r s)
    (r s : κ) {a b' : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b') :
    capGen v b0 w0 r s a b' ≤ capA b w r s a b' := by
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  unfold capA
  have h1 := hb r s
  have h2 := mul_le_mul_of_nonneg_right (hw r s) ha
  have h3 := mul_le_mul_of_nonneg_right (hw s r) hb'
  linarith

/-! ### Proposition 6.1 (`Cert2725F`), `pairs/27-25/two_class.json` -/

/-- File caps `b` of `pairs/27-25/two_class.json` in `ℝ`. -/
noncomputable def b27_25 (r s : Fin 2) : ℝ :=
  if r = 0 ∧ s = 0 then ((500000 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
  else if r = 1 ∧ s = 1 then ((553000 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
  else ((528812 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)

/-- File slopes `w` of `pairs/27-25/two_class.json` in `ℝ`. -/
noncomputable def w27_25 (r s : Fin 2) : ℝ :=
  if r = 0 then
    (if s = 0 then ((174718 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
     else ((146679 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ))
  else
    (if s = 0 then ((410867 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
     else ((354625 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ))

theorem h2725_eq_ubar (r : Fin 2) : h2725 r = (F27_25.ubar r : ℝ) := by
  fin_cases r <;> norm_num [h2725, F27_25.ubar]

theorem h2725_nonneg (r : Fin 2) : 0 ≤ h2725 r := by
  fin_cases r <;> norm_num [h2725]

theorem h2725_pos (r : Fin 2) : 0 < h2725 r := by
  fin_cases r <;> norm_num [h2725]

theorem caps_27_25 (r s : Fin 2) : b2725 r s ≤ b27_25 r s ∧ w2725 r s ≤ w27_25 r s := by
  fin_cases r <;> fin_cases s <;> norm_num [b2725, w2725, b27_25, w27_25]

theorem beta_27_25 (r s : Fin 2) (a b' : ℝ) (ha0 : 0 ≤ a) (_ : a ≤ h2725 r)
    (hb0 : 0 ≤ b') (_ : b' ≤ h2725 s) :
    capGen vStd b2725 w2725 r s a b' ≤ capA b27_25 w27_25 r s a b' :=
  capGen_le_capA_of_le (fun i j => (caps_27_25 i j).1) (fun i j => (caps_27_25 i j).2) r s ha0 hb0

/-! ### Section E.3 (`Cert2720F`, branch 1), `pairs/27-20/s27_le_2.35.json` -/

/-- File caps `b` of `pairs/27-20/s27_le_2.35.json` in `ℝ`. -/
noncomputable def b27_20_le (r s : Fin 2) : ℝ :=
  if r = 0 ∧ s = 0 then ((500000 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
  else if r = 1 ∧ s = 1 then ((552896 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
  else ((528750 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)

/-- File slopes `w` of `pairs/27-20/s27_le_2.35.json` in `ℝ`. -/
noncomputable def w27_20_le (r s : Fin 2) : ℝ :=
  if r = 0 then
    (if s = 0 then ((62543 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
     else ((52527 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ))
  else
    (if s = 0 then ((89383 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
     else ((76475 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ))

theorem stepH_27_20_le (r : Fin 2) :
    stepH (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753) r ≤ (F27_20_le.ubar r : ℝ) ∧
      (F27_20_le.ubar r : ℝ) ≤ 1 := by
  fin_cases r <;> norm_num [stepH, f2, F27_20_le.ubar]

theorem ubar_27_20_le_pos (r : Fin 2) : 0 < (F27_20_le.ubar r : ℝ) := by
  fin_cases r <;> norm_num [F27_20_le.ubar]

theorem caps_27_20_le (r s : Fin 2) :
    kapA (f2 2 2.115) r s ≤ b27_20_le r s ∧
      slopeW (f2 2 2.115) (stepV (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753))
        (f2 0.25017 0.35753) r s ≤ w27_20_le r s := by
  fin_cases r <;> fin_cases s <;>
    norm_num [kapA, kap, slopeW, stepV, f2, b27_20_le, w27_20_le]

theorem beta_27_20_le (r s : Fin 2) (a b' : ℝ) (ha0 : 0 ≤ a)
    (_ : a ≤ (F27_20_le.ubar r : ℝ)) (hb0 : 0 ≤ b') (_ : b' ≤ (F27_20_le.ubar s : ℝ)) :
    capGen (stepV (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753))
      (kapA (f2 2 2.115))
      (slopeW (f2 2 2.115) (stepV (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753))
        (f2 0.25017 0.35753)) r s a b' ≤ capA b27_20_le w27_20_le r s a b' :=
  capGen_le_capA_of_le (fun i j => (caps_27_20_le i j).1) (fun i j => (caps_27_20_le i j).2)
    r s ha0 hb0

/-! ### Section E.3 (`Cert2720F`, branch 2), `pairs/27-20/s27_ge_2.35.json` -/

/-- File caps `b` of `pairs/27-20/s27_ge_2.35.json` in `ℝ`. -/
noncomputable def b27_20_ge (r s : Fin 2) : ℝ :=
  if r = 0 ∧ s = 0 then ((500000 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
  else if r = 1 ∧ s = 1 then ((552896 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
  else ((528750 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)

/-- File slopes `w` of `pairs/27-20/s27_ge_2.35.json` in `ℝ`. -/
noncomputable def w27_20_ge (r s : Fin 2) : ℝ :=
  if r = 0 then
    (if s = 0 then ((21100 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
     else ((17688 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ))
  else
    (if s = 0 then ((32000 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)
     else ((27242 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ))

theorem stepH_27_20_ge (r : Fin 2) :
    stepH (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128) r ≤ (F27_20_ge.ubar r : ℝ) ∧
      (F27_20_ge.ubar r : ℝ) ≤ 1 := by
  fin_cases r <;> norm_num [stepH, f2, F27_20_ge.ubar]

theorem ubar_27_20_ge_pos (r : Fin 2) : 0 < (F27_20_ge.ubar r : ℝ) := by
  fin_cases r <;> norm_num [F27_20_ge.ubar]

theorem caps_27_20_ge (r s : Fin 2) :
    kapA (f2 2 2.115) r s ≤ b27_20_ge r s ∧
      slopeW (f2 2 2.115) (stepV (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128))
        (f2 0.0844 0.128) r s ≤ w27_20_ge r s := by
  fin_cases r <;> fin_cases s <;>
    norm_num [kapA, kap, slopeW, stepV, f2, b27_20_ge, w27_20_ge]

theorem beta_27_20_ge (r s : Fin 2) (a b' : ℝ) (ha0 : 0 ≤ a)
    (_ : a ≤ (F27_20_ge.ubar r : ℝ)) (hb0 : 0 ≤ b') (_ : b' ≤ (F27_20_ge.ubar s : ℝ)) :
    capGen (stepV (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128))
      (kapA (f2 2 2.115))
      (slopeW (f2 2 2.115) (stepV (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128))
        (f2 0.0844 0.128)) r s a b' ≤ capA b27_20_ge w27_20_ge r s a b' :=
  capGen_le_capA_of_le (fun i j => (caps_27_20_ge i j).1) (fun i j => (caps_27_20_ge i j).2)
    r s ha0 hb0

end D4Packing.CasePairs.T2a
