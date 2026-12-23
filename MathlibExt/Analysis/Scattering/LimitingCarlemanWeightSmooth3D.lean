/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightNecessity3D
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# 3D Limiting Carleman Weights: the smooth model (AH83, rung N5, part 2)

The algebra `C3` of smooth real functions on `ℝ³` (`ContDiff ℝ ∞`), with the partial derivatives
`dC i` as commuting derivations (`dC_comm`, Schwarz), point evaluations `evAt`, point separation
(`c3_sep`), and inverses of nonvanishing functions (`c3_units`). With the coordinate `xC = x₀`
it is a `Coord3`, so the Nil metric `nilOn smoothCoord` lives on smooth functions.

* `nil_smooth_not_isLCW_of_cotton`: **the Nil metric admits no smooth limiting Carleman weight
  on `ℝ³`**, conditional only on `CottonDetConformal` (rung N4, conformal invariance of
  `det CY = 0`, proved in a separate thread's file).

Note: `IsLCW` quantifies over all `ℝ`-algebra maps `C3 → ℝ`, which include the point
evaluations; that is all the proof uses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/-- `ℝ³`. -/
abbrev E3 := Fin 3 → ℝ

/-- Smooth functions on `ℝ³` as a subalgebra of all functions. -/
def smoothSub : Subalgebra ℝ (E3 → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; exact ha.mul hb
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; exact ha.add hb
  algebraMap_mem' r := by
    change ContDiff ℝ ∞ (fun _ => r)
    exact contDiff_const

/-- Smooth real functions on `ℝ³`. -/
abbrev C3 := ↥smoothSub

lemma mem_smoothSub {f : E3 → ℝ} : f ∈ smoothSub ↔ ContDiff ℝ ∞ f := Iff.rfl

lemma smooth (f : C3) : ContDiff ℝ ∞ (f : E3 → ℝ) := mem_smoothSub.mp f.2

/-- The partial derivative `∂_i f` of a function on `ℝ³`. -/
noncomputable def pd (i : Fin 3) (f : E3 → ℝ) : E3 → ℝ := fun x => fderiv ℝ f x (Pi.single i 1)

lemma pd_smooth (i : Fin 3) {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pd i f) := by
  have := hf.fderiv_right (m := ∞) (by simp)
  exact this.clm_apply contDiff_const


lemma diff_of_smooth {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E3) : DifferentiableAt ℝ f x :=
  (hf.differentiable (by simp)).differentiableAt

/-- `∂_i` as a linear map. -/
noncomputable def dLin (i : Fin 3) : C3 →ₗ[ℝ] C3 where
  toFun f := ⟨pd i f, mem_smoothSub.mpr (pd_smooth i (smooth f))⟩
  map_add' f g := by
    apply Subtype.ext; funext x
    simp only [pd, Subalgebra.coe_add]
    rw [fderiv_add (diff_of_smooth (smooth f) x) (diff_of_smooth (smooth g) x)]; rfl
  map_smul' c f := by
    apply Subtype.ext; funext x
    simp only [pd, Subalgebra.coe_smul, RingHom.id_apply]
    rw [fderiv_const_smul (diff_of_smooth (smooth f) x)]; rfl

/-- `∂_i` as a derivation of `C3`. -/
noncomputable def dC (i : Fin 3) : Derivation ℝ C3 C3 :=
  Derivation.mk' (dLin i) fun f g => by
    apply Subtype.ext; funext x
    simp only [dLin, LinearMap.coe_mk, AddHom.coe_mk, pd, Subalgebra.coe_mul, smul_eq_mul,
      Subalgebra.coe_add, Pi.add_apply, Pi.mul_apply]
    rw [fderiv_mul (diff_of_smooth (smooth f) x) (diff_of_smooth (smooth g) x)]
    simp

lemma dC_apply (i : Fin 3) (f : C3) (x : E3) : (dC i f : E3 → ℝ) x = pd i f x := rfl

theorem dC_comm (i j : Fin 3) (f : C3) : dC i (dC j f) = dC j (dC i f) := by
  apply Subtype.ext; funext x
  simp only [dC_apply, pd]
  have hs := ((smooth f).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have h1 : ∀ k l : Fin 3, fderiv ℝ (fun y => fderiv ℝ (f : E3 → ℝ) y (Pi.single l 1)) x
      (Pi.single k 1) = fderiv ℝ (fderiv ℝ (f : E3 → ℝ)) x (Pi.single k 1) (Pi.single l 1) := by
    intro k l
    rw [fderiv_clm_apply (((smooth f).fderiv_right (m := 1) (by simp)).differentiable
      (by simp)).differentiableAt (differentiableAt_const _)]
    simp
  change fderiv ℝ (fun y => fderiv ℝ (f : E3 → ℝ) y (Pi.single j 1)) x (Pi.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ (f : E3 → ℝ) y (Pi.single i 1)) x (Pi.single j 1)
  rw [h1, h1, hs]

/-- Evaluation at a point of `ℝ³`. -/
def evAt (p : E3) : C3 →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ => ℝ) p).comp smoothSub.val

lemma evAt_apply (p : E3) (f : C3) : evAt p f = (f : E3 → ℝ) p := rfl

theorem c3_sep (x : C3) (hx : ∀ ev : C3 →ₐ[ℝ] ℝ, ev x = 0) : x = 0 := by
  apply Subtype.ext; funext p; exact hx (evAt p)

theorem c3_units (x : C3) (hx : ∀ ev : C3 →ₐ[ℝ] ℝ, ev x ≠ 0) : IsUnit x := by
  have hne : ∀ p, (x : E3 → ℝ) p ≠ 0 := fun p => hx (evAt p)
  refine IsUnit.of_mul_eq_one
    (⟨fun p => ((x : E3 → ℝ) p)⁻¹, mem_smoothSub.mpr ((smooth x).inv hne)⟩ : C3) ?_
  apply Subtype.ext; funext p
  simp [hne p]

/-- The coordinate function `x₀`. -/
def xC : C3 :=
  ⟨fun p => p 0, mem_smoothSub.mpr
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff⟩

theorem dC_x (i : Fin 3) : dC i xC = if i = 0 then 1 else 0 := by
  apply Subtype.ext; funext p
  simp only [dC_apply, pd, xC]
  have : fderiv ℝ (fun p : E3 => p 0) p =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).fderiv
  rw [this]
  split_ifs with h <;> subst_vars <;> simp [*]


/-- `ℝ³` with smooth functions and the coordinate `x₀`. -/
def smoothCoord : Coord3 C3 where
  d := dC
  x := xC
  hx0 := by rw [dC_x]; rfl
  hx1 := by rw [dC_x]; rfl
  hx2 := by rw [dC_x]; rfl

instance : Nontrivial C3 := ⟨⟨0, 1, fun h => by
  have := congrArg (evAt 0) h; simp [evAt_apply] at this⟩⟩

/-- **Nil has no smooth LCW on `ℝ³`**, conditional only on rung N4 (`CottonDetConformal`). -/
theorem nil_smooth_not_isLCW_of_cotton (hN4 : CottonDetConformal (nilOn smoothCoord)) (f : C3) :
    ¬ IsLCW (nilOn smoothCoord) f :=
  nilOn_not_isLCW smoothCoord (fun i j x => dC_comm i j x) c3_sep c3_units hN4 f

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
