/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D

/-!
# The true `d_F` in box coordinates: the chain-rule identity (tensor rigidity 4f, C1)

`GaugeCoeffToBox3D` computes the box-chart coefficients `dsCoefR (E, c, Γ)` of the conjugated
symmetric gradient and proves #1693's bounds from bounds on `(E, c, Γ)`. It leaves open that the
TRUE operator has those coefficients. This file proves it, pointwise.

Fix a scattering chart `ch`, a box `b = (x_j, y_j)` with `x_j ≠ 0` and its box map
`Φ = boxMap b` (`Z ↦ (x_j + x_j² X, y_j + x_j Y)`, #1719 / `ScatCommutatorBound3D`), and a real
transport factor `s` (in the application `s(Z) = (x_j⁴ ρ(Φ Z))^{1/2}`, `ρ = x^{2r-4}`; only
`s Z ≠ 0` and differentiability are used). The transport of a one-form is
`(T w)(Z) = s(Z) w(Φ Z)`. Then (`chain_dsF`), at every point where the data are differentiable,

`s(Z) (d_F w)(Φ Z)_k = Σ_{l,m} α_{m,k,l}(Z) ∂_m (T w)_l(Z) + Σ_l α_{0,k,l}(Z) (T w)_l(Z)`,

with `α = dsCoefR (E Z, c Z, Γ Z)` and

* `E Z i = Φ'⁻¹ V_i(Φ Z)` (`frameBox`, the frame in box coordinates),
* `c Z i = V_i(F/x)(Φ Z) − (∂_{E Z i} s)(Z) / s(Z)` (`cBox`; for `s = (x_j⁴ρ∘Φ)^{1/2}` the second
  term is `½ V_i log ρ`, the extra zeroth-order term of the one-measure convention),
* `Γ Z = ch.Γ (Φ Z)` (`ΓBox`).

So the left side is `T(d_F w)` and the right side is #1693's `Σ_m α_m ∂_m W + α_0 W` at
`W = T w`: the identity "`T_j d_F T_j⁻¹` has coefficients `dsCoefR (E, c, Γ)`" of STATUS_COEFF.
Combined with `dsCoef_true_eq` (true = frozen + deviation), the deviation passed to
`gaugeCoeffToBox` is `(frameBox − stdE, cBox − stdC F, ΓBox − modelΓ)`. Its bounds on the polar
chart are C2, not proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugeChainBox3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (ScatChart Vec3C Sym6 toSym6 symIdx symCoef)
open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D (dsCoefR dsCoefG kd dsCoef stdE stdC
  dsCoef_true_eq)
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (alphaF)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (modelΓ)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (boxLin boxMap hasFDerivAt_boxMap)
open Real

/-- Shorthand for `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## The inverse of the box chart's linear part -/

/-- `Φ'⁻¹`: `(V₀, V₁, V₂) ↦ (V₀ / x_j², V₁ / x_j, V₂ / x_j)`. -/
def boxLinInv (b : ℝ × (Fin 2 → ℝ)) (V : E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![V 0 / b.1 ^ 2, V 1 / b.1, V 2 / b.1]

lemma boxLin_boxLinInv {b : ℝ × (Fin 2 → ℝ)} (hb : b.1 ≠ 0) (V : E3) :
    boxLin b (boxLinInv b V) = V := by
  ext i
  fin_cases i <;> simp [boxLin, boxLinInv] <;> field_simp

/-- A vector in the standard basis. -/
lemma clm_apply_eq_sum (f : E3 →L[ℝ] ℂ) (e : E3) :
    f e = ∑ m, (e m : ℂ) * f (EuclideanSpace.single m 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e]
  simp [map_sum, Complex.real_smul]

/-! ## The transported data -/

variable (ch : ScatChart) (F : ℝ) (b : ℝ × (Fin 2 → ℝ)) (s : E3 → ℝ)

/-- The frame in box coordinates, `E Z i m = (Φ'⁻¹ V_i(Φ Z))_m`. -/
def frameBox (Z : E3) : Fin 3 → Fin 3 → ℝ := fun i m => boxLinInv b (ch.frame (boxMap b Z) i) m

/-- The zeroth-order term in box coordinates, `c Z i = V_i(F/x)(Φ Z) − ∂_{E Z i} s / s`. -/
def cBox (Z : E3) : Fin 3 → ℝ := fun i =>
  fderiv ℝ (fun z => F / ch.x z) (boxMap b Z) (ch.frame (boxMap b Z) i) -
    fderiv ℝ s Z (boxLinInv b (ch.frame (boxMap b Z) i)) / s Z

/-- The connection in box coordinates (a function of the point only). -/
def ΓBox (Z : E3) : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k i j => ch.Γ (boxMap b Z) k i j

/-- The transport `(T w)(Z) = s(Z) w(Φ Z)`, componentwise. -/
def tr (w : E3 → Vec3C) (l : Fin 3) (Z : E3) : ℂ := (s Z : ℂ) * w (boxMap b Z) l

/-! ## Three derivative computations -/

variable {ch F b s}

/-- The exponential conjugation: `V(e^{F/x} w_j) = e^{F/x} (V w_j + V(F/x) w_j)`. -/
lemma fderiv_exp_smul {w : E3 → Vec3C} {z : E3} (hx : DifferentiableAt ℝ ch.x z) (hx0 : ch.x z ≠ 0)
    (j : Fin 3) (hw : DifferentiableAt ℝ (fun z => w z j) z) (V : E3) :
    fderiv ℝ (fun z => ((rexp (F / ch.x z) : ℂ) • w z) j) z V =
      (rexp (F / ch.x z) : ℂ) * (fderiv ℝ (fun z => w z j) z V +
        (fderiv ℝ (fun z => F / ch.x z) z V : ℂ) * w z j) := by
  have h0 : DifferentiableAt ℝ (fun z => F / ch.x z) z := by
    fun_prop (disch := exact hx0)
  have h1 : HasFDerivAt (fun z => F / ch.x z) (fderiv ℝ (fun z => F / ch.x z) z) z :=
    h0.hasFDerivAt
  have h2 := h1.exp
  have h3 : HasFDerivAt (fun z => (rexp (F / ch.x z) : ℂ))
      (Complex.ofRealCLM.comp (rexp (F / ch.x z) • fderiv ℝ (fun z => F / ch.x z) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h2
  have h4 := h3.mul hw.hasFDerivAt
  have e : (fun z => ((rexp (F / ch.x z) : ℂ) • w z) j) =
      (fun z => (rexp (F / ch.x z) : ℂ)) * fun z => w z j := by
    funext z; simp
  rw [e, h4.fderiv]
  simp
  ring

/-- The chain rule through the box map: `V w_l(Φ Z) = ∂_{Φ'⁻¹ V} (w_l ∘ Φ)(Z)`. -/
lemma fderiv_boxMap {w : E3 → Vec3C} {Z : E3} (hb : b.1 ≠ 0) (l : Fin 3)
    (hw : DifferentiableAt ℝ (fun z => w z l) (boxMap b Z)) (V : E3) :
    fderiv ℝ (fun z => w z l) (boxMap b Z) V =
      fderiv ℝ (fun Z => w (boxMap b Z) l) Z (boxLinInv b V) := by
  have h := hw.hasFDerivAt.comp Z (hasFDerivAt_boxMap b Z)
  rw [show (fun Z => w (boxMap b Z) l) = (fun z => w z l) ∘ boxMap b from rfl, h.fderiv,
    ContinuousLinearMap.comp_apply, boxLin_boxLinInv hb]

/-- Differentiating the transport: `∂_e (T w)_l = (∂_e s) w_l(Φ Z) + s ∂_e (w_l ∘ Φ)`. -/
lemma fderiv_tr {w : E3 → Vec3C} {Z : E3} (l : Fin 3) (hs : DifferentiableAt ℝ s Z)
    (hw : DifferentiableAt ℝ (fun Z => w (boxMap b Z) l) Z) (e : E3) :
    fderiv ℝ (tr b s w l) Z e = (fderiv ℝ s Z e : ℂ) * w (boxMap b Z) l +
      (s Z : ℂ) * fderiv ℝ (fun Z => w (boxMap b Z) l) Z e := by
  have h3 : HasFDerivAt (fun Z => (s Z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ s Z)) Z :=
    Complex.ofRealCLM.hasFDerivAt.comp Z hs.hasFDerivAt
  have h4 := h3.mul hw.hasFDerivAt
  rw [show tr b s w l = (fun Z => (s Z : ℂ)) * fun Z => w (boxMap b Z) l from rfl, h4.fderiv]
  simp
  ring

lemma exp_neg_div (x : ℝ) : (rexp (-F / x) : ℂ) = ((rexp (F / x) : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_div]

/-- **C1, the chain-rule identity**: the transported true `d_F` has coefficients
`dsCoefR (frameBox, cBox, ΓBox)` in box coordinates. -/
theorem chain_dsF (hb : b.1 ≠ 0) {w : E3 → Vec3C} {Z : E3}
    (hs : DifferentiableAt ℝ s Z) (hs0 : s Z ≠ 0)
    (hx : DifferentiableAt ℝ ch.x (boxMap b Z)) (hx0 : ch.x (boxMap b Z) ≠ 0)
    (hw : ∀ l, DifferentiableAt ℝ (fun z => w z l) (boxMap b Z)) (k : Fin 6) :
    (s Z : ℂ) * ch.dsF F w (boxMap b Z) k =
      ∑ l, ∑ m, (dsCoefR (frameBox ch b Z) (cBox ch F b s Z) (ΓBox ch b Z) (some m) k l : ℂ) *
          fderiv ℝ (tr b s w l) Z (EuclideanSpace.single m 1) +
        ∑ l, (dsCoefR (frameBox ch b Z) (cBox ch F b s Z) (ΓBox ch b Z) none k l : ℂ) *
          tr b s w l Z := by
  set z := boxMap b Z with hz
  have hs0' : (s Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
  have hwc : ∀ l, DifferentiableAt ℝ (fun Z => w (boxMap b Z) l) Z := fun l =>
    DifferentiableAt.comp (g := fun z => w z l) Z (hw l)
      (hasFDerivAt_boxMap b Z).differentiableAt
  have K : ∀ a l, fderiv ℝ (fun z => w z l) z (ch.frame z a) =
      ((∑ m, (frameBox ch b Z a m : ℂ) * fderiv ℝ (tr b s w l) Z (EuclideanSpace.single m 1)) -
        ((fderiv ℝ s Z (boxLinInv b (ch.frame z a)) / s Z : ℝ) : ℂ) * tr b s w l Z) /
          (s Z : ℂ) := by
    intro a l
    have h1 := fderiv_tr (s := s) (w := w) l hs (hwc l) (boxLinInv b (ch.frame z a))
    rw [clm_apply_eq_sum] at h1
    simp only [frameBox, ← hz]
    rw [h1, fderiv_boxMap hb l (hw l), tr]
    push_cast
    field_simp
    ring
  have Wl : ∀ l, w z l = tr b s w l Z / (s Z : ℂ) := fun l => by
    rw [tr, hz]; field_simp
  have Ke : ∀ a i, fderiv ℝ (fun z => ((rexp (F / ch.x z) : ℂ) • w z) i) z (ch.frame z a) =
      (rexp (F / ch.x z) : ℂ) * (fderiv ℝ (fun z => w z i) z (ch.frame z a) +
        (fderiv ℝ (fun z => F / ch.x z) z (ch.frame z a) : ℂ) * w z i) := fun a i =>
    fderiv_exp_smul hx hx0 i (hw i) _
  have hex : ((rexp (F / ch.x z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [show ch.dsF F w z k = (rexp (-F / ch.x z) : ℂ) * ((symCoef k : ℂ) *
      ch.dsym (fun z => (rexp (F / ch.x z) : ℂ) • w z) z (symIdx k).1 (symIdx k).2) from rfl]
  simp only [ScatChart.dsym, ScatChart.frameD]
  rw [Ke, Ke]
  simp only [K, exp_neg_div, PiLp.smul_apply, smul_eq_mul]
  generalize ((rexp (F / ch.x z) : ℝ) : ℂ) = E at hex ⊢
  fin_cases k <;>
    simp [symIdx, symCoef, dsCoefR, dsCoefG, kd, Fin.sum_univ_three, Wl, cBox, ΓBox,
      ScatChart.Γs, ← hz] <;>
    field_simp <;> ring

/-! ## The deviation that `gaugeCoeffToBox` takes -/

variable (ch F b s)

/-- The frame deviation `E − e`. -/
def devE (Z : E3) : Fin 3 → Fin 3 → ℝ := frameBox ch b Z - stdE

/-- The zeroth-order deviation `c + F e₀`. -/
def devC (Z : E3) : Fin 3 → ℝ := cBox ch F b s Z - stdC F

/-- The connection deviation `Γ − Γ_model`. -/
def devΓ (a₁ a₂ b' : ℝ) (Z : E3) : Fin 3 → Fin 3 → Fin 3 → ℝ := ΓBox ch b Z - modelΓ a₁ a₂ b'

variable {ch F b s}

/-- **C1 in #1693's form**: the transported true `d_F` is `Σ_m α_m ∂_m W + α_0 W` with
`α = alphaF F a₁ a₂ b' + dsCoef (devE, devC, devΓ)` (frozen + deviation), for any frozen
parameters `a₁ a₂ b'`; the deviation is exactly what `gaugeCoeffToBox` bounds. -/
theorem chain_dsF_dev (a₁ a₂ b' : ℝ) (hb : b.1 ≠ 0) {w : E3 → Vec3C} {Z : E3}
    (hs : DifferentiableAt ℝ s Z) (hs0 : s Z ≠ 0)
    (hx : DifferentiableAt ℝ ch.x (boxMap b Z)) (hx0 : ch.x (boxMap b Z) ≠ 0)
    (hw : ∀ l, DifferentiableAt ℝ (fun z => w z l) (boxMap b Z)) (k : Fin 6) :
    (s Z : ℂ) * ch.dsF F w (boxMap b Z) k =
      ∑ l, ∑ m, (alphaF F a₁ a₂ b' (some m) k l Z +
          dsCoef (devE ch b) (devC ch F b s) (devΓ ch b a₁ a₂ b') (some m) k l Z) *
          fderiv ℝ (tr b s w l) Z (EuclideanSpace.single m 1) +
        ∑ l, (alphaF F a₁ a₂ b' none k l Z +
          dsCoef (devE ch b) (devC ch F b s) (devΓ ch b a₁ a₂ b') none k l Z) * tr b s w l Z := by
  have h : ∀ o k l, (dsCoefR (frameBox ch b Z) (cBox ch F b s Z) (ΓBox ch b Z) o k l : ℂ) =
      alphaF F a₁ a₂ b' o k l Z +
        dsCoef (devE ch b) (devC ch F b s) (devΓ ch b a₁ a₂ b') o k l Z := fun o k l => by
    rw [← dsCoef_true_eq]
    simp [dsCoef, devE, devC, devΓ]
  rw [chain_dsF hb hs hs0 hx hx0 hw k]
  simp only [h]

end MathlibExt.Analysis.Scattering.GaugeChainBox3D
