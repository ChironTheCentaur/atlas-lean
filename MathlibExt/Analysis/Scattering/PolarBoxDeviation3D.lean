/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeChainBox3D
public import MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D
public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-!
# Polar cap chart deviation from the frozen model in box coordinates (tensor rigidity 4f, C2)

C1 (`GaugeChainBox3D.chain_dsF_dev`) writes the transported true `d_F` as the frozen operator plus
a deviation `(devE, devC, devΓ)`, for the box map `Z ↦ (x_j + x_j² X, y_j + x_j Y)`. On the polar
cap chart the box is the ruling (b') box `Φ = boxMapA (1/ρ_j) x_j c` (#1737), affine in the
chart's own coordinates `w = (w₀, y)` with base point `c = (w_j, y_j)`, `x_j = xc c`, `ρ_j = ρc c`.

* `chain_dsF_G`: C1's identity for ANY affine box map `Φ` with linear part `L` and a right inverse
  `Linv` of `L` (C1's proof, unchanged); `chain_dsF_A` / `chain_dsF_dev_A` for `boxMapA`.
* Exact formulas on the polar chart, `Δ = a t² Z₀`, `E = e^Δ`, `X = xc(Φ Z) = t + ρ_j (E − 1)`:
  `devE` is diagonal with `devE 0 0 = X² / (ρc(Φ Z) a t²) − 1`, `devE i i = X / t − 1`;
  for the transport factor `s Z = σ X^q`, `devC = (−q X, 0, 0)` (`V₀(F/x) = −F` exactly);
  `devΓ = Γp(Φ Z) − modelΓ` with the bend frozen at the centre.
* Bounds on the box `S_L = {|Z_i| ≤ L}` with `4 t L ≤ 1`, all `O(t)`, from the Christoffel bounds
  `|chr| ≤ X0`, `‖D chr‖ ≤ X1` on `Φ '' S_L` (named hypotheses, proved elsewhere).
* `polarBox_gaugeCoeff`: the hypotheses of `GaugeCoeffToBox3D.gaugeCoeffToBox` for the cut
  deviations `ψ · dev` (`ψ = 1` on `supp φ`), with explicit constants; `ψ · dev` is `C¹`.

No mathematical novelty is claimed: this is the bookkeeping of the frozen-coefficient step of
P. Stefanov, G. Uhlmann, A. Vasy, *Inverting the local geodesic X-ray transform on tensors*,
J. Anal. Math. 136 (2018), 151–208.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarBoxDeviation3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (ScatChart Vec3C Sym6 toSym6 symIdx symCoef
  modelΓ bendMat)
open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D (dsCoefR dsCoefG kd dsCoef stdE stdC
  dsCoef_true_eq)
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (alphaF)
open MathlibExt.Analysis.Scattering.GaugeChainBox3D (clm_apply_eq_sum fderiv_exp_smul exp_neg_div)
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA boxMapA_apply)
open Real

/-- Shorthand for `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## C1 for any affine box map -/

section Generic

variable (ch : ScatChart) (F : ℝ) (Φ : E3 → E3) (Linv : E3 → E3) (s : E3 → ℝ)

/-- The frame in box coordinates, `E Z i m = (Linv V_i(Φ Z))_m`. -/
def frameG (Z : E3) : Fin 3 → Fin 3 → ℝ := fun i m => Linv (ch.frame (Φ Z) i) m

/-- The zeroth-order term in box coordinates, `c Z i = V_i(F/x)(Φ Z) − ∂_{E Z i} s / s`. -/
def cG (Z : E3) : Fin 3 → ℝ := fun i =>
  fderiv ℝ (fun z => F / ch.x z) (Φ Z) (ch.frame (Φ Z) i) -
    fderiv ℝ s Z (Linv (ch.frame (Φ Z) i)) / s Z

/-- The connection in box coordinates. -/
def ΓG (Z : E3) : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k i j => ch.Γ (Φ Z) k i j

/-- The transport `(T w)(Z) = s(Z) w(Φ Z)`, componentwise. -/
def trG (w : E3 → Vec3C) (l : Fin 3) (Z : E3) : ℂ := (s Z : ℂ) * w (Φ Z) l

variable {ch F Φ Linv s}

lemma fderiv_compG {L : E3 →L[ℝ] E3} (hΦ : ∀ Z, HasFDerivAt Φ L Z) (hL : ∀ V, L (Linv V) = V)
    {w : E3 → Vec3C} {Z : E3} (l : Fin 3)
    (hw : DifferentiableAt ℝ (fun z => w z l) (Φ Z)) (V : E3) :
    fderiv ℝ (fun z => w z l) (Φ Z) V = fderiv ℝ (fun Z => w (Φ Z) l) Z (Linv V) := by
  have h := hw.hasFDerivAt.comp Z (hΦ Z)
  rw [show (fun Z => w (Φ Z) l) = (fun z => w z l) ∘ Φ from rfl, h.fderiv,
    ContinuousLinearMap.comp_apply, hL]

lemma fderiv_trG {w : E3 → Vec3C} {Z : E3} (l : Fin 3) (hs : DifferentiableAt ℝ s Z)
    (hw : DifferentiableAt ℝ (fun Z => w (Φ Z) l) Z) (e : E3) :
    fderiv ℝ (trG Φ s w l) Z e = (fderiv ℝ s Z e : ℂ) * w (Φ Z) l +
      (s Z : ℂ) * fderiv ℝ (fun Z => w (Φ Z) l) Z e := by
  have h3 : HasFDerivAt (fun Z => (s Z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ s Z)) Z :=
    Complex.ofRealCLM.hasFDerivAt.comp Z hs.hasFDerivAt
  have h4 := h3.mul hw.hasFDerivAt
  rw [show trG Φ s w l = (fun Z => (s Z : ℂ)) * fun Z => w (Φ Z) l from rfl, h4.fderiv]
  simp
  ring

/-- **C1 for any affine box map**: the transported true `d_F` has coefficients
`dsCoefR (frameG, cG, ΓG)`. -/
theorem chain_dsF_G {L : E3 →L[ℝ] E3} (hΦ : ∀ Z, HasFDerivAt Φ L Z)
    (hL : ∀ V, L (Linv V) = V) {w : E3 → Vec3C} {Z : E3}
    (hs : DifferentiableAt ℝ s Z) (hs0 : s Z ≠ 0)
    (hx : DifferentiableAt ℝ ch.x (Φ Z)) (hx0 : ch.x (Φ Z) ≠ 0)
    (hw : ∀ l, DifferentiableAt ℝ (fun z => w z l) (Φ Z)) (k : Fin 6) :
    (s Z : ℂ) * ch.dsF F w (Φ Z) k =
      ∑ l, ∑ m, (dsCoefR (frameG ch Φ Linv Z) (cG ch F Φ Linv s Z) (ΓG ch Φ Z) (some m) k l : ℂ) *
          fderiv ℝ (trG Φ s w l) Z (EuclideanSpace.single m 1) +
        ∑ l, (dsCoefR (frameG ch Φ Linv Z) (cG ch F Φ Linv s Z) (ΓG ch Φ Z) none k l : ℂ) *
          trG Φ s w l Z := by
  set z := Φ Z with hz
  have hs0' : (s Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
  have hwc : ∀ l, DifferentiableAt ℝ (fun Z => w (Φ Z) l) Z := fun l =>
    DifferentiableAt.comp (g := fun z => w z l) Z (hw l) (hΦ Z).differentiableAt
  have K : ∀ a l, fderiv ℝ (fun z => w z l) z (ch.frame z a) =
      ((∑ m, (frameG ch Φ Linv Z a m : ℂ) *
          fderiv ℝ (trG Φ s w l) Z (EuclideanSpace.single m 1)) -
        ((fderiv ℝ s Z (Linv (ch.frame z a)) / s Z : ℝ) : ℂ) * trG Φ s w l Z) /
          (s Z : ℂ) := by
    intro a l
    have h1 := fderiv_trG (Φ := Φ) (s := s) (w := w) l hs (hwc l) (Linv (ch.frame z a))
    rw [clm_apply_eq_sum] at h1
    simp only [frameG, ← hz]
    rw [h1, fderiv_compG hΦ hL l (hw l), trG]
    push_cast
    field_simp
    ring
  have Wl : ∀ l, w z l = trG Φ s w l Z / (s Z : ℂ) := fun l => by
    rw [trG, hz]; field_simp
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
    simp [symIdx, symCoef, dsCoefR, dsCoefG, kd, Fin.sum_univ_three, Wl, cG, ΓG,
      ScatChart.Γs, ← hz] <;>
    field_simp <;> ring

end Generic

/-! ## The ruling (b') box map `boxMapA a t c` -/

/-- The linear part `diag(a t², t, t)` of `boxMapA a t c`, as a continuous linear map. -/
def boxLinA (a t : ℝ) : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (diagLin (boxScaleA a t))

lemma boxLinA_apply (a t : ℝ) (Z : E3) (i : Fin 3) : boxLinA a t Z i = boxScaleA a t i * Z i :=
  diagLin_apply _ _ _

theorem hasFDerivAt_boxMapA (a t : ℝ) (c Z : E3) : HasFDerivAt (boxMapA a t c) (boxLinA a t) Z := by
  have : boxMapA a t c = fun Z => c + boxLinA a t Z := rfl
  rw [this]
  exact (boxLinA a t).hasFDerivAt.const_add _

/-- `Φ'⁻¹ = diag(1/(a t²), 1/t, 1/t)`. -/
def boxLinInvA (a t : ℝ) (V : E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![V 0 / (a * t ^ 2), V 1 / t, V 2 / t]

lemma boxLinInvA_apply (a t : ℝ) (V : E3) :
    boxLinInvA a t V 0 = V 0 / (a * t ^ 2) ∧ boxLinInvA a t V 1 = V 1 / t ∧
      boxLinInvA a t V 2 = V 2 / t := by
  simp [boxLinInvA]

lemma boxLinA_boxLinInvA {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) (V : E3) :
    boxLinA a t (boxLinInvA a t V) = V := by
  ext i
  fin_cases i <;> simp [boxLinA_apply, boxLinInvA, boxScaleA] <;> field_simp

section BoxA

variable (ch : ScatChart) (F a t : ℝ) (c : E3) (s : E3 → ℝ)

/-- The frame in (b') box coordinates. -/
abbrev frameBoxA : E3 → Fin 3 → Fin 3 → ℝ := frameG ch (boxMapA a t c) (boxLinInvA a t)
/-- The zeroth-order term in (b') box coordinates. -/
abbrev cBoxA : E3 → Fin 3 → ℝ := cG ch F (boxMapA a t c) (boxLinInvA a t) s
/-- The connection in (b') box coordinates. -/
abbrev ΓBoxA : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ := ΓG ch (boxMapA a t c)
/-- The (b') transport. -/
abbrev trA (w : E3 → Vec3C) (l : Fin 3) : E3 → ℂ := trG (boxMapA a t c) s w l

/-- The frame deviation `E − e`. -/
def devEA (Z : E3) : Fin 3 → Fin 3 → ℝ := frameBoxA ch a t c Z - stdE
/-- The zeroth-order deviation `c + F e₀`. -/
def devCA (Z : E3) : Fin 3 → ℝ := cBoxA ch F a t c s Z - stdC F
/-- The connection deviation `Γ − Γ_model`. -/
def devΓA (a₁ a₂ b' : ℝ) (Z : E3) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ΓBoxA ch a t c Z - modelΓ a₁ a₂ b'

variable {ch F a t c s}

/-- **C1 for the (b') box.** -/
theorem chain_dsF_A (ha : a ≠ 0) (ht : t ≠ 0) {w : E3 → Vec3C} {Z : E3}
    (hs : DifferentiableAt ℝ s Z) (hs0 : s Z ≠ 0)
    (hx : DifferentiableAt ℝ ch.x (boxMapA a t c Z)) (hx0 : ch.x (boxMapA a t c Z) ≠ 0)
    (hw : ∀ l, DifferentiableAt ℝ (fun z => w z l) (boxMapA a t c Z)) (k : Fin 6) :
    (s Z : ℂ) * ch.dsF F w (boxMapA a t c Z) k =
      ∑ l, ∑ m, (dsCoefR (frameBoxA ch a t c Z) (cBoxA ch F a t c s Z) (ΓBoxA ch a t c Z)
          (some m) k l : ℂ) * fderiv ℝ (trA a t c s w l) Z (EuclideanSpace.single m 1) +
        ∑ l, (dsCoefR (frameBoxA ch a t c Z) (cBoxA ch F a t c s Z) (ΓBoxA ch a t c Z)
          none k l : ℂ) * trA a t c s w l Z :=
  chain_dsF_G (hasFDerivAt_boxMapA a t c) (boxLinA_boxLinInvA ha ht) hs hs0 hx hx0 hw k

/-- **C1 in #1693's form for the (b') box**: frozen + deviation. -/
theorem chain_dsF_dev_A (a₁ a₂ b' : ℝ) (ha : a ≠ 0) (ht : t ≠ 0) {w : E3 → Vec3C} {Z : E3}
    (hs : DifferentiableAt ℝ s Z) (hs0 : s Z ≠ 0)
    (hx : DifferentiableAt ℝ ch.x (boxMapA a t c Z)) (hx0 : ch.x (boxMapA a t c Z) ≠ 0)
    (hw : ∀ l, DifferentiableAt ℝ (fun z => w z l) (boxMapA a t c Z)) (k : Fin 6) :
    (s Z : ℂ) * ch.dsF F w (boxMapA a t c Z) k =
      ∑ l, ∑ m, (alphaF F a₁ a₂ b' (some m) k l Z +
          dsCoef (devEA ch a t c) (devCA ch F a t c s) (devΓA ch a t c a₁ a₂ b') (some m) k l Z) *
          fderiv ℝ (trA a t c s w l) Z (EuclideanSpace.single m 1) +
        ∑ l, (alphaF F a₁ a₂ b' none k l Z +
          dsCoef (devEA ch a t c) (devCA ch F a t c s) (devΓA ch a t c a₁ a₂ b') none k l Z) *
          trA a t c s w l Z := by
  have h : ∀ o k l, (dsCoefR (frameBoxA ch a t c Z) (cBoxA ch F a t c s Z) (ΓBoxA ch a t c Z)
      o k l : ℂ) = alphaF F a₁ a₂ b' o k l Z +
        dsCoef (devEA ch a t c) (devCA ch F a t c s) (devΓA ch a t c a₁ a₂ b') o k l Z :=
    fun o k l => by
      rw [← dsCoef_true_eq]
      simp [dsCoef, devEA, devCA, devΓA]
  rw [chain_dsF_A ha ht hs hs0 hx hx0 hw k]
  simp only [h]

end BoxA


/-! ## Scalar facts on the box: `Δ = a t² z`, `E = e^Δ`, `X = t + p (E − 1)` -/

section Scalar

/-- The box hypotheses in scalar form: `p = ρ_j > t = x_j > 0`, `a = 1 / p`, `|z| ≤ L`,
`4 t L ≤ 1`. -/
structure BoxScalar (p t L : ℝ) : Prop where
  t_pos : 0 < t
  t_lt : t < p
  L_nonneg : 0 ≤ L
  small : 4 * t * L ≤ 1

variable {p t L : ℝ}

namespace BoxScalar

variable (h : BoxScalar p t L)
include h

lemma p_pos : 0 < p := h.t_pos.trans h.t_lt

lemma at_le_one : p⁻¹ * t ≤ 1 := by
  rw [inv_mul_le_iff₀ h.p_pos]; linarith [h.t_lt]

lemma at2_le : p⁻¹ * t ^ 2 ≤ t := by
  have := h.at_le_one; have ht := h.t_pos
  calc p⁻¹ * t ^ 2 = (p⁻¹ * t) * t := by ring
    _ ≤ 1 * t := by gcongr
    _ = t := one_mul t

lemma abs_Δ_le {z : ℝ} (hz : |z| ≤ L) : |p⁻¹ * t ^ 2 * z| ≤ t * L := by
  have h0 : 0 ≤ p⁻¹ * t ^ 2 := by have := h.p_pos; positivity
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul h.at2_le hz (abs_nonneg _) h.t_pos.le

lemma tL_le : t * L ≤ 1 / 4 := by linarith [h.small]

lemma abs_E_sub_one {z : ℝ} (hz : |z| ≤ L) :
    |rexp (p⁻¹ * t ^ 2 * z) - 1| ≤ 2 * (p⁻¹ * t ^ 2 * |z|) := by
  have h1 := h.abs_Δ_le hz
  have h2 : |p⁻¹ * t ^ 2 * z| ≤ 1 := by linarith [h.tL_le]
  have h3 := Real.abs_exp_sub_one_le h2
  have h0 : 0 ≤ p⁻¹ * t ^ 2 := by have := h.p_pos; positivity
  rwa [abs_mul, abs_of_nonneg h0] at h3

lemma E_ge {z : ℝ} (hz : |z| ≤ L) : 3 / 4 ≤ rexp (p⁻¹ * t ^ 2 * z) := by
  have h1 := h.abs_Δ_le hz
  have h2 := Real.add_one_le_exp (p⁻¹ * t ^ 2 * z)
  have := neg_abs_le (p⁻¹ * t ^ 2 * z)
  linarith [h.tL_le]

lemma E_le {z : ℝ} (hz : |z| ≤ L) : rexp (p⁻¹ * t ^ 2 * z) ≤ 3 / 2 := by
  have h1 := h.abs_E_sub_one hz
  have h2 := h.abs_Δ_le hz
  have h0 : 0 ≤ p⁻¹ * t ^ 2 := by have := h.p_pos; positivity
  rw [abs_mul, abs_of_nonneg h0] at h2
  have := le_abs_self (rexp (p⁻¹ * t ^ 2 * z) - 1)
  linarith [h.tL_le]

/-- `|X − t| = p |E − 1| ≤ 2 t² L`. -/
lemma abs_X_sub {z : ℝ} (hz : |z| ≤ L) :
    |t + p * (rexp (p⁻¹ * t ^ 2 * z) - 1) - t| ≤ 2 * t ^ 2 * L := by
  have hp := h.p_pos
  rw [show t + p * (rexp (p⁻¹ * t ^ 2 * z) - 1) - t = p * (rexp (p⁻¹ * t ^ 2 * z) - 1) by ring,
    abs_mul, abs_of_pos hp]
  have h1 := h.abs_E_sub_one hz
  calc p * |rexp (p⁻¹ * t ^ 2 * z) - 1| ≤ p * (2 * (p⁻¹ * t ^ 2 * |z|)) := by gcongr
    _ = 2 * t ^ 2 * |z| := by field_simp
    _ ≤ 2 * t ^ 2 * L := by gcongr

lemma X_bounds {z : ℝ} (hz : |z| ≤ L) :
    t / 2 ≤ t + p * (rexp (p⁻¹ * t ^ 2 * z) - 1) ∧
      t + p * (rexp (p⁻¹ * t ^ 2 * z) - 1) ≤ 3 / 2 * t := by
  have h1 := h.abs_X_sub hz
  have ht := h.t_pos
  have h2 : 2 * t ^ 2 * L ≤ t / 2 := by nlinarith [h.small]
  constructor <;> [have := neg_abs_le (t + p * (rexp (p⁻¹ * t ^ 2 * z) - 1) - t);
    have := le_abs_self (t + p * (rexp (p⁻¹ * t ^ 2 * z) - 1) - t)] <;> linarith

end BoxScalar

/-- `X(z) = t + p (e^{a t² z} − 1)`, `a = 1/p`: the boundary distance along the box. -/
def Xh (p t z : ℝ) : ℝ := t + p * (rexp (p⁻¹ * t ^ 2 * z) - 1)

/-- The tangential frame deviation `X / t − 1`. -/
def g11 (p t z : ℝ) : ℝ := Xh p t z / t - 1

/-- The normal frame deviation `(X / t)² e^{−Δ} − 1`. -/
def g00 (p t z : ℝ) : ℝ := (Xh p t z / t) ^ 2 * rexp (-(p⁻¹ * t ^ 2 * z)) - 1

/-- The zeroth-order deviation `−q X`. -/
def gC (q p t z : ℝ) : ℝ := -q * Xh p t z

lemma hasDerivAt_Xh (p t z : ℝ) (hp : p ≠ 0) :
    HasDerivAt (Xh p t) (t ^ 2 * rexp (p⁻¹ * t ^ 2 * z)) z := by
  have h1 : HasDerivAt (fun z => p⁻¹ * t ^ 2 * z) (p⁻¹ * t ^ 2) z := by
    simpa using (hasDerivAt_id z).const_mul (p⁻¹ * t ^ 2)
  have h2 := ((h1.exp.sub_const 1).const_mul p).const_add t
  exact h2.congr_deriv (by field_simp)

lemma hasDerivAt_g11 (p t z : ℝ) (hp : p ≠ 0) :
    HasDerivAt (g11 p t) (t ^ 2 * rexp (p⁻¹ * t ^ 2 * z) / t) z :=
  ((hasDerivAt_Xh p t z hp).div_const t).sub_const 1

lemma hasDerivAt_g00 (p t z : ℝ) (hp : p ≠ 0) :
    HasDerivAt (g00 p t)
      (2 * (Xh p t z / t) * (t ^ 2 * rexp (p⁻¹ * t ^ 2 * z) / t) *
          rexp (-(p⁻¹ * t ^ 2 * z)) +
        (Xh p t z / t) ^ 2 * (rexp (-(p⁻¹ * t ^ 2 * z)) * -(p⁻¹ * t ^ 2))) z := by
  have hu := (hasDerivAt_Xh p t z hp).div_const t
  have h1 : HasDerivAt (fun z => -(p⁻¹ * t ^ 2 * z)) (-(p⁻¹ * t ^ 2)) z := by
    have h0 := hasDerivAt_mul_const (x := z) (-(p⁻¹ * t ^ 2))
    convert h0 using 1
    funext y; ring
  exact (((hu.pow 2).mul h1.exp).sub_const 1).congr_deriv (by simp)

lemma hasDerivAt_gC (q p t z : ℝ) (hp : p ≠ 0) :
    HasDerivAt (gC q p t) (-q * (t ^ 2 * rexp (p⁻¹ * t ^ 2 * z))) z :=
  (hasDerivAt_Xh p t z hp).const_mul (-q)

namespace BoxScalar

variable (h : BoxScalar p t L)
include h

lemma abs_g11_le {z : ℝ} (hz : |z| ≤ L) : |g11 p t z| ≤ 2 * t * L := by
  have h1 := h.abs_X_sub hz
  have ht := h.t_pos
  rw [g11, show Xh p t z / t - 1 = (Xh p t z - t) / t by field_simp, abs_div, abs_of_pos ht,
    div_le_iff₀ ht]
  unfold Xh; nlinarith

lemma abs_u_sub_one {z : ℝ} (hz : |z| ≤ L) : |Xh p t z / t - 1| ≤ 1 / 2 := by
  have := h.abs_g11_le hz; rw [g11] at this; linarith [h.tL_le]

lemma abs_g00_le {z : ℝ} (hz : |z| ≤ L) : |g00 p t z| ≤ 10 * t * L := by
  set u := Xh p t z / t
  set E := rexp (p⁻¹ * t ^ 2 * z)
  have hu := h.abs_g11_le hz
  rw [g11] at hu
  have hu2 := h.abs_u_sub_one hz
  have hE := h.abs_E_sub_one hz
  have hE1 := h.E_ge hz
  have hΔ := h.abs_Δ_le hz
  have h0 : 0 ≤ p⁻¹ * t ^ 2 := by have := h.p_pos; positivity
  rw [abs_mul, abs_of_nonneg h0] at hΔ
  have hEpos : 0 < E := Real.exp_pos _
  have hinv : rexp (-(p⁻¹ * t ^ 2 * z)) = E⁻¹ := Real.exp_neg _
  have key : g00 p t z = (u - 1) * (u + 1) * E⁻¹ + (1 - E) * E⁻¹ := by
    rw [g00, hinv]; field_simp; ring
  rw [key]
  have hEi : E⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ hEpos (by norm_num)]; linarith
  have hEi0 : 0 ≤ E⁻¹ := inv_nonneg.2 hEpos.le
  have a1 : |(u - 1) * (u + 1) * E⁻¹| ≤ 2 * t * L * (5 / 2) * (4 / 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hEi0]
    have : |u + 1| ≤ 5 / 2 := by
      rw [abs_le]; constructor <;> [have := neg_abs_le (u - 1); have := le_abs_self (u - 1)] <;>
        linarith
    have ht := h.t_pos; have hL := h.L_nonneg
    gcongr
  have ht := h.t_pos; have hL := h.L_nonneg
  have a2 : |(1 - E) * E⁻¹| ≤ 2 * (t * L) * (4 / 3) := by
    rw [abs_mul, abs_of_nonneg hEi0, abs_sub_comm]
    gcongr
    linarith
  have := abs_add_le ((u - 1) * (u + 1) * E⁻¹) ((1 - E) * E⁻¹)
  have ht := h.t_pos; have hL := h.L_nonneg
  nlinarith

lemma abs_gC_le (q : ℝ) {z : ℝ} (hz : |z| ≤ L) : |gC q p t z| ≤ 3 / 2 * |q| * t := by
  have hX := h.X_bounds hz
  have h2 : Xh p t z ≤ 3 / 2 * t := hX.2
  have hXpos : 0 < Xh p t z := lt_of_lt_of_le (by linarith [h.t_pos]) hX.1
  rw [gC, abs_mul, abs_neg, abs_of_pos hXpos]
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg q)
  linarith

lemma abs_dg11_le {z : ℝ} (hz : |z| ≤ L) :
    |t ^ 2 * rexp (p⁻¹ * t ^ 2 * z) / t| ≤ 3 / 2 * t := by
  have ht := h.t_pos
  have hE := h.E_le hz
  rw [show t ^ 2 * rexp (p⁻¹ * t ^ 2 * z) / t = t * rexp (p⁻¹ * t ^ 2 * z) by field_simp,
    abs_of_pos (by positivity)]
  nlinarith

lemma abs_dg00_le {z : ℝ} (hz : |z| ≤ L) :
    |2 * (Xh p t z / t) * (t ^ 2 * rexp (p⁻¹ * t ^ 2 * z) / t) * rexp (-(p⁻¹ * t ^ 2 * z)) +
        (Xh p t z / t) ^ 2 * (rexp (-(p⁻¹ * t ^ 2 * z)) * -(p⁻¹ * t ^ 2))| ≤ 6 * t := by
  set u := Xh p t z / t
  set E := rexp (p⁻¹ * t ^ 2 * z)
  have ht := h.t_pos
  have hEpos : 0 < E := Real.exp_pos _
  have hinv : rexp (-(p⁻¹ * t ^ 2 * z)) = E⁻¹ := Real.exp_neg _
  have hu2 := h.abs_u_sub_one hz
  have hu0 : 1 / 2 ≤ u ∧ u ≤ 3 / 2 := by
    constructor <;> [have := neg_abs_le (u - 1); have := le_abs_self (u - 1)] <;> linarith
  have hE1 := h.E_ge hz
  have hEi : E⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ hEpos (by norm_num)]; linarith
  have hEi0 : 0 ≤ E⁻¹ := inv_nonneg.2 hEpos.le
  have hat := h.at2_le
  have h0 : 0 ≤ p⁻¹ * t ^ 2 := by have := h.p_pos; positivity
  rw [hinv, show 2 * u * (t ^ 2 * E / t) * E⁻¹ + u ^ 2 * (E⁻¹ * -(p⁻¹ * t ^ 2)) =
      2 * u * t - u ^ 2 * E⁻¹ * (p⁻¹ * t ^ 2) by field_simp; ring]
  have b1 : 0 ≤ u ^ 2 * E⁻¹ * (p⁻¹ * t ^ 2) := by positivity
  have b2 : u ^ 2 * E⁻¹ * (p⁻¹ * t ^ 2) ≤ (9 / 4) * (4 / 3) * t := by
    have : u ^ 2 ≤ 9 / 4 := by nlinarith
    calc u ^ 2 * E⁻¹ * (p⁻¹ * t ^ 2) ≤ (9 / 4) * (4 / 3) * t := by gcongr
      _ = _ := rfl
  rw [abs_le]; constructor <;> nlinarith

lemma abs_dgC_le (q : ℝ) {z : ℝ} (hz : |z| ≤ L) :
    |-q * (t ^ 2 * rexp (p⁻¹ * t ^ 2 * z))| ≤ 3 / 2 * |q| * t ^ 2 := by
  have hE := h.E_le hz
  have ht := h.t_pos
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < t ^ 2 * rexp (p⁻¹ * t ^ 2 * z))]
  have h1 : t ^ 2 * rexp (p⁻¹ * t ^ 2 * z) ≤ t ^ 2 * (3 / 2) :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg q)
  linarith

end BoxScalar

end Scalar


/-! ## Norms on `ℝ³` -/

lemma abs_apply_le_norm (V : E3) (i : Fin 3) : |V i| ≤ ‖V‖ := by
  have h := MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.norm_sq_E3' V
  have : V i ^ 2 ≤ ‖V‖ ^ 2 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2)]
  simpa [abs_norm] using sq_le_sq.mp this

lemma norm_proj_le (i : Fin 3) : ‖(EuclideanSpace.proj i : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun V => by
    simpa [Real.norm_eq_abs] using abs_apply_le_norm V i

lemma proj0_apply (v : E3) : (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) v = v 0 := rfl

/-- A function of the first coordinate. -/
lemma hasFDerivAt_coord0 {f : ℝ → ℝ} {f' : ℝ} {w : E3} (hf : HasDerivAt f f' (w 0)) :
    HasFDerivAt (fun w : E3 => f (w 0)) (f' • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) w := by
  have h := hf.hasFDerivAt.comp w (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  exact h.congr_fderiv (by ext v; simp [mul_comm])

lemma norm_smul_proj_le (f' : ℝ) : ‖f' • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)‖ ≤ |f'| := by
  rw [norm_smul, Real.norm_eq_abs]
  have := norm_proj_le 0
  nlinarith [abs_nonneg f']

/-- `‖diag(a t², t, t)‖ ≤ t` when `0 ≤ a t² ≤ t`. -/
lemma norm_boxLinA_le {a t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a * t ^ 2) (hat : a * t ^ 2 ≤ t) :
    ‖boxLinA a t‖ ≤ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun Z => ?_
  have h1 := MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.norm_sq_E3' (boxLinA a t Z)
  have h2 := MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.norm_sq_E3' Z
  simp only [boxLinA_apply, boxScaleA] at h1
  simp at h1
  have h3 : ‖boxLinA a t Z‖ ^ 2 ≤ (t * ‖Z‖) ^ 2 := by
    rw [h1, show (t * ‖Z‖) ^ 2 = t ^ 2 * ‖Z‖ ^ 2 by ring, h2]
    have : (a * t ^ 2 * Z 0) ^ 2 ≤ (t * Z 0) ^ 2 := by
      have h4 : (a * t ^ 2) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (Z 0))]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

/-- On the box `{|Z_i| ≤ L}`, `‖Z‖ ≤ 2 L`. -/
lemma norm_le_of_box {L : ℝ} {Z : E3} (hZ : ∀ i, |Z i| ≤ L) : ‖Z‖ ≤ 2 * L := by
  have h2 := MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.norm_sq_E3' Z
  have hL : 0 ≤ L := (abs_nonneg _).trans (hZ 0)
  have : ‖Z‖ ^ 2 ≤ (2 * L) ^ 2 := by
    rw [h2]
    have a0 := sq_le_sq' (neg_le_of_abs_le (hZ 0)) (le_of_abs_le (hZ 0))
    have a1 := sq_le_sq' (neg_le_of_abs_le (hZ 1)) (le_of_abs_le (hZ 1))
    have a2 := sq_le_sq' (neg_le_of_abs_le (hZ 2)) (le_of_abs_le (hZ 2))
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 this

/-- The box `S_L = {Z : |Z_i| ≤ L}`. -/
def boxSet (L : ℝ) : Set E3 := {Z | ∀ i, |Z i| ≤ L}

lemma isClosed_boxSet (L : ℝ) : IsClosed (boxSet L) := by
  have : boxSet L = ⋂ i, {Z : E3 | |Z i| ≤ L} := by ext Z; simp [boxSet]
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs) continuous_const

lemma convex_boxSet (L : ℝ) : Convex ℝ (boxSet L) := by
  have : boxSet L = ⋂ i, {Z : E3 | |Z i| ≤ L} := by ext Z; simp [boxSet]
  rw [this]
  refine convex_iInter fun i => ?_
  have : {Z : E3 | |Z i| ≤ L} = (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (-L) L := by
    ext Z; simp [abs_le]
  rw [this]
  exact (convex_Icc _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

lemma zero_mem_boxSet {L : ℝ} (hL : 0 ≤ L) : (0 : E3) ∈ boxSet L := fun i => by simpa using hL

/-! ## Cutting off a deviation -/

/-- A deviation `g`, bounded with its derivative on a closed set `S`, cut off by `ψ`
(`|ψ| ≤ 1`, `‖∇ψ‖ ≤ Gψ`, `ψ = 0` off `S`), is `C¹` with explicit global bounds. -/
theorem cut_bounds {S : Set E3} (hS : IsClosed S) {ψ g : E3 → ℝ} {Gψ d0 d1 : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hg : ContDiff ℝ 1 g) (hψ1 : ∀ Z, |ψ Z| ≤ 1)
    (hGψ : ∀ Z, ‖fderiv ℝ ψ Z‖ ≤ Gψ) (hsupp : ∀ Z, ψ Z ≠ 0 → Z ∈ S)
    (hg0 : ∀ Z ∈ S, |g Z| ≤ d0) (hg1 : ∀ Z ∈ S, ‖fderiv ℝ g Z‖ ≤ d1) (hd0 : 0 ≤ d0)
    (hd1 : 0 ≤ d1) :
    ContDiff ℝ 1 (fun Z => ψ Z * g Z) ∧ (∀ Z, |ψ Z * g Z| ≤ d0) ∧
      ∀ Z, ‖fderiv ℝ (fun Z => ψ Z * g Z) Z‖ ≤ d1 + Gψ * d0 := by
  have hGψ0 : 0 ≤ Gψ := (norm_nonneg _).trans (hGψ 0)
  refine ⟨hψ.mul hg, fun Z => ?_, fun Z => ?_⟩
  · by_cases h0 : ψ Z = 0
    · simp [h0, hd0]
    · rw [abs_mul]
      have := hg0 Z (hsupp Z h0)
      have := abs_nonneg (g Z)
      nlinarith [hψ1 Z, abs_nonneg (ψ Z)]
  · by_cases hZ : Z ∈ S
    · have hdψ : DifferentiableAt ℝ ψ Z := (hψ.differentiable one_ne_zero) Z
      have hdg : DifferentiableAt ℝ g Z := (hg.differentiable one_ne_zero) Z
      rw [show (fun Z => ψ Z * g Z) = ψ * g from rfl, fderiv_mul hdψ hdg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have a1 : |ψ Z| * ‖fderiv ℝ g Z‖ ≤ d1 :=
        (mul_le_of_le_one_left (norm_nonneg _) (hψ1 Z)).trans (hg1 Z hZ)
      have a2 : |g Z| * ‖fderiv ℝ ψ Z‖ ≤ d0 * Gψ :=
        mul_le_mul (hg0 Z hZ) (hGψ Z) (norm_nonneg _) hd0
      linarith
    · have hev : (fun Z => ψ Z * g Z) =ᶠ[nhds Z] fun _ => 0 := by
        filter_upwards [hS.isOpen_compl.mem_nhds hZ] with W hW
        by_cases h0 : ψ W = 0
        · simp [h0]
        · exact absurd (hsupp W h0) hW
      rw [hev.fderiv_eq]
      simpa using (by positivity : (0 : ℝ) ≤ d1 + Gψ * d0)


/-! ## The polar cap chart: functions of `w₀` -/

section Polar

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀ xc ρc scale frame e e_apply diagCoef
  coef Γp chr pullMetric polarCapChart Form3D ρc_eq ρc_pos contDiff_chr contDiff_pullMetric
  pullMetric_pos chr_symm pullMetric_apply contDiff_coord)

variable {r d η : ℝ}

/-- `x` as a function of `τ = w₀`. -/
def xf (r d η τ : ℝ) : ℝ := s₀ r d η * (rexp τ - 1)
/-- `ρ` as a function of `τ = w₀`. -/
def ρf (r d η τ : ℝ) : ℝ := s₀ r d η * rexp τ

/-- A function of `w₀` with `|A| ≤ 2ρ` and `|A'| ≤ 3ρ` where `x ≥ 0`. -/
structure Good (r d η : ℝ) (A A' : ℝ → ℝ) : Prop where
  der : ∀ τ, HasDerivAt A (A' τ) τ
  bd : ∀ τ, 0 ≤ xf r d η τ → |A τ| ≤ 2 * ρf r d η τ ∧ |A' τ| ≤ 3 * ρf r d η τ

section GoodFns

variable (hs : 0 < s₀ r d η)
include hs

lemma ρf_pos (τ : ℝ) : 0 < ρf r d η τ := mul_pos hs (exp_pos τ)

lemma xf_le (τ : ℝ) : xf r d η τ ≤ ρf r d η τ := by
  simp only [xf, ρf]; nlinarith

omit hs in
lemma hasDerivAt_xf' (τ : ℝ) : HasDerivAt (xf r d η) (ρf r d η τ) τ := by
  exact ((Real.hasDerivAt_exp τ).sub_const 1).const_mul (s₀ r d η)

omit hs in
lemma hasDerivAt_ρf' (τ : ℝ) : HasDerivAt (ρf r d η) (ρf r d η τ) τ := by
  exact (Real.hasDerivAt_exp τ).const_mul (s₀ r d η)

lemma good_zero : Good r d η (fun _ => 0) (fun _ => 0) :=
  ⟨fun τ => hasDerivAt_const τ 0, fun τ _ => by
    have := ρf_pos hs τ; constructor <;> simp <;> linarith⟩

lemma good_x : Good r d η (xf r d η) (ρf r d η) :=
  ⟨hasDerivAt_xf', fun τ hx => by
    have := ρf_pos hs τ; have := xf_le hs τ
    rw [abs_of_nonneg hx, abs_of_pos (ρf_pos hs τ)]; constructor <;> linarith⟩

lemma good_ρ : Good r d η (ρf r d η) (ρf r d η) :=
  ⟨hasDerivAt_ρf', fun τ _ => by
    have := ρf_pos hs τ
    rw [abs_of_pos this]; constructor <;> linarith⟩

lemma x2_le {τ : ℝ} (hx : 0 ≤ xf r d η τ) :
    0 ≤ xf r d η τ ^ 2 / ρf r d η τ ∧ xf r d η τ ^ 2 / ρf r d η τ ≤ xf r d η τ := by
  have hρ := ρf_pos hs τ; have := xf_le hs τ
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hρ]; nlinarith

lemma x3_le {τ : ℝ} (hx : 0 ≤ xf r d η τ) :
    0 ≤ xf r d η τ ^ 3 / ρf r d η τ ^ 2 ∧ xf r d η τ ^ 3 / ρf r d η τ ^ 2 ≤ xf r d η τ := by
  have hρ := ρf_pos hs τ; have := xf_le hs τ
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : xf r d η τ ^ 2 ≤ ρf r d η τ ^ 2 := by nlinarith
  nlinarith [sq_nonneg (xf r d η τ)]

lemma good_x2 : Good r d η (fun τ => xf r d η τ ^ 2 / ρf r d η τ)
    (fun τ => 2 * xf r d η τ - xf r d η τ ^ 2 / ρf r d η τ) := by
  have hxf := hasDerivAt_xf' (r := r) (d := d) (η := η)
  have hρf := hasDerivAt_ρf' (r := r) (d := d) (η := η)
  refine ⟨fun τ => ?_, fun τ hx => ?_⟩
  · have h := ((hxf τ).pow 2).div (hρf τ) (ρf_pos hs τ).ne'
    have := (ρf_pos hs τ).ne'
    exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)
  · obtain ⟨h0, h1⟩ := x2_le hs hx
    have := ρf_pos hs τ; have := xf_le hs τ
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; constructor <;> linarith

lemma good_x3 : Good r d η (fun τ => xf r d η τ ^ 3 / ρf r d η τ ^ 2)
    (fun τ => 3 * (xf r d η τ ^ 2 / ρf r d η τ) - 2 * (xf r d η τ ^ 3 / ρf r d η τ ^ 2)) := by
  have hxf := hasDerivAt_xf' (r := r) (d := d) (η := η)
  have hρf := hasDerivAt_ρf' (r := r) (d := d) (η := η)
  refine ⟨fun τ => ?_, fun τ hx => ?_⟩
  · have h := ((hxf τ).pow 3).div ((hρf τ).pow 2)
      (pow_ne_zero 2 (ρf_pos hs τ).ne')
    have := (ρf_pos hs τ).ne'
    exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)
  · obtain ⟨h0, h1⟩ := x2_le hs hx
    obtain ⟨h2, h3⟩ := x3_le hs hx
    have := ρf_pos hs τ; have := xf_le hs τ
    rw [abs_of_nonneg h2, abs_le]; refine ⟨by linarith, by constructor <;> linarith⟩

lemma good_diag00 : Good r d η (fun τ => 2 * xf r d η τ - xf r d η τ ^ 2 / ρf r d η τ)
    (fun τ => 2 * ρf r d η τ - (2 * xf r d η τ - xf r d η τ ^ 2 / ρf r d η τ)) := by
  have hxf := hasDerivAt_xf' (r := r) (d := d) (η := η)
  have hρf := hasDerivAt_ρf' (r := r) (d := d) (η := η)
  refine ⟨fun τ => ((hxf τ).const_mul 2).sub ((good_x2 hs).der τ), fun τ hx => ?_⟩
  obtain ⟨h0, h1⟩ := x2_le hs hx
  have := ρf_pos hs τ; have := xf_le hs τ
  rw [abs_le, abs_le]; constructor <;> constructor <;> linarith

end GoodFns

lemma coord0_eq_xc (w : E3) : xc r d η w = xf r d η (w 0) := rfl
lemma coord0_eq_ρc (w : E3) : ρc r d η w = ρf r d η (w 0) := rfl

lemma good_ite (P : Prop) [Decidable P] {f f' g g' : ℝ → ℝ} (hf : Good r d η f f')
    (hg : Good r d η g g') :
    Good r d η (fun τ => if P then f τ else g τ) (fun τ => if P then f' τ else g' τ) := by
  by_cases h : P
  · simp only [h, ite_true]; exact hf
  · simp only [h, ite_false]; exact hg

/-- The diagonal part of `Γp` as a function of `w₀` (mirrors `diagCoef`). -/
def Afun (r d η : ℝ) (k i j : Fin 3) (τ : ℝ) : ℝ :=
  if k = j then (if i = 0 then (if j = 0 then 2 * xf r d η τ - xf r d η τ ^ 2 / ρf r d η τ
    else xf r d η τ) else 0) else 0

/-- Its derivative. -/
def A'fun (r d η : ℝ) (k i j : Fin 3) (τ : ℝ) : ℝ :=
  if k = j then (if i = 0 then (if j = 0 then
    2 * ρf r d η τ - (2 * xf r d η τ - xf r d η τ ^ 2 / ρf r d η τ)
    else ρf r d η τ) else 0) else 0

/-- The coefficient part of `Γp` as a function of `w₀` (mirrors `coef`). -/
def Bfun (r d η : ℝ) (k i j : Fin 3) (τ : ℝ) : ℝ :=
  if k = 0 then
    (if i = 0 then (if j = 0 then xf r d η τ ^ 2 / ρf r d η τ else xf r d η τ)
      else (if j = 0 then xf r d η τ else ρf r d η τ))
  else
    (if i = 0 then (if j = 0 then xf r d η τ ^ 3 / ρf r d η τ ^ 2 else xf r d η τ ^ 2 / ρf r d η τ)
      else (if j = 0 then xf r d η τ ^ 2 / ρf r d η τ else xf r d η τ))

/-- Its derivative. -/
def B'fun (r d η : ℝ) (k i j : Fin 3) (τ : ℝ) : ℝ :=
  if k = 0 then
    (if i = 0 then (if j = 0 then 2 * xf r d η τ - xf r d η τ ^ 2 / ρf r d η τ else ρf r d η τ)
      else (if j = 0 then ρf r d η τ else ρf r d η τ))
  else
    (if i = 0 then (if j = 0 then
        3 * (xf r d η τ ^ 2 / ρf r d η τ) - 2 * (xf r d η τ ^ 3 / ρf r d η τ ^ 2)
      else 2 * xf r d η τ - xf r d η τ ^ 2 / ρf r d η τ)
      else (if j = 0 then 2 * xf r d η τ - xf r d η τ ^ 2 / ρf r d η τ else ρf r d η τ))

/-- **Shape of the connection coefficients**: `Γp k i j = A(w₀) + B(w₀) chr k i j` with `A, B`
`Good`. -/
theorem Γp_shape (hs : 0 < s₀ r d η) (k i j : Fin 3) :
    ∃ A A' B B' : ℝ → ℝ, Good r d η A A' ∧ Good r d η B B' ∧
      ∀ w : E3, (if k = j then diagCoef r d η w i j else 0) = A (w 0) ∧
        coef r d η w k i j = B (w 0) :=
  ⟨Afun r d η k i j, A'fun r d η k i j, Bfun r d η k i j, B'fun r d η k i j,
    good_ite _ (good_ite _ (good_ite _ (good_diag00 hs) (good_x hs)) (good_zero hs)) (good_zero hs),
    good_ite _ (good_ite _ (good_ite _ (good_x2 hs) (good_x hs))
        (good_ite _ (good_x hs) (good_ρ hs)))
      (good_ite _ (good_ite _ (good_x3 hs) (good_x2 hs)) (good_ite _ (good_x2 hs) (good_x hs))),
    fun _ => ⟨rfl, rfl⟩⟩

/-! ## The polar box: exact deviations -/

variable {O : E3 ≃ₗᵢ[ℝ] E3} {η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ r d η}
  {hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G}

/-- The polar box map of the centre `c`: `boxMapA (1/ρ_j) x_j c`. -/
abbrev polarBox (r d η : ℝ) (c : E3) : E3 → E3 :=
  boxMapA (ρc r d η c)⁻¹ (xc r d η c) c

lemma polarBox_zero_coord (c Z : E3) :
    polarBox r d η c Z 0 = c 0 + (ρc r d η c)⁻¹ * xc r d η c ^ 2 * Z 0 := by
  rw [boxMapA_apply]; simp [boxScaleA]

lemma polarBox_at_zero (c : E3) : polarBox r d η c 0 = c := by
  ext i; rw [boxMapA_apply]; simp

lemma ρc_polarBox (c Z : E3) :
    ρc r d η (polarBox r d η c Z) =
      ρc r d η c * rexp ((ρc r d η c)⁻¹ * xc r d η c ^ 2 * Z 0) := by
  rw [coord0_eq_ρc, polarBox_zero_coord]; simp only [ρf, ρc, Real.exp_add]; ring

lemma xc_polarBox (c Z : E3) :
    xc r d η (polarBox r d η c Z) = Xh (ρc r d η c) (xc r d η c) (Z 0) := by
  rw [coord0_eq_xc, polarBox_zero_coord]; simp only [xf, Xh, ρc, xc, Real.exp_add]; ring

lemma frame_coord (w : E3) (i m : Fin 3) :
    frame r d η w i m = if m = i then scale r d η w i else 0 := by
  simp [frame, e_apply]

/-- **The frame deviation, exactly**: diagonal, `g00` in the normal slot, `g11` tangentially. -/
theorem devEA_polar (c Z : E3) (ht : 0 < xc r d η c) (i m : Fin 3) :
    devEA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ (xc r d η c) c Z i m =
      if i = m then (if i = 0 then g00 (ρc r d η c) (xc r d η c) (Z 0)
        else g11 (ρc r d η c) (xc r d η c) (Z 0)) else 0 := by
  have hp := (ρc_pos hs c).ne'
  have hρ := (ρc_pos hs (polarBox r d η c Z)).ne'
  have ht' := ht.ne'
  have hE := Real.exp_pos ((ρc r d η c)⁻¹ * xc r d η c ^ 2 * Z 0)
  simp only [devEA, frameBoxA, frameG, Pi.sub_apply, stdE, kd]
  change boxLinInvA _ _ (frame r d η (polarBox r d η c Z) i) m - _ = _
  fin_cases i <;> fin_cases m <;>
    simp [boxLinInvA, frame_coord, scale, g00, g11, ← xc_polarBox, Real.exp_neg]
  rw [ρc_polarBox]; field_simp

/-- `V_i(F/x) = −F` in the normal slot, `0` tangentially, where `x ≠ 0`. -/
lemma fderiv_F_div_xc (hs : 0 < s₀ r d η) (F : ℝ) (w : E3) (hx : xc r d η w ≠ 0) (i : Fin 3) :
    fderiv ℝ (fun z => F / xc r d η z) w (frame r d η w i) = if i = 0 then -F else 0 := by
  have hρ := ρc_pos hs w
  have hd : HasDerivAt (fun τ => F / xf r d η τ)
      ((0 * xf r d η (w 0) - F * ρf r d η (w 0)) / xf r d η (w 0) ^ 2) (w 0) :=
    (hasDerivAt_const _ F).div (hasDerivAt_xf' (r := r) (d := d) (η := η) (w 0)) hx
  have hf := (hasFDerivAt_coord0 hd).fderiv
  rw [show (fun z => F / xc r d η z) = fun z : E3 => F / xf r d η (z 0) from rfl, hf]
  simp only [smul_apply, smul_eq_mul, proj0_apply]
  rw [frame_coord]
  fin_cases i <;> simp [scale, coord0_eq_xc, coord0_eq_ρc] at hx ⊢
  · have : ρf r d η (w 0) ≠ 0 := hρ.ne'
    field_simp

/-- **The zeroth-order deviation, exactly**, for a transport factor `s = σ x(Φ Z)^q` near `Z`. -/
theorem devCA_polar (c Z : E3) (ht : 0 < xc r d η c) (F σ q : ℝ) (hσ : σ ≠ 0) {s : E3 → ℝ}
    (hsZ : s =ᶠ[nhds Z] fun Z => σ * xc r d η (polarBox r d η c Z) ^ q)
    (hX : 0 < xc r d η (polarBox r d η c Z)) (i : Fin 3) :
    devCA (polarCapChart O r d η η₂ G hs hG) F (ρc r d η c)⁻¹ (xc r d η c) c s Z i =
      if i = 0 then gC q (ρc r d η c) (xc r d η c) (Z 0) else 0 := by
  set p := ρc r d η c with hpdef
  set t := xc r d η c with htdef
  have hp := ρc_pos hs c
  set X := Xh p t (Z 0) with hXdef
  have hXe : xc r d η (polarBox r d η c Z) = X := xc_polarBox c Z
  rw [hXe] at hX
  have hfun : (fun Z => σ * xc r d η (polarBox r d η c Z) ^ q) =
      fun Z : E3 => (fun z => σ * Xh p t z ^ q) (Z 0) := by
    funext Z; rw [xc_polarBox]
  have hd : HasDerivAt (fun z => σ * Xh p t z ^ q)
      (σ * (t ^ 2 * rexp (p⁻¹ * t ^ 2 * Z 0) * q * Xh p t (Z 0) ^ (q - 1))) (Z 0) :=
    ((hasDerivAt_Xh p t (Z 0) hp.ne').rpow_const (Or.inl hX.ne')).const_mul σ
  have hsd : fderiv ℝ s Z =
      (σ * (t ^ 2 * rexp (p⁻¹ * t ^ 2 * Z 0) * q * Xh p t (Z 0) ^ (q - 1))) •
        (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) := by
    rw [hsZ.fderiv_eq, hfun]; exact (hasFDerivAt_coord0 hd).fderiv
  have hsv : s Z = σ * X ^ q := by rw [hsZ.eq_of_nhds, hXe]
  simp only [devCA, cBoxA, cG, Pi.sub_apply, stdC, kd]
  change fderiv ℝ (fun z => F / xc r d η z) (polarBox r d η c Z)
      (frame r d η (polarBox r d η c Z) i) -
    fderiv ℝ s Z (boxLinInvA p⁻¹ t (frame r d η (polarBox r d η c Z) i)) / s Z - _ = _
  rw [fderiv_F_div_xc hs F _ (by rw [hXe]; exact hX.ne') i, hsd, hsv]
  simp only [smul_apply, smul_eq_mul]
  have hEpos := Real.exp_pos (p⁻¹ * t ^ 2 * Z 0)
  have hXq : X ^ (q - 1) = X ^ q / X := Real.rpow_sub_one hX.ne' q
  have hXq0 : 0 < X ^ q := Real.rpow_pos_of_pos hX q
  have hp' : p ≠ 0 := hp.ne'
  fin_cases i <;> simp [boxLinInvA, frame_coord, scale, gC, hXe, ← hXdef]
  · rw [ρc_polarBox, ← hpdef, ← htdef, hXq]
    field_simp
    ring


/-! ## The connection deviation, bend frozen at the centre -/

/-- The centre bend `a₁ = −ρ_j chr⁰₁₁(c) / 2`. -/
def a1C (r d η : ℝ) (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (c : E3) : ℝ := -(ρc r d η c * chr g c 0 1 1) / 2
/-- The centre bend `a₂ = −ρ_j chr⁰₂₂(c) / 2`. -/
def a2C (r d η : ℝ) (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (c : E3) : ℝ := -(ρc r d η c * chr g c 0 2 2) / 2
/-- The centre bend `b = −ρ_j chr⁰₁₂(c) / 2`. -/
def bC (r d η : ℝ) (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (c : E3) : ℝ := -(ρc r d η c * chr g c 0 1 2) / 2

/-- The block of `Γp` the model carries: `k = 0`, `i, j ≠ 0`. -/
def IsBlock (k i j : Fin 3) : Prop := k = 0 ∧ i ≠ 0 ∧ j ≠ 0

instance (k i j : Fin 3) : Decidable (IsBlock k i j) := by unfold IsBlock; infer_instance

lemma modelΓ_centre_block {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {c : E3}
    (hsym : chr g c 0 2 1 = chr g c 0 1 2) {k i j : Fin 3} (hb : IsBlock k i j) :
    modelΓ (a1C r d η g c) (a2C r d η g c) (bC r d η g c) k i j = ρc r d η c * chr g c k i j := by
  obtain ⟨rfl, hi, hj⟩ := hb
  fin_cases i <;> fin_cases j <;> simp_all [modelΓ, bendMat, a1C, a2C, bC] <;> ring

lemma modelΓ_off_block (a₁ a₂ b : ℝ) {k i j : Fin 3} (hb : ¬IsBlock k i j) :
    modelΓ a₁ a₂ b k i j = 0 := by
  unfold IsBlock at hb
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [modelΓ, bendMat]

lemma coef_block {w : E3} {k i j : Fin 3} (hb : IsBlock k i j) :
    coef r d η w k i j = ρc r d η w := by
  obtain ⟨rfl, hi, hj⟩ := hb
  fin_cases i <;> fin_cases j <;> simp_all [coef]

lemma diag_block {w : E3} {k i j : Fin 3} (hb : IsBlock k i j) :
    (if k = j then diagCoef r d η w i j else 0) = 0 := by
  obtain ⟨rfl, hi, hj⟩ := hb
  simp [Ne.symm hj]

lemma abs_coef_off_block (hs : 0 < s₀ r d η) {w : E3} (hx : 0 ≤ xc r d η w) {k i j : Fin 3}
    (hb : ¬IsBlock k i j) : |coef r d η w k i j| ≤ xc r d η w := by
  rw [coord0_eq_xc] at hx ⊢
  obtain ⟨h0, h1⟩ := x2_le hs hx
  obtain ⟨h2, h3⟩ := x3_le hs hx
  unfold IsBlock at hb
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all [coef, coord0_eq_xc, coord0_eq_ρc, abs_of_nonneg]

lemma abs_diag_le (hs : 0 < s₀ r d η) {w : E3} (hx : 0 ≤ xc r d η w) (k i j : Fin 3) :
    |if k = j then diagCoef r d η w i j else 0| ≤ 2 * xc r d η w := by
  rw [coord0_eq_xc] at hx ⊢
  obtain ⟨h0, h1⟩ := x2_le hs hx
  split_ifs
  · fin_cases i <;> fin_cases j <;> simp [diagCoef, coord0_eq_xc, coord0_eq_ρc] <;>
      first
      | (rw [abs_le]; constructor <;> linarith)
      | linarith
  · simp; linarith


/-! ## Bounds of the connection deviation on the box -/

section GammaBounds

variable (O r d η G)

/-- The pulled-back metric is differentiable and symmetric, so `chr` is symmetric. -/
lemma chr_symm_pull (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G) (w : E3)
    (m i j : Fin 3) : chr (pullMetric O r d η G) w m i j = chr (pullMetric O r d η G) w m j i :=
  chr_symm ((contDiff_pullMetric (n := 1) (hG.smooth.of_le (by norm_num))).differentiable
    one_ne_zero) (fun w a b => by simp only [pullMetric_apply]; exact hG.symm _ _ _) w m i j

lemma contDiff_chr_pull (hs : 0 < s₀ r d η)
    (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G) (m i j : Fin 3) :
    ContDiff ℝ 1 fun w => chr (pullMetric O r d η G) w m i j :=
  contDiff_chr ((contDiff_pullMetric hG.smooth).of_le (by norm_num))
    (fun w a ha => pullMetric_pos hs hG.coercive w a ha) m i j

variable {O r d η G}

lemma devΓA_polar_eq (c Z : E3) (a₁ a₂ b' : ℝ) (k i j : Fin 3) :
    devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ (xc r d η c) c a₁ a₂ b' Z k i j =
      (if k = j then diagCoef r d η (polarBox r d η c Z) i j else 0) +
        coef r d η (polarBox r d η c Z) k i j *
          chr (pullMetric O r d η G) (polarBox r d η c Z) k i j - modelΓ a₁ a₂ b' k i j := rfl

include hs hG in
/-- The mean value step: `|chr(Φ Z) − chr(c)| ≤ 2 X1 t L` on the box. -/
lemma abs_chr_box_sub {c : E3} {L X1 : ℝ} (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (hX1 : ∀ Z ∈ boxSet L, ∀ k i j,
      ‖fderiv ℝ (fun w => chr (pullMetric O r d η G) w k i j) (polarBox r d η c Z)‖ ≤ X1)
    {Z : E3} (hZ : Z ∈ boxSet L) (k i j : Fin 3) :
    |chr (pullMetric O r d η G) (polarBox r d η c Z) k i j - chr (pullMetric O r d η G) c k i j|
      ≤ X1 * xc r d η c * (2 * L) := by
  set f := fun Z => chr (pullMetric O r d η G) (polarBox r d η c Z) k i j
  have hdiff : Differentiable ℝ fun w => chr (pullMetric O r d η G) w k i j :=
    (contDiff_chr_pull r d η O G hs hG k i j).differentiable one_ne_zero
  have hF : ∀ Z, HasFDerivAt f ((fderiv ℝ (fun w => chr (pullMetric O r d η G) w k i j)
      (polarBox r d η c Z)).comp (boxLinA (ρc r d η c)⁻¹ (xc r d η c))) Z := fun Z =>
    (hdiff _).hasFDerivAt.comp Z (hasFDerivAt_boxMapA _ _ c Z)
  have hlin := norm_boxLinA_le hb.t_pos.le (by have := hb.p_pos; have := hb.t_pos; positivity)
    hb.at2_le
  have hX1n : 0 ≤ X1 := (norm_nonneg _).trans (hX1 0 (zero_mem_boxSet hb.L_nonneg) k i j)
  have hbd : ∀ Z ∈ boxSet L, ‖fderiv ℝ f Z‖ ≤ X1 * xc r d η c := fun Z hZ => by
    rw [(hF Z).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (hX1 Z hZ k i j) hlin (norm_nonneg _) hX1n
  have h := (convex_boxSet L).norm_image_sub_le_of_norm_fderiv_le
    (fun Z _ => (hF Z).differentiableAt) hbd (zero_mem_boxSet hb.L_nonneg) hZ
  have h0 : f 0 = chr (pullMetric O r d η G) c k i j := by simp [f, polarBox_at_zero]
  rw [h0, sub_zero, Real.norm_eq_abs] at h
  refine h.trans ?_
  have := norm_le_of_box hZ
  have : 0 ≤ X1 * xc r d η c := mul_nonneg hX1n hb.t_pos.le
  gcongr

/-- The connection deviation's sup bound `γδ`. -/
def gammaδ (p t L X0 X1 : ℝ) : ℝ := 2 * t * L * (t * X0 + p * X1) + 3 / 2 * t * (2 + X0)

/-- **The connection deviation on the box is `O(x_j)`**, bend frozen at the centre. -/
theorem abs_devΓA_polar {c : E3} {L X0 X1 : ℝ} (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (hX0 : ∀ Z ∈ boxSet L, ∀ k i j,
      |chr (pullMetric O r d η G) (polarBox r d η c Z) k i j| ≤ X0)
    (hX1 : ∀ Z ∈ boxSet L, ∀ k i j,
      ‖fderiv ℝ (fun w => chr (pullMetric O r d η G) w k i j) (polarBox r d η c Z)‖ ≤ X1)
    {Z : E3} (hZ : Z ∈ boxSet L) (k i j : Fin 3) :
    |devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ (xc r d η c) c
        (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) Z k i j| ≤
      gammaδ (ρc r d η c) (xc r d η c) L X0 X1 := by
  have hz := hZ 0
  have hXb := hb.X_bounds hz
  have hXs := hb.abs_X_sub hz
  rw [← Xh, ← xc_polarBox (r := r) (d := d) (η := η) c Z] at hXb hXs
  have ht := hb.t_pos; have hp := hb.p_pos; have hL := hb.L_nonneg
  have hX0n : 0 ≤ X0 := (abs_nonneg _).trans (hX0 0 (zero_mem_boxSet hL) 0 0 0)
  have hX1n : 0 ≤ X1 := (norm_nonneg _).trans (hX1 0 (zero_mem_boxSet hL) 0 0 0)
  have hxw : 0 ≤ xc r d η (polarBox r d η c Z) := by linarith [hXb.1]
  rw [devΓA_polar_eq]
  unfold gammaδ
  by_cases hblk : IsBlock k i j
  · rw [modelΓ_centre_block (chr_symm_pull r d η O G hG c 0 2 1) hblk, diag_block hblk,
      coef_block hblk, zero_add]
    have hρ : ρc r d η (polarBox r d η c Z) - ρc r d η c =
        xc r d η (polarBox r d η c Z) - xc r d η c := by
      simp only [ρc_eq]; ring
    have hmv := abs_chr_box_sub (hs := hs) (hG := hG) hb hX1 hZ k i j
    have e1 : ρc r d η (polarBox r d η c Z) * chr (pullMetric O r d η G) (polarBox r d η c Z) k i j
        - ρc r d η c * chr (pullMetric O r d η G) c k i j =
        (ρc r d η (polarBox r d η c Z) - ρc r d η c) *
          chr (pullMetric O r d η G) (polarBox r d η c Z) k i j +
        ρc r d η c * (chr (pullMetric O r d η G) (polarBox r d η c Z) k i j -
          chr (pullMetric O r d η G) c k i j) := by ring
    rw [e1, hρ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hp]
    have b1 := mul_le_mul hXs (hX0 Z hZ k i j) (abs_nonneg _) (by positivity)
    have b2 := mul_le_mul_of_nonneg_left hmv hp.le
    nlinarith [mul_nonneg ht.le hX0n]
  · rw [modelΓ_off_block _ _ _ hblk, sub_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have b1 := abs_diag_le hs hxw k i j
    have b2 := mul_le_mul (abs_coef_off_block hs hxw hblk) (hX0 Z hZ k i j) (abs_nonneg _) hxw
    nlinarith [mul_nonneg ht.le (mul_nonneg hL (add_nonneg (mul_nonneg ht.le hX0n)
      (mul_nonneg hp.le hX1n)))]


/-- The connection deviation's derivative bound `γ₁'`. -/
def gamma1 (p t X0 X1 : ℝ) : ℝ := 3 / 2 * p * t * (3 + 3 * X0 + 2 * X1)

lemma contDiff_polarBox (c : E3) : ContDiff ℝ 1 (polarBox r d η c) := by
  have : polarBox r d η c = fun Z => c + boxLinA (ρc r d η c)⁻¹ (xc r d η c) Z := rfl
  rw [this]; exact contDiff_const.add (boxLinA _ _).contDiff

lemma contDiff_devΓA_polar (c : E3) (a₁ a₂ b' : ℝ) (k i j : Fin 3) :
    ContDiff ℝ 1 fun Z =>
      devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ (xc r d η c) c a₁ a₂ b' Z k i j :=
  (((polarCapChart O r d η η₂ G hs hG).contDiff_Γ k i j).comp (contDiff_polarBox c)).sub
    contDiff_const

/-- **The derivative of the connection deviation on the box is `O(x_j)`.** -/
theorem norm_fderiv_devΓA_polar {c : E3} {L X0 X1 : ℝ}
    (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (hX0 : ∀ Z ∈ boxSet L, ∀ k i j,
      |chr (pullMetric O r d η G) (polarBox r d η c Z) k i j| ≤ X0)
    (hX1 : ∀ Z ∈ boxSet L, ∀ k i j,
      ‖fderiv ℝ (fun w => chr (pullMetric O r d η G) w k i j) (polarBox r d η c Z)‖ ≤ X1)
    (a₁ a₂ b' : ℝ) {Z : E3} (hZ : Z ∈ boxSet L) (k i j : Fin 3) :
    ‖fderiv ℝ (fun Z => devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ (xc r d η c) c
        a₁ a₂ b' Z k i j) Z‖ ≤ gamma1 (ρc r d η c) (xc r d η c) X0 X1 := by
  obtain ⟨A, A', B, B', gA, gB, hAB⟩ := Γp_shape hs k i j
  set g := pullMetric O r d η G
  set w := polarBox r d η c Z with hw
  have hdiff : Differentiable ℝ fun w => chr g w k i j :=
    (contDiff_chr_pull r d η O G hs hG k i j).differentiable one_ne_zero
  have hfun : (fun Z => devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ (xc r d η c) c
      a₁ a₂ b' Z k i j) = fun Z => (fun w : E3 => A (w 0) + B (w 0) * chr g w k i j)
        (polarBox r d η c Z) - modelΓ a₁ a₂ b' k i j := by
    funext Z; rw [devΓA_polar_eq, (hAB _).1, (hAB _).2]
  have hH : HasFDerivAt (fun w : E3 => A (w 0) + B (w 0) * chr g w k i j)
      (A' (w 0) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) +
        (B (w 0) • fderiv ℝ (fun w => chr g w k i j) w +
          chr g w k i j • (B' (w 0) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)))) w :=
    (hasFDerivAt_coord0 (gA.der _)).add
      ((hasFDerivAt_coord0 (gB.der _)).mul (hdiff w).hasFDerivAt)
  have hT := (hH.comp Z (hasFDerivAt_boxMapA _ _ c Z)).sub_const (modelΓ a₁ a₂ b' k i j)
  have hT' : HasFDerivAt (fun Z => (fun w : E3 => A (w 0) + B (w 0) * chr g w k i j)
    (polarBox r d η c Z) - modelΓ a₁ a₂ b' k i j) _ Z := hT
  rw [hfun, hT'.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hz := hZ 0
  have hXb := hb.X_bounds hz
  rw [← Xh, ← xc_polarBox (r := r) (d := d) (η := η) c Z] at hXb
  have ht := hb.t_pos; have hp := hb.p_pos
  have hx0 : 0 ≤ xf r d η (w 0) := by rw [← coord0_eq_xc]; linarith [hXb.1]
  have hρw : ρf r d η (w 0) ≤ 3 / 2 * ρc r d η c := by
    rw [← coord0_eq_ρc, hw, ρc_polarBox]; nlinarith [hb.E_le hz]
  have hρ0 : 0 < ρf r d η (w 0) := ρf_pos hs _
  obtain ⟨hA0, hA1⟩ := gA.bd _ hx0
  obtain ⟨hB0, hB1⟩ := gB.bd _ hx0
  have hlin := norm_boxLinA_le ht.le (by positivity) hb.at2_le
  have hX0n : 0 ≤ X0 := (abs_nonneg _).trans (hX0 0 (zero_mem_boxSet hb.L_nonneg) 0 0 0)
  have hX1n : 0 ≤ X1 := (norm_nonneg _).trans (hX1 0 (zero_mem_boxSet hb.L_nonneg) 0 0 0)
  have hnorm : ‖A' (w 0) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) +
      (B (w 0) • fderiv ℝ (fun w => chr g w k i j) w +
        chr g w k i j • (B' (w 0) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)))‖ ≤
      3 * ρf r d η (w 0) + (2 * ρf r d η (w 0) * X1 + X0 * (3 * ρf r d η (w 0))) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_smul_proj_le _).trans hA1) ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hB0 (hX1 Z hZ k i j) (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hX0 Z hZ k i j) ((norm_smul_proj_le _).trans hB1) (norm_nonneg _) hX0n
  calc _ ≤ (3 * ρf r d η (w 0) + (2 * ρf r d η (w 0) * X1 + X0 * (3 * ρf r d η (w 0)))) *
        xc r d η c := mul_le_mul hnorm hlin (norm_nonneg _) (by positivity)
    _ ≤ gamma1 (ρc r d η c) (xc r d η c) X0 X1 := by
        unfold gamma1
        have : 0 ≤ 3 + 3 * X0 + 2 * X1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hρw (mul_nonneg ht.le this)]

end GammaBounds

/-! ## The explicit frame and zeroth-order deviations: `C¹`, bounds -/

/-- The explicit frame deviation. -/
def devEx (p t : ℝ) (Z : E3) (i m : Fin 3) : ℝ :=
  if i = m then (if i = 0 then g00 p t (Z 0) else g11 p t (Z 0)) else 0

/-- The explicit zeroth-order deviation. -/
def devCx (q p t : ℝ) (Z : E3) (i : Fin 3) : ℝ := if i = 0 then gC q p t (Z 0) else 0

lemma contDiff_coord0_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 fun Z : E3 => f (Z 0) := hf.comp (contDiff_coord 0)

lemma contDiff_g00 (p t : ℝ) : ContDiff ℝ 1 (g00 p t) := by unfold g00 Xh; fun_prop
lemma contDiff_g11 (p t : ℝ) : ContDiff ℝ 1 (g11 p t) := by unfold g11 Xh; fun_prop
lemma contDiff_gC (q p t : ℝ) : ContDiff ℝ 1 (gC q p t) := by unfold gC Xh; fun_prop

lemma contDiff_devEx (p t : ℝ) (i m : Fin 3) : ContDiff ℝ 1 fun Z => devEx p t Z i m := by
  unfold devEx
  split_ifs
  · exact contDiff_coord0_comp (contDiff_g00 p t)
  · exact contDiff_coord0_comp (contDiff_g11 p t)
  · exact contDiff_const

lemma contDiff_devCx (q p t : ℝ) (i : Fin 3) : ContDiff ℝ 1 fun Z => devCx q p t Z i := by
  unfold devCx
  split_ifs
  · exact contDiff_coord0_comp (contDiff_gC q p t)
  · exact contDiff_const

lemma norm_fderiv_coord0_le {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) (Z : E3) :
    ‖fderiv ℝ (fun Z : E3 => f (Z 0)) Z‖ ≤ |f' (Z 0)| := by
  rw [(hasFDerivAt_coord0 (hf (Z 0))).fderiv]; exact norm_smul_proj_le _

namespace BoxScalar

variable {p t L : ℝ} (h : BoxScalar p t L)
include h

lemma abs_devEx_le {Z : E3} (hZ : Z ∈ boxSet L) (i m : Fin 3) :
    |devEx p t Z i m| ≤ 10 * t * L := by
  have := h.abs_g00_le (hZ 0); have := h.abs_g11_le (hZ 0)
  have ht := h.t_pos; have hL := h.L_nonneg
  unfold devEx; split_ifs
  · assumption
  · nlinarith
  · simp; positivity

lemma norm_fderiv_devEx_le {Z : E3} (hZ : Z ∈ boxSet L) (i m : Fin 3) :
    ‖fderiv ℝ (fun Z => devEx p t Z i m) Z‖ ≤ 6 * t := by
  have hp := h.p_pos.ne'; have ht := h.t_pos
  unfold devEx; split_ifs
  · exact (norm_fderiv_coord0_le (fun z => hasDerivAt_g00 p t z hp) Z).trans (h.abs_dg00_le (hZ 0))
  · exact (norm_fderiv_coord0_le (fun z => hasDerivAt_g11 p t z hp) Z).trans
      ((h.abs_dg11_le (hZ 0)).trans (by linarith))
  · simp; positivity

lemma abs_devCx_le (q : ℝ) {Z : E3} (hZ : Z ∈ boxSet L) (i : Fin 3) :
    |devCx q p t Z i| ≤ 3 / 2 * |q| * t := by
  unfold devCx; split_ifs
  · exact h.abs_gC_le q (hZ 0)
  · simp; have := h.t_pos; positivity

lemma norm_fderiv_devCx_le (q : ℝ) {Z : E3} (hZ : Z ∈ boxSet L) (i : Fin 3) :
    ‖fderiv ℝ (fun Z => devCx q p t Z i) Z‖ ≤ 3 / 2 * |q| * t ^ 2 := by
  have hp := h.p_pos.ne'
  unfold devCx; split_ifs
  · exact (norm_fderiv_coord0_le (fun z => hasDerivAt_gC q p t z hp) Z).trans
      (h.abs_dgC_le q (hZ 0))
  · simp; positivity

end BoxScalar


/-! ## The cut deviations and `gaugeCoeffToBox` -/

section Assembly

open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (IsBdd betaF dFr)
open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D (betaOf gaugeCoeffToBox)

variable (O r d η η₂ G hs hG)

/-- The cut frame deviation `ψ · devE`. -/
def cutE (ψ : E3 → ℝ) (c : E3) : E3 → Fin 3 → Fin 3 → ℝ := fun Z i m =>
  ψ Z * devEA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ (xc r d η c) c Z i m

/-- The cut zeroth-order deviation `ψ · devC`. -/
def cutC (F : ℝ) (s ψ : E3 → ℝ) (c : E3) : E3 → Fin 3 → ℝ := fun Z i =>
  ψ Z * devCA (polarCapChart O r d η η₂ G hs hG) F (ρc r d η c)⁻¹ (xc r d η c) c s Z i

/-- The cut connection deviation `ψ · devΓ`, bend frozen at the centre. -/
def cutΓ (ψ : E3 → ℝ) (c : E3) : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun Z k i j =>
  ψ Z * devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ (xc r d η c) c
    (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
    (bC r d η (pullMetric O r d η G) c) Z k i j

variable {O r d η η₂ G hs hG}

/-- The data of one polar box: centre, box size, transport factor, Christoffel bounds and the
two cut-offs (`ψ = 1` on `supp φ`, `ψ = 0` off the box). -/
structure PolarBoxData (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (G : Form3D) (c : E3)
    (L q σ X0 X1 Gφ Gψ : ℝ) (s φ ψ : E3 → ℝ) : Prop where
  box : BoxScalar (ρc r d η c) (xc r d η c) L
  σ_ne : σ ≠ 0
  s_eq : ∀ Z ∈ boxSet L, s =ᶠ[nhds Z] fun Z => σ * xc r d η (polarBox r d η c Z) ^ q
  chr0 : ∀ Z ∈ boxSet L, ∀ k i j,
    |chr (pullMetric O r d η G) (polarBox r d η c Z) k i j| ≤ X0
  chr1 : ∀ Z ∈ boxSet L, ∀ k i j,
    ‖fderiv ℝ (fun w => chr (pullMetric O r d η G) w k i j) (polarBox r d η c Z)‖ ≤ X1
  φ_C1 : ContDiff ℝ 1 φ
  φ_le : ∀ Z, |φ Z| ≤ 1
  φ_grad : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ Gφ
  ψ_C1 : ContDiff ℝ 1 ψ
  ψ_le : ∀ Z, |ψ Z| ≤ 1
  ψ_grad : ∀ Z, ‖fderiv ℝ ψ Z‖ ≤ Gψ
  ψ_supp : ∀ Z, ψ Z ≠ 0 → Z ∈ boxSet L
  φψ : ∀ Z, φ Z * ψ Z = φ Z

namespace PolarBoxData

variable {c : E3} {L q σ X0 X1 Gφ Gψ : ℝ} {s φ ψ : E3 → ℝ}
  (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ)
include D

lemma φ_supp : ∀ Z, φ Z ≠ 0 → Z ∈ boxSet L := fun Z h => D.ψ_supp Z fun h0 => by
  have := D.φψ Z; rw [h0, mul_zero] at this; exact h this.symm

lemma cutE_eq (Z : E3) (i m : Fin 3) :
    cutE r d η O η₂ G hs hG ψ c Z i m = ψ Z * devEx (ρc r d η c) (xc r d η c) Z i m := by
  rw [cutE, devEA_polar c Z D.box.t_pos]; rfl

lemma cutC_eq (F : ℝ) (Z : E3) (i : Fin 3) :
    cutC r d η O η₂ G hs hG F s ψ c Z i = ψ Z * devCx q (ρc r d η c) (xc r d η c) Z i := by
  by_cases h0 : ψ Z = 0
  · simp [cutC, h0]
  · have hZ := D.ψ_supp Z h0
    have hXb := D.box.X_bounds (hZ 0)
    rw [← Xh, ← xc_polarBox (r := r) (d := d) (η := η) c Z] at hXb
    rw [cutC, devCA_polar c Z D.box.t_pos F σ q D.σ_ne (D.s_eq Z hZ)
      (by linarith [hXb.1, D.box.t_pos])]
    rfl

lemma φ_mul_cut (Z : E3) (x : ℝ) : φ Z * (ψ Z * x) = φ Z * x := by
  rw [← mul_assoc, D.φψ]

/-- The `ψ`-cut deviations are `C¹` with explicit bounds (what the box-data `CutData` needs). -/
theorem cut_C1 (F : ℝ) :
    (∀ i m, ContDiff ℝ 1 (fun Z => cutE r d η O η₂ G hs hG ψ c Z i m) ∧
      (∀ Z, |cutE r d η O η₂ G hs hG ψ c Z i m| ≤ 10 * xc r d η c * L) ∧
      ∀ Z, ‖fderiv ℝ (fun Z => cutE r d η O η₂ G hs hG ψ c Z i m) Z‖ ≤
        6 * xc r d η c + Gψ * (10 * xc r d η c * L)) ∧
    (∀ i, ContDiff ℝ 1 (fun Z => cutC r d η O η₂ G hs hG F s ψ c Z i) ∧
      (∀ Z, |cutC r d η O η₂ G hs hG F s ψ c Z i| ≤ 3 / 2 * |q| * xc r d η c) ∧
      ∀ Z, ‖fderiv ℝ (fun Z => cutC r d η O η₂ G hs hG F s ψ c Z i) Z‖ ≤
        3 / 2 * |q| * xc r d η c ^ 2 + Gψ * (3 / 2 * |q| * xc r d η c)) ∧
    (∀ k i j, ContDiff ℝ 1 (fun Z => cutΓ r d η O η₂ G hs hG ψ c Z k i j) ∧
      (∀ Z, |cutΓ r d η O η₂ G hs hG ψ c Z k i j| ≤
        gammaδ (ρc r d η c) (xc r d η c) L X0 X1) ∧
      ∀ Z, ‖fderiv ℝ (fun Z => cutΓ r d η O η₂ G hs hG ψ c Z k i j) Z‖ ≤
        gamma1 (ρc r d η c) (xc r d η c) X0 X1 +
          Gψ * gammaδ (ρc r d η c) (xc r d η c) L X0 X1) := by
  have hb := D.box
  have ht := hb.t_pos; have hp := hb.p_pos; have hL := hb.L_nonneg
  have hX0n : 0 ≤ X0 := (abs_nonneg _).trans (D.chr0 0 (zero_mem_boxSet hL) 0 0 0)
  have hX1n : 0 ≤ X1 := (norm_nonneg _).trans (D.chr1 0 (zero_mem_boxSet hL) 0 0 0)
  refine ⟨fun i m => ?_, fun i => ?_, fun k i j => ?_⟩
  · have e : (fun Z => cutE r d η O η₂ G hs hG ψ c Z i m) =
        fun Z => ψ Z * devEx (ρc r d η c) (xc r d η c) Z i m := funext fun Z => D.cutE_eq Z i m
    rw [e]; simp only [D.cutE_eq]
    exact cut_bounds (isClosed_boxSet L) D.ψ_C1 (contDiff_devEx _ _ i m) D.ψ_le D.ψ_grad
      D.ψ_supp (fun Z hZ => hb.abs_devEx_le hZ i m) (fun Z hZ => hb.norm_fderiv_devEx_le hZ i m)
      (by positivity) (by positivity)
  · have e : (fun Z => cutC r d η O η₂ G hs hG F s ψ c Z i) =
        fun Z => ψ Z * devCx q (ρc r d η c) (xc r d η c) Z i := funext fun Z => D.cutC_eq F Z i
    rw [e]; simp only [D.cutC_eq F]
    exact cut_bounds (isClosed_boxSet L) D.ψ_C1 (contDiff_devCx _ _ _ i) D.ψ_le D.ψ_grad
      D.ψ_supp (fun Z hZ => hb.abs_devCx_le q hZ i)
      (fun Z hZ => hb.norm_fderiv_devCx_le q hZ i) (by positivity) (by positivity)
  · exact cut_bounds (isClosed_boxSet L) D.ψ_C1 (contDiff_devΓA_polar c _ _ _ k i j) D.ψ_le
      D.ψ_grad D.ψ_supp (fun Z hZ => abs_devΓA_polar hb D.chr0 D.chr1 hZ k i j)
      (fun Z hZ => norm_fderiv_devΓA_polar hb D.chr0 D.chr1 _ _ _ hZ k i j)
      (by unfold gammaδ; positivity) (by unfold gamma1; positivity)

/-- **C2**: on a polar box, the cut deviations satisfy every hypothesis of
`GaugeCoeffToBox3D.gaugeCoeffToBox`, with `κ = max |a₁| (max |a₂| |b|)` (centre bend) and
`e_δ = e₀ = 10 x_j L`, `c_δ = c₀ = (3/2)|q| x_j`, `γ_δ = γ₀ = gammaδ`,
`e₁ = 6 x_j + G_φ e₀`, `c₁ = (3/2)|q| x_j² + G_φ c₀`, `γ₁ = gamma1 + G_φ γ₀`. -/
theorem gaugeCoeff (F : ℝ) (hF : 0 ≤ F) :
    let g := pullMetric O r d η G
    let a₁ := a1C r d η g c
    let a₂ := a2C r d η g c
    let b := bC r d η g c
    let κ := max |a₁| (max |a₂| |b|)
    let dE := cutE r d η O η₂ G hs hG ψ c
    let dc := cutC r d η O η₂ G hs hG F s ψ c
    let dΓ := cutΓ r d η O η₂ G hs hG ψ c
    let t := xc r d η c
    let eδ := 10 * t * L
    let cδ := 3 / 2 * |q| * t
    let γδ := gammaδ (ρc r d η c) t L X0 X1
    (∀ o i l, IsBdd (dsCoef dE dc dΓ o i l)) ∧
    (∀ o i l, Differentiable ℝ fun x => (φ x : ℂ) * dsCoef dE dc dΓ o i l x) ∧
    (∀ o i l x, ‖(φ x : ℂ) * dsCoef dE dc dΓ o i l x‖ ≤ √2 * (eδ + cδ + γδ)) ∧
    (∀ o i l x, ‖fderiv ℝ (fun x => (φ x : ℂ) * dsCoef dE dc dΓ o i l x) x‖ ≤
      √2 * ((6 * t + Gφ * eδ) + (3 / 2 * |q| * t ^ 2 + Gφ * cδ) +
        (gamma1 (ρc r d η c) t X0 X1 + Gφ * γδ))) ∧
    (∀ o l j, MeasureTheory.AEStronglyMeasurable (betaOf (dsCoef dE dc dΓ) o l j)) ∧
    (∀ o l j x, ‖betaOf (dsCoef dE dc dΓ) o l j x‖ ≤ √2 * (eδ + cδ + γδ)) ∧
    (∀ o l j x, ‖betaF F a₁ a₂ b o l j x + betaOf (dsCoef dE dc dΓ) o l j x‖ ≤
      dFr F κ + √2 * (eδ + cδ + γδ)) := by
  intro g a₁ a₂ b κ dE dc dΓ t eδ cδ γδ
  obtain ⟨hE, hC, hΓ⟩ := D.cut_C1 (hs := hs) (hG := hG) (η₂ := η₂) F
  have hb := D.box
  have ht := hb.t_pos; have hp := hb.p_pos; have hL := hb.L_nonneg
  have hX0n : 0 ≤ X0 := (abs_nonneg _).trans (D.chr0 0 (zero_mem_boxSet hL) 0 0 0)
  have hX1n : 0 ≤ X1 := (norm_nonneg _).trans (D.chr1 0 (zero_mem_boxSet hL) 0 0 0)
  -- the `φ`-cut is the `φ`-cut of the uncut explicit deviation
  have fE := fun i m => cut_bounds (isClosed_boxSet L) D.φ_C1 (contDiff_devEx (ρc r d η c) t i m)
    D.φ_le D.φ_grad D.φ_supp (fun Z hZ => hb.abs_devEx_le hZ i m)
    (fun Z hZ => hb.norm_fderiv_devEx_le hZ i m) (by positivity) (by positivity)
  have fC := fun i => cut_bounds (isClosed_boxSet L) D.φ_C1 (contDiff_devCx q (ρc r d η c) t i)
    D.φ_le D.φ_grad D.φ_supp (fun Z hZ => hb.abs_devCx_le q hZ i)
    (fun Z hZ => hb.norm_fderiv_devCx_le q hZ i) (by positivity) (by positivity)
  have fΓ := fun k i j => cut_bounds (isClosed_boxSet L) D.φ_C1
    (contDiff_devΓA_polar (hs := hs) (hG := hG) (η₂ := η₂) c a₁ a₂ b k i j) D.φ_le D.φ_grad
    D.φ_supp (fun Z hZ => abs_devΓA_polar hb D.chr0 D.chr1 hZ k i j)
    (fun Z hZ => norm_fderiv_devΓA_polar hb D.chr0 D.chr1 _ _ _ hZ k i j)
    (by unfold gammaδ; positivity) (by unfold gamma1; positivity)
  have eE : ∀ i m, (fun Z => φ Z * dE Z i m) =
      fun Z => φ Z * devEx (ρc r d η c) t Z i m := fun i m => funext fun Z => by
    simp only [dE]; rw [D.cutE_eq, D.φ_mul_cut]
  have eC : ∀ i, (fun Z => φ Z * dc Z i) = fun Z => φ Z * devCx q (ρc r d η c) t Z i :=
    fun i => funext fun Z => by simp only [dc]; rw [D.cutC_eq, D.φ_mul_cut]
  have eΓ : ∀ k i j, (fun Z => φ Z * dΓ Z k i j) = fun Z => φ Z *
      devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ t c a₁ a₂ b Z k i j :=
    fun k i j => funext fun Z => by simp only [dΓ, cutΓ]; rw [D.φ_mul_cut]
  refine gaugeCoeffToBox hF (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
    (fun i m => (hE i m).1.continuous.measurable) (fun i => (hC i).1.continuous.measurable)
    (fun k i j => (hΓ k i j).1.continuous.measurable)
    (fun Z i m => (hE i m).2.1 Z) (fun Z i => (hC i).2.1 Z) (fun Z k i j => (hΓ k i j).2.1 Z)
    (fun Z i m => ?_) (fun Z i => ?_) (fun Z k i j => ?_)
    (fun i m => ?_) (fun i => ?_) (fun k i j => ?_)
    (fun Z i m => ?_) (fun Z i => ?_) (fun Z k i j => ?_)
  · rw [show φ Z * dE Z i m = φ Z * devEx (ρc r d η c) t Z i m from congrFun (eE i m) Z]
    exact (fE i m).2.1 Z
  · rw [show φ Z * dc Z i = φ Z * devCx q (ρc r d η c) t Z i from congrFun (eC i) Z]
    exact (fC i).2.1 Z
  · rw [show φ Z * dΓ Z k i j = φ Z * devΓA (polarCapChart O r d η η₂ G hs hG) (ρc r d η c)⁻¹ t c
      a₁ a₂ b Z k i j from congrFun (eΓ k i j) Z]
    exact (fΓ k i j).2.1 Z
  · rw [eE]; exact (D.φ_C1.mul (contDiff_devEx _ _ i m)).differentiable one_ne_zero
  · rw [eC]; exact (D.φ_C1.mul (contDiff_devCx _ _ _ i)).differentiable one_ne_zero
  · rw [eΓ]; exact (D.φ_C1.mul (contDiff_devΓA_polar c _ _ _ k i j)).differentiable one_ne_zero
  · rw [eE]; exact (fE i m).2.2 Z
  · rw [eC]; exact (fC i).2.2 Z
  · rw [eΓ]; exact (fΓ k i j).2.2 Z

end PolarBoxData

end Assembly

end Polar

end MathlibExt.Analysis.Scattering.PolarBoxDeviation3D
